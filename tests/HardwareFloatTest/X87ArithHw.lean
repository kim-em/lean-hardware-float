/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Hw

/-!
# x87 arithmetic and comparison harness: ops, model, inputs

The arithmetic and comparison ops of the x87 driver (`tests/hw/x87/arith.S`, the
`<op2>` commands of `tests/hw/x87/driver.c`): every encoded form of `fadd`,
`fsub`, `fsubr`, `fmul`, `fdiv` and `fdivr`, `fsqrt`, every comparison, the
x87 consumer sequences, and glibc's `fmal` and `sqrtl`; the model of each
in `X86Float.X87` (`X86Float/X87/Spec/Arith.lean`); the edge corpus and random
inputs; the fault variants (tests/ORACLES.md).

A reply is `R <r0> <r1> <sw> <rflags> <tag> <sw'>`: the registers left on
the stack after the instruction (raw 80-bit patterns, `ST(0)` first), the
status word read at once after it, for `fcomi`/`fucomi` RFLAGS, and the
tag word and status word after the stub's stores.  The stubs preset
`C3 C1 C0` to 1 before the instruction, so the model predicts every
condition code the instruction must write.  `TOP` in the first status word
shows how many registers the instruction left (one fewer for each pop);
the tag word `0xFFFF` and `TOP = 0` after the stores show that the stub
stored exactly those.
-/
namespace HardwareFloatTest.X87Arith
open IEEEFloat X86Float HardwareFloatTest.X87Hw

/-! ## Expected and observed outcomes -/

/-- What the model predicts.  `r0`, `r1`: the registers left (or a
sequence's integer result), `none` when the op leaves none there. -/
structure Expect where
  r0 : Option Nat := none
  r1 : Option Nat := none
  flags : Nat := 0
  c1 : Bool := false
  /-- `C3 C2 C0`, compared when given. -/
  codes : Option (Bool × Bool × Bool) := none
  /-- `ZF PF CF`, compared when given (and then `OF SF AF` must be 0). -/
  zpc : Option (Bool × Bool × Bool) := none
  /-- The flags compared (status-word bits 0–5). -/
  flagMask : Nat := 0x3F
  /-- `C1` compared. -/
  c1Check : Bool := true
  /-- A NaN `r0` is matched by any NaN (the libm oracles: non-NaN result
  bits only). -/
  nanAny : Bool := false
  /-- A note printed with a mismatch (the sequences' specification
  function, when it disagrees with the composed instructions). -/
  note : String := ""
  /-- `TOP` in the status word read after the instruction, compared when
  given (and then the stack must be empty after the stub's stores). -/
  top : Option Nat := none
deriving Repr, Inhabited, BEq

def b01 (b : Bool) : String := if b then "1" else "0"

def optHex : Option Nat → String
  | some x => hexN x
  | none => "-"

def Expect.render (e : Expect) : String :=
  let codes := match e.codes with
    | some (c3, c2, c0) => s!" C3C2C0={b01 c3}{b01 c2}{b01 c0}" | none => ""
  let zpc := match e.zpc with
    | some (z, p, c) => s!" ZPC={b01 z}{b01 p}{b01 c}" | none => ""
  let mask := if e.flagMask == 0x3F then "" else s!" (flags mask {toHex e.flagMask})"
  let c1 := if e.c1Check then s!" C1={b01 e.c1}" else ""
  let note := if e.note == "" then "" else s!" [{e.note}]"
  let top := match e.top with
    | some t => s!" TOP={t}, then tag=ffff TOP=0" | none => ""
  s!"{optHex e.r0} {optHex e.r1} flags={toHex e.flags}{mask}{c1}{codes}{zpc}{top}{note}"

/-- A hardware reply, or `err msg` (an infrastructure error).  `stk`: the
tag word and status word after the stub's stores. -/
inductive HwOut where
  | ok (r0 r1 : Option Nat) (sw : Nat) (rf : Option Nat) (stk : Option (Nat × Nat))
  | err (msg : String)
deriving Repr, Inhabited, BEq

/-- `TOP`, status-word bits 11–13. -/
def topOf (sw : Nat) : Nat := (sw >>> 11) % 8

def HwOut.render : HwOut → String
  | .ok r0 r1 sw rf stk =>
    let rfs := match rf with
      | some f => s!" rflags={toHex f} (ZPC={b01 (bit f 6)}{b01 (bit f 2)}{b01 (bit f 0)} \
          OF SF AF={b01 (bit f 11)}{b01 (bit f 7)}{b01 (bit f 4)})"
      | none => ""
    let stks := match stk with
      | some (tag, fsw) => s!" then tag={toHex tag 4} TOP={topOf fsw}"
      | none => ""
    s!"{optHex r0} {optHex r1} sw={toHex sw 4} (flags={toHex (sw % 64)} C1={b01 (bit sw 9)} \
      C3C2C0={b01 (bit sw 14)}{b01 (bit sw 10)}{b01 (bit sw 8)} TOP={topOf sw}){rfs}{stks}"
  | .err m => s!"error {m}"

def isNaN80 (x : Nat) : Bool := exp80 x == 32767 && jbit80 x && frac80 x != 0

def agrees (e : Expect) : HwOut → Bool
  | .ok r0 r1 sw rf stk =>
    let r0ok := match e.r0, r0 with
      | some x, some y => if e.nanAny && isNaN80 x then isNaN80 y else x == y
      | none, none => true
      | _, _ => false
    let rfok := match e.zpc, rf with
      | some (z, p, c), some f =>
        bit f 6 == z && bit f 2 == p && bit f 0 == c && !bit f 11 && !bit f 7 && !bit f 4
      | none, none => true
      | _, _ => false
    let stackok := match e.top, stk with
      | some t, some (tag, fsw) => topOf sw == t && tag == 0xFFFF && topOf fsw == 0
      | some _, none => false
      | none, _ => true
    r0ok && r1 == e.r1 && rfok && stackok &&
      (sw % 64) &&& e.flagMask == e.flags &&& e.flagMask && !bit sw 6 && !bit sw 7 &&
      (!e.c1Check || bit sw 9 == e.c1) &&
      match e.codes with
      | some (c3, c2, c0) => bit sw 14 == c3 && bit sw 10 == c2 && bit sw 8 == c0
      | none => true
  | .err _ => false

/-! ## Fault variants -/

inductive Fault where
  | none
  /-- A finite nonzero computed result off by one in its last place. -/
  | ulp
  /-- A NaN result with another payload. -/
  | nan
  /-- The precision flag flipped. -/
  | flag
  /-- The sign of a zero result flipped. -/
  | zeroSign
  /-- The integer bit ignored: each 80-bit operand read with `J` as its
  exponent implies (a pseudo-denormal is a denormal, an unnormal a normal,
  a pseudo-infinity an infinity, a pseudo-NaN a NaN). -/
  | jbit
  /-- `C1` flipped. -/
  | c1
  /-- When both operands of the operation are NaNs of the same kind, the
  first one (quieted) in place of the one with the larger significand. -/
  | firstNaN
  /-- The operands of the operation exchanged (`fsub` computed as `fsubr`,
  a comparison's operands swapped). -/
  | swap
  /-- Not a model variant: the driver's `_late` stubs, which read the
  status word after the first result store. -/
  | late
  /-- Not a model variant: the driver's `_pop` stubs, in which each popping
  form pops once fewer (`faddp` as `fadd ST(0), ST(1)`, `fcompp` as
  `fcomp`), with the same value in `ST(0)` and the same stores. -/
  | pop
deriving DecidableEq, Repr, Inhabited

def Fault.all : List Fault :=
  [.ulp, .nan, .flag, .zeroSign, .jbit, .c1, .firstNaN, .swap, .late, .pop]

def Fault.name : Fault → String
  | .none => "none" | .ulp => "ulp" | .nan => "nan" | .flag => "flag" | .zeroSign => "zerosign"
  | .jbit => "jbit" | .c1 => "c1" | .firstNaN => "firstnan" | .swap => "swap" | .late => "late"
  | .pop => "pop"

def Fault.ofString? (s : String) : Option Fault := (Fault.none :: Fault.all).find? (·.name == s)

/-! ## The model -/

def f80 (x : Nat) : X87.F80 := BitVec.ofNat 80 x

/-- An 80-bit operand's encoding as the model reads it under fault `k`. -/
def rdBits (k : Fault) (x : Nat) : X87.F80 := f80 (if k == .jbit then canonJ x else x)

/-- An 80-bit operand as the model reads it under fault `k`. -/
def rd (k : Fault) (x : Nat) : X87.Ext := X87.Ext.ofBits (rdBits k x)

def m32 (b : Nat) : IEEEFloat.F32 := .ofBits (BitVec.ofNat 32 b)
def m64 (b : Nat) : IEEEFloat.F64 := .ofBits (BitVec.ofNat 64 b)

/-- The widened 80-bit pattern of an operand (for `firstNaN`): `none` for
an unsupported one. -/
def opBits (o : X87.Operand) : Option Nat := o.map fun (b, _) => (X87.ofCanon b).toNat

/-- Is `x` a canonical signalling NaN? -/
def isSNaN80 (x : Nat) : Bool := isNaN80 x && !bit x 62

/-- `firstNaN`: the first NaN (quieted) when both operands are NaNs of the
same kind. -/
def firstNaNOf (x y : X87.Operand) : Option Nat :=
  match opBits x, opBits y with
  | some a, some b =>
    if isNaN80 a && isNaN80 b && isSNaN80 a == isSNaN80 b then some (a ||| 2 ^ 62) else none
  | _, _ => none

/-- Apply a result fault to a computed 80-bit result. -/
def faultResult (k : Fault) (r : X87.Ext × X87.Status) : Nat × X87.Status :=
  let x := r.1.toBits.toNat
  let s := r.2
  match k with
  | .ulp => (if isFiniteNonzeroOf .f80 x then (x + 1) % 2 ^ 80 else x, s)
  | .nan =>
    if isNaN80 x then (if isNaN80 (x ^^^ 1) then x ^^^ 1 else x ^^^ 2, s) else (x, s)
  | .flag => (x, { s with flags := { s.flags with precision := !s.flags.precision } })
  | .zeroSign => (if isZeroOf .f80 x then x ^^^ 2 ^ 79 else x, s)
  | .c1 => (x, { s with c1 := !s.c1 })
  | _ => (x, s)

/-- A comparison outcome under a fault (`flag`, `c1`; the operand faults
are applied by the caller). -/
def faultCmp (k : Fault) (o : X87.CmpOutcome) : X87.CmpOutcome :=
  match k with
  | .flag => { o with status := { o.status with flags := { o.status.flags with
      precision := !o.status.flags.precision } } }
  -- `C1` flipped where the instruction writes it; where it leaves `C1`
  -- unchanged (`fcomi`, `fucomi`), the SDM's rule instead: `C1` cleared
  | .c1 => if o.writesC1 then { o with status := { o.status with c1 := !o.status.c1 } }
      else { o with writesC1 := true, status := { o.status with c1 := false } }
  | _ => o

/-- The encoded forms of a two-operand arithmetic instruction. -/
inductive Form where
  /-- `op ST(0), ST(1)` -/
  | st0i
  /-- `op ST(1), ST(0)` -/
  | sti0
  /-- `opp ST(1), ST(0)` -/
  | pop
  | m32 | m64 | i16 | i32
deriving DecidableEq, Repr, Inhabited

def Form.all : List Form := [.st0i, .sti0, .pop, .m32, .m64, .i16, .i32]

def arithName (op : X87.ArithOp) : String :=
  match op with
  | .add => "add" | .sub => "sub" | .subr => "subr" | .mul => "mul" | .div => "div" | .divr => "divr"

def Form.opName (f : Form) (op : X87.ArithOp) : String :=
  let n := arithName op
  match f with
  | .st0i => s!"f{n}_st0i" | .sti0 => s!"f{n}_sti0" | .pop => s!"f{n}p"
  | .m32 => s!"f{n}_m32" | .m64 => s!"f{n}_m64" | .i16 => s!"fi{n}_m16" | .i32 => s!"fi{n}_m32"

def Form.src : Form → Kind
  | .st0i | .sti0 | .pop => .f80 | .m32 => .f32 | .m64 => .f64 | .i16 => .int 16 | .i32 => .int 32

/-- The operation with its operands exchanged (`swap`). -/
def ArithOp.swapped : X87.ArithOp → X87.ArithOp
  | .sub => .subr | .subr => .sub | .div => .divr | .divr => .div | o => o

/-- The model of an arithmetic form: `a` is `ST(0)`, `b` is `ST(1)` or the
memory operand. -/
def arithModel (op : X87.ArithOp) (form : Form) (k : Fault) (rm : RoundingMode) (a b : Nat) :
    Expect :=
  let op := if k == .swap then ArithOp.swapped op else op
  -- the encoded form's public function (each runs the fast path)
  let r := match form with
    | .st0i => X87.Ext.arithWith op rm (rd k a) (rd k b)
    | .sti0 | .pop => X87.Ext.arithWith op rm (rd k b) (rd k a)
    | .m32 => X87.Ext.arithF32With op rm (rd k a) (m32 b)
    | .m64 => X87.Ext.arithF64With op rm (rd k a) (m64 b)
    | .i16 => X87.Ext.arithInt16With op rm (rd k a) (Int16.ofBitVec (BitVec.ofNat 16 b))
    | .i32 => X87.Ext.arithInt32With op rm (rd k a) (Int32.ofBitVec (BitVec.ofNat 32 b))
  let (v, s) := faultResult k r
  let v := if k == .firstNaN then
      -- destination and source operands of the instruction, and of the
      -- expression in order
      let (dst, src) : X87.Operand × X87.Operand := match form with
        | .st0i => (X87.reg (rdBits k a), X87.reg (rdBits k b))
        | .sti0 | .pop => (X87.reg (rdBits k b), X87.reg (rdBits k a))
        | .m32 => (X87.reg (rdBits k a), X87.mem32 (BitVec.ofNat 32 b))
        | .m64 => (X87.reg (rdBits k a), X87.mem64 (BitVec.ofNat 64 b))
        | .i16 => (X87.reg (rdBits k a), X87.memInt 16 (BitVec.ofNat 16 b))
        | .i32 => (X87.reg (rdBits k a), X87.memInt 32 (BitVec.ofNat 32 b))
      let (x, y) := match op with
        | .subr | .divr => (src, dst)
        | _ => (dst, src)
      (firstNaNOf x y).getD v
    else v
  let base : Expect := { flags := IEEEFloat.Flags.toNat s.flags, c1 := s.c1 }
  match form with
  | .st0i => { base with r0 := some v, r1 := some b }
  | .sti0 => { base with r0 := some a, r1 := some v }
  | _ => { base with r0 := some v }

/-- The comparison forms. -/
inductive CmpForm where
  /-- `fcom`/`fucom ST(1)` (two registers left), `fcomp`/`fucomp ST(1)`
  (one), `fcompp`/`fucompp` (none). -/
  | reg (keep : Nat)
  /-- `fcom`/`fcomp m32fp` (one, none left). -/
  | m32 (keep : Nat)
  | m64 (keep : Nat)
  /-- `fcomi`/`fucomi` (two left), `fcomip`/`fucomip` (one).  `c1`: the
  `C1` check's stubs, run with `C1` preset to 1 (the others preset 0). -/
  | comi (keep : Nat) (c1 : Bool := false)
  | tst
deriving DecidableEq, Repr, Inhabited

/-- The registers left: `ST(0) = a`, `ST(1) = b` before, `keep` of them
after (the popped ones are the top). -/
def kept (keep : Nat) (a b : Nat) : Option Nat × Option Nat :=
  match keep with
  | 2 => (some a, some b)
  | 1 => (some b, none)
  | _ => (none, none)

/-- The model of a comparison: the specification's outcome, with `C1` as
the stub preset it where the instruction leaves it unchanged. -/
def cmpModel (signaling : Bool) (form : CmpForm) (k : Fault) (a b : Nat) : Expect :=
  let (x, y) := if k == .swap then (b, a) else (a, b)
  let cmpWith (f : X87.Ext → X87.Ext → X87.CmpOutcome) := faultCmp k (f (rd k x) (rd k y))
  let st (o : X87.CmpOutcome) : Expect :=
    { flags := IEEEFloat.Flags.toNat o.status.flags, c1 := o.status.c1 }
  match form with
  | .reg keep =>
    let o := cmpWith (if signaling then X87.Ext.fcom else X87.Ext.fucom)
    let (r0, r1) := kept keep a b
    { st o with r0, r1, codes := o.codes }
  | .m32 keep =>
    let o := faultCmp k (X87.Ext.fcomF32 (rd k a) (m32 b))
    let o := if k == .swap then { o with codes := o.codes.map fun (c3, c2, c0) =>
      if c2 then (c3, c2, c0) else (c3, c2, !c0 && !c3) } else o
    { st o with r0 := if keep == 1 then some a else none, codes := o.codes }
  | .m64 keep =>
    let o := faultCmp k (X87.Ext.fcomF64 (rd k a) (m64 b))
    let o := if k == .swap then { o with codes := o.codes.map fun (c3, c2, c0) =>
      if c2 then (c3, c2, c0) else (c3, c2, !c0 && !c3) } else o
    { st o with r0 := if keep == 1 then some a else none, codes := o.codes }
  | .comi keep c1 =>
    let o := cmpWith (if signaling then X87.Ext.fcomi else X87.Ext.fucomi)
    let (r0, r1) := kept keep a b
    -- C3 C2 C0 unchanged: the stub's preset 1 0 1; C1 unchanged:
    -- the stub's preset, 1 for the `C1` check's stubs
    { st o with r0, r1, zpc := o.codes, codes := some (true, false, true),
                c1 := if o.writesC1 then o.status.c1 else c1 }
  | .tst =>
    let o := faultCmp k (X87.Ext.ftst (rd k a))
    { st o with r0 := some a, codes := o.codes }

def sqrtModel (k : Fault) (rm : RoundingMode) (a : Nat) : Expect :=
  let (v, s) := faultResult k (X87.Ext.sqrtWith rm (rd k a))
  { r0 := some v, flags := IEEEFloat.Flags.toNat s.flags, c1 := s.c1 }

/-! ### Consumer sequences

The hardware is compared with the library's sequences
(`X86Float/Consumer/X87.lean`, on `X87.Ext`): `Consumer.u64ToExtWith` for
`seq_u64told`, `Consumer.extToU64With` (GCC's sequence) for `seq_ldtou64`
and `Consumer.fistTrunc16Env`/`32Env`/`64Env` for `seq_trunc16/32/64`, in
the stub's environment (the control word, `C3 C1 C0` preset).  Each must
also agree with the test's own composition of the instructions below, and
with its specification function: `Ext.ofUInt64` with no flags,
`Ext.toUInt64?` where it is `some`, and `Ext.cvtt16Env` (and the 32- and
64-bit forms).  Clang's `long double → uint64` (`seq_ldtou64c`) has no
library version: it is compared with the test's composition
(`seqF80ToU64Clang`), which must agree with `toUInt64?` where that is
`some` and with `extToU64With` there. -/

def orFlags (a b : Flags) : Flags :=
  { invalid := a.invalid || b.invalid, denormal := a.denormal || b.denormal,
    divByZero := a.divByZero || b.divByZero, overflow := a.overflow || b.overflow,
    underflow := a.underflow || b.underflow, precision := a.precision || b.precision }

/-- `uint64 → long double`: `fild m64int`, then `fadd m32fp` of `2^64`
(`0x5F800000`) when the top bit is set. -/
def seqU64ToF80 (rm : RoundingMode) (n : UInt64) : X87.Ext × X87.Status :=
  let r := (X87.Ext.ofInt64 n.toInt64, ({} : X87.Status))
  if n.toBitVec.msb then
    let s := X87.Ext.arithF32With .add rm r.1 (.ofBits 0x5F800000)
    (s.1, { flags := orFlags r.2.flags s.2.flags, c1 := s.2.c1 })
  else r

/-- `2^63` as loaded by `fld m32fp` of `0x5F000000`. -/
def two63 : X87.Ext := X87.Ext.ofF32 (.ofBits 0x5F000000)

/-- `long double → uint64`, GCC (`fcomi`, `fsubrp`, `fisttp`, `btc`). -/
def seqF80ToU64Gcc (rm : RoundingMode) (x : X87.Ext) : UInt64 × X87.Status :=
  let c := X87.Ext.fcomi x two63
  let cf := match c.codes with | some (_, _, cf) => cf | none => true
  if !cf then
    let d := X87.Ext.arithWith .subr rm two63 x
    let t := X87.Ext.cvtt64With d.1
    (t.1.toUInt64 ^^^ 0x8000000000000000,
      { flags := orFlags c.status.flags (orFlags d.2.flags t.2.flags), c1 := t.2.c1 })
  else
    let t := X87.Ext.cvtt64With x
    (t.1.toUInt64, { flags := orFlags c.status.flags t.2.flags, c1 := t.2.c1 })

/-- `long double → uint64`, Clang (`fucomi` of `2^63` with `x`, `fcmovbe`,
`fsubp`, truncation by the rounding control and `fistp`, `xor`). -/
def seqF80ToU64Clang (rm : RoundingMode) (x : X87.Ext) : UInt64 × X87.Status :=
  let c := X87.Ext.fucomi two63 x
  let be := match c.codes with | some (zf, _, cf) => zf || cf | none => true
  let s : X87.Ext := if be then two63 else default
  let d := X87.Ext.arithWith .sub rm x s
  let t := X87.Ext.cvt64With .towardZero d.1
  (t.1.toUInt64 ^^^ (if be then 0x8000000000000000 else 0),
    { flags := orFlags c.status.flags (orFlags d.2.flags t.2.flags), c1 := t.2.c1 })

/-- Truncation without `fisttp`: `fistp` under rounding control toward
zero, as the word's bits. -/
def seqTrunc (w : Nat) (x : X87.Ext) : Nat × X87.Status :=
  match w with
  | 16 => let t := X87.Ext.cvt16With .towardZero x; (t.1.toUInt16.toNat, t.2)
  | 32 => let t := X87.Ext.cvt32With .towardZero x; (t.1.toUInt32.toNat, t.2)
  | _ => let t := X87.Ext.cvt64With .towardZero x; (t.1.toUInt64.toNat, t.2)

/-- `Consumer.fistTrunc16Env` (and the 32- and 64-bit forms) and
`Ext.cvtt16Env` (and the others) as the environment after the store, the
word as its bits. -/
def truncEnv (w : Nat) (env : X87.Env) (x : X87.Ext) :
    Option (Nat × X87.Env) × Option (Nat × X87.Env) :=
  let full {α : Type} (r : Option (X87.Step α)) (f : α → Nat) : Option (Nat × X87.Env) :=
    r.bind fun s => s.dest.map fun v => (f v, { env with sw := s.sw })
  match w with
  | 16 => ((Consumer.fistTrunc16Env env x).map (fun p => (p.1.toUInt16.toNat, p.2)),
      full (X87.Ext.cvtt16Env env x) (·.toUInt16.toNat))
  | 32 => ((Consumer.fistTrunc32Env env x).map (fun p => (p.1.toUInt32.toNat, p.2)),
      full (X87.Ext.cvtt32Env env x) (·.toUInt32.toNat))
  | _ => ((Consumer.fistTrunc64Env env x).map (fun p => (p.1.toUInt64.toNat, p.2)),
      full (X87.Ext.cvtt64Env env x) (·.toUInt64.toNat))

def seqFault (k : Fault) (e : Expect) : Expect :=
  match k with
  | .ulp => { e with r0 := e.r0.map fun v => v + 1 }
  | .flag => { e with flags := e.flags ^^^ 0x20 }
  | .c1 => { e with c1 := !e.c1 }
  | _ => e

/-- The control word of the harness's rounding mode (`cwTable`). -/
def cwOfMode : RoundingMode → BitVec 16
  | .nearestEven => 0x037F | .down => 0x077F | .up => 0x0B7F | _ => 0x0F7F

/-- The stubs' environment before a sequence: the control word, and the
status word with `C3 C1 C0` preset. -/
def seqEnv (rm : RoundingMode) : X87.Env :=
  { cw := cwOfMode rm, sw := { c0 := true, c1 := true, c3 := true } }

def seqModel (name : String) (k : Fault) (rm : RoundingMode) (a : Nat) : Expect :=
  let st (s : X87.Status) : Expect := { flags := IEEEFloat.Flags.toNat s.flags, c1 := s.c1 }
  let e : Expect := match name with
    | "seq_u64told" =>
      let n := a.toUInt64
      let r := Consumer.u64ToExtWith rm n
      let comp := seqU64ToF80 rm n
      let spec := X87.Ext.ofUInt64 n
      let note :=
        if comp != r then s!"the test's composition gives {hexN comp.1.toBits.toNat} {repr comp.2}"
        else if !(spec == r.1 && r.2 == {}) then
          s!"ofUInt64 gives {hexN spec.toBits.toNat} with no flags"
        else ""
      { st r.2 with r0 := some r.1.toBits.toNat, note }
    | "seq_ldtou64" | "seq_ldtou64c" =>
      let x := rd k a
      let lib := Consumer.extToU64With rm x
      let gcc := name == "seq_ldtou64"
      let r := if gcc then lib else seqF80ToU64Clang rm x
      let spec := x.toUInt64?
      let note :=
        if gcc && seqF80ToU64Gcc rm x != r then
          s!"the test's composition gives {repr (seqF80ToU64Gcc rm x)}"
        else match spec with
          | some v =>
            if v.toNat != r.1.toNat then s!"toUInt64? gives {hexN v.toNat}"
            else if lib.1 != r.1 then s!"extToU64With gives {hexN lib.1.toNat}"
            else ""
          | none => ""
      { st r.2 with r0 := some r.1.toNat, note }
    | _ =>
      let w := if name == "seq_trunc16" then 16 else if name == "seq_trunc32" then 32 else 64
      let x := rd k a
      let env := seqEnv rm
      let (r, t) := truncEnv w env x
      let comp := seqTrunc w x
      match r with
      | some (v, env') =>
        let note :=
          if r != t then "cvttEnv differs"
          else if env'.cw != env.cw then "the control word is not restored"
          else if comp != (v, ({ flags := env'.sw.flags, c1 := env'.sw.c1 } : X87.Status)) then
            s!"the test's composition gives {repr comp}"
          else ""
        { r0 := some v, flags := IEEEFloat.Flags.toNat env'.sw.flags, c1 := env'.sw.c1, note }
      | none => { r0 := some 0, note := "fistTruncEnv gives none" }
  -- a sequence that disagrees with its specification function never passes
  let e := if e.note == "" then e else { e with r0 := some (2 ^ 81) }
  seqFault k e

/-! ### glibc `fmal` and `sqrtl`

Black-box oracles for the non-NaN result bits of `X87.Ext.fmaWith` and
`X87.Ext.sqrtWith`
(a NaN result is matched by any NaN); `C1` is not compared, and the flags
compared are those of `libFlagMask`. -/

/-- The flags glibc raises as the specification does (tests/ORACLES.md):
invalid, divide-by-zero, overflow, underflow, inexact; the
denormal-operand flag is not compared. -/
def libFlagMask : Nat := 0x3D

/-- `±0 × ±∞ + qNaN`, in either factor order: glibc's `fmal` raises
invalid (C11 F.10.10.1 lets it), the library's `fma` does not. -/
def zeroInfQNaN (a b c : Nat) : Bool :=
  let zero (x : Nat) := isZeroOf .f80 x
  let inf (x : Nat) := exp80 x == 32767 && jbit80 x && frac80 x == 0
  ((zero a && inf b) || (inf a && zero b)) && isNaN80 c && bit c 62

def libModel (name : String) (k : Fault) (rm : RoundingMode) (args : Array Nat) : Expect :=
  let r := if name == "lib_fmal" then
      X87.Ext.fmaWith rm (rd k args[0]!) (rd k args[1]!) (rd k args[2]!)
    else X87.Ext.sqrtWith rm (rd k args[0]!)
  let (v, s) := faultResult k r
  let mask := if name == "lib_fmal" && zeroInfQNaN args[0]! args[1]! args[2]! then
    libFlagMask &&& 0x3E else libFlagMask
  { r0 := some v, flags := IEEEFloat.Flags.toNat s.flags, flagMask := mask,
    c1Check := false, nanAny := true }

/-! ## Ops -/

structure Op where
  name : String
  /-- The operand kinds, in order. -/
  args : List Kind
  family : String
  model : Fault → RoundingMode → Array Nat → Expect
  /-- The registers on the stack when the status word is read (`TOP` is
  `8 - depth` mod 8); `none` for the libm calls. -/
  depth : Option Nat := none

def arithOps : List Op :=
  [X87.ArithOp.add, .sub, .subr, .mul, .div, .divr].flatMap fun op =>
    Form.all.map fun f =>
      { name := f.opName op, args := [.f80, f.src], family := "arith",
        model := fun k rm v => arithModel op f k rm v[0]! v[1]!,
        depth := some (if f == .st0i || f == .sti0 then 2 else 1) }

/-- The registers a comparison form leaves. -/
def CmpForm.depth : CmpForm → Nat
  | .reg k | .m32 k | .m64 k | .comi k _ => k
  | .tst => 1

def mkCmp (n : String) (sig : Bool) (f : CmpForm) (src : Kind) : Op :=
  { name := n, args := if f == .tst then [.f80] else [.f80, src], family := "cmp",
    model := fun k _ v => cmpModel sig f k v[0]! (v[1]?.getD 0), depth := some f.depth }

def cmpOps : List Op :=
  let mk := fun n sig f src => mkCmp n sig f src
  [ mk "ftst" true .tst .f80,
    mk "fcom_st1" true (.reg 2) .f80, mk "fcomp_st1" true (.reg 1) .f80,
    mk "fcompp" true (.reg 0) .f80,
    mk "fcom_m32" true (.m32 1) .f32, mk "fcom_m64" true (.m64 1) .f64,
    mk "fcomp_m32" true (.m32 0) .f32, mk "fcomp_m64" true (.m64 0) .f64,
    mk "fucom_st1" false (.reg 2) .f80, mk "fucomp_st1" false (.reg 1) .f80,
    mk "fucompp" false (.reg 0) .f80,
    mk "fcomi" true (.comi 2) .f80, mk "fcomip" true (.comi 1) .f80,
    mk "fucomi" false (.comi 2) .f80, mk "fucomip" false (.comi 1) .f80 ]

/-- The named `C1` check (family `vendor`): `C1` preset to 1 before the
`fcomi` family must stay 1 on every vendor (the SDM's `FCOMI`
page says cleared). -/
def vendorOps : List Op :=
  let mk := fun n sig f => { mkCmp n sig f .f80 with family := "vendor" }
  [ mk "fcomi_c1" true (.comi 2 true), mk "fcomip_c1" true (.comi 1 true),
    mk "fucomi_c1" false (.comi 2 true), mk "fucomip_c1" false (.comi 1 true) ]

/-- `frndint` in rounding mode `rm`. -/
def frndintModel (k : Fault) (rm : RoundingMode) (a : Nat) : Expect :=
  let (v, s) := faultResult k (X87.Ext.frndintWith rm (rd k a))
  { r0 := some v, flags := IEEEFloat.Flags.toNat s.flags, c1 := s.c1 }

def frndintOp : Op :=
  { name := "frndint", args := [.f80], family := "round",
    model := fun k rm v => frndintModel k rm v[0]!, depth := some 1 }

def sqrtOp : Op :=
  { name := "fsqrt", args := [.f80], family := "sqrt", model := fun k rm v => sqrtModel k rm v[0]!,
    depth := some 1 }

def seqOps : List Op :=
  ["seq_u64told", "seq_ldtou64", "seq_ldtou64c", "seq_trunc16", "seq_trunc32", "seq_trunc64"].map
    fun n =>
      { name := n, args := [if n == "seq_u64told" then .int 64 else .f80], family := "seq",
        model := fun k rm v => seqModel n k rm v[0]!,
        -- seq_u64told reads the status word before its store; the others
        -- after the final fisttp or fistp
        depth := some (if n == "seq_u64told" then 1 else 0) }

def libOps : List Op :=
  [ { name := "lib_fmal", args := [.f80, .f80, .f80], family := "lib",
      model := fun k rm v => libModel "lib_fmal" k rm v },
    { name := "lib_sqrtl", args := [.f80], family := "lib",
      model := fun k rm v => libModel "lib_sqrtl" k rm v } ]

/-- Every op. -/
def opTable : List Op :=
  arithOps ++ [sqrtOp, frndintOp] ++ cmpOps ++ vendorOps ++ seqOps ++ libOps

def findOp? (name : String) : Option Op := opTable.find? (·.name == name)

/-- The model under fault `k` for control word `cw`, with the expected
`TOP` after the instruction. -/
def expect (k : Fault) (op : Op) (cw : Nat) (v : Array Nat) : Expect :=
  { op.model k (X87.rcMode (BitVec.ofNat 16 cw)) v with top := op.depth.map fun d => (8 - d) % 8 }

/-! ## The edge corpus -/

/-- Class representatives at the x87 format, with distinct payloads, both
signs: zeros, denormals, normals at the boundaries, infinities, quiet and
signalling NaNs (equal payloads at both signs, so both orders of an
equal-significand opposite-sign pair occur among the pairs),
pseudo-denormals, unnormals and pseudo-zeros, pseudo-infinities and
pseudo-NaNs. -/
def classReps : List Nat :=
  let fm := 2 ^ 63
  let qb := 2 ^ 62
  let p := 0x123456789ABCDEF
  bothSigns80 [
    mk80 false 0 false 0,                                            -- zero
    mk80 false 0 false 1, mk80 false 0 false qb, mk80 false 0 false (fm - 1),  -- denormals
    mk80 false 1 true 0, mk80 false 1 true (fm - 1), mk80 false 2 true 1,
    mk80 false 16383 true 0, mk80 false 16383 true qb, mk80 false 16383 true 1,
    mk80 false 16382 true (fm - 1), mk80 false 16446 true 0, mk80 false 16446 true (fm - 1),
    mk80 false 32766 true 0, mk80 false 32766 true (fm - 1),
    mk80 false 32767 true 0,                                         -- infinity
    mk80 false 32767 true qb, mk80 false 32767 true (qb + 1),        -- quiet NaNs
    mk80 false 32767 true (qb + p), mk80 false 32767 true (fm - 1),
    mk80 false 32767 true 1, mk80 false 32767 true p,                -- signalling NaNs
    mk80 false 32767 true (qb - 1),
    mk80 false 0 true 0, mk80 false 0 true 1, mk80 false 0 true (fm - 1),  -- pseudo-denormals
    mk80 false 1 false 0, mk80 false 16383 false 0,                  -- pseudo-zeros
    mk80 false 1 false 1, mk80 false 16383 false p, mk80 false 32766 false (fm - 1),  -- unnormals
    mk80 false 32767 false 0,                                        -- pseudo-infinity
    mk80 false 32767 false 1, mk80 false 32767 false qb, mk80 false 32767 false (qb + p) ]

/-- Values at the rounding boundaries of the two-operand operations:
significands with structured tails at exponents around the denormal
threshold, `1`, the 64-bit cancellation distance and the overflow
threshold, and their halves (products and quotients near both ends). -/
def boundaryReps : List Nat :=
  let top := 2 ^ 63
  let sigs := [top, top + 1, top + 2 ^ 62, 2 ^ 64 - 1, 2 ^ 64 - 2, top + 2 ^ 10 + 1]
  let exps := [1, 2, 3, 8191, 8192, 16382, 16383, 16384, 16446, 24574, 24575, 32765, 32766]
  bothSigns80 <| exps.flatMap fun e => sigs.map fun s => mk80 false e true (s % 2 ^ 63)

/-- The binary32/binary64 memory operands: every class, the subnormal
boundaries, NaN payloads with the quiet bit set and clear, both signs. -/
def memReps (k : Kind) : List Nat :=
  match k with
  | .f32 => dedup (binCorpus 8 24)
  | .f64 => dedup (binCorpus 11 53)
  | .int w => dedup (fildCorpus w)
  | .f80 => dedup (classReps ++ boundaryReps)

/-- The corpus of an op: tuples of operands. -/
def corpusFor (op : Op) : Array (Array Nat) :=
  match op.args with
  | [.f80] =>
    let reps := dedup (classReps ++ boundaryReps ++ corpus80)
    -- glibc sqrtl: canonical encodings only (the non-canonical ones are
    -- checked against fsqrt itself)
    let reps := if op.family == "lib" then
      reps.filter fun x => XBits.isCanonical (f := Format.x87) (f80 x) else reps
    reps.toArray.map (#[·])
  | [.int 64] => (dedup (fildCorpus 64)).toArray.map (#[·])
  | [.f80, .f80] =>
    let reps := dedup (classReps ++ boundaryReps)
    (reps.flatMap fun a => reps.map fun b => #[a, b]).toArray
  | [.f80, k] =>
    let reps := dedup (classReps ++ boundaryReps)
    (reps.flatMap fun a => (memReps k).map fun b => #[a, b]).toArray
  | [.f80, .f80, .f80] =>
    -- glibc fmal: canonical class representatives only
    let reps := dedup (classReps.filter fun x => XBits.isCanonical (f := Format.x87) (f80 x))
    (reps.flatMap fun a => reps.flatMap fun b => reps.map fun c => #[a, b, c]).toArray
  | _ => #[]

/-! ## Random inputs -/

/-- A random value at unbiased exponent `e` (clamped to the encodable
range), `J` set unless the exponent is 0 (mostly). -/
def atExp (s : Bool) (e : Int) : Gen Nat := do
  let be := max 0 (min 32766 (e + 16383))
  let j := be != 0 || (← randBelow 8) == 0
  return mk80 s be.toNat j (← randSig)

def unbiased (x : Nat) : Int := (exp80 x : Int) - 16383

/-- A random 80-bit operand pair: independent operands (any encoding),
close exponents (cancellation, alignment and sticky bits), exponents
whose sum or difference is near the overflow or underflow threshold, or
a class representative against a random value. -/
def randPair80 : Gen (Nat × Nat) := do
  match ← randBelow 6 with
  | 0 => return (← rand80 "fadd", ← rand80 "fadd")
  | 1 | 2 =>
    let a ← rand80 "fadd"
    let d : Int := (← randBelow 141 : Nat) - 70
    return (a, ← atExp (← randBool) (unbiased a + d))
  | 3 =>
    -- product or quotient near the ends of the exponent range
    let target : Int ← pick [16383, 16384, -16382, -16383, -16400, -16446, -16447]
    let ea : Int := (← randBelow 32766 : Nat) - 16382
    let eb := if ← randBool then target - ea else ea - target
    return (← atExp (← randBool) ea, ← atExp (← randBool) eb)
  | 4 =>
    let r ← pick classReps
    let x ← rand80 "fadd"
    return if ← randBool then (r, x) else (x, r)
  | _ => return (← pick boundaryReps, ← pick boundaryReps)

/-- A random memory operand, its exponent near `a`'s half the time. -/
def randMem (k : Kind) (a : Nat) : Gen Nat := do
  match k with
  | .f32 | .f64 =>
    let (e, p) := if k == .f32 then (8, 24) else (11, 53)
    if ← randBool then randBin e p else
    let bias : Int := 2 ^ (e - 1) - 1
    let d : Int := (← randBelow 141 : Nat) - 70
    let be := max 0 (min (2 ^ e - 2 : Int) (unbiased a + d + bias))
    return mkBin e p (← randBool) be.toNat ((← randSig) % 2 ^ (p - 1))
  | .int w => randInt w
  | .f80 => rand80 "fadd"

/-- A random `fsqrt` operand: as for the other ops, or an exact square
(a 32-bit integer squared, scaled by an even power of two). -/
def randSqrt : Gen Nat := do
  if (← randBelow 4) != 0 then rand80 "fsqrt" else
  let m := (← randBelow (2 ^ 32 - 1)) + 1
  let q : Int := 2 * (((← randBelow 16000 : Nat) : Int) - 8000)
  return (ofScaled false (m * m) q).getD 0

/-- A random `frndint` operand: as for the other ops, one in the range of
the integer stores, or one with a small exponent (a fraction to round),
half of those exactly halfway between two integers. -/
def randRound : Gen Nat := do
  match ← randBelow 4 with
  | 0 => rand80 "fadd"
  | 1 => rand80 "fistp64"
  | 2 => atExp (← randBool) (((← randBelow 68 : Nat) : Int) - 2)
  | _ =>
    let m := (← randBelow (2 ^ 62)) * 2 + 1
    return (ofScaled (← randBool) m (-1)).getD 0

def randArgs' (op : Op) : Gen (Array Nat) := do
  match op.args with
  | [.f80] =>
    if op.name == "fsqrt" || op.name == "lib_sqrtl" then return #[← randSqrt]
    else if op.name == "frndint" then return #[← randRound]
    else if op.name.startsWith "seq" then return #[← rand80 "fistp64"]
    else return #[← rand80 "fadd"]
  | [.int 64] => return #[← randInt 64]
  | [.f80, .f80] => let (a, b) ← randPair80; return #[a, b]
  | [.f80, k] => let a ← rand80 "fadd"; return #[a, ← randMem k a]
  | [.f80, .f80, .f80] =>
    let (a, b) ← randPair80
    -- the addend near the product's exponent half the time
    let c ← if ← randBool then rand80 "fadd" else
      atExp (← randBool) (unbiased a + unbiased b + ((← randBelow 141 : Nat) : Int) - 70)
    return #[a, b, c]
  | _ => return #[]

/-- Random operands; for the libm oracles, canonical ones only (glibc's
reading of a non-canonical encoding is not the SDM's; those are checked
against the instructions). -/
def randArgs (op : Op) : Gen (Array Nat) := do
  let v ← randArgs' op
  return if op.family == "lib" then v.map canonJ else v

/-! ## The driver -/

def render (op : String) (cw : Nat) (v : Array Nat) : String :=
  " ".intercalate (op :: hexN cw :: v.toList.map hexN)

def parseField (s : String) : Option (Option Nat) :=
  if s == "-" then some none else (parseHexN? s).map some

def parseOut (line : String) : HwOut :=
  match line.trimAscii.toString.splitOn " " with
  | ["R", r0, r1, sw, rf, tag, fsw] =>
    match parseField r0, parseField r1, parseHexN? sw, parseField rf, parseField tag,
      parseField fsw with
    | some r0, some r1, some sw, some rf, some tag, some fsw =>
      .ok r0 r1 sw rf (match tag, fsw with | some t, some f => some (t, f) | _, _ => none)
    | _, _, _, _, _, _ => .err line
  | _ => .err line

def runBatch (driver : System.FilePath) (cmds : Array String) : IO (Array HwOut) := do
  let input := String.intercalate "\n" cmds.toList ++ "\n"
  let out ← outputWithInput driver.toString input
  if out.exitCode != 0 then
    throw <| IO.userError s!"driver exited with {out.exitCode}: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  if lines.length != cmds.size then
    throw <| IO.userError s!"driver returned {lines.length} lines for {cmds.size} commands"
  return (lines.map parseOut).toArray

/-! ### The binary protocol (`bin2`)

The throughput form of the same commands: 48-byte records each way (see
`tests/hw/x87/driver.c`).  A mismatch is still reported as the text
command, which replays it. -/

def pushU64 (b : ByteArray) (x : UInt64) : ByteArray := Id.run do
  let mut b := b
  for i in [0:8] do
    b := b.push ((x >>> (8 * i).toUInt64) &&& 0xFF).toUInt8
  return b

/-- An operand below `2^128` as 16 little-endian bytes. -/
def pushN (b : ByteArray) (x : Nat) : ByteArray :=
  pushU64 (pushU64 b x.toUInt64) (x >>> 64).toUInt64

def getU64 (b : ByteArray) (i : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for j in [0:8] do
    x := x ||| ((b.get! (i + j)).toUInt64 <<< (8 * j).toUInt64)
  return x

def getN (b : ByteArray) (i : Nat) : Nat :=
  let lo := getU64 b i
  let hi := getU64 b (i + 8)
  if hi == 0 then lo.toNat else (hi.toNat <<< 64) ||| lo.toNat

def parseRecord (b : ByteArray) (i : Nat) : HwOut :=
  let p := b.get! (i + 34)
  if p &&& 0x80 != 0 then .err "operand does not fit its width" else
  let u16 (j : Nat) := (b.get! (i + j)).toNat + (b.get! (i + j + 1)).toNat * 256
  .ok (if p &&& 1 != 0 then some (getN b i) else none)
    (if p &&& 2 != 0 then some (getN b (i + 16)) else none) (u16 32)
    (if p &&& 4 != 0 then some (getU64 b (i + 40)).toNat else none)
    (if p &&& 8 != 0 then some (u16 36, u16 38) else none)

/-- Run a batch of operand tuples of `op` under `cw` through the driver's
`bin2` command. -/
def runBatchBin (driver : System.FilePath) (op : String) (cw : Nat) (vs : Array (Array Nat)) :
    IO (Array HwOut) := do
  let mut inp := s!"bin2 {op} {hexN cw} {hexN vs.size}\n".toUTF8
  for v in vs do
    for k in [0:3] do
      inp := pushN inp (v[k]?.getD 0)
  let child ← IO.Process.spawn
    { cmd := driver.toString, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let input := inp
  let writer ← IO.asTask (prio := .dedicated) do
    stdin.write input
    stdin.flush
  let err ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let out ← child.stdout.readBinToEnd
  let code ← child.wait
  let err ← IO.ofExcept err.get
  if let .error e := writer.get then
    if code == 0 then throw e
  if code != 0 then
    throw <| IO.userError s!"driver exited with {code} on bin2 {op}: {err} \
      {String.fromUTF8? out |>.getD ""}"
  if out.size != 48 * vs.size then
    throw <| IO.userError s!"driver returned {out.size} bytes for {vs.size} records"
  return (Array.range vs.size).map fun i => parseRecord out (48 * i)

end HardwareFloatTest.X87Arith

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87ArithHw

/-!
# x87 under the full control word: ops, model, inputs

The ops of the x87 driver's `bin3` command (`tests/hw/x87/exec.S`): every
instruction form of the other x87 harnesses that has an `…Exec` function
on `X86Float.X87.Ext` (`X86Float/X87/APIEnv.lean`), run under any
control word (precision control, rounding control, exception masks) and a
preset status word.  The model of each is its `…Exec` function in the
environment `{ cw, sw := preset }`, which gives a `Step`: the destination
written or not, the status word, and whether a popping form pops.

The hardware record (see `tests/hw/x87/driver.c`, `run3`): the physical
registers `R6` and `R7` (every register is preloaded with a signalling-NaN
sentinel, so an unwritten push is seen), the memory destination
(prefilled with a sentinel of its width), the status word at once after
the instruction and in the saved x87 state, the abridged tag word, whether
`SIGFPE` was delivered at the stub's `fwait`, and `RFLAGS`.  An unmasked
exception is observed through that `SIGFPE`; the state recorded is then
the signal context's.
-/
namespace HardwareFloatTest.X87Exec
open IEEEFloat X86Float
open HardwareFloatTest.X87Hw (Kind mk80 exp80 jbit80 frac80 mkBin bit hexN Gen randBelow randBool
  randBits pick randSig rand64 randBin randInt rand80 windows dedup halfwaySigs)
open HardwareFloatTest.X87Arith (Form pushN getN getU64 b01 optHex)

/-! ## Ops -/

/-- Where an op writes its result. -/
inductive DestK where
  /-- the physical register `R6` or `R7` -/
  | reg (k : Nat)
  /-- memory of `w` bytes -/
  | mem (w : Nat)
  | none
deriving DecidableEq, Repr, Inhabited

/-- The expected outcome of one case: the value written to the destination
(`none`: not written), the status word without `TOP`, whether the popping
form pops (for the loads: whether the push happens), and for
`fcomi`/`fucomi` the `ZF PF CF` written (`none`: not written). -/
structure Exp where
  dest : Option Nat := none
  sw : X87.SW := {}
  pops : Bool := false
  zpc : Option (Bool × Bool × Bool) := none
deriving Repr, Inhabited, BEq

def ofStep {α : Type} (toN : α → Nat) (s : X87.Step α) : Exp :=
  { dest := s.dest.map toN, sw := s.sw, pops := s.pops }

/-- The x87 operand from its 80-bit pattern. -/
def fx (x : Nat) : X87.F80 := BitVec.ofNat 80 x

/-- The x87 value from its 80-bit pattern. -/
def ex (x : Nat) : X87.Ext := X87.Ext.ofBits (fx x)

def extN (x : X87.Ext) : Nat := x.toBits.toNat
def m32 (b : Nat) : IEEEFloat.F32 := .ofBits (BitVec.ofNat 32 b)
def m64 (b : Nat) : IEEEFloat.F64 := .ofBits (BitVec.ofNat 64 b)

structure XOp where
  name : String
  /-- `arith` (the six two-operand operations), `sqrt`, `unary` (`fchs`,
  `fabs`, `fxam`, `ftst`), `cmp`, `load`, `store`. -/
  family : String
  /-- Register operands loaded: 2 (`b` then `a`), 1 (`a`) or 0. -/
  nreg : Nat
  dest : DestK
  /-- Registers the popping form pops (when it pops). -/
  popN : Nat := 0
  /-- A load: pushes when the destination is written. -/
  push : Bool := false
  /-- `fcomi`/`fucomi`: the result is `ZF PF CF`. -/
  comi : Bool := false
  /-- The kind of `b` (the second register operand or the memory operand;
  for the loads the loaded operand); `none` if there is none. -/
  bKind : Option Kind
  /-- For the arithmetic: the operation and form. -/
  arith : Option (X87.ArithOp × Form) := none
  model : X87.Env → Nat → Nat → Option Exp

def XOp.dummy : XOp where
  name := ""
  family := ""
  nreg := 0
  dest := .none
  bKind := none
  model := fun _ _ _ => none

instance : Inhabited XOp := ⟨XOp.dummy⟩

def arithModel (op : X87.ArithOp) (f : Form) (env : X87.Env) (a b : Nat) : Option Exp :=
  let s := match f with
    | .st0i => X87.Ext.arithEnv env op (ex a) (ex b)
    | .sti0 | .pop => X87.Ext.arithEnv env op (ex b) (ex a)
    | .m32 => X87.Ext.arithF32Env env op (ex a) (m32 b)
    | .m64 => X87.Ext.arithF64Env env op (ex a) (m64 b)
    | .i16 => X87.Ext.arithInt16Env env op (ex a) (Int16.ofBitVec (BitVec.ofNat 16 b))
    | .i32 => X87.Ext.arithInt32Env env op (ex a) (Int32.ofBitVec (BitVec.ofNat 32 b))
  s.map (ofStep extN)

def arithOps : List XOp :=
  [X87.ArithOp.add, .sub, .subr, .mul, .div, .divr].flatMap fun op =>
    Form.all.map fun f =>
      { name := f.opName op, family := "arith", nreg := if f == .st0i || f == .sti0 || f == .pop then 2 else 1,
        dest := .reg (if f == .st0i then 6 else 7), popN := if f == .pop then 1 else 0,
        bKind := some f.src, arith := some (op, f), model := arithModel op f }

/-- A comparison: `cc` writes `C3 C2 C0` (in the status word), otherwise
`ZF PF CF`. -/
def cmpOp (name : String) (nreg popN : Nat) (b : Option Kind) (comi : Bool)
    (m : X87.Env → X87.Ext → Nat → Option (X87.Step (Bool × Bool × Bool))) : XOp :=
  { name, family := "cmp", nreg, dest := .none, popN, comi, bKind := b,
    model := fun env a bv => (m env (ex a) bv).map fun s =>
      { ofStep (fun _ => 0) s with dest := none, zpc := if comi then s.dest else none } }

def cmpOps : List XOp :=
  let r := some Kind.f80
  [ cmpOp "ftst" 1 0 none false fun env a _ => X87.Ext.ftstEnv env a,
    cmpOp "fcom_st1" 2 0 r false fun env a b => X87.Ext.fcomEnv env a (ex b),
    cmpOp "fcomp_st1" 2 1 r false fun env a b => X87.Ext.fcomEnv env a (ex b),
    cmpOp "fcompp" 2 2 r false fun env a b => X87.Ext.fcomEnv env a (ex b),
    cmpOp "fcom_m32" 1 0 (some .f32) false fun env a b => X87.Ext.fcomF32Env env a (m32 b),
    cmpOp "fcom_m64" 1 0 (some .f64) false fun env a b => X87.Ext.fcomF64Env env a (m64 b),
    cmpOp "fcomp_m32" 1 1 (some .f32) false fun env a b => X87.Ext.fcomF32Env env a (m32 b),
    cmpOp "fcomp_m64" 1 1 (some .f64) false fun env a b => X87.Ext.fcomF64Env env a (m64 b),
    cmpOp "fucom_st1" 2 0 r false fun env a b => X87.Ext.fucomEnv env a (ex b),
    cmpOp "fucomp_st1" 2 1 r false fun env a b => X87.Ext.fucomEnv env a (ex b),
    cmpOp "fucompp" 2 2 r false fun env a b => X87.Ext.fucomEnv env a (ex b),
    cmpOp "fcomi" 2 0 r true fun env a b => X87.Ext.fcomiEnv env a (ex b),
    cmpOp "fcomip" 2 1 r true fun env a b => X87.Ext.fcomiEnv env a (ex b),
    cmpOp "fucomi" 2 0 r true fun env a b => X87.Ext.fucomiEnv env a (ex b),
    cmpOp "fucomip" 2 1 r true fun env a b => X87.Ext.fucomiEnv env a (ex b) ]

def unaryOps : List XOp :=
  let u (name fam : String) (dest : DestK) (m : X87.Env → X87.Ext → Option Exp) : XOp :=
    { name, family := fam, nreg := 1, dest, bKind := none, model := fun env a _ => m env (ex a) }
  [ u "fsqrt" "sqrt" (.reg 7) fun env a => (X87.Ext.sqrtEnv env a).map (ofStep extN),
    u "fchs" "unary" (.reg 7) fun env a => (X87.Ext.negEnv env a).map (ofStep extN),
    u "frndint" "unary" (.reg 7) fun env a => (X87.Ext.frndintEnv env a).map (ofStep extN),
    u "fabs" "unary" (.reg 7) fun env a => (X87.Ext.absEnv env a).map (ofStep extN),
    -- fxam writes only the condition codes (in the status word)
    u "fxam" "unary" .none fun env a => (X87.Ext.fxamEnv env a).map fun s =>
      { ofStep (fun _ => 0) s with dest := none } ]

def loadOps : List XOp :=
  let l (name : String) (k : Kind) (m : X87.Env → Nat → Option Exp) : XOp :=
    { name, family := "load", nreg := 0, dest := .reg 7, push := true, bKind := some k,
      model := fun env _ b => m env b }
  [ l "fld32" .f32 fun env b => (X87.Ext.ofF32Env env (m32 b)).map (ofStep extN),
    l "fld64" .f64 fun env b => (X87.Ext.ofF64Env env (m64 b)).map (ofStep extN),
    l "fild16" (.int 16) fun env b => (X87.Ext.ofInt16Env env (Int16.ofBitVec (BitVec.ofNat 16 b))).map
      (ofStep extN),
    l "fild32" (.int 32) fun env b => (X87.Ext.ofInt32Env env (Int32.ofBitVec (BitVec.ofNat 32 b))).map
      (ofStep extN),
    l "fild64" (.int 64) fun env b => (X87.Ext.ofInt64Env env (Int64.ofBitVec (BitVec.ofNat 64 b))).map
      (ofStep extN),
    l "fld80" .f80 fun env b => (X87.Ext.moveEnv env (ex b)).map (ofStep extN) ]

def storeOps : List XOp :=
  let s (name : String) (w : Nat) (pop : Bool) (m : X87.Env → X87.Ext → Option Exp) : XOp :=
    { name, family := "store", nreg := 1, dest := .mem w, popN := if pop then 1 else 0, bKind := none,
      model := fun env a _ => m env (ex a) }
  let fist (w : Nat) (env : X87.Env) (a : X87.Ext) := match w with
    | 16 => (X87.Ext.cvt16Env env a).map (ofStep (·.toUInt16.toNat))
    | 32 => (X87.Ext.cvt32Env env a).map (ofStep (·.toUInt32.toNat))
    | _ => (X87.Ext.cvt64Env env a).map (ofStep (·.toUInt64.toNat))
  let fisttp (w : Nat) (env : X87.Env) (a : X87.Ext) := match w with
    | 16 => (X87.Ext.cvtt16Env env a).map (ofStep (·.toUInt16.toNat))
    | 32 => (X87.Ext.cvtt32Env env a).map (ofStep (·.toUInt32.toNat))
    | _ => (X87.Ext.cvtt64Env env a).map (ofStep (·.toUInt64.toNat))
  [ s "fst32" 4 false fun env a => (X87.Ext.toF32Env env a).map (ofStep (·.toBits.toNat)),
    s "fstp32" 4 true fun env a => (X87.Ext.toF32Env env a).map (ofStep (·.toBits.toNat)),
    s "fst64" 8 false fun env a => (X87.Ext.toF64Env env a).map (ofStep (·.toBits.toNat)),
    s "fstp64" 8 true fun env a => (X87.Ext.toF64Env env a).map (ofStep (·.toBits.toNat)),
    s "fstp80" 10 true fun env a => (X87.Ext.moveEnv env a).map (ofStep extN),
    s "fist16" 2 false (fist 16), s "fist32" 4 false (fist 32),
    s "fistp16" 2 true (fist 16), s "fistp32" 4 true (fist 32), s "fistp64" 8 true (fist 64),
    s "fisttp16" 2 true (fisttp 16), s "fisttp32" 4 true (fisttp 32), s "fisttp64" 8 true (fisttp 64) ]

def opTable : List XOp := arithOps ++ unaryOps ++ cmpOps ++ loadOps ++ storeOps

def findOp? (name : String) : Option XOp := opTable.find? (·.name == name)

/-! ## Fault variants

Each is a deliberately wrong model, which the tests must detect. -/

inductive Fault where
  | none
  /-- Precision control ignored: every operation rounds at 64 bits. -/
  | pcIgnored
  /-- No rebias: an unmasked overflow or underflow with a register
  destination writes the masked result. -/
  | noRebias
  /-- A memory store (`fst`/`fstp m32fp`/`m64fp`) with an unmasked overflow
  writes the masked result (and `fstp` pops). -/
  | memStore
  /-- The wrong priority: a denormal operand stops a division by zero (DE
  over ZE) when `DM` is clear. -/
  | priority
  /-- A comparison with an unmasked invalid operation does not write its
  condition codes (`C3 C2 C0`, or `ZF PF CF`). -/
  | cmpCodes
  /-- `ES` (and `B`) not set by an unmasked exception. -/
  | noES
  /-- Not specified (`none`) for every store (`fst`, `fist`, `fisttp`) with
  `UM` clear, as a regression of the domain of `exec…` would be: the
  harness must count `none` for a ready case as a failure, not a skip. -/
  | noneUM
deriving DecidableEq, Repr, Inhabited

def Fault.all : List Fault := [.pcIgnored, .noRebias, .memStore, .priority, .cmpCodes, .noES, .noneUM]

def Fault.name : Fault → String
  | .none => "none" | .pcIgnored => "pcignored" | .noRebias => "norebias" | .memStore => "memstore"
  | .priority => "priority" | .cmpCodes => "cmpcodes" | .noES => "noes" | .noneUM => "noneum"

def Fault.ofString? (s : String) : Option Fault := (Fault.none :: Fault.all).find? (·.name == s)

/-- Does the operand pair of an arithmetic form have a denormal operand
(the `Bool` of `X87.Operand`)? -/
def hasDenormal (f : Form) (a b : Nat) : Bool :=
  let d (o : X87.Operand) : Bool := match o with | some (_, d) => d | none => false
  d (X87.reg (fx a)) || match f with
    | .st0i | .sti0 | .pop => d (X87.reg (fx b))
    | .m32 => d (X87.mem32 (BitVec.ofNat 32 b))
    | .m64 => d (X87.mem64 (BitVec.ofNat 64 b))
    | _ => false

/-- The model under fault `k`. -/
def model (k : Fault) (op : XOp) (env : X87.Env) (a b : Nat) : Option Exp := do
  let e ← op.model env a b
  let um := X87.unmaskedOf env.cw e.sw.flags
  let masked (sw : X87.SW) : Option Exp := op.model { cw := env.cw ||| 0x3F, sw } a b
  match k with
  | .none => return e
  | .pcIgnored => op.model { env with cw := env.cw ||| 0x0300 } a b
  | .noES => return { e with sw := { e.sw with es := false, b := false } }
  | .noneUM => if op.family == "store" && !(X87.masksOf env.cw).underflow then none else return e
  | .noRebias =>
    if (op.family == "arith" || op.family == "sqrt") && (um.overflow || um.underflow) then
      let m ← masked env.sw
      return { e with dest := m.dest }
    else return e
  | .memStore =>
    if (op.name.startsWith "fst") && um.overflow then
      let m ← masked env.sw
      return { e with dest := m.dest, pops := true }
    else return e
  | .priority =>
    match op.arith with
    | some (aop, f) =>
      if (aop == .div || aop == .divr) && !(X87.masksOf env.cw).denormal && hasDenormal f a b then
        let m0 ← masked {}
        if m0.sw.flags.divByZero then
          return { dest := none, sw := env.sw.raise env.cw { denormal := true } false, pops := false }
        else return e
      else return e
    | none => return e
  | .cmpCodes =>
    if op.family == "cmp" && um.invalid then
      if op.comi then return { e with zpc := none }
      else return { e with sw := { e.sw with c3 := env.sw.c3, c2 := env.sw.c2, c0 := env.sw.c0 } }
    else return e

/-- Is the case outside the domain of `exec…`, decided from the control
word and preset directly (not from the model under test): `PC = 01`
(reserved), or a fault pending in the preset (`ES` set, or a sticky flag
set whose exception the control word leaves unmasked). -/
def unspecified (cw preset : Nat) : Bool :=
  (cw >>> 8) % 4 == 1 || bit preset 7 || (preset &&& 0x3F &&& (0x3F ^^^ (cw &&& 0x3F))) != 0

/-! ## The hardware record and the comparison -/

/-- The register sentinel, `7FFF:A5A5A5A5A5A5A5A5` (a signalling NaN). -/
def regSent : Nat := 0x7FFFA5A5A5A5A5A5A5A5

/-- The memory destination's sentinel of `w` bytes. -/
def memSent (w : Nat) : Nat :=
  if w == 10 then regSent else
  if w == 2 then 0x5A5A else if w == 4 then 0x7F8A5A5A else 0x7FF5A5A5A5A5A5A5

structure HwRec where
  r6 : Nat
  r7 : Nat
  mem : Nat
  sw : Nat
  fsw : Nat
  ftw : Nat
  st : Nat
  rflags : Nat
deriving Repr, Inhabited, BEq

/-- What the hardware must show. -/
structure Want where
  r6 : Nat
  r7 : Nat
  mem : Option Nat
  sw : Nat
  ftw : Nat
  fault : Bool
  /-- `fcomi`/`fucomi`: the `ZF PF CF` expected (`1 1 0`, the stub's
  preset, when unwritten). -/
  zpc : Option (Bool × Bool × Bool)
  /-- `OF SF AF` checked to be 0 (a written `fcomi` result). -/
  zpcWritten : Bool
deriving Repr, Inhabited, BEq

def topOf (sw : Nat) : Nat := (sw >>> 11) % 8

/-- The expected hardware state from the model's outcome. -/
def want (op : XOp) (a b : Nat) (e : Exp) : Want :=
  let r6 := if op.nreg == 2 then a else regSent
  let r7 := if op.nreg == 2 then b else if op.nreg == 1 then a else regSent
  let (r6, r7) := match op.dest, e.dest with
    | .reg 6, some v => (v, r7)
    | .reg _, some v => (r6, v)
    | _, _ => (r6, r7)
  let mem := match op.dest with
    | .mem w => some (e.dest.getD (memSent w))
    | _ => none
  let top0 := (8 - op.nreg) % 8
  let popped := if e.pops then op.popN else 0
  let pushed := if op.push && e.dest.isSome then 1 else 0
  let top := (top0 + popped + 8 - pushed) % 8
  let depth := (8 - top) % 8
  let ftw := if depth == 0 then 0 else (0xFF <<< top) &&& 0xFF
  let sw := (e.sw.toBits.toNat &&& 0xC7FF) ||| (top <<< 11)
  let zpc := if op.comi then some (e.zpc.getD (true, true, false)) else none
  { r6, r7, mem, sw, ftw, fault := e.sw.es, zpc, zpcWritten := op.comi && e.zpc.isSome }

def agrees (w : Want) (h : HwRec) : Bool :=
  let zpcOk := match w.zpc with
    | some (z, p, c) =>
      bit h.rflags 6 == z && bit h.rflags 2 == p && bit h.rflags 0 == c &&
        (!w.zpcWritten || (!bit h.rflags 11 && !bit h.rflags 7 && !bit h.rflags 4))
    | none => true
  h.r6 == w.r6 && h.r7 == w.r7 && (w.mem.all (· == h.mem)) && h.sw == w.sw && h.fsw == h.sw &&
    h.ftw == w.ftw && bit h.st 0 == w.fault && !bit h.st 1 && zpcOk

def zpcStr (z : Bool × Bool × Bool) : String := s!"{b01 z.1}{b01 z.2.1}{b01 z.2.2}"

def Want.render (w : Want) : String :=
  let mem := match w.mem with | some m => s!" mem={hexN m}" | none => ""
  let z := match w.zpc with | some z => s!" ZPC={zpcStr z}" | none => ""
  s!"R6={hexN w.r6} R7={hexN w.r7}{mem} sw={HardwareFloatTest.toHex w.sw 4} ftw={HardwareFloatTest.toHex w.ftw 2} \
    sigfpe={b01 w.fault}{z}"

def HwRec.render (h : HwRec) (op : XOp) : String :=
  let mem := match op.dest with | .mem _ => s!" mem={hexN h.mem}" | _ => ""
  let z := if op.comi then
      s!" ZPC={b01 (bit h.rflags 6)}{b01 (bit h.rflags 2)}{b01 (bit h.rflags 0)} rflags={HardwareFloatTest.toHex h.rflags 3}"
    else ""
  s!"R6={hexN h.r6} R7={hexN h.r7}{mem} sw={HardwareFloatTest.toHex h.sw 4} ftw={HardwareFloatTest.toHex h.ftw 2} \
    sigfpe={b01 (bit h.st 0)}{z}{if h.fsw != h.sw then s!" saved-sw={HardwareFloatTest.toHex h.fsw 4}" else ""}\
    {if bit h.st 1 then " (signal context differs from the stub's image)" else ""}"

/-! ## The binary protocol (`bin3`) -/

def pushU16 (b : ByteArray) (x : Nat) : ByteArray := (b.push (x % 256).toUInt8).push ((x / 256) % 256).toUInt8

structure Case where
  cw : Nat
  preset : Nat
  a : Nat
  b : Nat
  /-- The input family (index into `families`). -/
  fam : Nat
deriving Repr, Inhabited

def parseRec (o : ByteArray) (i : Nat) : Option HwRec :=
  let p := o.get! (i + 47)
  if p &&& 0x80 != 0 then none else
  let u16 (j : Nat) := (o.get! (i + j)).toNat + (o.get! (i + j + 1)).toNat * 256
  let r80 (j : Nat) := getN o (i + j) % 2 ^ 80
  some { r6 := r80 0, r7 := r80 16, mem := r80 32, sw := u16 42, fsw := u16 44,
         ftw := (o.get! (i + 46)).toNat, st := p.toNat, rflags := u16 48 }

/-- Run a batch of cases of `op` through the driver's `bin3` command. -/
def runBatchBin (driver : System.FilePath) (op : String) (cs : Array Case) :
    IO (Array (Option HwRec)) := do
  let mut inp := s!"bin3 {op} {hexN cs.size}\n".toUTF8
  for c in cs do
    inp := pushN inp c.a
    inp := pushN inp c.b
    inp := pushU16 (pushU16 inp c.preset) c.cw
    for _ in [0:12] do inp := inp.push 0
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
    throw <| IO.userError s!"driver exited with {code} on bin3 {op}: {err} \
      {String.fromUTF8? out |>.getD ""}"
  if out.size != 64 * cs.size then
    throw <| IO.userError s!"driver returned {out.size} bytes for {cs.size} records"
  return (Array.range cs.size).map fun i => parseRec out (64 * i)

/-- The replay command of a case (the driver's text `exec`). -/
def render (op : XOp) (c : Case) : String :=
  s!"exec {op.name} {hexN c.cw} {hexN c.preset} {hexN c.a} {hexN c.b}"

/-! ## Control words -/

/-- The control word with precision control `pc`, rounding control `rc`
and exception masks `masks` (bit 6, reserved, set as `fninit` leaves it). -/
def cwOf (pc rc masks : Nat) : Nat := 0x40 ||| masks ||| (pc <<< 8) ||| (rc <<< 10)

/-- The mask settings: all masked, each of the six unmasked singly, all
unmasked, and pairs (DE+ZE, OE+UE, OE+PE, UE+PE, IE+DE). -/
def maskTable : List (String × Nat) :=
  [("masked", 0x3F), ("im", 0x3E), ("dm", 0x3D), ("zm", 0x3B), ("om", 0x37), ("um", 0x2F),
   ("pm", 0x1F), ("none", 0x00), ("dm+zm", 0x39), ("om+um", 0x27), ("om+pm", 0x17),
   ("um+pm", 0x0F), ("im+dm", 0x3C)]

def pcTable : List (String × Nat) := [("single", 0), ("double", 2), ("extended", 3)]

/-- With the reserved `PC = 01` (`--pcs reserved`, not in the default
settings): every case is unspecified, a skip. -/
def pcTableAll : List (String × Nat) := pcTable ++ [("reserved", 1)]
def rcTable : List (String × Nat) := [("nearest", 0), ("down", 1), ("up", 2), ("zero", 3)]

/-! ## Inputs -/

/-- The input families. -/
def families : List String := ["corpus", "random", "pcb", "den", "store"]

/-- A random preset status word for control word `cw`: random `C0`–`C3`;
half the time some of the masked flags set; and 1 in 32 a pending fault
(an unmasked flag, or `ES` when every exception is masked), which the
model does not specify (a skip). -/
def randPreset (cw : Nat) : Gen Nat := do
  let c ← randBits 4
  let codes := (if bit c 0 then 0x100 else 0) ||| (if bit c 1 then 0x200 else 0) |||
    (if bit c 2 then 0x400 else 0) ||| (if bit c 3 then 0x4000 else 0)
  let masks := cw &&& 0x3F
  let k ← randBelow 32
  if k == 0 then
    let um := 0x3F &&& (0x3F ^^^ masks)
    if um == 0 then return codes ||| 0x80
    let bits := (List.range 6).filter (bit um ·)
    return codes ||| (1 <<< (← pick bits))
  else if k < 16 then return codes
  else return codes ||| ((← randBits 6) &&& masks)

/-- `±m · 2^(e − 63)` for a 64-bit `m` with its top bit set, written as an
80-bit pattern: a normal for an exponent in range, the denormal
(truncated) below it, infinity above. -/
def mkE (s : Bool) (e : Int) (m : Nat) : Nat :=
  let be := e + 16383
  if be ≥ 32767 then mk80 s 32767 true 0
  else if be ≥ 1 then mk80 s be.toNat true (m % 2 ^ 63)
  else
    let sh := (1 - be).toNat
    mk80 s 0 false (if sh ≥ 64 then 0 else m >>> sh)

/-- A significand with its top bit set, with a structured tail at the
24-bit or 53-bit rounding position (precision control single, double),
or a 64-bit one. -/
def pcSig : Gen Nat := do
  let r := (← rand64) ||| 2 ^ 63
  match ← randBelow 3 with
  | 0 => return (← randSig) ||| 2 ^ 63
  | k =>
    let pos := if k == 1 then 40 else 11
    let half := 2 ^ (pos - 1)
    let tail ← pick [0, 1, half - 1, half, half + 1, 2 ^ pos - 1, 2 ^ pos - 2]
    let r := (r >>> pos) <<< pos
    -- a run of ones above the position, for carries into the next bit
    let ones := (2 ^ (64 - pos) - 1 - (← randBits 3)) <<< pos
    let r := if ← randBool then r ||| ones else r
    return (r ||| tail) ||| 2 ^ 63

/-- A random exponent target for the result: near overflow, tiny (every
exponent from −16382 to −16448), the rebias ranges far beyond, or
normal. -/
def pcTarget : Gen Int := do
  match ← randBelow 8 with
  | 0 | 1 => return 16383 + ((← randBelow 2 : Nat) : Int)
  | 2 | 3 | 4 => return -16382 - ((← randBelow 67 : Nat) : Int)
  | 5 => return 16384 + ((← randBelow 8100 : Nat) : Int)
  | 6 => return -16449 - ((← randBelow 8100 : Nat) : Int)
  | _ => return ((← randBelow 121 : Nat) : Int) - 60

/-- A memory operand of kind `k` at about `2^e` (clamped to its range). -/
def memAt (k : Kind) (s : Bool) (e : Int) : Gen Nat := do
  match k with
  | .f32 | .f64 =>
    let (eb, p) := if k == .f32 then (8, 24) else (11, 53)
    let bias : Int := 2 ^ (eb - 1) - 1
    let be := max 1 (min (2 ^ eb - 2 : Int) (e + bias))
    return mkBin eb p s be.toNat ((← pcSig) >>> (64 - p))
  | .int w =>
    let e := max 0 (min (w - 2 : Int) e)
    let v := (2 ^ e.toNat + (← randBits e.toNat)) % 2 ^ (w - 1)
    return if s then (2 ^ w - v) % 2 ^ w else v
  | .f80 => return mkE s e (← pcSig)

/-- The exponent of a memory operand (for the targeting). -/
def memExp (k : Kind) (x : Nat) : Int :=
  match k with
  | .f32 => (((x >>> 23) % 256 : Nat) : Int) - 127
  | .f64 => (((x >>> 52) % 2048 : Nat) : Int) - 1023
  | .int w =>
    let v := if x ≥ 2 ^ (w - 1) then 2 ^ w - x else x
    (Nat.log2 v : Int)
  | .f80 => (exp80 x : Int) - 16383

/-- A result just below `2^−16382` (obs.c's `pcb` cases), where the
tininess rules and the precision-control roundings differ, for a
two-operand form with an 80-bit or m64 second operand. -/
def boundaryPair (op : X87.ArithOp) (f : Form) : Gen (Nat × Nat) := do
  let sg ← randBool
  let small := max 1 ((← rand64) >>> (4 + (← randBelow 60)))
  let fwd := !(f == .sti0 || f == .pop)
  match op with
  | .add | .sub | .subr =>
    -- 2^-16382 - small · 2^-16445: the smallest normal and a denormal of the
    -- opposite effective sign
    let sub := op != .add
    return (mk80 sg 1 true 0, mk80 (sg != !sub) 0 false (small >>> 1))
  | .mul =>
    if f == .m64 then
      let bv := (if ← randBool then 0x3FEFFFFFFFFFFFFF else 0x3FF0000000000001) |||
        (if ← randBool then 2 ^ 63 else 0)
      return (mk80 sg 1 true (if ← randBool then 0 else small % 2 ^ 63), bv)
    let lo := (← rand64) >>> 60
    return (mk80 sg 0x3FFE true ((2 ^ 64 - 1 - small) % 2 ^ 63),
      mk80 (← randBool) 1 true (if ← randBool then lo else 0))
  | _ =>
    if f == .m64 then
      let bv := (if ← randBool then 0x3FEFFFFFFFFFFFFF else 0x3FF0000000000001)
      return (mk80 sg 1 true (small % 2 ^ 63), bv)
    let num := mk80 sg 1 true ((small >>> 8) % 2 ^ 63)
    let den := mk80 (← randBool) 0x3FFF true (small % 2 ^ 63)
    let rev := op == .divr
    return if fwd != rev then (num, den) else (den, num)

/-- Targeted operands for the seven instructions that precision control
affects: results near overflow, tiny, far beyond either end (the unmasked
rebias), just below `2^−16382`, and normal, with significands structured at
the 24-bit and 53-bit rounding positions; for `fsqrt`, operands across the
range and squares of 25-bit odd numbers (exact midpoints at 24 bits). -/
def pcbArgs (op : XOp) : Gen (Nat × Nat) := do
  match op.arith with
  | none =>
    -- fsqrt
    match ← randBelow 3 with
    | 0 =>
      let m := (2 ^ 24 + (← randBits 24)) ||| 1
      let sq := m * m          -- 49 bits: a 24-bit midpoint
      let q : Int := 2 * (((← randBelow 16000 : Nat) : Int) - 8000)
      return ((HardwareFloatTest.X87Hw.ofScaled false sq q).getD 0, 0)
    | 1 => return (mkE false (-16382 - ((← randBelow 64 : Nat) : Int)) (← pcSig), 0)
    | _ => return (mkE false (((← randBelow 32766 : Nat) : Int) - 16382) (← pcSig), 0)
  | some (aop, f) =>
    let kb := f.src
    let reg := f == .st0i || f == .sti0 || f == .pop
    let bnd := reg || (f == .m64 && (aop == .mul || aop == .div || aop == .divr))
    if bnd && (← randBelow 5) == 0 then return ← boundaryPair aop f
    let t ← pcTarget
    let sa ← randBool
    let sb ← randBool
    -- (x, y): x is the instruction's destination operand, y the source
    -- for the forward operation; the register forms in stub order (a, b)
    let order (x y : Nat) : Nat × Nat :=
      match f with
      | .sti0 | .pop => (y, x)
      | _ => (x, y)
    match aop with
    | .add | .sub | .subr =>
      if t > 16383 || t < -16448 then
        -- no sum reaches the rebias ranges: near overflow instead
        let x := mkE sa 16383 ((← pcSig) ||| 0xFFFFFF0000000000)
        let y ← if reg then pure (mkE (if aop == .add then sa else !sa) (16383 - ((← randBelow 61 : Nat) : Int)) (← pcSig))
          else memAt kb (if aop == .add then sa else !sa) (← pick [127, 1023, 100])
        return order x y
      if t ≥ 16383 then
        let x := mkE sa 16383 ((← pcSig) ||| 0xFFFFFF0000000000)
        let y ← if reg then pure (mkE (if aop == .add then sa else !sa) (16383 - ((← randBelow 61 : Nat) : Int)) (← pcSig))
          else memAt kb (if aop == .add then sa else !sa) (← pick [127, 1023, 100])
        return order x y
      if t < -16000 then
        -- tiny sums: both operands tiny (register forms), or a tiny and a
        -- zero memory operand
        let x := mkE sa (t + ((← randBelow 3 : Nat) : Int)) (← pcSig)
        if reg then
          return order x (mkE sb (t + ((← randBelow 6 : Nat) : Int) - 3) (← pcSig))
        else return order x (if sb then (match kb with | .f32 => 2 ^ 31 | .f64 => 2 ^ 63 | _ => 0) else 0)
      let x := mkE sa t (← pcSig)
      let y ← if reg then pure (mkE sb (t + ((← randBelow 141 : Nat) : Int) - 70) (← pcSig)) else memAt kb sb (t + ((← randBelow 41 : Nat) : Int) - 20)
      return order x y
    | .mul =>
      let y ← if reg then pure (mkE sb (((← randBelow 32000 : Nat) : Int) - 16000) (← pcSig))
        else memAt kb sb (((← randBelow 2001 : Nat) : Int) - 1000)
      let ey := memExp (if reg then .f80 else kb) y
      return order (mkE sa (t - ey + ((← randBelow 2 : Nat) : Int) - 1) (← pcSig)) y
    | _ =>
      -- x / y near 2^t (div), y / x (divr)
      let y ← if reg then pure (mkE sb (((← randBelow 32000 : Nat) : Int) - 16000) (← pcSig))
        else memAt kb sb (((← randBelow 2001 : Nat) : Int) - 1000)
      let ey := memExp (if reg then .f80 else kb) y
      let d : Int := ((← randBelow 2 : Nat) : Int) - 1
      let m ← pcSig
      let x := if aop == .div then mkE sa (t + ey + d) m else mkE sa (ey - t + d) m
      return order x y

/-- A denormal or pseudo-denormal 80-bit pattern. -/
def randDen80 : Gen Nat := do
  let f := (← randSig) % 2 ^ 63
  let f := if f == 0 then 1 else f
  let sh ← randBelow 63
  return mk80 (← randBool) 0 ((← randBelow 3) == 0) (if (← randBelow 4) == 0 then f >>> sh else f)

/-- A partner for a denormal operand: zero, denormal, small, normal, big,
infinity, quiet or signalling NaN, unnormal. -/
def randPartner80 : Gen Nat := do
  let s ← randBool
  match ← randBelow 9 with
  | 0 => return mk80 s 0 false 0
  | 1 => randDen80
  | 2 => return mkE s (-16382 + ((← randBelow 70 : Nat) : Int)) (← pcSig)
  | 3 => return mkE s (((← randBelow 41 : Nat) : Int) - 20) (← pcSig)
  | 4 => return mkE s (16383 - ((← randBelow 70 : Nat) : Int)) (← pcSig)
  | 5 => return mk80 s 32767 true 0
  | 6 => return mk80 s 32767 true (2 ^ 62 + (← randBits 62))
  | 7 => return mk80 s 32767 true (max 1 (← randBits 62))
  | _ => return mk80 s (1 + (← randBelow 32765)) false (← randBits 63)

/-- A denormal memory operand of kind `k`, or a zero half the time for the
integer forms. -/
def randDenMem (k : Kind) : Gen Nat := do
  match k with
  | .f32 => return mkBin 8 24 (← randBool) 0 (max 1 ((← randBits 23) >>> (← randBelow 23)))
  | .f64 => return mkBin 11 53 (← randBool) 0 (max 1 ((← randBits 52) >>> (← randBelow 52)))
  | .int w => if ← randBool then return 0 else randInt w
  | .f80 => randDen80

/-- A memory operand of kind `k` that is a zero or a partner value. -/
def randMemPartner (k : Kind) : Gen Nat := do
  match k with
  | .f32 => if ← randBool then pick [0, 2 ^ 31] else randBin 8 24
  | .f64 => if ← randBool then pick [0, 2 ^ 63] else randBin 11 53
  | .int w => if ← randBool then return 0 else randInt w
  | .f80 => randPartner80

/-- Denormal and pseudo-denormal operands (the denormal-operand exception),
in either position, against zeros (division by zero), denormals,
normals, infinities and NaNs. -/
def denArgs (op : XOp) : Gen (Nat × Nat) := do
  match op.family with
  | "load" =>
    match op.bKind with
    | some k => return (0, ← if (← randBelow 4) == 0 then randMemPartner k else randDenMem k)
    | none => return (0, 0)
  | "arith" | "cmp" =>
    match op.bKind with
    | some .f80 =>
      let d ← randDen80
      let p ← randPartner80
      return if ← randBool then (d, p) else (p, d)
    | some k =>
      if ← randBool then return (← randDen80, ← randMemPartner k)
      else return (← randPartner80, ← randDenMem k)
    | none => return (← randDen80, 0)
  | _ => return (← randDen80, 0)

/-- The stores' boundaries: values around and far beyond the overflow and
underflow thresholds of m32fp and m64fp (and the halfway points there),
and around the integer limits for `fist`/`fisttp`. -/
def storeArgs (op : XOp) : Gen (Nat × Nat) := do
  let s ← randBool
  let ws : List (Int × Int) :=
    if op.name.startsWith "fst" then
      let (emax, emin, p) : Int × Int × Int := if op.name.endsWith "32" then (127, -126, 24) else (1023, -1022, 53)
      [(emax - 1, emax + 1), (emax + 2, 16383), (emin - p - 3, emin + 1), (-16445, emin - p - 4)]
    else windows op.name
  let (lo, hi) ← pick ws
  let e := lo + ((← randBelow (hi - lo + 1).toNat : Nat) : Int)
  let sig ← if (← randBelow 3) == 0 then pick halfwaySigs else pcSig
  return (mkE s e (sig ||| 2 ^ 63), 0)

/-- The arithmetic harness's op (`X87ArithHw.lean`), for its corpus and
generators. -/
def arithHwOp (op : XOp) : HardwareFloatTest.X87Arith.Op :=
  let args : List Kind := match op.family, op.bKind with
    | "load", some k => [k]
    | _, some k => [.f80, k]
    | _, none => [.f80]
  { name := if op.family == "sqrt" then "fsqrt" else op.name, args, family := "arith",
    model := fun _ _ _ => default }

/-- The arithmetic harness's (for the loads and stores, `X87Hw.lean`'s)
edge corpus of an op, as
`(a, b)` pairs. -/
def corpusOf (op : XOp) : Array (Nat × Nat) :=
  match op.family with
  | "load" => match op.bKind with
    | some k => (HardwareFloatTest.X87Hw.corpusFor k).toArray.map ((0, ·))
    | none => #[]
  | "store" => (HardwareFloatTest.X87Hw.corpusFor .f80).toArray.map ((·, 0))
  | _ => (HardwareFloatTest.X87Arith.corpusFor (arithHwOp op)).map fun v => (v[0]!, v[1]?.getD 0)

/-- Random operands with the arithmetic harness's generators (for the
loads and stores, `X87Hw.lean`'s). -/
def randomArgs (op : XOp) : Gen (Nat × Nat) := do
  match op.family with
  | "load" => match op.bKind with
    | some .f32 => return (0, ← randBin 8 24)
    | some .f64 => return (0, ← randBin 11 53)
    | some (.int w) => return (0, ← randInt w)
    | some .f80 => return (0, ← rand80 "fadd")
    | _ => return (0, 0)
  | "store" => return (← rand80 op.name, 0)
  | _ =>
    let v ← HardwareFloatTest.X87Arith.randArgs' (arithHwOp op)
    return (v[0]!, v[1]?.getD 0)

/-- Does input family `fam` apply to `op`? -/
def famApplies (fam : String) (op : XOp) : Bool :=
  match fam with
  | "pcb" => op.family == "arith" || op.family == "sqrt"
  | "store" => op.family == "store"
  | _ => true

def genArgs (fam : String) (op : XOp) : Gen (Nat × Nat) :=
  match fam with
  | "pcb" => pcbArgs op
  | "den" => denArgs op
  | "store" => storeArgs op
  | _ => randomArgs op

end HardwareFloatTest.X87Exec

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.TestFloat

open IEEEFloat

/-!
# Berkeley TestFloat: the x87 conversions, arithmetic and precision control

The `extF80` conversions of `testfloat_gen` at rounding precision 80
(`-precision80`, its default) with tininess after rounding, against the
compiled x87 API on `X86Float.X87.Ext`, in the four rounding modes of the
x87 rounding control (`near_even min max minMag`):

* `f32_to_extF80`, `f64_to_extF80`: `Ext.ofF32With`, `Ext.ofF64With`
  (exact; the rounding mode is ignored);
* `extF80_to_f32`, `extF80_to_f64`: `Ext.toF32With rm`, `Ext.toF64With rm`;
* `i32_to_extF80`, `i64_to_extF80`, `ui32_to_extF80`, `ui64_to_extF80`:
  `Ext.ofIntWith rm`, which must agree, value and flags, with the
  specification's `X87.fild 32`/`fild 64` (signed, and `fild 64` of the
  zero-extended operand for `ui32`) and with `Ext.ofInt32Env`/`ofInt64Env`
  under the default environment (signed), and in value with
  `Ext.ofInt32`/`ofInt64` (signed), `Ext.ofInt64` of the zero-extended
  operand (`ui32`) and `Ext.ofUInt64` (`ui32`, `ui64`);
* `extF80_to_i32`, `extF80_to_i64` (with `-exact`): `Ext.cvt32With rm`,
  `Ext.cvt64With rm`, which must agree with the specification form
  `X87.toIntRound? rm` on the signed range, and in `minMag` with
  `Ext.cvtt32With`/`cvtt64With` and the specification form `X87.toInt?`
  (TestFloat's truncating conversion is its `-rminMag` run);
* `extF80_to_ui32`, `extF80_to_ui64` (with `-exact`): the specification
  form `X87.toIntRound? rm` on `[0, 2^w - 1]`, with inexact iff the
  rounded integer differs from the operand's value, and in `minMag` also
  `X87.toInt?` and `Ext.toUInt32?`/`toUInt64?`.

When the alternative forms of one operation disagree with each other the
case is reported as a mismatch (our result `none`, flags `ff`).

Result and flag comparison is that of `HardwareFloatTest.TestFloat.check`:
result bits exactly, except that a NaN result of TestFloat requires only a
NaN; for conversions to integer, when TestFloat signals invalid we require
invalid (the integer indefinite of `Ext.cvt32With`, or `none` from the
specification forms) and do not compare its integer.  Flags are invalid,
divide-by-zero, overflow, underflow and inexact; the denormal-operand flag
and `C1` are not compared.

An `extF80` operand that is not a canonical encoding (a pseudo-denormal,
unnormal, pseudo-infinity or pseudo-NaN) is excluded and counted
(`excluded=`): SoftFloat's reading of those is its own, and they are
checked against hardware instead.
-/

namespace HardwareFloatTest.TestFloat
open X86Float

/-- The x87 rounding modes, by their testfloat_gen names. -/
def x87Modes : List String := ["near_even", "min", "max", "minMag"]

open X87 (Ext)

/-- The x87 value with the 80-bit encoding `x`. -/
def ext80 (x : Nat) : Ext := Ext.ofBits (BitVec.ofNat 80 x)

/-- The 80-bit encoding of an x87 value. -/
def natOf (x : Ext) : Nat := x.toBits.toNat

/-- Is an 80-bit operand non-canonical? -/
def nonCanonical (x : Nat) : Bool := !(ext80 x).isCanonical

/-- A float result with x87 status (`C1` dropped). -/
def outX {α : Type} (toNat : α → Nat) (r : α × X87.Status) : Ours :=
  ⟨some (toNat r.1), IEEEFloat.Flags.toNat r.2.flags⟩

/-- `o` if every alternative form agrees with it, otherwise an outcome
that matches nothing (`none` with all flags). -/
def agree (o : Ours) (alts : List Ours) : Ours :=
  if alts.all (· == o) then o else ⟨none, 0xFF⟩

/-- An integer store as an `Ours`: no value when invalid.  `bits` is the
stored integer's two's-complement bit pattern. -/
def outIntStore (bits : Nat) (st : X87.Status) : Ours :=
  ⟨if st.flags.invalid then none else some bits, IEEEFloat.Flags.toNat st.flags⟩

/-- `fist m32int`/`m64int` in mode `rm` (`w` = 32, 64). -/
def fistX (w : Nat) (rm : RoundingMode) (x : Ext) : Ours :=
  if w == 32 then let r := Ext.cvt32With rm x; outIntStore r.1.toBitVec.toNat r.2
  else let r := Ext.cvt64With rm x; outIntStore r.1.toBitVec.toNat r.2

/-- `fisttp m32int`/`m64int` (`w` = 32, 64). -/
def fisttpX (w : Nat) (x : Ext) : Ours :=
  if w == 32 then let r := Ext.cvtt32With x; outIntStore r.1.toBitVec.toNat r.2
  else let r := Ext.cvtt64With x; outIntStore r.1.toBitVec.toNat r.2

/-- A specification-form integer result (`none` is invalid) of rounding the
operand `x`, at width `w`: inexact iff the integer differs from the value. -/
def outIntSpec (w : Nat) (x : Ext) (o : Option Int) : Ours :=
  match o with
  | none => ⟨none, IEEEFloat.Flags.toNat { invalid := true }⟩
  | some t => ⟨some (BitVec.ofInt w t).toNat,
      IEEEFloat.Flags.toNat { precision := decide (some (t : Rat) ≠ x.toRat?) }⟩

/-- An x87 function: the four x87 rounding modes; an `extF80` operand that
is not canonical is excluded. -/
def x87Func (name : String) (args : List Arg) (res : Arg)
    (eval : RoundingMode → Array Nat → Ours) : Func :=
  { name, args, res, eval, modeSet := some x87Modes
    toInt := match res with | .int .. => true | _ => false
    excluded := fun v => (args.zipIdx.any fun (a, i) => (match a with | .x80 => true | _ => false) && nonCanonical v[i]!) }

/-- Float to a signed `w`-bit integer (`w` = 32, 64): `Ext.cvt32With rm`
(`cvt64With`), the specification form `X87.toIntRound? rm`, and in
`minMag` also `Ext.cvtt32With` (`cvtt64With`) and `X87.toInt?`. -/
def toSigned (w : Nat) (rm : RoundingMode) (x : Ext) : Ours :=
  let lo : Int := -(2 ^ (w - 1) : Nat)
  let hi : Int := 2 ^ (w - 1) - 1
  agree (fistX w rm x) <|
    outIntSpec w x (X87.toIntRound? rm lo hi x.toBits) ::
      if rm == .towardZero then
        [fisttpX w x, outIntSpec w x (X87.toInt? lo hi x.toBits)]
      else []

/-- Float to an unsigned `w`-bit integer (`w` = 32, 64): the specification
form `X87.toIntRound? rm`, and in `minMag` also `X87.toInt?` and
`Ext.toUInt32?`/`toUInt64?`. -/
def toUnsigned (w : Nat) (rm : RoundingMode) (x : Ext) : Ours :=
  let hi : Int := 2 ^ w - 1
  let typed : Option Int :=
    if w == 32 then x.toUInt32?.map (·.toNat) else x.toUInt64?.map (·.toNat)
  agree (outIntSpec w x (X87.toIntRound? rm 0 hi x.toBits)) <|
    if rm == .towardZero then [outIntSpec w x (X87.toInt? 0 hi x.toBits), outIntSpec w x typed]
    else []

/-- An exact result with no flags, for an agreement check. -/
def exact (x : Ext) : Ours := ⟨some (natOf x), 0⟩

/-- A two-operand x87 arithmetic result (`C1` dropped), required to agree
with the reversed form (`fsubr`, `fdivr` with the operands exchanged) where
there is one. -/
def arithX (op : X87.ArithOp) (rm : RoundingMode) (a b : Ext) : Ours :=
  let o := outX natOf (Ext.arithWith op rm a b)
  match op with
  | .sub => agree o [outX natOf (Ext.arithWith .subr rm b a)]
  | .div => agree o [outX natOf (Ext.arithWith .divr rm b a)]
  | _ => o

/-- A comparison predicate (`signaling`: invalid for any NaN), from
`Ext.cmpPredWith`, required to agree with the condition codes and flags of
the instruction of the same kind: `fcom`/`fucom` (`C3 C2 C0`) for `eq`,
`fcomi`/`fucomi` (`ZF PF CF`) for `lt` and `le`. -/
def cmpX (signaling : Bool) (p : CmpPred) (a b : Ext) : Ours :=
  let r := Ext.cmpPredWith signaling p a b
  let o : Ours := ⟨some (if r.1 then 1 else 0), IEEEFloat.Flags.toNat r.2⟩
  let viaCodes (out : X87.CmpOutcome) (holds : Bool × Bool × Bool → Bool) : Ours :=
    ⟨out.codes.map fun c => if holds c then 1 else 0, IEEEFloat.Flags.toNat out.status.flags⟩
  let alt := match p with
    | .eq => viaCodes (if signaling then Ext.fcom a b else Ext.fucom a b)
        fun (c3, c2, _) => c3 && !c2
    | .lt => viaCodes (if signaling then Ext.fcomi a b else Ext.fucomi a b)
        fun (_, pf, cf) => cf && !pf
    | _ => viaCodes (if signaling then Ext.fcomi a b else Ext.fucomi a b)
        fun (zf, pf, cf) => (zf || cf) && !pf
  agree o [alt]

/-- The x87 arithmetic and comparisons of the TestFloat run:
`extF80_add sub mul div sqrt` against `Ext.arithWith` and `Ext.sqrtWith`
in the four x87 modes, and `extF80_eq le lt eq_signaling le_quiet lt_quiet`
against `Ext.cmpPredWith`.  testfloat_gen has no `extF80_mulAdd`. -/
def funcsX87Arith : List Func :=
  let xa := Arg.x80
  let ar (n : String) (op : X87.ArithOp) :=
    x87Func s!"extF80_{n}" [xa, xa] xa fun rm v => arithX op rm (ext80 v[0]!) (ext80 v[1]!)
  let cmp (n : String) (sig : Bool) (p : CmpPred) :=
    { x87Func s!"extF80_{n}" [xa, xa] .bool (fun _ v => cmpX sig p (ext80 v[0]!) (ext80 v[1]!)) with
      rounding := false, modeSet := none }
  [ ar "add" .add, ar "sub" .sub, ar "mul" .mul, ar "div" .div,
    x87Func "extF80_sqrt" [xa] xa fun rm v => outX natOf (Ext.sqrtWith rm (ext80 v[0]!)),
    cmp "eq" false .eq, cmp "le" true .le, cmp "lt" true .lt,
    cmp "eq_signaling" true .eq, cmp "le_quiet" false .le, cmp "lt_quiet" false .lt ]

/-- The control word with precision-control field `pc` (`0` single, `2`
double), the rounding control of `rm` and every exception masked; `none`
for a mode the x87 rounding control does not have. -/
def cwPC (pc : Nat) (rm : RoundingMode) : Option (BitVec 16) :=
  let rc? : Option Nat := match rm with
    | .nearestEven => some 0
    | .down => some 1
    | .up => some 2
    | .towardZero => some 3
    | _ => none
  rc?.map fun rc => BitVec.ofNat 16 (0x7F ||| (pc <<< 8) ||| (rc <<< 10))

/-- An instruction step under a masked control word as an `Ours`: the
written value and the flags raised (from a clear status word); a mode
without a control word, or no step, matches nothing. -/
def outStep (s : Option (X87.Step Ext)) : Ours :=
  match s with
  | some s => ⟨s.dest.map natOf, IEEEFloat.Flags.toNat s.sw.flags⟩
  | none => ⟨none, 0xFF⟩

/-- The x87 arithmetic under precision control:
`extF80_add sub mul div sqrt` at testfloat_gen's rounding precision 32 and
64 (`-precision32`, `-precision64`) against `Ext.arithEnv` and
`Ext.sqrtEnv` under a control word with precision control single and
double and every exception masked, in the four x87 modes (selected as
`extF80_add/rp32` etc.).  `sub` and `div` must agree with the reversed
forms, as at precision 80. -/
def funcsX87PC : List Func :=
  let xa := Arg.x80
  let env? (pc : Nat) (rm : RoundingMode) : Option X87.Env := (cwPC pc rm).map fun cw => { cw }
  [(32, 0), (64, 2)].flatMap fun (rp, pc) =>
    let out (op : X87.ArithOp) (rm : RoundingMode) (a b : Ext) :=
      outStep ((env? pc rm).bind fun env => Ext.arithEnv env op a b)
    let ar (n : String) (op : X87.ArithOp) (rev : Option X87.ArithOp) :=
      { x87Func s!"extF80_{n}" [xa, xa] xa (fun rm v =>
          let a := ext80 v[0]!
          let b := ext80 v[1]!
          agree (out op rm a b) (match rev with | some r => [out r rm b a] | none => [])) with
        rp := some rp }
    [ ar "add" .add none, ar "sub" .sub (some .subr), ar "mul" .mul none, ar "div" .div (some .divr),
      { x87Func "extF80_sqrt" [xa] xa (fun rm v =>
          outStep ((env? pc rm).bind fun env => Ext.sqrtEnv env (ext80 v[0]!))) with
        rp := some rp } ]

/-- The x87 conversions of the TestFloat run. -/
def funcsX87 : List Func :=
  let xa := Arg.x80
  [ x87Func "f32_to_extF80" [.float Format.binary32 "f32"] xa fun _ v =>
      outX natOf (Ext.ofF32With (F32.ofBits (BitVec.ofNat 32 v[0]!))),
    x87Func "f64_to_extF80" [.float Format.binary64 "f64"] xa fun _ v =>
      outX natOf (Ext.ofF64With (F64.ofBits (BitVec.ofNat 64 v[0]!))),
    x87Func "extF80_to_f32" [xa] (.float Format.binary32 "f32") fun rm v =>
      outX (·.toBits.toNat) (Ext.toF32With rm (ext80 v[0]!)),
    x87Func "extF80_to_f64" [xa] (.float Format.binary64 "f64") fun rm v =>
      outX (·.toBits.toNat) (Ext.toF64With rm (ext80 v[0]!)),
    x87Func "i32_to_extF80" [.int true 32] xa fun rm v =>
      let n := signedOf 32 v[0]!
      agree (outX natOf (Ext.ofIntWith rm n))
        [outX BitVec.toNat (X87.fild 32 (BitVec.ofNat 32 v[0]!)),
          outStep (Ext.ofInt32Env X87.Env.default (Int32.ofBitVec (BitVec.ofNat 32 v[0]!))),
          exact (Ext.ofInt32 (Int32.ofBitVec (BitVec.ofNat 32 v[0]!))),
          exact (Ext.ofInt64 (Int64.ofInt n))],
    x87Func "i64_to_extF80" [.int true 64] xa fun rm v =>
      let n := signedOf 64 v[0]!
      agree (outX natOf (Ext.ofIntWith rm n))
        [outX BitVec.toNat (X87.fild 64 (BitVec.ofNat 64 v[0]!)),
          outStep (Ext.ofInt64Env X87.Env.default (Int64.ofBitVec (BitVec.ofNat 64 v[0]!))),
          exact (Ext.ofInt64 (Int64.ofBitVec (BitVec.ofNat 64 v[0]!))),
          exact (Ext.ofInt64 (Int64.ofInt n))],
    x87Func "ui32_to_extF80" [.int false 32] xa fun rm v =>
      agree (outX natOf (Ext.ofIntWith rm v[0]!))
        [outX BitVec.toNat (X87.fild 64 (BitVec.ofNat 64 v[0]!)),
          exact (Ext.ofInt64 (Int64.ofBitVec (BitVec.ofNat 64 v[0]!))),
          exact (Ext.ofUInt64 v[0]!.toUInt64)],
    x87Func "ui64_to_extF80" [.int false 64] xa fun rm v =>
      agree (outX natOf (Ext.ofIntWith rm v[0]!)) [exact (Ext.ofUInt64 v[0]!.toUInt64)] ] ++
  [32, 64].flatMap (fun w =>
    [ x87Func s!"extF80_to_i{w}" [xa] (.int true w) fun rm v => toSigned w rm (ext80 v[0]!),
      x87Func s!"extF80_to_ui{w}" [xa] (.int false w) fun rm v => toUnsigned w rm (ext80 v[0]!) ]) ++
  funcsX87Arith ++ funcsX87PC

end HardwareFloatTest.TestFloat

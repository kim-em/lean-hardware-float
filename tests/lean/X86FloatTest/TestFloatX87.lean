/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.TestFloat

open IEEEFloat

/-!
# Berkeley TestFloat: the x87 conversions (milestone 20a), arithmetic (20c) and precision control (20d)

The `extF80` conversions of `testfloat_gen` at rounding precision 80
(`-precision80`, its default) with tininess after rounding, against
`X86Float.X87`, in the four rounding modes of the x87 rounding control
(`near_even min max minMag`):

* `f32_to_extF80`, `f64_to_extF80`: `X87.fld32`, `X87.fld64` (exact; the
  rounding mode is ignored);
* `extF80_to_f32`, `extF80_to_f64`: `X87.fst32 rm`, `X87.fst64 rm`;
* `i32_to_extF80`, `i64_to_extF80`, `ui32_to_extF80`, `ui64_to_extF80`:
  `X87.ofInt rm`, which must agree with `X87.fild 32`/`fild 64` (signed),
  `X87.fild 64` of the zero-extended operand (`ui32`), `X87.ofInt64`
  (`i64`) and `X87.ofUInt64` (`ui64`);
* `extF80_to_i32`, `extF80_to_i64` (with `-exact`): `X87.fist rm`, which
  must agree with `X87.toIntRound? rm` on the signed range, and in
  `minMag` with `X87.fisttp` and `X87.toInt?` (TestFloat's truncating
  conversion is its `-rminMag` run);
* `extF80_to_ui32`, `extF80_to_ui64` (with `-exact`): the specification
  forms `X87.toIntRound? rm` on `[0, 2^w - 1]`, with inexact iff the
  rounded integer differs from the operand's value, and in `minMag` also
  `X87.toInt?` and `X87.toUInt32?`/`toUInt64?`.

When the alternative forms of one operation disagree with each other the
case is reported as a mismatch (our result `none`, flags `ff`).

Result and flag comparison is that of `X86FloatTest.TestFloat.check`:
result bits exactly, except that a NaN result of TestFloat requires only a
NaN; for conversions to integer, when TestFloat signals invalid we require
invalid (`fist`'s integer indefinite, or `none` from the specification
forms) and do not compare its integer.  Flags are invalid, divide-by-zero,
overflow, underflow and inexact; the denormal-operand flag and `C1` are
not compared.

An `extF80` operand that is not a canonical encoding (a pseudo-denormal,
unnormal, pseudo-infinity or pseudo-NaN) is excluded and counted
(`excluded=`): SoftFloat's reading of those is its own, and they are
checked against hardware instead.
-/

namespace X86FloatTest.TestFloat
open X86Float

/-- The x87 rounding modes, by their testfloat_gen names. -/
def x87Modes : List String := ["near_even", "min", "max", "minMag"]

def f80 (x : Nat) : X87.F80 := BitVec.ofNat 80 x

/-- Is an 80-bit operand non-canonical? -/
def nonCanonical (x : Nat) : Bool := !XBits.isCanonical (f := Format.x87) (f80 x)

/-- A float result with x87 status (`C1` dropped). -/
def outX {α : Type} (toNat : α → Nat) (r : α × X87.Status) : Ours :=
  ⟨some (toNat r.1), IEEEFloat.Flags.toNat r.2.flags⟩

/-- `o` if every alternative form agrees with it, otherwise an outcome
that matches nothing (`none` with all flags). -/
def agree (o : Ours) (alts : List Ours) : Ours :=
  if alts.all (· == o) then o else ⟨none, 0xFF⟩

/-- An integer store as an `Ours`: no value when invalid. -/
def outIntStore {w : Nat} (r : BitVec w × X87.Status) : Ours :=
  ⟨if r.2.flags.invalid then none else some r.1.toNat, IEEEFloat.Flags.toNat r.2.flags⟩

/-- A specification-form integer result (`none` is invalid) of rounding the
operand `x`, at width `w`: inexact iff the integer differs from the value. -/
def outIntSpec (w : Nat) (x : X87.F80) (o : Option Int) : Ours :=
  match o with
  | none => ⟨none, IEEEFloat.Flags.toNat { invalid := true }⟩
  | some t => ⟨some (BitVec.ofInt w t).toNat,
      IEEEFloat.Flags.toNat
        { precision := decide (some (t : Rat) ≠ XBits.toRat? (f := Format.x87) x) }⟩

/-- An x87 function: the four x87 rounding modes; an `extF80` operand that
is not canonical is excluded. -/
def x87Func (name : String) (args : List Arg) (res : Arg)
    (eval : RoundingMode → Array Nat → Ours) : Func :=
  { name, args, res, eval, modeSet := some x87Modes
    toInt := match res with | .int .. => true | _ => false
    excluded := fun v => (args.zipIdx.any fun (a, i) => (match a with | .x80 => true | _ => false) && nonCanonical v[i]!) }

/-- Float to a signed `w`-bit integer: `fist rm`, `toIntRound? rm`, and in
`minMag` also `fisttp` and `toInt?`. -/
def toSigned (w : Nat) (rm : RoundingMode) (x : X87.F80) : Ours :=
  let lo : Int := -(2 ^ (w - 1) : Nat)
  let hi : Int := 2 ^ (w - 1) - 1
  agree (outIntStore (X87.fist rm w x)) <|
    outIntSpec w x (X87.toIntRound? rm lo hi x) ::
      if rm == .towardZero then
        [outIntStore (X87.fisttp w x), outIntSpec w x (X87.toInt? lo hi x)]
      else []

/-- Float to an unsigned `w`-bit integer (`w` = 32, 64): `toIntRound? rm`,
and in `minMag` also `toInt?` and `toUInt32?`/`toUInt64?`. -/
def toUnsigned (w : Nat) (rm : RoundingMode) (x : X87.F80) : Ours :=
  let hi : Int := 2 ^ w - 1
  let typed : Option Int :=
    if w == 32 then (X87.toUInt32? x).map (·.toNat) else (X87.toUInt64? x).map (·.toNat)
  agree (outIntSpec w x (X87.toIntRound? rm 0 hi x)) <|
    if rm == .towardZero then [outIntSpec w x (X87.toInt? 0 hi x), outIntSpec w x typed]
    else []

/-- An exact result with no flags, for an agreement check. -/
def exact (x : X87.F80) : Ours := ⟨some x.toNat, 0⟩

/-- A two-operand x87 arithmetic result (`C1` dropped), required to agree
with the reversed form (`fsubr`, `fdivr` with the operands exchanged) where
there is one. -/
def arithX (op : X87.ArithOp) (rm : RoundingMode) (a b : X87.F80) : Ours :=
  let o := outX BitVec.toNat (X87.arithReg op rm a b)
  match op with
  | .sub => agree o [outX BitVec.toNat (X87.arithReg .subr rm b a)]
  | .div => agree o [outX BitVec.toNat (X87.arithReg .divr rm b a)]
  | _ => o

/-- A comparison predicate (`signaling`: invalid for any NaN), from
`X87.cmpPredWith`, required to agree with the condition codes and flags of
the instruction of the same kind: `fcom`/`fucom` (`C3 C2 C0`) for `eq`,
`fcomi`/`fucomi` (`ZF PF CF`) for `lt` and `le`. -/
def cmpX (signaling : Bool) (p : CmpPred) (a b : X87.F80) : Ours :=
  let r := X87.cmpPredWith signaling p a b
  let o : Ours := ⟨some (if r.1 then 1 else 0), IEEEFloat.Flags.toNat r.2⟩
  let viaCodes (out : X87.CmpOutcome) (holds : Bool × Bool × Bool → Bool) : Ours :=
    ⟨out.codes.map fun c => if holds c then 1 else 0, IEEEFloat.Flags.toNat out.status.flags⟩
  let alt := match p with
    | .eq => viaCodes (if signaling then X87.fcom a b else X87.fucom a b)
        fun (c3, c2, _) => c3 && !c2
    | .lt => viaCodes (if signaling then X87.fcomi a b else X87.fucomi a b)
        fun (_, pf, cf) => cf && !pf
    | _ => viaCodes (if signaling then X87.fcomi a b else X87.fucomi a b)
        fun (zf, pf, cf) => (zf || cf) && !pf
  agree o [alt]

/-- The x87 arithmetic and comparisons of the TestFloat run (milestone
20c): `extF80_add sub mul div sqrt` against `X87.arithReg` and
`X87.fsqrt` in the four x87 modes, and `extF80_eq le lt eq_signaling
le_quiet lt_quiet` against `X87.cmpPredWith`.  testfloat_gen has no
`extF80_mulAdd`. -/
def funcsX87Arith : List Func :=
  let xa := Arg.x80
  let ar (n : String) (op : X87.ArithOp) :=
    x87Func s!"extF80_{n}" [xa, xa] xa fun rm v => arithX op rm (f80 v[0]!) (f80 v[1]!)
  let cmp (n : String) (sig : Bool) (p : CmpPred) :=
    { x87Func s!"extF80_{n}" [xa, xa] .bool (fun _ v => cmpX sig p (f80 v[0]!) (f80 v[1]!)) with
      rounding := false, modeSet := none }
  [ ar "add" .add, ar "sub" .sub, ar "mul" .mul, ar "div" .div,
    x87Func "extF80_sqrt" [xa] xa fun rm v => outX BitVec.toNat (X87.fsqrt rm (f80 v[0]!)),
    cmp "eq" false .eq, cmp "le" true .le, cmp "lt" true .lt,
    cmp "eq_signaling" true .eq, cmp "le_quiet" false .le, cmp "lt_quiet" false .lt ]

/-- The x87 arithmetic under precision control (milestone 20d):
`extF80_add sub mul div sqrt` at testfloat_gen's rounding precision 32 and
64 (`-precision32`, `-precision64`) against `X87.arithRegPC` and
`X87.fsqrtPC` at precision control single and double, in the four x87
modes (selected as `extF80_add/rp32` etc.).  `sub` and `div` must agree
with the reversed forms, as at precision 80. -/
def funcsX87PC : List Func :=
  let xa := Arg.x80
  [(32, X87.Precision.single), (64, X87.Precision.double)].flatMap fun (rp, pc) =>
    let out (op : X87.ArithOp) (rm : RoundingMode) (a b : X87.F80) :=
      outX BitVec.toNat (X87.arithRegPC op pc rm a b)
    let ar (n : String) (op : X87.ArithOp) (rev : Option X87.ArithOp) :=
      { x87Func s!"extF80_{n}" [xa, xa] xa (fun rm v =>
          let a := f80 v[0]!
          let b := f80 v[1]!
          agree (out op rm a b) (match rev with | some r => [out r rm b a] | none => [])) with
        rp := some rp }
    [ ar "add" .add none, ar "sub" .sub (some .subr), ar "mul" .mul none, ar "div" .div (some .divr),
      { x87Func "extF80_sqrt" [xa] xa (fun rm v => outX BitVec.toNat (X87.fsqrtPC pc rm (f80 v[0]!))) with
        rp := some rp } ]

/-- The x87 conversions of the TestFloat run. -/
def funcsX87 : List Func :=
  let xa := Arg.x80
  [ x87Func "f32_to_extF80" [.float Format.binary32 "f32"] xa fun _ v =>
      outX BitVec.toNat (X87.fld32 (BitVec.ofNat 32 v[0]!)),
    x87Func "f64_to_extF80" [.float Format.binary64 "f64"] xa fun _ v =>
      outX BitVec.toNat (X87.fld64 (BitVec.ofNat 64 v[0]!)),
    x87Func "extF80_to_f32" [xa] (.float Format.binary32 "f32") fun rm v =>
      outX BitVec.toNat (X87.fst32 rm (f80 v[0]!)),
    x87Func "extF80_to_f64" [xa] (.float Format.binary64 "f64") fun rm v =>
      outX BitVec.toNat (X87.fst64 rm (f80 v[0]!)),
    x87Func "i32_to_extF80" [.int true 32] xa fun rm v =>
      let n := signedOf 32 v[0]!
      agree (outX BitVec.toNat (X87.ofInt rm n))
        [outX BitVec.toNat (X87.fild 32 (BitVec.ofNat 32 v[0]!)), outX BitVec.toNat (X87.fild 64 (BitVec.ofInt 64 n))],
    x87Func "i64_to_extF80" [.int true 64] xa fun rm v =>
      let n := signedOf 64 v[0]!
      agree (outX BitVec.toNat (X87.ofInt rm n))
        [outX BitVec.toNat (X87.fild 64 (BitVec.ofNat 64 v[0]!)), exact (X87.ofInt64 (Int64.ofInt n))],
    x87Func "ui32_to_extF80" [.int false 32] xa fun rm v =>
      agree (outX BitVec.toNat (X87.ofInt rm v[0]!))
        [outX BitVec.toNat (X87.fild 64 (BitVec.ofNat 64 v[0]!)), exact (X87.ofUInt64 v[0]!.toUInt64)],
    x87Func "ui64_to_extF80" [.int false 64] xa fun rm v =>
      agree (outX BitVec.toNat (X87.ofInt rm v[0]!)) [exact (X87.ofUInt64 v[0]!.toUInt64)] ] ++
  [32, 64].flatMap (fun w =>
    [ x87Func s!"extF80_to_i{w}" [xa] (.int true w) fun rm v => toSigned w rm (f80 v[0]!),
      x87Func s!"extF80_to_ui{w}" [xa] (.int false w) fun rm v => toUnsigned w rm (f80 v[0]!) ]) ++
  funcsX87Arith ++ funcsX87PC

end X86FloatTest.TestFloat

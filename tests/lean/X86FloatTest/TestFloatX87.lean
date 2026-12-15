/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.TestFloat

open IEEEFloat

/-!
# Berkeley TestFloat: the x87 conversions (milestone 20a)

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
  ⟨some (toNat r.1), X86Float.Flags.toNat r.2.flags⟩

/-- `o` if every alternative form agrees with it, otherwise an outcome
that matches nothing (`none` with all flags). -/
def agree (o : Ours) (alts : List Ours) : Ours :=
  if alts.all (· == o) then o else ⟨none, 0xFF⟩

/-- An integer store as an `Ours`: no value when invalid. -/
def outIntStore {w : Nat} (r : BitVec w × X87.Status) : Ours :=
  ⟨if r.2.flags.invalid then none else some r.1.toNat, X86Float.Flags.toNat r.2.flags⟩

/-- A specification-form integer result (`none` is invalid) of rounding the
operand `x`, at width `w`: inexact iff the integer differs from the value. -/
def outIntSpec (w : Nat) (x : X87.F80) (o : Option Int) : Ours :=
  match o with
  | none => ⟨none, X86Float.Flags.toNat { invalid := true }⟩
  | some t => ⟨some (BitVec.ofInt w t).toNat,
      X86Float.Flags.toNat
        { precision := decide (some (t : Rat) ≠ XBits.toRat? (f := Format.x87) x) }⟩

/-- An x87 function: the four x87 rounding modes; an `extF80` operand that
is not canonical is excluded. -/
def x87Func (name : String) (args : List Arg) (res : Arg)
    (eval : RoundingMode → Array Nat → Ours) : Func :=
  { name, args, res, eval, modeSet := some x87Modes
    toInt := match res with | .int .. => true | _ => false
    excluded := fun v => match args with
      | [.x80] => nonCanonical v[0]!
      | _ => false }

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
  [32, 64].flatMap fun w =>
    [ x87Func s!"extF80_to_i{w}" [xa] (.int true w) fun rm v => toSigned w rm (f80 v[0]!),
      x87Func s!"extF80_to_ui{w}" [xa] (.int false w) fun rm v => toUnsigned w rm (f80 v[0]!) ]

end X86FloatTest.TestFloat

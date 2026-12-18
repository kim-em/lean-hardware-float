/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Explicit
public import X86Float.X87.Policy

open IEEEFloat

@[expose] public section

/-!
# x87 extended: encodings, classification and conversions

The definitions, written over the specification, without their `@[csimp]`
hooks: code compiled against this module alone runs the specification.
Import `X86Float.X87.Spec` (or `X86Float`), which adds the hooks.

The x87 double extended-precision format on its 80-bit encodings
(`F80 = XBits Format.x87`, definitionally `BitVec 80`), following the
Intel SDM (Vol. 1 §4.2.2, §8.1, §8.2.2, §4.8.3.5, §4.9; the Vol. 2 pages of
`FLD`, `FST`/`FSTP`, `FILD`, `FIST`/`FISTP`, `FISTTP`, `FCHS`, `FABS`,
`FXAM`), exceptions masked.  Each rule was checked on an AMD EPYC 9R14
(`tests/hw/x87`).

* **Values.** A canonical encoding is an encoding of `Format.x87`
  (`⟨15, 64⟩`) with the integer bit inserted; the operations compute on
  those with the generic specification under `x87Policy`.  A
  pseudo-denormal is read as the normal of biased exponent 1 with the same
  fraction, which has its value; an unnormal, pseudo-infinity or pseudo-NaN
  is *unsupported* (`XBits.operand`).
* **Raw-bit operations.** `fchs` and `fabs` change the sign bit only, on
  every encoding, and raise nothing.  `fld m80fp` and `fstp m80fp` copy the
  80 bits unchanged and raise nothing; they need no definition.
* **Results** of the computing operations (`fld32`, `fld64`, `fild`,
  `ofInt`) are canonical (`ofCanon`).
* **Status.** Each operation returns the six sticky flags (`Flags`) and the
  status-word bit `C1` (`Status`).  For the rounding instructions (`fst`,
  `fist`), `C1` is 1 exactly when the result is inexact and was rounded up
  in magnitude (an overflow to infinity counts); `fisttp`, `fld` and `fild`
  clear it; `fxam` sets it to the sign.
* **Integer conversions.** `fist`/`fistp` round in the rounding control,
  `fisttp` truncates; a NaN, an infinity, an unsupported encoding or a
  rounded value out of range gives the integer indefinite `0x80…0` with
  invalid.  No denormal-operand flag is raised by stores or integer stores.
-/

namespace X86Float
namespace X87

/-- An x87 extended encoding: 80 bits, with the integer bit explicit. -/
abbrev F80 := XBits Format.x87

theorem f80_eq : F80 = BitVec 80 := rfl

/-- The values of the format. -/
abbrev fmt : Format := Format.x87

/-- The three specified settings of the precision-control field (the
reserved `PC = 01` is not specified). -/
inductive Precision where
  | single | double | extended
deriving DecidableEq, Repr, Inhabited

/-- The x87 status word bits an operation reports: the six sticky
exception flags and the condition code `C1`. -/
structure Status where
  flags : Flags := {}
  c1 : Bool := false
deriving DecidableEq, Repr, Inhabited

/-- The canonical 80-bit encoding of an encoding of `Format.x87`. -/
def ofCanon (b : Bits fmt) : F80 := XBits.ofCanon b

/-- The QNaN floating-point indefinite, `0xFFFF C000000000000000`. -/
def indefinite : F80 := ofCanon (NaN.default fmt)

theorem indefinite_toNat : indefinite.toNat = 0xFFFFC000000000000000 := by decide +kernel

/-! ## The control word -/

/-- The rounding mode of the control word's rounding-control field
(bits 10–11): `00` nearest, `01` down, `10` up, `11` toward zero. -/
def rcMode (cw : BitVec 16) : RoundingMode :=
  match (cw.toNat / 1024) % 4 with
  | 0 => .nearestEven
  | 1 => .down
  | 2 => .up
  | _ => .towardZero

/-- The control word set by `FNINIT`, also the Linux default: precision
control extended, round to nearest, all exceptions masked. -/
def defaultCW : BitVec 16 := 0x037F

/-! ## Classification -/

/-- The class of an encoding: an IEEE class for a canonical encoding, or
one of the four non-canonical classes. -/
def cls (x : F80) : XClass := x.cls

/-- The `fxam` classes (SDM Vol. 2, `FXAM`; `C3 C2 C0`). -/
inductive FxamClass where
  /-- `000`: unnormal, pseudo-infinity or pseudo-NaN. -/
  | unsupported
  /-- `001`. -/
  | nan
  /-- `010`. -/
  | normal
  /-- `011`. -/
  | infinity
  /-- `100`. -/
  | zero
  /-- `101`: an empty register, outside the value-level API. -/
  | empty
  /-- `110`: a denormal or a pseudo-denormal. -/
  | denormal
deriving DecidableEq, Repr, Inhabited

/-- The condition codes `C3 C2 C0` of an `fxam` class. -/
def FxamClass.codes : FxamClass → Bool × Bool × Bool
  | .unsupported => (false, false, false)
  | .nan => (false, false, true)
  | .normal => (false, true, false)
  | .infinity => (false, true, true)
  | .zero => (true, false, false)
  | .empty => (true, false, true)
  | .denormal => (true, true, false)

/-- The `fxam` class of a (non-empty) register. -/
def fxamClass (x : F80) : FxamClass :=
  match x.cls with
  | .canonical .zero => .zero
  | .canonical .subnormal => .denormal
  | .canonical .normal => .normal
  | .canonical .infinite => .infinity
  | .canonical .qnan | .canonical .snan => .nan
  | .pseudoDenormal => .denormal
  | .unnormal | .pseudoInfinity | .pseudoNaN => .unsupported

/-- `fxam`: the class, and `C1` = the sign bit.  No flags. -/
def fxam (x : F80) : FxamClass × Bool := (fxamClass x, x.sign)

/-! ## Sign-bit operations -/

/-- `fchs`: change the sign bit only, on every encoding; no flags, and
`C1` cleared. -/
def fchs (x : F80) : F80 × Status := (x.neg, {})

/-- `fabs`: clear the sign bit only, on every encoding; no flags, and `C1`
cleared. -/
def fabs (x : F80) : F80 × Status := (x.abs, {})

/-! ## `C1` of a rounded result -/

/-- `C1` of a rounding instruction: 1 when the result `v` (of any format)
of rounding the exact value `q` is inexact and larger in magnitude than
`q`; an infinity from an overflow counts as larger. -/
def roundedUp {g : Format} (q : Rat) (v : Value g) (fl : Flags) : Bool :=
  fl.precision &&
    match v with
    | .inf _ => true
    | .finite .. => decide ((if q < 0 then -q else q) < (if v.rat < 0 then -v.rat else v.rat))
    | .nan .. => false

/-- `C1` of an integer result `t` of rounding the exact value `q`. -/
def roundedUpInt (q : Rat) (t : Int) (fl : Flags) : Bool :=
  fl.precision && decide ((if q < 0 then -q else q) < ((t.natAbs : Nat) : Rat))

/-! ## Loads from binary32 and binary64 -/

/-- Widen an encoding of `src` exactly to the x87 format (`fld m32fp`,
`fld m64fp`): the generic conversion under `x87Policy`.  A subnormal source
raises the denormal-operand flag; a signalling NaN is quieted with invalid,
its payload moved to the top of the fraction.  `C1` is cleared. -/
def fldFrom (src : Format) (a : Bits src) : F80 × Status :=
  let r := Spec.convert x87Policy .nearestEven src fmt a
  (ofCanon r.1, { flags := r.2 })

/-- `fld m32fp`. -/
def fld32 (a : BitVec 32) : F80 × Status := fldFrom Format.binary32 a

/-- `fld m64fp`. -/
def fld64 (a : BitVec 64) : F80 × Status := fldFrom Format.binary64 a

/-! ## Stores to binary32 and binary64 -/

/-- Narrow to `dst` in rounding mode `rm` (`fst`/`fstp m32fp`, `m64fp`):
an unsupported encoding gives the default NaN of `dst` with invalid;
otherwise the generic conversion under `x87StorePolicy` (no
denormal-operand flag), a pseudo-denormal by its value. -/
def fstTo (dst : Format) (rm : RoundingMode) (x : F80) : Bits dst × Status :=
  match x.operand with
  | none => (NaN.default dst, { flags := { invalid := true } })
  | some (b, _) =>
    let r := Spec.convert x87StorePolicy rm fmt dst b
    (r.1, { flags := r.2, c1 := roundedUp (decode b).rat (decode r.1) r.2 })

/-- `fst`/`fstp m32fp` in rounding mode `rm`. -/
def fst32 (rm : RoundingMode) (x : F80) : BitVec 32 × Status := fstTo Format.binary32 rm x

/-- `fst`/`fstp m64fp` in rounding mode `rm`. -/
def fst64 (rm : RoundingMode) (x : F80) : BitVec 64 × Status := fstTo Format.binary64 rm x

/-! ## Integer conversions -/

/-- Round an integer to the x87 format in mode `rm`: exact for every
integer of magnitude below `2^64`. -/
def ofInt (rm : RoundingMode) (n : Int) : F80 × Status :=
  let r := Spec.ofInt x87Policy fmt rm n
  (ofCanon r.1, { flags := r.2, c1 := roundedUp (n : Rat) (decode r.1) r.2 })

/-- `fild m16int`, `m32int`, `m64int` (`w` = 16, 32, 64): exact, so no
flags and `C1` cleared (`fild_exact`). -/
def fild (w : Nat) (n : BitVec w) : F80 × Status := ofInt .nearestEven n.toInt

/-- `fist`/`fistp` to a `w`-bit integer (`w` = 16, 32, 64; `fist` has no
64-bit form) in rounding mode `rm`: the rounded integer when it is in
range, with precision if inexact and `C1` if rounded up in magnitude;
otherwise (NaN, infinity, unsupported encoding, out of range) the integer
indefinite with invalid. -/
def fist (rm : RoundingMode) (w : Nat) (x : F80) : BitVec w × Status :=
  match x.operand with
  | none => (intIndefinite w, { flags := { invalid := true } })
  | some (b, _) =>
    let r := Spec.toInt x87Policy fmt rm true w b
    (r.1, { flags := r.2, c1 := roundedUpInt (decode b).rat r.1.toInt r.2 })

/-- `fisttp` to a `w`-bit integer: truncation whatever the rounding
control; `C1` is cleared. -/
def fisttp (w : Nat) (x : F80) : BitVec w × Status :=
  let r := fist .towardZero w x
  (r.1, { r.2 with c1 := false })

/-! ## Specification forms -/

/-- Float to integer, specification form: truncate toward zero; `none` for
a NaN, an infinity, an unsupported encoding, or a truncated value outside
`[lo, hi]`.  A pseudo-denormal is read by its value. -/
def toInt? (lo hi : Int) (x : F80) : Option Int :=
  match x.operand with
  | none => none
  | some (b, _) => Spec.toInt? fmt lo hi b

/-- Float to integer in mode `rm`, specification form (`toIntRound?`). -/
def toIntRound? (rm : RoundingMode) (lo hi : Int) (x : F80) : Option Int :=
  match x.operand with
  | none => none
  | some (b, _) => Spec.toIntRound? fmt rm lo hi b

def toInt16? (x : F80) : Option Int16 := (toInt? (-2 ^ 15) (2 ^ 15 - 1) x).map Int.toInt16
def toInt32? (x : F80) : Option Int32 := (toInt? (-2 ^ 31) (2 ^ 31 - 1) x).map Int.toInt32
def toInt64? (x : F80) : Option Int64 := (toInt? (-2 ^ 63) (2 ^ 63 - 1) x).map Int.toInt64
def toUInt16? (x : F80) : Option UInt16 := (toInt? 0 (2 ^ 16 - 1) x).map (·.toNat.toUInt16)
def toUInt32? (x : F80) : Option UInt32 := (toInt? 0 (2 ^ 32 - 1) x).map (·.toNat.toUInt32)
def toUInt64? (x : F80) : Option UInt64 := (toInt? 0 (2 ^ 64 - 1) x).map (·.toNat.toUInt64)
/-- To a signed 128-bit integer (C's `__int128`), as a `BitVec 128`. -/
def toInt128? (x : F80) : Option (BitVec 128) :=
  (toInt? (-2 ^ 127) (2 ^ 127 - 1) x).map (BitVec.ofInt 128)
/-- To an unsigned 128-bit integer (C's `unsigned __int128`). -/
def toUInt128? (x : F80) : Option (BitVec 128) :=
  (toInt? 0 (2 ^ 128 - 1) x).map (BitVec.ofInt 128)

/-- From a signed 64-bit integer: exact. -/
def ofInt64 (n : Int64) : F80 := (ofInt .nearestEven n.toInt).1
/-- From an unsigned 64-bit integer: exact. -/
def ofUInt64 (n : UInt64) : F80 := (ofInt .nearestEven n.toNat).1
/-- From a signed 128-bit integer, rounding in `rm`. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toInt
/-- From an unsigned 128-bit integer, rounding in `rm`. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F80 × Status := ofInt rm n.toNat

end X87
end X86Float

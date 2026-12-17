/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import IEEEFloat.Literal.ShortestFast

@[expose] public section

/-!
# The value types `F16`, `BF16`, `F32`, `F64`

`IEEEFloat.F64` is a binary64 value: a structure around its bit pattern as
a `UInt64` (field `bits`).  `F32` (binary32) wraps a `UInt32`, and `F16`
(binary16) and `BF16` (bfloat16) wrap a `UInt16`.  The types are shared by
the architecture layers; their operations live there (`X86Float`,
`AArch64Float`), since results such as the NaN of `∞ − ∞` depend on the
architecture.

**The bit-pattern boundary.**  The specification works on `BitVec` bit
patterns (`Bits Format.binary64` is `BitVec 64`):

* `x.toBits : BitVec 64` and `F64.ofBits : BitVec 64 → F64` cross it, with
  `toBits_ofBits` and `ofBits_toBits` (`simp`, both `rfl`);
* `x.bits : UInt64` and the constructor `⟨u⟩` (`F64.mk u`) are the same
  value as an unsigned integer, for compiled code; `toNat_toUInt64` reads
  the field back from `toBits`.

There is no `OfNat` instance: a constant is written `F64.ofBits 0x…#64` or
`⟨0x…⟩`.  Equality is extensional through `toBits` (`F64.ext`).

**Instances.**  `DecidableEq` is equality of bit patterns, not IEEE 754
equality: `+0` and `−0` are different values, a NaN is equal to itself, and
two NaNs are equal exactly when their sign and payload agree.  `Hashable`
hashes the bits, `Inhabited` is `+0`, and `Repr` prints an expression that
reads back as the value, `F64.ofBits 0x3ff0000000000000#64`.  `ToString`
prints the shortest decimal that reads back as a finite value
(`Literal.toShortestDec`, as `toShortestDecimal` renders it, with no C
suffix), and `[-]inf`, `[-]qnan:0xP` or `[-]snan:0xP` for an infinity or
NaN (as `toHexString` does).  There are no arithmetic or order instances
(`Add`, `Mul`, `LT`, `LE`, `Ord`): those are operations of an architecture.

**Architecture-neutral functions.**  Classification (`cls`, `isNaN`,
`isSNaN`, `isQNaN`, `isInf`, `isZero`, `isFinite`, `isSubnormal`,
`isNormal`), the sign bit (`sign`), the rational value (`toRat?`) and the
sign-bit operations `neg` and `abs` are defined in each type's namespace,
so dot notation reaches them, through `toBits` and the generic definitions
on `Bits`; each has its equation `…_def`, by `rfl`.
-/

namespace IEEEFloat

namespace Literal

/-- The printed form of an encoding, as characters: the shortest
round-trip decimal of a finite encoding, unsuffixed, and the hex
printer's form of an infinity or NaN. -/
def toValueChars {f : Format} (b : Bits f) : List Char :=
  if b.bexp = f.maxBExp then toHexChars b else (toShortestDec b).render false

/-- `toValueChars` with the search on natural numbers. -/
def toValueCharsFast {f : Format} (b : Bits f) : List Char :=
  if b.bexp = f.maxBExp then toHexChars b
  else
    let r := shortestCoreFast b
    (⟨b.sign, r.1, r.2⟩ : Decimal).render false

/-- Compiled code runs the search on natural numbers. -/
@[csimp] theorem toValueChars_eq_fast : @toValueChars = @toValueCharsFast := by
  funext f b
  unfold toValueCharsFast toValueChars toShortestDec
  rw [shortestCoreFast_eq]

/-- Off an infinity or NaN, the printed form is `toShortestDecimal`. -/
theorem toValueChars_of_ne {f : Format} {b : Bits f} (h : b.bexp ≠ f.maxBExp) :
    String.ofList (toValueChars b) = toShortestDecimal f b := by
  simp [toValueChars, toShortestDecimal, h]

end Literal

/-! ## `F16`: binary16 -/

/-- A binary16 value, as its bit pattern (`bits`). -/
structure F16 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt16
deriving DecidableEq

namespace F16

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F16) : BitVec 16 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 16) : F16 := ⟨UInt16.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 16) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F16) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt16) : (⟨u⟩ : F16).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 16) : (ofBits b).bits = UInt16.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F16) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F16} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt16.toBitVec_inj.1 h

theorem toBits_inj {x y : F16} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 16} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt16 (x : F16) : x.toBits.toNat.toUInt16 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F16) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F16 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F16 := ⟨⟨0⟩⟩
/-- `F16.ofBits 0x…#16`, the hex digits padded to the width. -/
instance : Repr F16 := ⟨fun x prec => Repr.addAppParen ("F16.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F16 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary16) x.toBits)⟩

theorem default_eq : (default : F16) = ofBits 0 := rfl
theorem toString_def (x : F16) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary16) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F16) : FpClass := Bits.cls (f := Format.binary16) x.toBits
def isNaN (x : F16) : Bool := Bits.isNaN (f := Format.binary16) x.toBits
def isSNaN (x : F16) : Bool := Bits.isSNaN (f := Format.binary16) x.toBits
def isQNaN (x : F16) : Bool := Bits.isQNaN (f := Format.binary16) x.toBits
def isInf (x : F16) : Bool := Bits.isInf (f := Format.binary16) x.toBits
def isZero (x : F16) : Bool := Bits.isZero (f := Format.binary16) x.toBits
def isFinite (x : F16) : Bool := Bits.isFinite (f := Format.binary16) x.toBits
def isSubnormal (x : F16) : Bool := Bits.isSubnormal (f := Format.binary16) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F16) : Bool := Bits.cls (f := Format.binary16) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F16) : Bool := Bits.sign (f := Format.binary16) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F16) : Option Rat := Bits.toRat? (f := Format.binary16) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F16) : F16 := ofBits (Spec.neg Format.binary16 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F16) : F16 := ofBits (Spec.abs Format.binary16 x.toBits)

theorem cls_def (x : F16) : x.cls = Bits.cls (f := Format.binary16) x.toBits := rfl
theorem isNaN_def (x : F16) : x.isNaN = Bits.isNaN (f := Format.binary16) x.toBits := rfl
theorem isSNaN_def (x : F16) : x.isSNaN = Bits.isSNaN (f := Format.binary16) x.toBits := rfl
theorem isQNaN_def (x : F16) : x.isQNaN = Bits.isQNaN (f := Format.binary16) x.toBits := rfl
theorem isInf_def (x : F16) : x.isInf = Bits.isInf (f := Format.binary16) x.toBits := rfl
theorem isZero_def (x : F16) : x.isZero = Bits.isZero (f := Format.binary16) x.toBits := rfl
theorem isFinite_def (x : F16) : x.isFinite = Bits.isFinite (f := Format.binary16) x.toBits := rfl
theorem isSubnormal_def (x : F16) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary16) x.toBits := rfl
theorem isNormal_def (x : F16) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F16) : x.sign = Bits.sign (f := Format.binary16) x.toBits := rfl
theorem toRat?_def (x : F16) : x.toRat? = Bits.toRat? (f := Format.binary16) x.toBits := rfl
@[simp] theorem toBits_neg (x : F16) : x.neg.toBits = Spec.neg Format.binary16 x.toBits := rfl
@[simp] theorem toBits_abs (x : F16) : x.abs.toBits = Spec.abs Format.binary16 x.toBits := rfl

end F16

/-! ## `BF16`: bfloat16 -/

/-- A bfloat16 value, as its bit pattern (`bits`). -/
structure BF16 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt16
deriving DecidableEq

namespace BF16

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : BF16) : BitVec 16 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 16) : BF16 := ⟨UInt16.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 16) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : BF16) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt16) : (⟨u⟩ : BF16).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 16) : (ofBits b).bits = UInt16.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : BF16) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : BF16} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt16.toBitVec_inj.1 h

theorem toBits_inj {x y : BF16} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 16} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt16 (x : BF16) : x.toBits.toNat.toUInt16 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : BF16) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable BF16 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited BF16 := ⟨⟨0⟩⟩
/-- `BF16.ofBits 0x…#16`, the hex digits padded to the width. -/
instance : Repr BF16 := ⟨fun x prec => Repr.addAppParen ("BF16.ofBits " ++ repr x.toBits) prec⟩
instance : ToString BF16 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.bfloat16) x.toBits)⟩

theorem default_eq : (default : BF16) = ofBits 0 := rfl
theorem toString_def (x : BF16) :
    toString x = String.ofList (Literal.toValueChars (f := Format.bfloat16) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : BF16) : FpClass := Bits.cls (f := Format.bfloat16) x.toBits
def isNaN (x : BF16) : Bool := Bits.isNaN (f := Format.bfloat16) x.toBits
def isSNaN (x : BF16) : Bool := Bits.isSNaN (f := Format.bfloat16) x.toBits
def isQNaN (x : BF16) : Bool := Bits.isQNaN (f := Format.bfloat16) x.toBits
def isInf (x : BF16) : Bool := Bits.isInf (f := Format.bfloat16) x.toBits
def isZero (x : BF16) : Bool := Bits.isZero (f := Format.bfloat16) x.toBits
def isFinite (x : BF16) : Bool := Bits.isFinite (f := Format.bfloat16) x.toBits
def isSubnormal (x : BF16) : Bool := Bits.isSubnormal (f := Format.bfloat16) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : BF16) : Bool := Bits.cls (f := Format.bfloat16) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : BF16) : Bool := Bits.sign (f := Format.bfloat16) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : BF16) : Option Rat := Bits.toRat? (f := Format.bfloat16) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : BF16) : BF16 := ofBits (Spec.neg Format.bfloat16 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : BF16) : BF16 := ofBits (Spec.abs Format.bfloat16 x.toBits)

theorem cls_def (x : BF16) : x.cls = Bits.cls (f := Format.bfloat16) x.toBits := rfl
theorem isNaN_def (x : BF16) : x.isNaN = Bits.isNaN (f := Format.bfloat16) x.toBits := rfl
theorem isSNaN_def (x : BF16) : x.isSNaN = Bits.isSNaN (f := Format.bfloat16) x.toBits := rfl
theorem isQNaN_def (x : BF16) : x.isQNaN = Bits.isQNaN (f := Format.bfloat16) x.toBits := rfl
theorem isInf_def (x : BF16) : x.isInf = Bits.isInf (f := Format.bfloat16) x.toBits := rfl
theorem isZero_def (x : BF16) : x.isZero = Bits.isZero (f := Format.bfloat16) x.toBits := rfl
theorem isFinite_def (x : BF16) : x.isFinite = Bits.isFinite (f := Format.bfloat16) x.toBits := rfl
theorem isSubnormal_def (x : BF16) :
    x.isSubnormal = Bits.isSubnormal (f := Format.bfloat16) x.toBits := rfl
theorem isNormal_def (x : BF16) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : BF16) : x.sign = Bits.sign (f := Format.bfloat16) x.toBits := rfl
theorem toRat?_def (x : BF16) : x.toRat? = Bits.toRat? (f := Format.bfloat16) x.toBits := rfl
@[simp] theorem toBits_neg (x : BF16) : x.neg.toBits = Spec.neg Format.bfloat16 x.toBits := rfl
@[simp] theorem toBits_abs (x : BF16) : x.abs.toBits = Spec.abs Format.bfloat16 x.toBits := rfl

end BF16

/-! ## `F32`: binary32 -/

/-- A binary32 value, as its bit pattern (`bits`). -/
structure F32 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt32
deriving DecidableEq

namespace F32

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F32) : BitVec 32 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 32) : F32 := ⟨UInt32.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 32) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F32) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt32) : (⟨u⟩ : F32).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 32) : (ofBits b).bits = UInt32.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F32) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F32} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt32.toBitVec_inj.1 h

theorem toBits_inj {x y : F32} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 32} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt32 (x : F32) : x.toBits.toNat.toUInt32 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F32) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F32 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F32 := ⟨⟨0⟩⟩
/-- `F32.ofBits 0x…#32`, the hex digits padded to the width. -/
instance : Repr F32 := ⟨fun x prec => Repr.addAppParen ("F32.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F32 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary32) x.toBits)⟩

theorem default_eq : (default : F32) = ofBits 0 := rfl
theorem toString_def (x : F32) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary32) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F32) : FpClass := Bits.cls (f := Format.binary32) x.toBits
def isNaN (x : F32) : Bool := Bits.isNaN (f := Format.binary32) x.toBits
def isSNaN (x : F32) : Bool := Bits.isSNaN (f := Format.binary32) x.toBits
def isQNaN (x : F32) : Bool := Bits.isQNaN (f := Format.binary32) x.toBits
def isInf (x : F32) : Bool := Bits.isInf (f := Format.binary32) x.toBits
def isZero (x : F32) : Bool := Bits.isZero (f := Format.binary32) x.toBits
def isFinite (x : F32) : Bool := Bits.isFinite (f := Format.binary32) x.toBits
def isSubnormal (x : F32) : Bool := Bits.isSubnormal (f := Format.binary32) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F32) : Bool := Bits.cls (f := Format.binary32) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F32) : Bool := Bits.sign (f := Format.binary32) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F32) : Option Rat := Bits.toRat? (f := Format.binary32) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F32) : F32 := ofBits (Spec.neg Format.binary32 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F32) : F32 := ofBits (Spec.abs Format.binary32 x.toBits)

theorem cls_def (x : F32) : x.cls = Bits.cls (f := Format.binary32) x.toBits := rfl
theorem isNaN_def (x : F32) : x.isNaN = Bits.isNaN (f := Format.binary32) x.toBits := rfl
theorem isSNaN_def (x : F32) : x.isSNaN = Bits.isSNaN (f := Format.binary32) x.toBits := rfl
theorem isQNaN_def (x : F32) : x.isQNaN = Bits.isQNaN (f := Format.binary32) x.toBits := rfl
theorem isInf_def (x : F32) : x.isInf = Bits.isInf (f := Format.binary32) x.toBits := rfl
theorem isZero_def (x : F32) : x.isZero = Bits.isZero (f := Format.binary32) x.toBits := rfl
theorem isFinite_def (x : F32) : x.isFinite = Bits.isFinite (f := Format.binary32) x.toBits := rfl
theorem isSubnormal_def (x : F32) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary32) x.toBits := rfl
theorem isNormal_def (x : F32) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F32) : x.sign = Bits.sign (f := Format.binary32) x.toBits := rfl
theorem toRat?_def (x : F32) : x.toRat? = Bits.toRat? (f := Format.binary32) x.toBits := rfl
@[simp] theorem toBits_neg (x : F32) : x.neg.toBits = Spec.neg Format.binary32 x.toBits := rfl
@[simp] theorem toBits_abs (x : F32) : x.abs.toBits = Spec.abs Format.binary32 x.toBits := rfl

end F32

/-! ## `F64`: binary64 -/

/-- A binary64 value, as its bit pattern (`bits`). -/
structure F64 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt64
deriving DecidableEq

namespace F64

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F64) : BitVec 64 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 64) : F64 := ⟨UInt64.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 64) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F64) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt64) : (⟨u⟩ : F64).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 64) : (ofBits b).bits = UInt64.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F64) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F64} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt64.toBitVec_inj.1 h

theorem toBits_inj {x y : F64} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 64} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt64 (x : F64) : x.toBits.toNat.toUInt64 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F64) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F64 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F64 := ⟨⟨0⟩⟩
/-- `F64.ofBits 0x…#64`, the hex digits padded to the width. -/
instance : Repr F64 := ⟨fun x prec => Repr.addAppParen ("F64.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F64 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary64) x.toBits)⟩

theorem default_eq : (default : F64) = ofBits 0 := rfl
theorem toString_def (x : F64) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary64) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F64) : FpClass := Bits.cls (f := Format.binary64) x.toBits
def isNaN (x : F64) : Bool := Bits.isNaN (f := Format.binary64) x.toBits
def isSNaN (x : F64) : Bool := Bits.isSNaN (f := Format.binary64) x.toBits
def isQNaN (x : F64) : Bool := Bits.isQNaN (f := Format.binary64) x.toBits
def isInf (x : F64) : Bool := Bits.isInf (f := Format.binary64) x.toBits
def isZero (x : F64) : Bool := Bits.isZero (f := Format.binary64) x.toBits
def isFinite (x : F64) : Bool := Bits.isFinite (f := Format.binary64) x.toBits
def isSubnormal (x : F64) : Bool := Bits.isSubnormal (f := Format.binary64) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F64) : Bool := Bits.cls (f := Format.binary64) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F64) : Bool := Bits.sign (f := Format.binary64) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F64) : Option Rat := Bits.toRat? (f := Format.binary64) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F64) : F64 := ofBits (Spec.neg Format.binary64 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F64) : F64 := ofBits (Spec.abs Format.binary64 x.toBits)

theorem cls_def (x : F64) : x.cls = Bits.cls (f := Format.binary64) x.toBits := rfl
theorem isNaN_def (x : F64) : x.isNaN = Bits.isNaN (f := Format.binary64) x.toBits := rfl
theorem isSNaN_def (x : F64) : x.isSNaN = Bits.isSNaN (f := Format.binary64) x.toBits := rfl
theorem isQNaN_def (x : F64) : x.isQNaN = Bits.isQNaN (f := Format.binary64) x.toBits := rfl
theorem isInf_def (x : F64) : x.isInf = Bits.isInf (f := Format.binary64) x.toBits := rfl
theorem isZero_def (x : F64) : x.isZero = Bits.isZero (f := Format.binary64) x.toBits := rfl
theorem isFinite_def (x : F64) : x.isFinite = Bits.isFinite (f := Format.binary64) x.toBits := rfl
theorem isSubnormal_def (x : F64) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary64) x.toBits := rfl
theorem isNormal_def (x : F64) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F64) : x.sign = Bits.sign (f := Format.binary64) x.toBits := rfl
theorem toRat?_def (x : F64) : x.toRat? = Bits.toRat? (f := Format.binary64) x.toBits := rfl
@[simp] theorem toBits_neg (x : F64) : x.neg.toBits = Spec.neg Format.binary64 x.toBits := rfl
@[simp] theorem toBits_abs (x : F64) : x.abs.toBits = Spec.abs Format.binary64 x.toBits := rfl

end F64

end IEEEFloat

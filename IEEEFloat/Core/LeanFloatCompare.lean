/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Compare

@[expose] public section

/-!
# Core's `Float` and `Float32`: comparisons, classification, bits, sign operations, minimum and maximum

For each width:

* `float64_lt`, `float64_le`, `float64_beq`: core's `lt`, `le` and `beq` are
  IEEE `compareSignalingLess`, `compareSignalingLessEqual` and
  `compareQuietEqual` (`Spec.lt`, `Spec.le`, `Spec.eq`) under any policy
  without input flushing; `ofBits64_lt` etc. state the same on raw encodings;
* `float64_isNaN`, `float64_isInf`, `float64_isFinite`: core's
  classification is `Bits.isNaN`, `Bits.isInf`, `Bits.isFinite` of the bits;
* `ofBits64_toBits`: `Float.ofBits` then `Float.toBits` is `canon`, and
  `float64_canon_toBits`: the bits of a `Float` are canonical;
* `float64_neg`, `float64_abs`: core's negation and absolute value are
  `Spec.neg` and `Spec.abs` up to NaN canonicalisation, with `isNaN64_neg` and
  `eq64_neg` (and the same for `abs`) on raw encodings;
* `float64_minimum`, `float64_maximum`, `float64_minimumNumber`,
  `float64_maximumNumber`: core's operations are IEEE 754-2019 `minimum`,
  `maximum`, `minimumNumber` and `maximumNumber` (`Spec.minimum` etc.) under
  any compatible policy, up to NaN canonicalisation, again with the
  `isNaN64_…` and `eq64_…` forms on raw encodings.
-/

namespace IEEEFloat
namespace Core

variable {P : Policy}

/-! ## `Float` (`binary64`) -/

/-- Core's `Float.lt` is IEEE `compareSignalingLess` at `binary64` under a policy without input
flushing. -/
theorem float64_lt (h : P.flushInput Format.binary64 = none) (a b : Float) :
    a.lt b = (Spec.lt P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_lt h]; exact lt_eq (f := Format.binary64) _ _

/-- IEEE `compareSignalingLess` at `binary64` on raw encodings is core's `Float.lt` of `Float.ofBits`. -/
theorem ofBits64_lt (h : P.flushInput Format.binary64 = none) (a b : BitVec 64) :
    (Spec.lt P Format.binary64 a b).1 = (Float.ofBits (.ofBitVec a)).lt (Float.ofBits (.ofBitVec b)) := by
  erw [spec_lt h]
  show _ = Float.Model.UnpackedFloat.lt (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]
  exact (lt_eq (f := Format.binary64) a b).symm

/-- Core's `Float.le` is IEEE `compareSignalingLessEqual` at `binary64` under a policy without input
flushing. -/
theorem float64_le (h : P.flushInput Format.binary64 = none) (a b : Float) :
    a.le b = (Spec.le P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_le h]; exact le_eq (f := Format.binary64) _ _

/-- IEEE `compareSignalingLessEqual` at `binary64` on raw encodings is core's `Float.le` of `Float.ofBits`. -/
theorem ofBits64_le (h : P.flushInput Format.binary64 = none) (a b : BitVec 64) :
    (Spec.le P Format.binary64 a b).1 = (Float.ofBits (.ofBitVec a)).le (Float.ofBits (.ofBitVec b)) := by
  erw [spec_le h]
  show _ = Float.Model.UnpackedFloat.le (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]
  exact (le_eq (f := Format.binary64) a b).symm

/-- Core's `Float.beq` is IEEE `compareQuietEqual` at `binary64` under a policy without input
flushing. -/
theorem float64_beq (h : P.flushInput Format.binary64 = none) (a b : Float) :
    a.beq b = (Spec.eq P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_eq h]; exact beq_eq (f := Format.binary64) _ _

/-- IEEE `compareQuietEqual` at `binary64` on raw encodings is core's `Float.beq` of `Float.ofBits`. -/
theorem ofBits64_beq (h : P.flushInput Format.binary64 = none) (a b : BitVec 64) :
    (Spec.eq P Format.binary64 a b).1 = (Float.ofBits (.ofBitVec a)).beq (Float.ofBits (.ofBitVec b)) := by
  erw [spec_eq h]
  show _ = Float.Model.UnpackedFloat.beq (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]
  exact (beq_eq (f := Format.binary64) a b).symm

/-- Core's `Float.isNaN` is `Bits.isNaN` of the bits. -/
theorem float64_isNaN (a : Float) : a.isNaN = Bits.isNaN (f := Format.binary64) a.toBits.toBitVec :=
  isNaN_eq (f := Format.binary64) _

theorem ofBits64_isNaN (a : BitVec 64) : Bits.isNaN (f := Format.binary64) a = (Float.ofBits (.ofBitVec a)).isNaN := by
  show _ = Float.Model.UnpackedFloat.isNaN (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary64) a]
  exact (isNaN_eq (f := Format.binary64) a).symm

/-- Core's `Float.isInf` is `Bits.isInf` of the bits. -/
theorem float64_isInf (a : Float) : a.isInf = Bits.isInf (f := Format.binary64) a.toBits.toBitVec :=
  isInf_eq (f := Format.binary64) _

theorem ofBits64_isInf (a : BitVec 64) : Bits.isInf (f := Format.binary64) a = (Float.ofBits (.ofBitVec a)).isInf := by
  show _ = Float.Model.UnpackedFloat.isInf (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary64) a]
  exact (isInf_eq (f := Format.binary64) a).symm

/-- Core's `Float.isFinite` is `Bits.isFinite` of the bits. -/
theorem float64_isFinite (a : Float) : a.isFinite = Bits.isFinite (f := Format.binary64) a.toBits.toBitVec :=
  isFinite_eq (f := Format.binary64) _

theorem ofBits64_isFinite (a : BitVec 64) : Bits.isFinite (f := Format.binary64) a = (Float.ofBits (.ofBitVec a)).isFinite := by
  show _ = Float.Model.UnpackedFloat.isFinite (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary64) a]
  exact (isFinite_eq (f := Format.binary64) a).symm

/-- The bits of a `Float` are canonical: its NaN, if any, is core's canonical NaN. -/
theorem float64_canon_toBits (a : Float) : canon (f := Format.binary64) a.toBits.toBitVec = a.toBits.toBitVec :=
  canon_of_valid _ a.toModel.valid

/-- The bits of a `Float` are never a signalling NaN. -/
theorem float64_isSNaN (a : Float) : Bits.isSNaN (f := Format.binary64) a.toBits.toBitVec = false := by
  rw [← float64_canon_toBits]; exact isSNaN_canon _

/-- `Float.ofBits` followed by `Float.toBits` canonicalises NaNs and keeps every other encoding. -/
theorem ofBits64_toBits (a : BitVec 64) : (Float.ofBits (.ofBitVec a)).toBits.toBitVec = canon (f := Format.binary64) a :=
  pack_unpack (f := Format.binary64) a

/-- Core's `Float` neg is `Spec.neg` up to NaN canonicalisation. -/
theorem float64_neg (a : Float) : (-a).toBits.toBitVec = canon (Spec.neg Format.binary64 a.toBits.toBitVec) :=
  (neg_eq (f := Format.binary64) _).symm

theorem ofBits64_neg (a : BitVec 64) :
    (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.neg (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.neg (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a]

/-- `Spec.neg` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_neg (a : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.neg Format.binary64 a) = Bits.isNaN (f := Format.binary64) (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_neg]; exact isNaN_of_canon_eq (neg_eq (f := Format.binary64) a)

/-- When core's neg is not a NaN, `Spec.neg` at `binary64` has its bits. -/
theorem eq64_neg (a : BitVec 64) (h : Bits.isNaN (f := Format.binary64) (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    Spec.neg Format.binary64 a = (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_neg] at h ⊢; exact eq_of_canon_eq (neg_eq (f := Format.binary64) a) h

/-- Core's `Float` abs is `Spec.abs` up to NaN canonicalisation. -/
theorem float64_abs (a : Float) : (Float.abs a).toBits.toBitVec = canon (Spec.abs Format.binary64 a.toBits.toBitVec) :=
  (abs_eq (f := Format.binary64) _).symm

theorem ofBits64_abs (a : BitVec 64) :
    (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.abs (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.abs (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a]

/-- `Spec.abs` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_abs (a : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.abs Format.binary64 a) = Bits.isNaN (f := Format.binary64) (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_abs]; exact isNaN_of_canon_eq (abs_eq (f := Format.binary64) a)

/-- When core's abs is not a NaN, `Spec.abs` at `binary64` has its bits. -/
theorem eq64_abs (a : BitVec 64) (h : Bits.isNaN (f := Format.binary64) (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    Spec.abs Format.binary64 a = (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_abs] at h ⊢; exact eq_of_canon_eq (abs_eq (f := Format.binary64) a) h

/-- Core's `Float.minimum` is IEEE `minimum` at `binary64` up to NaN canonicalisation. -/
theorem float64_minimum (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (Float.minimum a b).toBits.toBitVec = canon (Spec.minimum P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (minimum_eq (f := Format.binary64) hP _ _).symm

theorem ofBits64_minimum (a b : BitVec 64) :
    (Float.minimum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.minimum (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.minimum (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- IEEE `minimum` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_minimum (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.minimum P Format.binary64 a b).1 = Bits.isNaN (f := Format.binary64) (Float.minimum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_minimum]; exact isNaN_of_canon_eq (minimum_eq hP a b)

/-- When core's `minimum` is not a NaN, IEEE `minimum` at `binary64` has its bits. -/
theorem eq64_minimum (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.minimum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.minimum P Format.binary64 a b).1 = (Float.minimum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_minimum] at h ⊢; exact eq_of_canon_eq (minimum_eq hP a b) h

/-- Core's `Float.maximum` is IEEE `maximum` at `binary64` up to NaN canonicalisation. -/
theorem float64_maximum (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (Float.maximum a b).toBits.toBitVec = canon (Spec.maximum P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (maximum_eq (f := Format.binary64) hP _ _).symm

theorem ofBits64_maximum (a b : BitVec 64) :
    (Float.maximum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.maximum (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.maximum (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- IEEE `maximum` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_maximum (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.maximum P Format.binary64 a b).1 = Bits.isNaN (f := Format.binary64) (Float.maximum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_maximum]; exact isNaN_of_canon_eq (maximum_eq hP a b)

/-- When core's `maximum` is not a NaN, IEEE `maximum` at `binary64` has its bits. -/
theorem eq64_maximum (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.maximum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.maximum P Format.binary64 a b).1 = (Float.maximum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_maximum] at h ⊢; exact eq_of_canon_eq (maximum_eq hP a b) h

/-- Core's `Float.minimumNumber` is IEEE `minimumNumber` at `binary64` up to NaN canonicalisation. -/
theorem float64_minimumNumber (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (Float.minimumNumber a b).toBits.toBitVec = canon (Spec.minimumNumber P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (minimumNumber_eq (f := Format.binary64) hP _ _).symm

theorem ofBits64_minimumNumber (a b : BitVec 64) :
    (Float.minimumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.minimumNumber (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.minimumNumber (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- IEEE `minimumNumber` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_minimumNumber (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.minimumNumber P Format.binary64 a b).1 = Bits.isNaN (f := Format.binary64) (Float.minimumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_minimumNumber]; exact isNaN_of_canon_eq (minimumNumber_eq hP a b)

/-- When core's `minimumNumber` is not a NaN, IEEE `minimumNumber` at `binary64` has its bits. -/
theorem eq64_minimumNumber (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.minimumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.minimumNumber P Format.binary64 a b).1 = (Float.minimumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_minimumNumber] at h ⊢; exact eq_of_canon_eq (minimumNumber_eq hP a b) h

/-- Core's `Float.maximumNumber` is IEEE `maximumNumber` at `binary64` up to NaN canonicalisation. -/
theorem float64_maximumNumber (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (Float.maximumNumber a b).toBits.toBitVec = canon (Spec.maximumNumber P Format.binary64 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (maximumNumber_eq (f := Format.binary64) hP _ _).symm

theorem ofBits64_maximumNumber (a b : BitVec 64) :
    (Float.maximumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.maximumNumber (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.maximumNumber (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- IEEE `maximumNumber` at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_maximumNumber (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.maximumNumber P Format.binary64 a b).1 = Bits.isNaN (f := Format.binary64) (Float.maximumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_maximumNumber]; exact isNaN_of_canon_eq (maximumNumber_eq hP a b)

/-- When core's `maximumNumber` is not a NaN, IEEE `maximumNumber` at `binary64` has its bits. -/
theorem eq64_maximumNumber (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.maximumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.maximumNumber P Format.binary64 a b).1 = (Float.maximumNumber (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_maximumNumber] at h ⊢; exact eq_of_canon_eq (maximumNumber_eq hP a b) h

/-! ## `Float32` (`binary32`) -/

/-- Core's `Float32.lt` is IEEE `compareSignalingLess` at `binary32` under a policy without input
flushing. -/
theorem float32_lt (h : P.flushInput Format.binary32 = none) (a b : Float32) :
    a.lt b = (Spec.lt P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_lt h]; exact lt_eq (f := Format.binary32) _ _

/-- IEEE `compareSignalingLess` at `binary32` on raw encodings is core's `Float32.lt` of `Float32.ofBits`. -/
theorem ofBits32_lt (h : P.flushInput Format.binary32 = none) (a b : BitVec 32) :
    (Spec.lt P Format.binary32 a b).1 = (Float32.ofBits (.ofBitVec a)).lt (Float32.ofBits (.ofBitVec b)) := by
  erw [spec_lt h]
  show _ = Float.Model.UnpackedFloat.lt (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]
  exact (lt_eq (f := Format.binary32) a b).symm

/-- Core's `Float32.le` is IEEE `compareSignalingLessEqual` at `binary32` under a policy without input
flushing. -/
theorem float32_le (h : P.flushInput Format.binary32 = none) (a b : Float32) :
    a.le b = (Spec.le P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_le h]; exact le_eq (f := Format.binary32) _ _

/-- IEEE `compareSignalingLessEqual` at `binary32` on raw encodings is core's `Float32.le` of `Float32.ofBits`. -/
theorem ofBits32_le (h : P.flushInput Format.binary32 = none) (a b : BitVec 32) :
    (Spec.le P Format.binary32 a b).1 = (Float32.ofBits (.ofBitVec a)).le (Float32.ofBits (.ofBitVec b)) := by
  erw [spec_le h]
  show _ = Float.Model.UnpackedFloat.le (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]
  exact (le_eq (f := Format.binary32) a b).symm

/-- Core's `Float32.beq` is IEEE `compareQuietEqual` at `binary32` under a policy without input
flushing. -/
theorem float32_beq (h : P.flushInput Format.binary32 = none) (a b : Float32) :
    a.beq b = (Spec.eq P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 := by
  erw [spec_eq h]; exact beq_eq (f := Format.binary32) _ _

/-- IEEE `compareQuietEqual` at `binary32` on raw encodings is core's `Float32.beq` of `Float32.ofBits`. -/
theorem ofBits32_beq (h : P.flushInput Format.binary32 = none) (a b : BitVec 32) :
    (Spec.eq P Format.binary32 a b).1 = (Float32.ofBits (.ofBitVec a)).beq (Float32.ofBits (.ofBitVec b)) := by
  erw [spec_eq h]
  show _ = Float.Model.UnpackedFloat.beq (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]
  exact (beq_eq (f := Format.binary32) a b).symm

/-- Core's `Float32.isNaN` is `Bits.isNaN` of the bits. -/
theorem float32_isNaN (a : Float32) : a.isNaN = Bits.isNaN (f := Format.binary32) a.toBits.toBitVec :=
  isNaN_eq (f := Format.binary32) _

theorem ofBits32_isNaN (a : BitVec 32) : Bits.isNaN (f := Format.binary32) a = (Float32.ofBits (.ofBitVec a)).isNaN := by
  show _ = Float.Model.UnpackedFloat.isNaN (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary32) a]
  exact (isNaN_eq (f := Format.binary32) a).symm

/-- Core's `Float32.isInf` is `Bits.isInf` of the bits. -/
theorem float32_isInf (a : Float32) : a.isInf = Bits.isInf (f := Format.binary32) a.toBits.toBitVec :=
  isInf_eq (f := Format.binary32) _

theorem ofBits32_isInf (a : BitVec 32) : Bits.isInf (f := Format.binary32) a = (Float32.ofBits (.ofBitVec a)).isInf := by
  show _ = Float.Model.UnpackedFloat.isInf (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary32) a]
  exact (isInf_eq (f := Format.binary32) a).symm

/-- Core's `Float32.isFinite` is `Bits.isFinite` of the bits. -/
theorem float32_isFinite (a : Float32) : a.isFinite = Bits.isFinite (f := Format.binary32) a.toBits.toBitVec :=
  isFinite_eq (f := Format.binary32) _

theorem ofBits32_isFinite (a : BitVec 32) : Bits.isFinite (f := Format.binary32) a = (Float32.ofBits (.ofBitVec a)).isFinite := by
  show _ = Float.Model.UnpackedFloat.isFinite (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))
  erw [unpack_pack_unpack (f := Format.binary32) a]
  exact (isFinite_eq (f := Format.binary32) a).symm

/-- The bits of a `Float32` are canonical: its NaN, if any, is core's canonical NaN. -/
theorem float32_canon_toBits (a : Float32) : canon (f := Format.binary32) a.toBits.toBitVec = a.toBits.toBitVec :=
  canon_of_valid _ a.toModel.valid

/-- The bits of a `Float32` are never a signalling NaN. -/
theorem float32_isSNaN (a : Float32) : Bits.isSNaN (f := Format.binary32) a.toBits.toBitVec = false := by
  rw [← float32_canon_toBits]; exact isSNaN_canon _

/-- `Float32.ofBits` followed by `Float32.toBits` canonicalises NaNs and keeps every other encoding. -/
theorem ofBits32_toBits (a : BitVec 32) : (Float32.ofBits (.ofBitVec a)).toBits.toBitVec = canon (f := Format.binary32) a :=
  pack_unpack (f := Format.binary32) a

/-- Core's `Float32` neg is `Spec.neg` up to NaN canonicalisation. -/
theorem float32_neg (a : Float32) : (-a).toBits.toBitVec = canon (Spec.neg Format.binary32 a.toBits.toBitVec) :=
  (neg_eq (f := Format.binary32) _).symm

theorem ofBits32_neg (a : BitVec 32) :
    (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.neg (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.neg (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a]

/-- `Spec.neg` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_neg (a : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.neg Format.binary32 a) = Bits.isNaN (f := Format.binary32) (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_neg]; exact isNaN_of_canon_eq (neg_eq (f := Format.binary32) a)

/-- When core's neg is not a NaN, `Spec.neg` at `binary32` has its bits. -/
theorem eq32_neg (a : BitVec 32) (h : Bits.isNaN (f := Format.binary32) (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    Spec.neg Format.binary32 a = (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_neg] at h ⊢; exact eq_of_canon_eq (neg_eq (f := Format.binary32) a) h

/-- Core's `Float32` abs is `Spec.abs` up to NaN canonicalisation. -/
theorem float32_abs (a : Float32) : (Float32.abs a).toBits.toBitVec = canon (Spec.abs Format.binary32 a.toBits.toBitVec) :=
  (abs_eq (f := Format.binary32) _).symm

theorem ofBits32_abs (a : BitVec 32) :
    (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.abs (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.abs (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a]

/-- `Spec.abs` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_abs (a : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.abs Format.binary32 a) = Bits.isNaN (f := Format.binary32) (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_abs]; exact isNaN_of_canon_eq (abs_eq (f := Format.binary32) a)

/-- When core's abs is not a NaN, `Spec.abs` at `binary32` has its bits. -/
theorem eq32_abs (a : BitVec 32) (h : Bits.isNaN (f := Format.binary32) (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    Spec.abs Format.binary32 a = (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_abs] at h ⊢; exact eq_of_canon_eq (abs_eq (f := Format.binary32) a) h

/-- Core's `Float32.minimum` is IEEE `minimum` at `binary32` up to NaN canonicalisation. -/
theorem float32_minimum (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (Float32.minimum a b).toBits.toBitVec = canon (Spec.minimum P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (minimum_eq (f := Format.binary32) hP _ _).symm

theorem ofBits32_minimum (a b : BitVec 32) :
    (Float32.minimum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.minimum (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.minimum (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- IEEE `minimum` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_minimum (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.minimum P Format.binary32 a b).1 = Bits.isNaN (f := Format.binary32) (Float32.minimum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_minimum]; exact isNaN_of_canon_eq (minimum_eq hP a b)

/-- When core's `minimum` is not a NaN, IEEE `minimum` at `binary32` has its bits. -/
theorem eq32_minimum (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.minimum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.minimum P Format.binary32 a b).1 = (Float32.minimum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_minimum] at h ⊢; exact eq_of_canon_eq (minimum_eq hP a b) h

/-- Core's `Float32.maximum` is IEEE `maximum` at `binary32` up to NaN canonicalisation. -/
theorem float32_maximum (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (Float32.maximum a b).toBits.toBitVec = canon (Spec.maximum P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (maximum_eq (f := Format.binary32) hP _ _).symm

theorem ofBits32_maximum (a b : BitVec 32) :
    (Float32.maximum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.maximum (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.maximum (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- IEEE `maximum` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_maximum (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.maximum P Format.binary32 a b).1 = Bits.isNaN (f := Format.binary32) (Float32.maximum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_maximum]; exact isNaN_of_canon_eq (maximum_eq hP a b)

/-- When core's `maximum` is not a NaN, IEEE `maximum` at `binary32` has its bits. -/
theorem eq32_maximum (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.maximum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.maximum P Format.binary32 a b).1 = (Float32.maximum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_maximum] at h ⊢; exact eq_of_canon_eq (maximum_eq hP a b) h

/-- Core's `Float32.minimumNumber` is IEEE `minimumNumber` at `binary32` up to NaN canonicalisation. -/
theorem float32_minimumNumber (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (Float32.minimumNumber a b).toBits.toBitVec = canon (Spec.minimumNumber P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (minimumNumber_eq (f := Format.binary32) hP _ _).symm

theorem ofBits32_minimumNumber (a b : BitVec 32) :
    (Float32.minimumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.minimumNumber (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.minimumNumber (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- IEEE `minimumNumber` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_minimumNumber (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.minimumNumber P Format.binary32 a b).1 = Bits.isNaN (f := Format.binary32) (Float32.minimumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_minimumNumber]; exact isNaN_of_canon_eq (minimumNumber_eq hP a b)

/-- When core's `minimumNumber` is not a NaN, IEEE `minimumNumber` at `binary32` has its bits. -/
theorem eq32_minimumNumber (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.minimumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.minimumNumber P Format.binary32 a b).1 = (Float32.minimumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_minimumNumber] at h ⊢; exact eq_of_canon_eq (minimumNumber_eq hP a b) h

/-- Core's `Float32.maximumNumber` is IEEE `maximumNumber` at `binary32` up to NaN canonicalisation. -/
theorem float32_maximumNumber (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (Float32.maximumNumber a b).toBits.toBitVec = canon (Spec.maximumNumber P Format.binary32 a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (maximumNumber_eq (f := Format.binary32) hP _ _).symm

theorem ofBits32_maximumNumber (a b : BitVec 32) :
    (Float32.maximumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.maximumNumber (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.maximumNumber (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- IEEE `maximumNumber` at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_maximumNumber (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.maximumNumber P Format.binary32 a b).1 = Bits.isNaN (f := Format.binary32) (Float32.maximumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_maximumNumber]; exact isNaN_of_canon_eq (maximumNumber_eq hP a b)

/-- When core's `maximumNumber` is not a NaN, IEEE `maximumNumber` at `binary32` has its bits. -/
theorem eq32_maximumNumber (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.maximumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.maximumNumber P Format.binary32 a b).1 = (Float32.maximumNumber (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_maximumNumber] at h ⊢; exact eq_of_canon_eq (maximumNumber_eq hP a b) h

end Core
end IEEEFloat

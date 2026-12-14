/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Ops

@[expose] public section

/-!
# Core's `Float` and `Float32` against the generic operations

For a policy compatible with core's model at `binary64` (resp. `binary32`),
each model-defined arithmetic operation of `Float` (resp. `Float32`) is the
generic operation in round to nearest even, up to NaN canonicalisation, in
three forms:

* `float64_add`: `(a + b).toBits = canon (Spec.add P binary64 .nearestEven a.toBits b.toBits).1`;
* `isNaN64_add`: on raw encodings, the generic result is a NaN exactly when
  core's result on `Float.ofBits` of the encodings is;
* `eq64_add`: when core's result is not a NaN, the generic result has its
  bits.

The last two are the form a `@[csimp]` lemma consumes: the generic operation
equals core's operation outside the NaN case, which stays in integer code.
-/

namespace IEEEFloat
namespace Core



variable {P : Policy}

/-! ## `Float` (`binary64`) -/

/-- Core's `Float` add is the generic add at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_add (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (a + b).toBits.toBitVec = canon (Spec.add P Format.binary64 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (add_eq hP _ _).symm

theorem ofBits64_add (a b : BitVec 64) :
    ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.add Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.add Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- The generic add at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_add (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.add P Format.binary64 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_add]; exact isNaN_of_canon_eq (add_eq hP a b)

/-- When core's add is not a NaN, the generic add at `binary64` has its bits. -/
theorem eq64_add (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.add P Format.binary64 .nearestEven a b).1 = ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_add] at h ⊢; exact eq_of_canon_eq (add_eq hP a b) h

/-- Core's `Float` sub is the generic sub at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_sub (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (a - b).toBits.toBitVec = canon (Spec.sub P Format.binary64 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (sub_eq hP _ _).symm

theorem ofBits64_sub (a b : BitVec 64) :
    ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.sub Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.sub Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- The generic sub at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_sub (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.sub P Format.binary64 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_sub]; exact isNaN_of_canon_eq (sub_eq hP a b)

/-- When core's sub is not a NaN, the generic sub at `binary64` has its bits. -/
theorem eq64_sub (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.sub P Format.binary64 .nearestEven a b).1 = ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_sub] at h ⊢; exact eq_of_canon_eq (sub_eq hP a b) h

/-- Core's `Float` mul is the generic mul at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_mul (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (a * b).toBits.toBitVec = canon (Spec.mul P Format.binary64 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (mul_eq hP _ _).symm

theorem ofBits64_mul (a b : BitVec 64) :
    ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.mul Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.mul Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- The generic mul at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_mul (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.mul P Format.binary64 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_mul]; exact isNaN_of_canon_eq (mul_eq hP a b)

/-- When core's mul is not a NaN, the generic mul at `binary64` has its bits. -/
theorem eq64_mul (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.mul P Format.binary64 .nearestEven a b).1 = ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_mul] at h ⊢; exact eq_of_canon_eq (mul_eq hP a b) h

/-- Core's `Float` div is the generic div at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_div (hP : P.CoreCompatible Format.binary64) (a b : Float) :
    (a / b).toBits.toBitVec = canon (Spec.div P Format.binary64 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (div_eq hP _ _).symm

theorem ofBits64_div (a b : BitVec 64) :
    ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.div Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.div Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b]

/-- The generic div at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_div (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.div P Format.binary64 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_div]; exact isNaN_of_canon_eq (div_eq hP a b)

/-- When core's div is not a NaN, the generic div at `binary64` has its bits. -/
theorem eq64_div (hP : P.CoreCompatible Format.binary64) (a b : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.div P Format.binary64 .nearestEven a b).1 = ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits64_div] at h ⊢; exact eq_of_canon_eq (div_eq hP a b) h

/-- Core's `Float` sqrt is the generic sqrt at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_sqrt (hP : P.CoreCompatible Format.binary64) (a : Float) :
    (Float.sqrt a).toBits.toBitVec = canon (Spec.sqrt P Format.binary64 .nearestEven a.toBits.toBitVec).1 :=
  (sqrt_eq hP _).symm

theorem ofBits64_sqrt (a : BitVec 64) :
    (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.sqrt Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.sqrt Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a]

/-- The generic sqrt at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_sqrt (hP : P.CoreCompatible Format.binary64) (a : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.sqrt P Format.binary64 .nearestEven a).1 =
      Bits.isNaN (f := Format.binary64) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_sqrt]; exact isNaN_of_canon_eq (sqrt_eq hP a)

/-- When core's sqrt is not a NaN, the generic sqrt at `binary64` has its bits. -/
theorem eq64_sqrt (hP : P.CoreCompatible Format.binary64) (a : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    (Spec.sqrt P Format.binary64 .nearestEven a).1 = (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits64_sqrt] at h ⊢; exact eq_of_canon_eq (sqrt_eq hP a) h

/-- Core's `Float` fma is the generic fma at `binary64` in round to nearest even, up to NaN
canonicalisation. -/
theorem float64_fma (hP : P.CoreCompatible Format.binary64) (a b c : Float) :
    (Float.fma a b c).toBits.toBitVec = canon (Spec.fma P Format.binary64 .nearestEven a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec).1 :=
  (fma_eq hP _ _ _).symm

theorem ofBits64_fma (a b c : BitVec 64) :
    (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.fma Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore c)) := by
  show Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.fma Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore b))) (Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore c)))) = _
  erw [unpack_pack_unpack (f := Format.binary64) a, unpack_pack_unpack (f := Format.binary64) b, unpack_pack_unpack (f := Format.binary64) c]

/-- The generic fma at `binary64` is a NaN exactly when core's is. -/
theorem isNaN64_fma (hP : P.CoreCompatible Format.binary64) (a b c : BitVec 64) :
    Bits.isNaN (f := Format.binary64) (Spec.fma P Format.binary64 .nearestEven a b c).1 =
      Bits.isNaN (f := Format.binary64) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec := by
  rw [ofBits64_fma]; exact isNaN_of_canon_eq (fma_eq hP a b c)

/-- When core's fma is not a NaN, the generic fma at `binary64` has its bits. -/
theorem eq64_fma (hP : P.CoreCompatible Format.binary64) (a b c : BitVec 64)
    (h : Bits.isNaN (f := Format.binary64) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    (Spec.fma P Format.binary64 .nearestEven a b c).1 = (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec := by
  rw [ofBits64_fma] at h ⊢; exact eq_of_canon_eq (fma_eq hP a b c) h

/-! ## `Float32` (`binary32`) -/

/-- Core's `Float32` add is the generic add at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_add (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (a + b).toBits.toBitVec = canon (Spec.add P Format.binary32 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (add_eq hP _ _).symm

theorem ofBits32_add (a b : BitVec 32) :
    ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.add Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.add Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- The generic add at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_add (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.add P Format.binary32 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_add]; exact isNaN_of_canon_eq (add_eq hP a b)

/-- When core's add is not a NaN, the generic add at `binary32` has its bits. -/
theorem eq32_add (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.add P Format.binary32 .nearestEven a b).1 = ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_add] at h ⊢; exact eq_of_canon_eq (add_eq hP a b) h

/-- Core's `Float32` sub is the generic sub at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_sub (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (a - b).toBits.toBitVec = canon (Spec.sub P Format.binary32 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (sub_eq hP _ _).symm

theorem ofBits32_sub (a b : BitVec 32) :
    ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.sub Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.sub Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- The generic sub at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_sub (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.sub P Format.binary32 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_sub]; exact isNaN_of_canon_eq (sub_eq hP a b)

/-- When core's sub is not a NaN, the generic sub at `binary32` has its bits. -/
theorem eq32_sub (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.sub P Format.binary32 .nearestEven a b).1 = ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_sub] at h ⊢; exact eq_of_canon_eq (sub_eq hP a b) h

/-- Core's `Float32` mul is the generic mul at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_mul (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (a * b).toBits.toBitVec = canon (Spec.mul P Format.binary32 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (mul_eq hP _ _).symm

theorem ofBits32_mul (a b : BitVec 32) :
    ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.mul Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.mul Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- The generic mul at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_mul (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.mul P Format.binary32 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_mul]; exact isNaN_of_canon_eq (mul_eq hP a b)

/-- When core's mul is not a NaN, the generic mul at `binary32` has its bits. -/
theorem eq32_mul (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.mul P Format.binary32 .nearestEven a b).1 = ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_mul] at h ⊢; exact eq_of_canon_eq (mul_eq hP a b) h

/-- Core's `Float32` div is the generic div at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_div (hP : P.CoreCompatible Format.binary32) (a b : Float32) :
    (a / b).toBits.toBitVec = canon (Spec.div P Format.binary32 .nearestEven a.toBits.toBitVec b.toBits.toBitVec).1 :=
  (div_eq hP _ _).symm

theorem ofBits32_div (a b : BitVec 32) :
    ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.div Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.div Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b]

/-- The generic div at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_div (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.div P Format.binary32 .nearestEven a b).1 =
      Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_div]; exact isNaN_of_canon_eq (div_eq hP a b)

/-- When core's div is not a NaN, the generic div at `binary32` has its bits. -/
theorem eq32_div (hP : P.CoreCompatible Format.binary32) (a b : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    (Spec.div P Format.binary32 .nearestEven a b).1 = ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  rw [ofBits32_div] at h ⊢; exact eq_of_canon_eq (div_eq hP a b) h

/-- Core's `Float32` sqrt is the generic sqrt at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_sqrt (hP : P.CoreCompatible Format.binary32) (a : Float32) :
    (Float32.sqrt a).toBits.toBitVec = canon (Spec.sqrt P Format.binary32 .nearestEven a.toBits.toBitVec).1 :=
  (sqrt_eq hP _).symm

theorem ofBits32_sqrt (a : BitVec 32) :
    (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.sqrt Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.sqrt Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a]

/-- The generic sqrt at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_sqrt (hP : P.CoreCompatible Format.binary32) (a : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.sqrt P Format.binary32 .nearestEven a).1 =
      Bits.isNaN (f := Format.binary32) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_sqrt]; exact isNaN_of_canon_eq (sqrt_eq hP a)

/-- When core's sqrt is not a NaN, the generic sqrt at `binary32` has its bits. -/
theorem eq32_sqrt (hP : P.CoreCompatible Format.binary32) (a : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    (Spec.sqrt P Format.binary32 .nearestEven a).1 = (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := by
  rw [ofBits32_sqrt] at h ⊢; exact eq_of_canon_eq (sqrt_eq hP a) h

/-- Core's `Float32` fma is the generic fma at `binary32` in round to nearest even, up to NaN
canonicalisation. -/
theorem float32_fma (hP : P.CoreCompatible Format.binary32) (a b c : Float32) :
    (Float32.fma a b c).toBits.toBitVec = canon (Spec.fma P Format.binary32 .nearestEven a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec).1 :=
  (fma_eq hP _ _ _).symm

theorem ofBits32_fma (a b c : BitVec 32) :
    (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec =
      Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.fma Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore c)) := by
  show Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.fma Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore b))) (Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore c)))) = _
  erw [unpack_pack_unpack (f := Format.binary32) a, unpack_pack_unpack (f := Format.binary32) b, unpack_pack_unpack (f := Format.binary32) c]

/-- The generic fma at `binary32` is a NaN exactly when core's is. -/
theorem isNaN32_fma (hP : P.CoreCompatible Format.binary32) (a b c : BitVec 32) :
    Bits.isNaN (f := Format.binary32) (Spec.fma P Format.binary32 .nearestEven a b c).1 =
      Bits.isNaN (f := Format.binary32) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec := by
  rw [ofBits32_fma]; exact isNaN_of_canon_eq (fma_eq hP a b c)

/-- When core's fma is not a NaN, the generic fma at `binary32` has its bits. -/
theorem eq32_fma (hP : P.CoreCompatible Format.binary32) (a b c : BitVec 32)
    (h : Bits.isNaN (f := Format.binary32) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    (Spec.fma P Format.binary32 .nearestEven a b c).1 = (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec := by
  rw [ofBits32_fma] at h ⊢; exact eq_of_canon_eq (fma_eq hP a b c) h

end Core
end IEEEFloat

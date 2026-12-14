/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloatInt

@[expose] public section

/-!
# Core's `Float` and `Float32`: `USize` and `ISize` conversions

The width of `USize` and `ISize` is the platform's, `System.Platform.numBits`
(32 or 64), so these are stated at that width:

* `float64_toUSize`: core's saturating `Float.toUSize` is
  `Spec.toInt P binary64 .towardZero false System.Platform.numBits` under a
  saturating policy without input flushing;
* `model64_toISize`: the same for the model of `Float.toISize`, signed
  (`IEEEFloat.Core.LeanFloatSInt` states it for `Float.toISize`, which core
  does not expose to modules);
* `ofUSize_toFloat`, `model64_ofISize`: the conversions from `USize` and
  `ISize` are `Spec.ofInt` of `toNat` and `toInt` in round to nearest even.

And the same for `Float32`.
-/

namespace IEEEFloat
namespace Core

open Float.Model

variable {P : Policy}

theorem numBits_pos : 0 < System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp_all

theorem isize_ofIntClamp (x : Int) :
    (ISize.ofIntClamp x).toBitVec = BitVec.ofInt System.Platform.numBits
      (max (-(2 ^ (System.Platform.numBits - 1))) (min (2 ^ (System.Platform.numBits - 1) - 1) x)) := by
  unfold ISize.ofIntClamp
  have e1 := ISize.toInt_minValue
  have e2 := ISize.toInt_maxValue
  have hp : (0 : Int) < 2 ^ (System.Platform.numBits - 1) := Int.pow_pos (by decide)
  split
  · rename_i h1
    split
    · rename_i h2
      rw [e1] at h1; rw [e2] at h2
      rw [show max (-(2 ^ (System.Platform.numBits - 1))) (min (2 ^ (System.Platform.numBits - 1) - 1) x) = x by
        lia]
      rfl
    · rename_i h2
      rw [e2] at h2
      rw [show max (-(2 ^ (System.Platform.numBits - 1))) (min (2 ^ (System.Platform.numBits - 1) - 1) x) =
        ISize.maxValue.toInt by rw [e2]; lia, ← ISize.toBitVec_ofInt, ISize.ofInt_toInt]
  · rename_i h1
    rw [e1] at h1
    rw [show max (-(2 ^ (System.Platform.numBits - 1))) (min (2 ^ (System.Platform.numBits - 1) - 1) x) =
      ISize.minValue.toInt by rw [e1]; lia, ← ISize.toBitVec_ofInt, ISize.ofInt_toInt]

theorem isize_min : ISize.minValue.toInt = (bif true then -(2 ^ (System.Platform.numBits - 1) : Int) else 0) := by
  rw [ISize.toInt_minValue]; rfl

theorem isize_max : ISize.maxValue.toInt =
    (bif true then 2 ^ (System.Platform.numBits - 1) - 1 else 2 ^ System.Platform.numBits - 1 : Int) := by
  rw [ISize.toInt_maxValue]; rfl

theorem usize_max : (USize.size : Int) - 1 =
    (bif false then 2 ^ (System.Platform.numBits - 1) - 1 else 2 ^ System.Platform.numBits - 1 : Int) := by
  rw [USize.size_eq_two_pow]; simp

/-! ## `Float` (`binary64`) -/

/-- Core's saturating `Float.toUSize` is the generic conversion toward zero at the platform width
under a saturating policy without input flushing. -/
theorem float64_toUSize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toUSize.toBitVec = (Spec.toInt P Format.binary64 .towardZero false System.Platform.numBits a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false numBits_pos a.toBits.toBitVec]
  show BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (USize.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, usize_max]
  rfl

theorem ofBits64_toUSize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero false System.Platform.numBits a).1 = (Float.ofBits (.ofBitVec a)).toUSize.toBitVec := by
  erw [toInt_sat hP hs false numBits_pos a]
  show _ = BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt 0 (USize.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [ofNatClamp_intToNat, usize_max]
  rfl

/-- When the truncation of `a` is in the range of `USize`, core's `Float.toUSize` is it. -/
theorem float64_toUSize_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 0 (2 ^ System.Platform.numBits - 1) a.toBits.toBitVec = some t) :
    a.toUSize = USize.ofNat t.toNat := by
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (USize.size : Int) - 1) h
  apply USize.toBitVec_inj.1
  show BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (USize.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ System.Platform.numBits - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float.toISize` (on the model) is the generic signed conversion toward zero
at the platform width under a saturating policy without input flushing. -/
theorem model64_toISize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toModel.toISize.toBitVec = (Spec.toInt P Format.binary64 .towardZero true System.Platform.numBits a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true numBits_pos a.toBits.toBitVec]
  show (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec = _
  rw [isize_ofIntClamp, isize_min, isize_max]
  rfl

theorem modelOfBits64_toISize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true System.Platform.numBits a).1 = (Float.ofBits (.ofBitVec a)).toModel.toISize.toBitVec := by
  erw [toInt_sat hP hs true numBits_pos a]
  show _ = (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [isize_ofIntClamp, isize_min, isize_max]
  rfl

/-- When the truncation of `a` is in the range of `ISize`, core's `Float.toISize` (on the model) is it. -/
theorem model64_toISize_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ (System.Platform.numBits - 1))) (2 ^ (System.Platform.numBits - 1) - 1)
      a.toBits.toBitVec = some t) :
    a.toModel.toISize = ISize.ofInt t := by
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := ISize.minValue.toInt) (hi' := ISize.maxValue.toInt) h
  apply ISize.toBitVec_inj.1
  show (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec = _
  rw [e, isize_ofIntClamp, ISize.toBitVec_ofInt]
  congr 1
  lia

/-- Core's `USize.toFloat` is the generic `Spec.ofInt` of `toNat` in round to nearest even under a
policy without output flushing. -/
theorem ofUSize_toFloat (hP : P.flushOutput Format.binary64 = none) (n : USize) :
    (n.toFloat).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `ISize.toFloat` (on the model) is the generic `Spec.ofInt` of `toInt` in round to nearest
even under a policy without output flushing. -/
theorem model64_ofISize (hP : P.flushOutput Format.binary64 = none) (n : ISize) :
    (Float.Model.ofISize n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-! ## `Float32` (`binary32`) -/

/-- Core's saturating `Float32.toUSize` is the generic conversion toward zero at the platform width
under a saturating policy without input flushing. -/
theorem float32_toUSize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toUSize.toBitVec = (Spec.toInt P Format.binary32 .towardZero false System.Platform.numBits a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false numBits_pos a.toBits.toBitVec]
  show BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (USize.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, usize_max]
  rfl

theorem ofBits32_toUSize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero false System.Platform.numBits a).1 = (Float32.ofBits (.ofBitVec a)).toUSize.toBitVec := by
  erw [toInt_sat hP hs false numBits_pos a]
  show _ = BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt 0 (USize.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [ofNatClamp_intToNat, usize_max]
  rfl

/-- When the truncation of `a` is in the range of `USize`, core's `Float32.toUSize` is it. -/
theorem float32_toUSize_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 0 (2 ^ System.Platform.numBits - 1) a.toBits.toBitVec = some t) :
    a.toUSize = USize.ofNat t.toNat := by
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (USize.size : Int) - 1) h
  apply USize.toBitVec_inj.1
  show BitVec.ofNatClamp System.Platform.numBits ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (USize.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ System.Platform.numBits - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float32.toISize` (on the model) is the generic signed conversion toward zero
at the platform width under a saturating policy without input flushing. -/
theorem model32_toISize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toModel.toISize.toBitVec = (Spec.toInt P Format.binary32 .towardZero true System.Platform.numBits a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true numBits_pos a.toBits.toBitVec]
  show (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec = _
  rw [isize_ofIntClamp, isize_min, isize_max]
  rfl

theorem modelOfBits32_toISize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true System.Platform.numBits a).1 = (Float32.ofBits (.ofBitVec a)).toModel.toISize.toBitVec := by
  erw [toInt_sat hP hs true numBits_pos a]
  show _ = (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [isize_ofIntClamp, isize_min, isize_max]
  rfl

/-- When the truncation of `a` is in the range of `ISize`, core's `Float32.toISize` (on the model) is it. -/
theorem model32_toISize_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ (System.Platform.numBits - 1))) (2 ^ (System.Platform.numBits - 1) - 1)
      a.toBits.toBitVec = some t) :
    a.toModel.toISize = ISize.ofInt t := by
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := ISize.minValue.toInt) (hi' := ISize.maxValue.toInt) h
  apply ISize.toBitVec_inj.1
  show (ISize.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt ISize.minValue.toInt ISize.maxValue.toInt)).toBitVec = _
  rw [e, isize_ofIntClamp, ISize.toBitVec_ofInt]
  congr 1
  lia

/-- Core's `USize.toFloat32` is the generic `Spec.ofInt` of `toNat` in round to nearest even under a
policy without output flushing. -/
theorem ofUSize_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : USize) :
    (n.toFloat32).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `ISize.toFloat32` (on the model) is the generic `Spec.ofInt` of `toInt` in round to nearest
even under a policy without output flushing. -/
theorem model32_ofISize (hP : P.flushOutput Format.binary32 = none) (n : ISize) :
    (Float32.Model.ofISize n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

end Core
end IEEEFloat

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.ToInt

@[expose] public section

/-!
# Core's `Float` and `Float32`: conversions to and from integers

For each width and each of `Int8`, `Int16`, `Int32`, `Int64` and `UInt8`, …,
`UInt64`:

* `float64_toInt32`: core's saturating `Float.toInt32` is the generic
  conversion toward zero `Spec.toInt P binary64 .towardZero true 32` under any
  policy without input flushing whose out-of-range rule saturates
  (`Policy.SaturatingInt`; A64 `fcvtzs`/`fcvtzu` are of this kind), and
  `ofBits64_toInt32` states it on raw encodings;
* `float64_toInt32_of_some`: when the truncation is in range
  (`Spec.toInt? … = some t`), core's result is `t`, whatever the policy;
* `ofInt32_toFloat`: `Int32.toFloat` is the generic `Spec.ofInt` in round to
  nearest even under any policy without output flushing (never a NaN, so no
  canonicalisation).

`USize` and `ISize` are left out: their width is the platform's.
-/

namespace IEEEFloat
namespace Core

open Float.Model

variable {P : Policy}

theorem int8_ofIntClamp (x : Int) :
    (Int8.ofIntClamp x).toBitVec = BitVec.ofInt 8 (max (-(2 ^ 7)) (min (2 ^ 7 - 1) x)) := by
  unfold Int8.ofIntClamp
  have e1 : Int8.minValue.toInt = -(2 ^ 7) := by decide
  have e2 : Int8.maxValue.toInt = 2 ^ 7 - 1 := by decide
  split
  · rename_i h1
    split
    · rename_i h2
      rw [e1] at h1; rw [e2] at h2
      rw [show max (-(2 ^ 7)) (min (2 ^ 7 - 1) x) = x by lia]
      rfl
    · rename_i h2
      rw [e2] at h2
      rw [show max (-(2 ^ 7)) (min (2 ^ 7 - 1) x) = 2 ^ 7 - 1 by lia]
      decide
  · rename_i h1
    rw [e1] at h1
    rw [show max (-(2 ^ 7)) (min (2 ^ 7 - 1) x) = -(2 ^ 7) by lia]
    decide

theorem int16_ofIntClamp (x : Int) :
    (Int16.ofIntClamp x).toBitVec = BitVec.ofInt 16 (max (-(2 ^ 15)) (min (2 ^ 15 - 1) x)) := by
  unfold Int16.ofIntClamp
  have e1 : Int16.minValue.toInt = -(2 ^ 15) := by decide
  have e2 : Int16.maxValue.toInt = 2 ^ 15 - 1 := by decide
  split
  · rename_i h1
    split
    · rename_i h2
      rw [e1] at h1; rw [e2] at h2
      rw [show max (-(2 ^ 15)) (min (2 ^ 15 - 1) x) = x by lia]
      rfl
    · rename_i h2
      rw [e2] at h2
      rw [show max (-(2 ^ 15)) (min (2 ^ 15 - 1) x) = 2 ^ 15 - 1 by lia]
      decide
  · rename_i h1
    rw [e1] at h1
    rw [show max (-(2 ^ 15)) (min (2 ^ 15 - 1) x) = -(2 ^ 15) by lia]
    decide

theorem int32_ofIntClamp (x : Int) :
    (Int32.ofIntClamp x).toBitVec = BitVec.ofInt 32 (max (-(2 ^ 31)) (min (2 ^ 31 - 1) x)) := by
  unfold Int32.ofIntClamp
  have e1 : Int32.minValue.toInt = -(2 ^ 31) := by decide
  have e2 : Int32.maxValue.toInt = 2 ^ 31 - 1 := by decide
  split
  · rename_i h1
    split
    · rename_i h2
      rw [e1] at h1; rw [e2] at h2
      rw [show max (-(2 ^ 31)) (min (2 ^ 31 - 1) x) = x by lia]
      rfl
    · rename_i h2
      rw [e2] at h2
      rw [show max (-(2 ^ 31)) (min (2 ^ 31 - 1) x) = 2 ^ 31 - 1 by lia]
      decide
  · rename_i h1
    rw [e1] at h1
    rw [show max (-(2 ^ 31)) (min (2 ^ 31 - 1) x) = -(2 ^ 31) by lia]
    decide

theorem int64_ofIntClamp (x : Int) :
    (Int64.ofIntClamp x).toBitVec = BitVec.ofInt 64 (max (-(2 ^ 63)) (min (2 ^ 63 - 1) x)) := by
  unfold Int64.ofIntClamp
  have e1 : Int64.minValue.toInt = -(2 ^ 63) := by decide
  have e2 : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  split
  · rename_i h1
    split
    · rename_i h2
      rw [e1] at h1; rw [e2] at h2
      rw [show max (-(2 ^ 63)) (min (2 ^ 63 - 1) x) = x by lia]
      rfl
    · rename_i h2
      rw [e2] at h2
      rw [show max (-(2 ^ 63)) (min (2 ^ 63 - 1) x) = 2 ^ 63 - 1 by lia]
      decide
  · rename_i h1
    rw [e1] at h1
    rw [show max (-(2 ^ 63)) (min (2 ^ 63 - 1) x) = -(2 ^ 63) by lia]
    decide

/-! ## `Float` (`binary64`) -/

/-- Core's saturating `Float.toInt8` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model64_toInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toModel.toInt8.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 8 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 8) (by decide) a.toBits.toBitVec]
  show (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec = _
  rw [int8_ofIntClamp, show Int8.minValue.toInt = (bif true then -(2 ^ (8 - 1) : Int) else 0) by decide,
    show Int8.maxValue.toInt = (bif true then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

theorem modelOfBits64_toInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 8 a).1 = (Float.ofBits (.ofBitVec a)).toModel.toInt8.toBitVec := by
  erw [toInt_sat hP hs true (w := 8) (by decide) a]
  show _ = (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [int8_ofIntClamp, show Int8.minValue.toInt = (bif true then -(2 ^ (8 - 1) : Int) else 0) by decide,
    show Int8.maxValue.toInt = (bif true then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int8`, core's `Float.toInt8` is it. -/
theorem model64_toInt8_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 7)) (2 ^ 7 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt8 = Int8.ofInt t := by
  apply Int8.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int8.minValue.toInt) (hi' := Int8.maxValue.toInt) h
  show (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec = _
  rw [e, int8_ofIntClamp, show max (-(2 ^ 7)) (min (2 ^ 7 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float.toUInt8` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float64_toUInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toUInt8.toBitVec = (Spec.toInt P Format.binary64 .towardZero false 8 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 8) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt8.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt8.size : Int) - 1 = (bif false then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

theorem ofBits64_toUInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero false 8 a).1 = (Float.ofBits (.ofBitVec a)).toUInt8.toBitVec := by
  erw [toInt_sat hP hs false (w := 8) (by decide) a]
  show _ = BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt 0 (UInt8.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [ofNatClamp_intToNat, show (UInt8.size : Int) - 1 = (bif false then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt8`, core's `Float.toUInt8` is it. -/
theorem float64_toUInt8_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (0) (2 ^ 8 - 1) a.toBits.toBitVec = some t) : a.toUInt8 = UInt8.ofNat t.toNat := by
  apply UInt8.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt8.size : Int) - 1) h
  show BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt8.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 8 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float.toInt16` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model64_toInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toModel.toInt16.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 16 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 16) (by decide) a.toBits.toBitVec]
  show (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec = _
  rw [int16_ofIntClamp, show Int16.minValue.toInt = (bif true then -(2 ^ (16 - 1) : Int) else 0) by decide,
    show Int16.maxValue.toInt = (bif true then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

theorem modelOfBits64_toInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 16 a).1 = (Float.ofBits (.ofBitVec a)).toModel.toInt16.toBitVec := by
  erw [toInt_sat hP hs true (w := 16) (by decide) a]
  show _ = (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [int16_ofIntClamp, show Int16.minValue.toInt = (bif true then -(2 ^ (16 - 1) : Int) else 0) by decide,
    show Int16.maxValue.toInt = (bif true then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int16`, core's `Float.toInt16` is it. -/
theorem model64_toInt16_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 15)) (2 ^ 15 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt16 = Int16.ofInt t := by
  apply Int16.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int16.minValue.toInt) (hi' := Int16.maxValue.toInt) h
  show (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec = _
  rw [e, int16_ofIntClamp, show max (-(2 ^ 15)) (min (2 ^ 15 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float.toUInt16` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float64_toUInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toUInt16.toBitVec = (Spec.toInt P Format.binary64 .towardZero false 16 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 16) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt16.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt16.size : Int) - 1 = (bif false then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

theorem ofBits64_toUInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero false 16 a).1 = (Float.ofBits (.ofBitVec a)).toUInt16.toBitVec := by
  erw [toInt_sat hP hs false (w := 16) (by decide) a]
  show _ = BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt 0 (UInt16.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [ofNatClamp_intToNat, show (UInt16.size : Int) - 1 = (bif false then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt16`, core's `Float.toUInt16` is it. -/
theorem float64_toUInt16_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (0) (2 ^ 16 - 1) a.toBits.toBitVec = some t) : a.toUInt16 = UInt16.ofNat t.toNat := by
  apply UInt16.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt16.size : Int) - 1) h
  show BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt16.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 16 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float.toInt32` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model64_toInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toModel.toInt32.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 32 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 32) (by decide) a.toBits.toBitVec]
  show (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec = _
  rw [int32_ofIntClamp, show Int32.minValue.toInt = (bif true then -(2 ^ (32 - 1) : Int) else 0) by decide,
    show Int32.maxValue.toInt = (bif true then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

theorem modelOfBits64_toInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 32 a).1 = (Float.ofBits (.ofBitVec a)).toModel.toInt32.toBitVec := by
  erw [toInt_sat hP hs true (w := 32) (by decide) a]
  show _ = (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [int32_ofIntClamp, show Int32.minValue.toInt = (bif true then -(2 ^ (32 - 1) : Int) else 0) by decide,
    show Int32.maxValue.toInt = (bif true then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int32`, core's `Float.toInt32` is it. -/
theorem model64_toInt32_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt32 = Int32.ofInt t := by
  apply Int32.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int32.minValue.toInt) (hi' := Int32.maxValue.toInt) h
  show (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec = _
  rw [e, int32_ofIntClamp, show max (-(2 ^ 31)) (min (2 ^ 31 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float.toUInt32` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float64_toUInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toUInt32.toBitVec = (Spec.toInt P Format.binary64 .towardZero false 32 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 32) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt32.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt32.size : Int) - 1 = (bif false then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

theorem ofBits64_toUInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero false 32 a).1 = (Float.ofBits (.ofBitVec a)).toUInt32.toBitVec := by
  erw [toInt_sat hP hs false (w := 32) (by decide) a]
  show _ = BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt 0 (UInt32.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [ofNatClamp_intToNat, show (UInt32.size : Int) - 1 = (bif false then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt32`, core's `Float.toUInt32` is it. -/
theorem float64_toUInt32_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (0) (2 ^ 32 - 1) a.toBits.toBitVec = some t) : a.toUInt32 = UInt32.ofNat t.toNat := by
  apply UInt32.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt32.size : Int) - 1) h
  show BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt32.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 32 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float.toInt64` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model64_toInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toModel.toInt64.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 64 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 64) (by decide) a.toBits.toBitVec]
  show (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec = _
  rw [int64_ofIntClamp, show Int64.minValue.toInt = (bif true then -(2 ^ (64 - 1) : Int) else 0) by decide,
    show Int64.maxValue.toInt = (bif true then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

theorem modelOfBits64_toInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 64 a).1 = (Float.ofBits (.ofBitVec a)).toModel.toInt64.toBitVec := by
  erw [toInt_sat hP hs true (w := 64) (by decide) a]
  show _ = (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [int64_ofIntClamp, show Int64.minValue.toInt = (bif true then -(2 ^ (64 - 1) : Int) else 0) by decide,
    show Int64.maxValue.toInt = (bif true then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int64`, core's `Float.toInt64` is it. -/
theorem model64_toInt64_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt64 = Int64.ofInt t := by
  apply Int64.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int64.minValue.toInt) (hi' := Int64.maxValue.toInt) h
  show (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec = _
  rw [e, int64_ofIntClamp, show max (-(2 ^ 63)) (min (2 ^ 63 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float.toUInt64` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float64_toUInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toUInt64.toBitVec = (Spec.toInt P Format.binary64 .towardZero false 64 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 64) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt64.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt64.size : Int) - 1 = (bif false then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

theorem ofBits64_toUInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero false 64 a).1 = (Float.ofBits (.ofBitVec a)).toUInt64.toBitVec := by
  erw [toInt_sat hP hs false (w := 64) (by decide) a]
  show _ = BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore (Float.Model.UnpackedFloat.pack Format.binary64.toCore (Float.Model.UnpackedFloat.unpack Format.binary64.toCore a))).toInt 0 (UInt64.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary64) a]
  rw [ofNatClamp_intToNat, show (UInt64.size : Int) - 1 = (bif false then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt64`, core's `Float.toUInt64` is it. -/
theorem float64_toUInt64_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (0) (2 ^ 64 - 1) a.toBits.toBitVec = some t) : a.toUInt64 = UInt64.ofNat t.toNat := by
  apply UInt64.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt64.size : Int) - 1) h
  show BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary64.toCore a.toBits.toBitVec).toInt 0 (UInt64.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 64 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's `Int8.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem model64_ofInt8 (hP : P.flushOutput Format.binary64 = none) (n : Int8) :
    (Float.Model.ofInt8 n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt8.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt8_toFloat (hP : P.flushOutput Format.binary64 = none) (n : UInt8) :
    (n.toFloat).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int16.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem model64_ofInt16 (hP : P.flushOutput Format.binary64 = none) (n : Int16) :
    (Float.Model.ofInt16 n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt16.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt16_toFloat (hP : P.flushOutput Format.binary64 = none) (n : UInt16) :
    (n.toFloat).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int32.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem model64_ofInt32 (hP : P.flushOutput Format.binary64 = none) (n : Int32) :
    (Float.Model.ofInt32 n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt32.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt32_toFloat (hP : P.flushOutput Format.binary64 = none) (n : UInt32) :
    (n.toFloat).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int64.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem model64_ofInt64 (hP : P.flushOutput Format.binary64 = none) (n : Int64) :
    (Float.Model.ofInt64 n).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt64.toFloat` is the generic `Spec.ofInt` at `binary64` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt64_toFloat (hP : P.flushOutput Format.binary64 = none) (n : UInt64) :
    (n.toFloat).toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-! ## `Float32` (`binary32`) -/

/-- Core's saturating `Float32.toInt8` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model32_toInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toModel.toInt8.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 8 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 8) (by decide) a.toBits.toBitVec]
  show (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec = _
  rw [int8_ofIntClamp, show Int8.minValue.toInt = (bif true then -(2 ^ (8 - 1) : Int) else 0) by decide,
    show Int8.maxValue.toInt = (bif true then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

theorem modelOfBits32_toInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 8 a).1 = (Float32.ofBits (.ofBitVec a)).toModel.toInt8.toBitVec := by
  erw [toInt_sat hP hs true (w := 8) (by decide) a]
  show _ = (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [int8_ofIntClamp, show Int8.minValue.toInt = (bif true then -(2 ^ (8 - 1) : Int) else 0) by decide,
    show Int8.maxValue.toInt = (bif true then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int8`, core's `Float32.toInt8` is it. -/
theorem model32_toInt8_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 7)) (2 ^ 7 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt8 = Int8.ofInt t := by
  apply Int8.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int8.minValue.toInt) (hi' := Int8.maxValue.toInt) h
  show (Int8.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int8.minValue.toInt Int8.maxValue.toInt)).toBitVec = _
  rw [e, int8_ofIntClamp, show max (-(2 ^ 7)) (min (2 ^ 7 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float32.toUInt8` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float32_toUInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toUInt8.toBitVec = (Spec.toInt P Format.binary32 .towardZero false 8 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 8) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt8.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt8.size : Int) - 1 = (bif false then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

theorem ofBits32_toUInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero false 8 a).1 = (Float32.ofBits (.ofBitVec a)).toUInt8.toBitVec := by
  erw [toInt_sat hP hs false (w := 8) (by decide) a]
  show _ = BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt 0 (UInt8.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [ofNatClamp_intToNat, show (UInt8.size : Int) - 1 = (bif false then 2 ^ (8 - 1) - 1 else 2 ^ 8 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt8`, core's `Float32.toUInt8` is it. -/
theorem float32_toUInt8_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (0) (2 ^ 8 - 1) a.toBits.toBitVec = some t) : a.toUInt8 = UInt8.ofNat t.toNat := by
  apply UInt8.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt8.size : Int) - 1) h
  show BitVec.ofNatClamp 8 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt8.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 8 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float32.toInt16` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model32_toInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toModel.toInt16.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 16 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 16) (by decide) a.toBits.toBitVec]
  show (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec = _
  rw [int16_ofIntClamp, show Int16.minValue.toInt = (bif true then -(2 ^ (16 - 1) : Int) else 0) by decide,
    show Int16.maxValue.toInt = (bif true then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

theorem modelOfBits32_toInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 16 a).1 = (Float32.ofBits (.ofBitVec a)).toModel.toInt16.toBitVec := by
  erw [toInt_sat hP hs true (w := 16) (by decide) a]
  show _ = (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [int16_ofIntClamp, show Int16.minValue.toInt = (bif true then -(2 ^ (16 - 1) : Int) else 0) by decide,
    show Int16.maxValue.toInt = (bif true then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int16`, core's `Float32.toInt16` is it. -/
theorem model32_toInt16_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 15)) (2 ^ 15 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt16 = Int16.ofInt t := by
  apply Int16.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int16.minValue.toInt) (hi' := Int16.maxValue.toInt) h
  show (Int16.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int16.minValue.toInt Int16.maxValue.toInt)).toBitVec = _
  rw [e, int16_ofIntClamp, show max (-(2 ^ 15)) (min (2 ^ 15 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float32.toUInt16` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float32_toUInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toUInt16.toBitVec = (Spec.toInt P Format.binary32 .towardZero false 16 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 16) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt16.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt16.size : Int) - 1 = (bif false then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

theorem ofBits32_toUInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero false 16 a).1 = (Float32.ofBits (.ofBitVec a)).toUInt16.toBitVec := by
  erw [toInt_sat hP hs false (w := 16) (by decide) a]
  show _ = BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt 0 (UInt16.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [ofNatClamp_intToNat, show (UInt16.size : Int) - 1 = (bif false then 2 ^ (16 - 1) - 1 else 2 ^ 16 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt16`, core's `Float32.toUInt16` is it. -/
theorem float32_toUInt16_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (0) (2 ^ 16 - 1) a.toBits.toBitVec = some t) : a.toUInt16 = UInt16.ofNat t.toNat := by
  apply UInt16.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt16.size : Int) - 1) h
  show BitVec.ofNatClamp 16 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt16.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 16 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float32.toInt32` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model32_toInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toModel.toInt32.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 32 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 32) (by decide) a.toBits.toBitVec]
  show (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec = _
  rw [int32_ofIntClamp, show Int32.minValue.toInt = (bif true then -(2 ^ (32 - 1) : Int) else 0) by decide,
    show Int32.maxValue.toInt = (bif true then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

theorem modelOfBits32_toInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 32 a).1 = (Float32.ofBits (.ofBitVec a)).toModel.toInt32.toBitVec := by
  erw [toInt_sat hP hs true (w := 32) (by decide) a]
  show _ = (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [int32_ofIntClamp, show Int32.minValue.toInt = (bif true then -(2 ^ (32 - 1) : Int) else 0) by decide,
    show Int32.maxValue.toInt = (bif true then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int32`, core's `Float32.toInt32` is it. -/
theorem model32_toInt32_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt32 = Int32.ofInt t := by
  apply Int32.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int32.minValue.toInt) (hi' := Int32.maxValue.toInt) h
  show (Int32.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int32.minValue.toInt Int32.maxValue.toInt)).toBitVec = _
  rw [e, int32_ofIntClamp, show max (-(2 ^ 31)) (min (2 ^ 31 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float32.toUInt32` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float32_toUInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toUInt32.toBitVec = (Spec.toInt P Format.binary32 .towardZero false 32 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 32) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt32.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt32.size : Int) - 1 = (bif false then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

theorem ofBits32_toUInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero false 32 a).1 = (Float32.ofBits (.ofBitVec a)).toUInt32.toBitVec := by
  erw [toInt_sat hP hs false (w := 32) (by decide) a]
  show _ = BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt 0 (UInt32.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [ofNatClamp_intToNat, show (UInt32.size : Int) - 1 = (bif false then 2 ^ (32 - 1) - 1 else 2 ^ 32 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt32`, core's `Float32.toUInt32` is it. -/
theorem float32_toUInt32_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (0) (2 ^ 32 - 1) a.toBits.toBitVec = some t) : a.toUInt32 = UInt32.ofNat t.toNat := by
  apply UInt32.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt32.size : Int) - 1) h
  show BitVec.ofNatClamp 32 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt32.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 32 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's saturating `Float32.toInt64` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem model32_toInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toModel.toInt64.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 64 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs true (w := 64) (by decide) a.toBits.toBitVec]
  show (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec = _
  rw [int64_ofIntClamp, show Int64.minValue.toInt = (bif true then -(2 ^ (64 - 1) : Int) else 0) by decide,
    show Int64.maxValue.toInt = (bif true then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

theorem modelOfBits32_toInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 64 a).1 = (Float32.ofBits (.ofBitVec a)).toModel.toInt64.toBitVec := by
  erw [toInt_sat hP hs true (w := 64) (by decide) a]
  show _ = (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [int64_ofIntClamp, show Int64.minValue.toInt = (bif true then -(2 ^ (64 - 1) : Int) else 0) by decide,
    show Int64.maxValue.toInt = (bif true then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `Int64`, core's `Float32.toInt64` is it. -/
theorem model32_toInt64_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec = some t) : a.toModel.toInt64 = Int64.ofInt t := by
  apply Int64.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := Int64.minValue.toInt) (hi' := Int64.maxValue.toInt) h
  show (Int64.ofIntClamp ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt Int64.minValue.toInt Int64.maxValue.toInt)).toBitVec = _
  rw [e, int64_ofIntClamp, show max (-(2 ^ 63)) (min (2 ^ 63 - 1) t) = t by lia]
  rfl

/-- Core's saturating `Float32.toUInt64` is the generic conversion toward zero under a saturating
policy without input flushing. -/
theorem float32_toUInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toUInt64.toBitVec = (Spec.toInt P Format.binary32 .towardZero false 64 a.toBits.toBitVec).1 := by
  erw [toInt_sat hP hs false (w := 64) (by decide) a.toBits.toBitVec]
  show BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt64.size - 1)).toNat = _
  rw [ofNatClamp_intToNat, show (UInt64.size : Int) - 1 = (bif false then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

theorem ofBits32_toUInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero false 64 a).1 = (Float32.ofBits (.ofBitVec a)).toUInt64.toBitVec := by
  erw [toInt_sat hP hs false (w := 64) (by decide) a]
  show _ = BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore (Float.Model.UnpackedFloat.pack Format.binary32.toCore (Float.Model.UnpackedFloat.unpack Format.binary32.toCore a))).toInt 0 (UInt64.size - 1)).toNat
  erw [unpack_pack_unpack (f := Format.binary32) a]
  rw [ofNatClamp_intToNat, show (UInt64.size : Int) - 1 = (bif false then 2 ^ (64 - 1) - 1 else 2 ^ 64 - 1 : Int) by decide]
  rfl

/-- When the truncation of `a` is in the range of `UInt64`, core's `Float32.toUInt64` is it. -/
theorem float32_toUInt64_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (0) (2 ^ 64 - 1) a.toBits.toBitVec = some t) : a.toUInt64 = UInt64.ofNat t.toNat := by
  apply UInt64.toBitVec_inj.1
  obtain ⟨e, h1, h2⟩ := toInt_of_some (lo' := 0) (hi' := (UInt64.size : Int) - 1) h
  show BitVec.ofNatClamp 64 ((Float.Model.UnpackedFloat.unpack Format.binary32.toCore a.toBits.toBitVec).toInt 0 (UInt64.size - 1)).toNat = _
  rw [e, ofNatClamp_intToNat, show max 0 (min (2 ^ 64 - 1) t) = ((t.toNat : Nat) : Int) by lia,
    BitVec.ofInt_natCast]
  rfl

/-- Core's `Int8.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem model32_ofInt8 (hP : P.flushOutput Format.binary32 = none) (n : Int8) :
    (Float32.Model.ofInt8 n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt8.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt8_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : UInt8) :
    (n.toFloat32).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int16.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem model32_ofInt16 (hP : P.flushOutput Format.binary32 = none) (n : Int16) :
    (Float32.Model.ofInt16 n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt16.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt16_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : UInt16) :
    (n.toFloat32).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int32.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem model32_ofInt32 (hP : P.flushOutput Format.binary32 = none) (n : Int32) :
    (Float32.Model.ofInt32 n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt32.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt32_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : UInt32) :
    (n.toFloat32).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `Int64.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem model32_ofInt64 (hP : P.flushOutput Format.binary32 = none) (n : Int64) :
    (Float32.Model.ofInt64 n).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 := by
  rw [ofInt_eq hP]; rfl

/-- Core's `UInt64.toFloat32` is the generic `Spec.ofInt` at `binary32` in round to nearest even under a
policy without output flushing. -/
theorem ofUInt64_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : UInt64) :
    (n.toFloat32).toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toNat).1 := by
  rw [ofInt_eq hP]; rfl

end Core
end IEEEFloat

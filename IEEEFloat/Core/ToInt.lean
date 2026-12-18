/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Compare

@[expose] public section

/-!
# Core's float to integer conversions

Core converts an unpacked float to an integer by truncation (`roundToInt`),
with a NaN sent to `0` and the infinities to given values (`toInt`); its
`toUIntN` and `toIntN` then clamp to the range of the type.  Here
`toInt_unpack` shows that on a decoded encoding this is `Spec.truncate`, and
`toInt_sat` that the clamped result is the generic `Spec.toInt` toward zero
under any policy without input flushing whose out-of-range rule saturates
(`Policy.SaturatingInt`): a NaN gives 0, any other out-of-range input the
bound on the side of its sign.
-/

namespace IEEEFloat

/-- A policy whose float-to-integer conversions saturate: a NaN gives 0 and any other input whose
truncation is out of range the bound on the side of its sign. -/
def Policy.SaturatingInt (P : Policy) (f : Format) : Prop :=
  ∀ (signed : Bool) (w : Nat) (a : Bits f), (P.intInvalid signed w a).1 =
    if a.isNaN then 0
    else if a.sign then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
    else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w)

namespace Core

open Float.Model UnpackedFloat

variable {f : Format} [hf : f.IsWF]

/-- Core's `roundToInt` truncates toward zero. -/
theorem roundToInt_eq (s : Bool) (m : Nat) (e : Int) :
    UnpackedFloat.roundToInt (sgn s) m e =
      (let t : Nat := if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
       if s then -(t : Int) else t) := by
  unfold UnpackedFloat.roundToInt decreaseExponent shiftToExponent
  simp only
  have h := (describes_shiftRight Nat.one_pos (describes_exact (m <<< (e - 0).toNat))
    ((0 - (e - ((e - 0).toNat : Int))).toNat)).1
  rw [h, Nat.one_mul, Nat.shiftLeft_eq]
  by_cases he : 0 ≤ e
  · rw [show (0 - (e - ((e - 0).toNat : Int))).toNat = 0 by lia, show (e - 0).toNat = e.toNat by lia]
    cases s <;> simp [sgn, Sign.apply, he]
  · rw [show (0 - (e - ((e - 0).toNat : Int))).toNat = (-e).toNat by lia, show (e - 0).toNat = 0 by lia]
    cases s <;> simp [sgn, Sign.apply, he]

/-- Core's conversion of a decoded encoding to an integer: truncation of a finite value, the given
values for the infinities, `0` for a NaN. -/
theorem toInt_unpack (lo hi : Int) (a : Bits f) :
    (UnpackedFloat.unpack f.toCore a).toInt lo hi =
      match decode a with
      | .finite .. => Spec.truncate f (decode a)
      | .inf s => if s then lo else hi
      | .nan .. => 0 := by
  rw [unpack_eq]
  generalize decode a = v
  cases v with
  | nan s m => rfl
  | inf s => cases s <;> rfl
  | finite s be m =>
    simp only
    rw [← Ref.truncate_eq_spec]
    unfold Ref.truncate
    by_cases h : (Value.finite s be m : Value f).sig = 0
    · simp only [ofValue, h, ↓reduceDIte, Nat.zero_mul, Nat.zero_div, ite_self, Int.natCast_zero,
        Int.neg_zero]
      rfl
    · rw [ofValue_finite h]
      show UnpackedFloat.roundToInt _ _ _ = _
      rw [roundToInt_eq]
      rfl

omit hf in
theorem allOnes_eq_ofInt (w : Nat) : BitVec.allOnes w = BitVec.ofInt w (2 ^ w - 1) := by
  have h : ((2 ^ w - 1 : Nat) : Int) = 2 ^ w - 1 := by
    have := Nat.one_le_two_pow (n := w); push_cast [Int.natCast_sub this]; rfl
  rw [← h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := w); lia)]

omit hf in
theorem ofNat_eq_ofInt (w n : Nat) : BitVec.ofNat w (2 ^ n - 1) = BitVec.ofInt w (2 ^ n - 1) := by
  have h : ((2 ^ n - 1 : Nat) : Int) = 2 ^ n - 1 := by
    have := Nat.one_le_two_pow (n := n); push_cast [Int.natCast_sub this]; rfl
  rw [← h, BitVec.ofInt_natCast]

variable {P : Policy}

/-- Core's clamped conversion is the generic conversion toward zero under a saturating policy
without input flushing, for every `w`-bit integer type, signed or not. -/
theorem toInt_sat (hP : P.flushInput f = none) (hs : P.SaturatingInt f) (signed : Bool) {w : Nat}
    (hw : 0 < w) (a : Bits f) :
    (Spec.toInt P f .towardZero signed w a).1 =
      BitVec.ofInt w (max (bif signed then -(2 ^ (w - 1) : Int) else 0)
        (min (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1)
          ((UnpackedFloat.unpack f.toCore a).toInt (bif signed then -(2 ^ (w - 1) : Int) else 0)
            (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1)))) := by
  have hp1 : (1 : Int) ≤ 2 ^ (w - 1) := by
    have : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
    lia
  have hp2 : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; lia
  unfold Spec.toInt Policy.unpack1
  rw [hP]
  simp only
  rw [Spec.toIntRound?_towardZero, toInt_unpack]
  unfold Spec.toInt?
  have hsg := Ref.decode_sign a
  have hn : a.isNaN = (decode a).isNaN := rfl
  have ht := Ref.truncate_eq_spec f (decode a)
  generalize decode a = v at *
  cases v with
  | nan s m =>
    simp only
    rw [hs, hn]
    cases signed <;> simp [Value.isNaN] <;> lia
  | inf s =>
    simp only
    rw [hs, hn, ← hsg]
    cases signed <;> cases s <;>
      simp only [Value.isNaN, Value.sign, Bool.false_eq_true, ite_false, ite_true, Bool.cond_true,
        Bool.cond_false, allOnes_eq_ofInt, ofNat_eq_ofInt] <;>
      first | rfl | (congr 1; lia)
  | finite s be m =>
    simp only
    rw [← ht]
    have hsign : (s = false → 0 ≤ Ref.truncate f (Value.finite s be m)) ∧
        (s = true → Ref.truncate f (Value.finite s be m) ≤ 0) := by
      unfold Ref.truncate; cases s <;> simp [Value.sign]
    generalize Ref.truncate f (Value.finite s be m) = T at *
    by_cases hin : (bif signed then -(2 ^ (w - 1) : Int) else 0) ≤ T ∧
        T ≤ (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1)
    · rw [ite_eq_left hin]
      simp only
      congr 1; cases signed <;> simp only [Bool.cond_true, Bool.cond_false] at hin ⊢ <;> lia
    · rw [ite_eq_right hin]
      have hout := hin
      simp only
      rw [hs, hn, ← hsg]
      cases signed <;> cases s <;>
        simp only [Value.isNaN, Value.sign, Bool.false_eq_true, ite_false, ite_true, Bool.cond_true,
          Bool.cond_false, allOnes_eq_ofInt, ofNat_eq_ofInt] at hout hsign ⊢ <;>
        first | rfl | (congr 1; lia)

omit hf in
/-- Core's unsigned clamp of a nonnegative part. -/
theorem ofNatClamp_intToNat (w : Nat) (x : Int) :
    BitVec.ofNatClamp w x.toNat = BitVec.ofInt w (max 0 (min (2 ^ w - 1) x)) := by
  have hp := Nat.one_le_two_pow (n := w)
  have e : ((2 ^ w : Nat) : Int) = 2 ^ w := by push_cast; rfl
  by_cases h : x.toNat < 2 ^ w
  · rw [BitVec.ofNatClamp_eq_ofNat h,
      show max 0 (min (2 ^ w - 1) x) = ((x.toNat : Nat) : Int) by lia, BitVec.ofInt_natCast]
  · rw [BitVec.ofNatClamp_eq_ofNat_of_le (by lia),
      show max 0 (min (2 ^ w - 1) x) = ((2 ^ w - 1 : Nat) : Int) by lia, BitVec.ofInt_natCast]

/-- In range, core's conversion is the truncation. -/
theorem toInt_of_some {lo hi lo' hi' t : Int} {a : Bits f} (h : Spec.toInt? f lo hi a = some t) :
    (UnpackedFloat.unpack f.toCore a).toInt lo' hi' = t ∧ lo ≤ t ∧ t ≤ hi := by
  rw [toInt_unpack]
  unfold Spec.toInt? at h
  generalize decode a = v at *
  cases v with
  | nan => simp at h
  | inf => simp at h
  | finite s be m =>
    simp only at h ⊢
    by_cases hin : lo ≤ Spec.truncate f (Value.finite s be m) ∧ Spec.truncate f (Value.finite s be m) ≤ hi
    · rw [ite_eq_left hin] at h; cases h; exact ⟨rfl, hin⟩
    · rw [ite_eq_right hin] at h; cases h

omit hf in
/-- In range, the generic conversion toward zero under any policy without input flushing is the
truncation. -/
theorem spec_toInt_of_some (hP : P.flushInput f = none) (signed : Bool) (w : Nat) {t : Int} {a : Bits f}
    (h : Spec.toInt? f (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a = some t) :
    (Spec.toInt P f .towardZero signed w a).1 = BitVec.ofInt w t := by
  unfold Spec.toInt Policy.unpack1
  rw [hP]
  simp only
  rw [Spec.toIntRound?_towardZero, h]

/-- Core's conversion of an integer is the generic `Spec.ofInt` in round to nearest even under a
policy without output flushing. -/
theorem ofInt_eq (hP : P.flushOutput f = none) (n : Int) :
    (Spec.ofInt P f .nearestEven n).1 = pack f.toCore (UnpackedFloat.ofInt f.toCore n) := by
  unfold Spec.ofInt UnpackedFloat.ofInt
  rw [policy_finite_fst hP, show (Sign.positive) = sgn false from rfl, pack_normalize]
  congr 1
  simp

end Core
end IEEEFloat

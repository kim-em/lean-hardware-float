/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Special
public import IEEEFloat.Ref.BasicCorrect

open IEEEFloat

@[expose] public section

/-!
# Fast truncating conversion to integers (`cvtt*2si`)

`cvttU` truncates `sig · 2^qexp` with shifts on small naturals (the
reference computes `2^k` for the whole exponent range), checks the range
`[-2^(w-1), 2^(w-1))` by shifts, and is proved equal to the specification
`Spec.toInt x86Policy f .towardZero true w` (`cvttU_eq_spec`), through an
integer truncation that tests exactness on the significand (`cvttRef`).
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

/-- The result for a truncated magnitude `t`: in range or the integer indefinite. -/
@[inline] def cvttFin (w : Nat) (neg : Bool) (t : Nat) (exact : Bool) : BitVec w × Flags :=
  if (if neg then (t - 1) >>> (w - 1) == 0 else t >>> (w - 1) == 0) then
    (if neg then -BitVec.ofNat w t else BitVec.ofNat w t, { precision := !exact })
  else (intIndefinite w, { invalid := true })

def cvttU (C : Consts) (w : Nat) (ua : UInt64) : BitVec w × Flags :=
  let be := bexpU C ua
  if be == C.maxBE then (intIndefinite w, { invalid := true }) else
  let s := (sigU C be (fracU C ua)).toNat
  let q := qexpU C be
  if 0 ≤ q then
    if w ≤ q.toNat then (intIndefinite w, { invalid := true })
    else cvttFin w (signU C ua) (s <<< q.toNat) true
  else
    let k := (-q).toNat
    let t := s >>> k
    cvttFin w (signU C ua) t (t <<< k == s)

section
variable {f : Format}

theorem cvttFin_eq (w : Nat) (_hw : 1 ≤ w) (neg : Bool) (t : Nat) (exact : Bool) :
    cvttFin w neg t exact =
      if -(2 ^ (w - 1) : Int) ≤ (if neg then -(t : Int) else t) ∧
          (if neg then -(t : Int) else t) ≤ 2 ^ (w - 1) - 1 then
        (BitVec.ofInt w (if neg then -(t : Int) else t), { precision := !exact })
      else (intIndefinite w, { invalid := true }) := by
  unfold cvttFin
  have hp : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hpi : (0 : Int) < 2 ^ (w - 1) := by exact_mod_cast hp
  have hc : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp
  cases neg
  · simp only [Bool.false_eq_true, ite_false, BitVec.ofInt_natCast]
    have : (t >>> (w - 1) == 0) = true ↔ -(2 ^ (w - 1) : Int) ≤ t ∧ (t : Int) ≤ 2 ^ (w - 1) - 1 := by
      rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt hp]
      constructor
      · intro h; constructor <;> lia
      · intro h; lia
    simp only [this]
  · simp only [ite_true, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    have : ((t - 1) >>> (w - 1) == 0) = true ↔
        -(2 ^ (w - 1) : Int) ≤ -(t : Int) ∧ -(t : Int) ≤ 2 ^ (w - 1) - 1 := by
      rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt hp]
      constructor
      · intro h; constructor <;> lia
      · intro h; lia
    simp only [this]

/-- Truncation to a `w`-bit integer in exact integer arithmetic, testing
exactness on the significand. -/
def cvttRef (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let v := decode a
  match IEEEFloat.Ref.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (intIndefinite w, { invalid := true })
  | some t =>
    let exact := 0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0
    (BitVec.ofInt w t, { precision := !exact })

theorem cvttRef_eq_spec (w : Nat) (a : Bits f) :
    cvttRef w a = Spec.toInt x86Policy f .towardZero true w a := by
  simp only [SSE.toInt_eq_toInt?]; unfold cvttRef
  rw [IEEEFloat.Ref.toInt?_eq_spec]
  cases h : Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => rfl
  | some t =>
    simp only
    have ht : t = Spec.truncate f (decode a) := by
      unfold Spec.toInt? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    congr
    have := IEEEFloat.Ref.truncate_exact_iff f (decode a)
    cases hb : (0 ≤ (decode a).qexp || (decode a).sig % 2 ^ (-(decode a).qexp).toNat = 0) <;>
      rw [hb] at this <;> simp_all

theorem cvttU_eq_ref (hf : Good f) (w : Nat) (hw : 1 ≤ w) (a : Bits f) :
    cvttU (Consts.of f) w a.toNat.toUInt64 = cvttRef w a := by
  unfold cvttU cvttRef Ref.toInt?
  dsimp only
  rw [beq_toNat, bexpU_toNat hf, maxBE_toNat hf]
  by_cases hm : a.bexp = f.maxBExp
  · have : (a.bexp == 2 ^ f.e - 1) = true := by unfold Format.maxBExp at hm; simp [hm]
    simp only [this, ite_true]
    simp only [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]; simp only [hm, ite_true]
    by_cases h0 : a.frac = 0 <;> simp [h0]
  have : (a.bexp == 2 ^ f.e - 1) = false := by unfold Format.maxBExp at hm; simp [hm]
  simp only [this, Bool.false_eq_true, ite_false]
  have hd := decode_finite hm
  simp only [hd]
  rw [sigU_toNat hf a a.sign, qexpU_eq hf a a.sign, signU_eq hf]
  unfold Ref.truncate
  simp only [Value.sign]
  -- the significand is at least `2` when `qexp ≥ 0`
  have hS : 0 ≤ (Value.finite a.sign a.bexp a.frac : Value f).qexp →
      2 ≤ (Value.finite a.sign a.bexp a.frac : Value f).sig := by
    intro h
    simp only [Value.qexp] at h
    have hb : a.bexp ≠ 0 := by
      intro h0; rw [h0] at h; have := hf.e2; have := hf.p3
      unfold Format.bias Format.fracBits at h; simp at h
      have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by lia)
      lia
    simp only [Value.sig, hb, ite_false]
    have : 2 ^ 1 ≤ 2 ^ f.fracBits := Nat.pow_le_pow_right (by decide) (by have := hf.p3; unfold Format.fracBits; lia)
    lia
  generalize (Value.finite a.sign a.bexp a.frac : Value f).sig = S at *
  generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = Q at *
  generalize a.sign = neg
  by_cases hq : 0 ≤ Q
  · have hS2 := hS hq
    simp only [hq, decide_true, Bool.true_or, ite_true, Bool.not_true]
    by_cases hw' : w ≤ Q.toNat
    · simp only [hw', ite_true]
      have : 2 ^ w ≤ S * 2 ^ Q.toNat := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) hw'
        have := Nat.mul_le_mul_right (2 ^ Q.toNat) (show 1 ≤ S by lia)
        lia
      have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
        rw [← Nat.pow_succ']; congr 1; lia
      have : ¬ (-(2 ^ (w - 1) : Int) ≤ (if neg then -((S * 2 ^ Q.toNat : Nat) : Int) else ((S * 2 ^ Q.toNat : Nat) : Int)) ∧
          (if neg then -((S * 2 ^ Q.toNat : Nat) : Int) else ((S * 2 ^ Q.toNat : Nat) : Int)) ≤ 2 ^ (w - 1) - 1) := by
        have hp := Nat.two_pow_pos (w - 1)
        have hc : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp
        cases neg <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> lia
      simp only [this, ite_false]
    · simp only [hw', ite_false]
      rw [cvttFin_eq w hw, Nat.shiftLeft_eq]
      cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> split <;> simp_all
  · simp only [hq, decide_false, Bool.false_or, ite_false]
    rw [cvttFin_eq w hw, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have : (S / 2 ^ (-Q).toNat * 2 ^ (-Q).toNat == S) = decide (S % 2 ^ (-Q).toNat = 0) := by
      have := Nat.mod_add_div S (2 ^ (-Q).toNat)
      rw [Nat.mul_comm] at this
      by_cases h : S % 2 ^ (-Q).toNat = 0
      · simp only [h, decide_true, beq_iff_eq]; lia
      · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; lia
    rw [this]
    cases neg <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> split <;> simp_all

theorem cvttU_eq_spec (hf : Good f) (w : Nat) (hw : 1 ≤ w) (a : Bits f) :
    cvttU (Consts.of f) w a.toNat.toUInt64 = Spec.toInt x86Policy f .towardZero true w a := by
  rw [cvttU_eq_ref hf w hw, cvttRef_eq_spec]

end

end Fast
end X86Float

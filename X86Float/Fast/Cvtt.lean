/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Special

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
-- END GENERATED ALIASES

/-!
# Fast truncating conversion to integers (`cvtt*2si`)

`cvttU` truncates `sig · 2^qexp` with shifts on small naturals (the
reference computes `2^k` for the whole exponent range), checks the range
`[-2^(w-1), 2^(w-1))` by shifts, and is proved equal to `Ref.cvtt`.
-/

namespace X86Float
namespace Fast

/-- The result for a truncated magnitude `t`: in range or the integer indefinite. -/
@[inline] def cvttFin (w : Nat) (neg : Bool) (t : Nat) (exact : Bool) : BitVec w × Flags :=
  if (if neg then (t - 1) >>> (w - 1) == 0 else t >>> (w - 1) == 0) then
    (if neg then -BitVec.ofNat w t else BitVec.ofNat w t, { precision := !exact })
  else (Spec.intIndefinite w, { invalid := true })

def cvttU (C : Consts) (w : Nat) (ua : UInt64) : BitVec w × Flags :=
  let be := bexpU C ua
  if be == C.maxBE then (Spec.intIndefinite w, { invalid := true }) else
  let s := (sigU C be (fracU C ua)).toNat
  let q := qexpU C be
  if 0 ≤ q then
    if w ≤ q.toNat then (Spec.intIndefinite w, { invalid := true })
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
      else (Spec.intIndefinite w, { invalid := true }) := by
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

theorem cvttU_eq (hf : Good f) (w : Nat) (hw : 1 ≤ w) (a : Bits f) :
    cvttU (Consts.of f) w a.toNat.toUInt64 = Ref.cvtt f w a := by
  unfold cvttU Ref.cvtt Ref.toInt?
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

end

end Fast
end X86Float

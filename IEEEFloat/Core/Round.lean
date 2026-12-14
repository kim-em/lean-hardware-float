/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Unpack

@[expose] public section

/-!
# Lean core's rounding is round-to-nearest-even

Core rounds a finite `(sign, mantissa, exponent)` with an `Accuracy` datum
(`roundWithAccuracy`): it shifts the mantissa right to the target exponent,
collecting a round bit and a sticky bit, rounds to nearest even, and shifts
once more if the rounding carried.  `pack` then overflows a too-large
exponent to infinity.

`Core.pack_roundWithAccuracy` proves that, for the exact value
`(-1)^neg · n/d · 2^k` (`n, d > 0`) given to core as the mantissa
`⌊n/d⌋` at exponent `k` with the accuracy of the fraction `(n mod d)/d`,
the packed result is this library's round-to-nearest-even result
`Ref.round f .nearestEven neg n d k` (equal to `IEEEFloat.round` of that
rational, `Ref.round_eq`), whenever `k` is at most the quantum exponent of
the value.  `Core.pack_round` is the exact case (`Float.Model`'s `round`,
which first lowers the exponent).
-/

namespace IEEEFloat
namespace Core

open Float.Model UnpackedFloat

/-! ## Round and sticky bits -/

/-- `em` is the integer part of `N / D` with the round and sticky bits of
its fraction `(N mod D) / D`. -/
def Describes (em : ExtendedMantissa) (N D : Nat) : Prop :=
  em.mantissa = N / D ∧ em.roundBit = decide (D ≤ 2 * (N % D)) ∧
    em.stickyBit = decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D)

theorem describes_shiftRightOne {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D)
    (h : Describes em N D) : Describes em.shiftRightOne N (D * 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hm : N % (D * 2) = N % D + D * (N / D % 2) := Nat.mod_mul
  have hr := Nat.mod_lt N hD
  have hq := Nat.mod_lt (N / D) (show 0 < 2 by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp only [ExtendedMantissa.shiftRightOne, h1, Nat.div_div_eq_div_mul]
  · simp only [ExtendedMantissa.shiftRightOne, h1, hm]
    rcases Nat.mod_two_eq_zero_or_one (N / D) with h | h <;> simp [h] <;> lia
  · simp only [ExtendedMantissa.shiftRightOne, h2, h3, hm]
    rcases Nat.mod_two_eq_zero_or_one (N / D) with h | h <;> simp [h] <;>
      by_cases hz : N % D = 0 <;> simp [hz] <;> lia

theorem describes_shiftRight {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D)
    (h : Describes em N D) (k : Nat) : Describes (em >>> k) N (D * 2 ^ k) := by
  induction k with
  | zero =>
    show Describes em N (D * 2 ^ 0)
    simpa using h
  | succ k ih =>
    show Describes (Nat.repeat ExtendedMantissa.shiftRightOne (k + 1) em) N (D * 2 ^ (k + 1))
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact describes_shiftRightOne (Nat.mul_pos hD (Nat.two_pow_pos k)) ih

theorem describes_ofMantissaAndAccuracy {n d : Nat} (hd : 0 < d) :
    Describes (ExtendedMantissa.ofMantissaAndAccuracy (n / d) (accuracyOfFraction (n % d) d)) n d := by
  have hr := Nat.mod_lt n hd
  unfold accuracyOfFraction
  by_cases hz : n % d = 0
  · simp only [hz, ite_true]
    refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
  · simp only [hz, ite_false]
    rcases Nat.lt_trichotomy (2 * (n % d)) d with h | h | h
    · have : compare (2 * (n % d)) d = .lt := Nat.compare_eq_lt.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
    · have : compare (2 * (n % d)) d = .eq := Nat.compare_eq_eq.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia
    · have : compare (2 * (n % d)) d = .gt := Nat.compare_eq_gt.mpr h
      rw [this]; refine ⟨rfl, ?_, ?_⟩ <;> simp [ExtendedMantissa.ofMantissaAndAccuracy, hz] <;> lia

/-- Core's round-to-nearest-even of a described mantissa is `Ref.roundDiv`. -/
theorem roundedMantissa_eq {em : ExtendedMantissa} {N D : Nat} (hD : 0 < D) (h : Describes em N D)
    (neg : Bool) : em.roundedMantissa = (Ref.roundDiv .nearestEven neg N D).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr := Nat.mod_lt N hD
  obtain ⟨m, rb, st⟩ := em
  simp only at h1 h2 h3
  subst h1 h2 h3
  unfold ExtendedMantissa.roundedMantissa ExtendedMantissa.accuracy Ref.roundDiv
  by_cases hz : N % D = 0
  · simp [hz, Accuracy.roundToNearestEven]; lia
  · rcases Nat.lt_trichotomy (2 * (N % D)) D with h | h | h
    · have a : decide (D ≤ 2 * (N % D)) = false := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = true := by simp; lia
      simp only [a, b, Accuracy.roundToNearestEven, h, ite_true]
    · have a : decide (D ≤ 2 * (N % D)) = true := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = false := by simp; lia
      simp only [a, b, Accuracy.roundToNearestEven]
      have : ¬ 2 * (N % D) < D := by lia
      have : ¬ D < 2 * (N % D) := by lia
      simp only [*]
      rcases Nat.mod_two_eq_zero_or_one (N / D) with e | e <;> simp [e]
    · have a : decide (D ≤ 2 * (N % D)) = true := by simp; lia
      have b : decide (N % D ≠ 0 ∧ 2 * (N % D) ≠ D) = true := by simp; lia
      have : ¬ 2 * (N % D) < D := by lia
      simp only [a, b, Accuracy.roundToNearestEven, h, ite_true, this, ite_false]

end Core
end IEEEFloat

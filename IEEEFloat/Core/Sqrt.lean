/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.Round
public import IEEEFloat.Theory.SqrtNoTie
public import IEEEFloat.Theory.Cells

@[expose] public section

/-!
# Core's square root of a positive finite value

Core computes `root = ⌊√N⌋` for `x = N · 4^T` at an exponent `T` no larger than
the result quantum `Q` of `Spec.sqrtPos`, together with how `√N` compares to
`root + 1/2`.  This file shows that rounding this description gives the
correctly rounded square root of `Spec.sqrtPos` (`pack_sqrtCore`).  The
argument works in integers: the candidate of `Spec.sqrtPos` at quantum `Q` is
`root / 2^(Q-T)` or one more, and the remaining bits of `root` and the
comparison decide which, as `Ref.roundDiv` does on the core's description.
-/

namespace IEEEFloat
namespace Core

theorem sqrt_div_mul_self (n J : Nat) (hJ : 0 < J) : Nat.sqrt (n / (J * J)) = Nat.sqrt n / J := by
  apply Nat.le_antisymm
  · have h1 := Nat.sqrt_le (n / (J * J))
    generalize Nat.sqrt (n / (J * J)) = t at h1
    have h2 : t * t * (J * J) ≤ n := (Nat.le_div_iff_mul_le (Nat.mul_pos hJ hJ)).1 h1
    have h3 : t * J ≤ Nat.sqrt n := Ref.le_natSqrt (by
      have : t * J * (t * J) = t * t * (J * J) := by rw [Nat.mul_mul_mul_comm]
      lia)
    exact (Nat.le_div_iff_mul_le hJ).2 h3
  · apply Ref.le_natSqrt
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hJ hJ)).2
    have h1 : Nat.sqrt n / J * J ≤ Nat.sqrt n := Nat.div_mul_le_self _ _
    have h2 := Nat.mul_self_le_mul_self h1
    have h3 := Nat.sqrt_le n
    have : Nat.sqrt n / J * (Nat.sqrt n / J) * (J * J) =
        Nat.sqrt n / J * J * (Nat.sqrt n / J * J) := by rw [Nat.mul_mul_mul_comm]
    lia

/-- Core's three-way description of `√N` against `root + 1/2`, as a numerator over `4`. -/
def sqrtDelta (N : Nat) : Nat :=
  if N - Nat.sqrt N * Nat.sqrt N = 0 then 0
  else if N - Nat.sqrt N * Nat.sqrt N ≤ Nat.sqrt N then 1 else 3

theorem sqrt_pick (N J : Nat) (hJ : 0 < J) (hJ2 : J = 1 ∨ J % 2 = 0)
    (hnt : 4 * N ≠ (2 * (Nat.sqrt N / J) + 1) * (2 * (Nat.sqrt N / J) + 1) * (J * J)) :
    (Ref.roundDiv .nearestEven false (4 * Nat.sqrt N + sqrtDelta N) (4 * J)).1 =
      if Nat.sqrt N / J * (Nat.sqrt N / J) * (J * J) = N then Nat.sqrt N / J
      else if 4 * N < (2 * (Nat.sqrt N / J) + 1) * (2 * (Nat.sqrt N / J) + 1) * (J * J) then
        Nat.sqrt N / J
      else Nat.sqrt N / J + 1 := by
  have hlo := Nat.sqrt_le N
  have hhi := Nat.lt_succ_sqrt N
  simp only [Nat.succ_eq_add_one] at hhi
  unfold sqrtDelta
  generalize Nat.sqrt N = root at *
  generalize hm : root / J = m at *
  have hdm := Nat.div_add_mod root J
  rw [hm] at hdm
  generalize hρ : root % J = ρ at hdm
  have hρJ : ρ < J := hρ ▸ Nat.mod_lt _ hJ
  subst hdm
  generalize hR : N - (J * m + ρ) * (J * m + ρ) = R
  have hN : N = (J * m + ρ) * (J * m + ρ) + R := by lia
  subst hN
  generalize hδ : (if R = 0 then 0 else if R ≤ J * m + ρ then 1 else 3) = δ
  have hδ4 : δ < 4 := by rw [← hδ]; split <;> (try split) <;> lia
  have hdiv : (4 * (J * m + ρ) + δ) / (4 * J) = m := by
    rw [show 4 * (J * m + ρ) + δ = (4 * ρ + δ) + (4 * J) * m by lia, Nat.add_mul_div_left _ _ (by lia),
      Nat.div_eq_of_lt (by lia), Nat.zero_add]
  have hmod : (4 * (J * m + ρ) + δ) % (4 * J) = 4 * ρ + δ := by
    rw [show 4 * (J * m + ρ) + δ = (4 * ρ + δ) + (4 * J) * m by lia, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by lia)]
  unfold Ref.roundDiv
  simp only [hdiv, hmod]
  have hRb : R ≤ 2 * (J * m + ρ) := by
    have : (J * m + ρ + 1) * (J * m + ρ + 1) = (J * m + ρ) * (J * m + ρ) + 2 * (J * m + ρ) + 1 := by
      grind
    lia
  have hδc : (R = 0 ∧ δ = 0) ∨ (R ≠ 0 ∧ R ≤ J * m + ρ ∧ δ = 1) ∨ (J * m + ρ < R ∧ δ = 3) := by
    rw [← hδ]; split
    · left; simp_all
    · split
      · right; left; simp_all
      · right; right; exact ⟨by lia, rfl⟩
  rcases hJ2 with rfl | hev
  · have hρ0 : ρ = 0 := by lia
    subst hρ0
    simp only [Nat.one_mul, Nat.mul_one, Nat.add_zero] at *
    have e : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by grind
    rw [e]
    rcases hδc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> subst δ <;>
      (repeat' split) <;> lia
  · obtain ⟨H, rfl⟩ : ∃ H, J = 2 * H := ⟨J / 2, by lia⟩
    have eK : (2 * m + 1) * (2 * m + 1) * (2 * H * (2 * H)) =
        4 * ((2 * H * m + H) * (2 * H * m + H)) := by grind
    rw [eK] at hnt ⊢
    by_cases hρH : ρ < H
    · have h1 : 2 * (4 * ρ + δ) < 4 * (2 * H) := by lia
      have h2 := Nat.mul_self_le_mul_self (show 2 * H * m + ρ + 1 ≤ 2 * H * m + H by lia)
      have h5 : 4 * ((2 * H * m + ρ) * (2 * H * m + ρ) + R) < 4 * ((2 * H * m + H) * (2 * H * m + H)) := by
        have : (2 * H * m + ρ + 1) * (2 * H * m + ρ + 1) ≤ (2 * H * m + H) * (2 * H * m + H) := h2
        lia
      simp only [h1, h5, ite_true, ite_self]
    · have h2 := Nat.mul_self_le_mul_self (show 2 * H * m + H ≤ 2 * H * m + ρ by lia)
      have h3 := Nat.mul_self_lt_mul_self (show 2 * H * m < 2 * H * m + ρ by lia)
      have e3 : m * m * (2 * H * (2 * H)) = 2 * H * m * (2 * H * m) := by grind
      have hne : ¬ m * m * (2 * H * (2 * H)) = (2 * H * m + ρ) * (2 * H * m + ρ) + R := by
        rw [e3]; lia
      have hnl : ¬ 4 * ((2 * H * m + ρ) * (2 * H * m + ρ) + R) <
          4 * ((2 * H * m + H) * (2 * H * m + H)) := by lia
      have hlt : ¬ 2 * (4 * ρ + δ) < 4 * (2 * H) := by lia
      by_cases h4 : 4 * (2 * H) < 2 * (4 * ρ + δ)
      · simp only [hne, hnl, hlt, h4, ite_true, ite_false]
      · exfalso
        have : ρ = H ∧ δ = 0 := by lia
        obtain ⟨rfl, rfl⟩ := this
        have : R = 0 := by rcases hδc with h | h | h <;> lia
        subst this
        exact hnt (by lia)

/-- The specification's choice at quantum `Q` from the description `(N, D)` of `x / 4^Q`,
in terms of a finer description `Nc / J²` of the same number. -/
theorem choose_rescale {N D Nc J : Nat} (hD : 0 < D) (hJ : 0 < J) (h : N * (J * J) = Nc * D) :
    (let m := Nat.sqrt (N / D)
     if m * m * D = N then m else if 4 * N < (2 * m + 1) * (2 * m + 1) * D then m else m + 1) =
      (if Nat.sqrt Nc / J * (Nat.sqrt Nc / J) * (J * J) = Nc then Nat.sqrt Nc / J
       else if 4 * Nc < (2 * (Nat.sqrt Nc / J) + 1) * (2 * (Nat.sqrt Nc / J) + 1) * (J * J) then
         Nat.sqrt Nc / J
       else Nat.sqrt Nc / J + 1) := by
  have hJJ : 0 < J * J := Nat.mul_pos hJ hJ
  have hq : N / D = Nc / (J * J) := by
    rw [← Nat.mul_div_mul_right N D hJJ, h, Nat.mul_comm D, Nat.mul_div_mul_right _ _ hD]
  simp only [hq, sqrt_div_mul_self Nc J hJ]
  generalize Nat.sqrt Nc / J = m
  have e1 : m * m * D = N ↔ m * m * (J * J) = Nc := by
    constructor
    · intro h1
      apply Nat.eq_of_mul_eq_mul_right hD
      rw [← h, ← h1, Nat.mul_right_comm]
    · intro h1
      apply Nat.eq_of_mul_eq_mul_right hJJ
      rw [h, ← h1, Nat.mul_right_comm]
  have e2 : 4 * N < (2 * m + 1) * (2 * m + 1) * D ↔ 4 * Nc < (2 * m + 1) * (2 * m + 1) * (J * J) := by
    have l1 := @Nat.mul_lt_mul_right (J * J) (4 * N) ((2 * m + 1) * (2 * m + 1) * D) hJJ
    have l2 := @Nat.mul_lt_mul_right D (4 * Nc) ((2 * m + 1) * (2 * m + 1) * (J * J)) hD
    rw [← l1, ← l2, Nat.mul_assoc 4 N, h, Nat.mul_right_comm _ D (J * J), Nat.mul_assoc 4 Nc]
  simp only [e1, e2]

theorem sqrtChoose_rescale (M : Nat) (e Q T : Int) (hT2 : 2 * T ≤ e) (hTQ : T ≤ Q)
    (hcase : 0 ≤ e - 2 * Q → T = Q) :
    (Ref.sqrtChoose .nearestEven M e Q).1 =
      (if Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat *
            (Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat) *
            (2 ^ (Q - T).toNat * 2 ^ (Q - T).toNat) = M * 2 ^ (e - 2 * T).toNat then
         Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat
       else if 4 * (M * 2 ^ (e - 2 * T).toNat) <
           (2 * (Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat) + 1) *
             (2 * (Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat) + 1) *
             (2 ^ (Q - T).toNat * 2 ^ (Q - T).toNat) then
         Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat
       else Nat.sqrt (M * 2 ^ (e - 2 * T).toNat) / 2 ^ (Q - T).toNat + 1) := by
  rw [← choose_rescale (N := (Ref.scale M 1 (e - 2 * Q)).1) (D := (Ref.scale M 1 (e - 2 * Q)).2)
    (Ref.scale_den_pos _ _ _ Nat.one_pos) (Nat.two_pow_pos _)]
  · unfold Ref.sqrtChoose
    rfl
  · unfold Ref.scale
    rw [← Nat.pow_add]
    split
    · rename_i h
      have := hcase h
      subst this
      simp only [Nat.mul_one, show (T - T).toNat + (T - T).toNat = 0 by lia, Nat.pow_zero]
    · simp only [Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      lia

open Float.Model UnpackedFloat RatPow

theorem sqrtDelta_div (N : Nat) : (4 * Nat.sqrt N + sqrtDelta N) / 4 = Nat.sqrt N := by
  unfold sqrtDelta; split <;> (try split) <;> lia

theorem sqrtDelta_acc (N : Nat) :
    accuracyOfFraction ((4 * Nat.sqrt N + sqrtDelta N) % 4) 4 =
      (if N - Nat.sqrt N * Nat.sqrt N = 0 then .exact
       else .inexact (if N - Nat.sqrt N * Nat.sqrt N ≤ Nat.sqrt N then .lt else .gt)) := by
  unfold sqrtDelta
  split
  · rw [show (4 * Nat.sqrt N + 0) % 4 = 0 by lia]; rfl
  · split
    · rw [show (4 * Nat.sqrt N + 1) % 4 = 1 by lia]; rfl
    · rw [show (4 * Nat.sqrt N + 3) % 4 = 3 by lia]; rfl

theorem log2_of_bounds {a : Rat} {E : Int} (h1 : (2 : Rat) ^ E ≤ a) (h2 : a < (2 : Rat) ^ (E + 1)) :
    floorLog2 a = E :=
  (floorLog2_eq_iff (Std.lt_of_lt_of_le (two_zpow_pos E) h1) E).2 ⟨h1, h2⟩

variable {f : Format} [hf : f.IsWF]

theorem pack_sqrtCore {M : Nat} {e : Int} (hM : 0 < M) (hMp : M < 2 ^ f.p)
    (he : f.minQuantumExp ≤ e) :
    (pack f.toCore (roundWithAccuracy f.toCore .positive (sqrtCore f.toCore M e).1
        (sqrtCore f.toCore M e).2.1 (sqrtCore f.toCore M e).2.2) : Bits f) =
      (Spec.sqrtPos f .nearestEven ((M : Rat) * 2 ^ e)).1 := by
  have hwf := hf.wf
  have hfb := Grid.one_le_fracBits hwf
  have hemin : f.emin ≤ 0 := by
    have := Grid.bias_eq hwf
    have : 4 ≤ 2 ^ f.e := by
      have := hwf.1
      exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) this)
    unfold Format.emin; lia
  -- the binade of `x` and of its square root
  have hL1 := Nat.log2_self_le (Nat.ne_of_gt hM)
  have hL2 := Nat.lt_log2_self (n := M)
  generalize hl : Nat.log2 M = l at hL1 hL2
  have hlogx : floorLog2 ((M : Rat) * 2 ^ e) = (l : Int) + e := by
    apply log2_of_bounds
    · rw [two_zpow_add]
      apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (two_zpow_pos _))
      rw [two_zpow_natCast]; exact_mod_cast hL1
    · rw [show (l : Int) + e + 1 = ((l + 1 : Nat) : Int) + e by lia, two_zpow_add]
      apply Rat.mul_lt_mul_of_pos_right _ (two_zpow_pos _)
      rw [two_zpow_natCast]; exact_mod_cast hL2
  generalize hE : Int.fdiv ((l : Int) + e) 2 = E
  have hE1 : 2 * E ≤ (l : Int) + e := by rw [← hE, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; lia
  have hE2 : (l : Int) + e ≤ 2 * E + 1 := by rw [← hE, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; lia
  generalize hQ : f.quantumExp E = Q
  have hQE : Q ≤ E := by
    rw [← hQ]; unfold Format.quantumExp; unfold Format.minQuantumExp at he; lia
  have hEQ : E - f.fracBits ≤ Q := by rw [← hQ]; unfold Format.quantumExp; lia
  have hQmin : f.minQuantumExp ≤ Q := by rw [← hQ]; exact Grid.minQuantumExp_le E
  -- core's exponent
  unfold sqrtCore
  simp only
  have hTdef : min (e.ediv 2) (f.toCore.targetExponent ((totalExponent M e + 1).ediv 2)) =
      min (e / 2) Q := by
    rw [targetExponent_eq, ← hQ, ← hE]
    unfold totalExponent
    rw [hl, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    congr 2
    show ((l : Int) + 1 + e + 1) / 2 - 1 = ((l : Int) + e) / 2
    lia
  rw [hTdef]
  generalize hT : min (e / 2) Q = T
  have hTQ : T ≤ Q := by lia
  have hT2 : 2 * T ≤ e := by lia
  have hcase : 0 ≤ e - 2 * Q → T = Q := by lia
  have hET : T ≤ E := by lia
  rw [Nat.shiftLeft_eq]
  generalize hNc : M * 2 ^ (e - 2 * T).toNat = Nc
  generalize hk : (E - T).toNat = k
  have hNc1 : 2 ^ k * 2 ^ k ≤ Nc := by
    rw [← hNc, ← Nat.pow_add]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (show k + k ≤ l + (e - 2 * T).toNat by lia)) ?_
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hL1
  have hNc2 : Nc < 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [← hNc, ← Nat.pow_add]
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by lia)
  have hr1 : 2 ^ k ≤ Nat.sqrt Nc := Ref.le_natSqrt hNc1
  have hr2 : Nat.sqrt Nc < 2 ^ (k + 1) := by
    false_or_by_contra; rename_i hc
    have := Nat.mul_self_le_mul_self (show 2 ^ (k + 1) ≤ Nat.sqrt Nc by lia)
    have := Nat.sqrt_le Nc
    lia
  have hδ4 : sqrtDelta Nc < 4 := by unfold sqrtDelta; split <;> (try split) <;> lia
  have hn : 0 < 4 * Nat.sqrt Nc + sqrtDelta Nc := by have := Nat.two_pow_pos k; lia
  have hy : ((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) =
      (Nat.sqrt Nc : Rat) + (sqrtDelta Nc : Rat) / 4 := by
    simp only [Rat.natCast_add, Rat.natCast_mul]; grind
  have hy1 : (Nat.sqrt Nc : Rat) ≤ ((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) := by
    rw [hy]; have : (0 : Rat) ≤ (sqrtDelta Nc : Rat) := Rat.natCast_nonneg; grind
  have hy2 : ((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) < (Nat.sqrt Nc : Rat) + 1 := by
    rw [hy]; have : (sqrtDelta Nc : Rat) < 4 := by exact_mod_cast hδ4
    grind
  have hkE : (k : Int) + T = E := by lia
  have hlogy : Ref.log2 (4 * Nat.sqrt Nc + sqrtDelta Nc) 4 T = E := by
    rw [Ref.log2_eq _ _ _ hn (by decide)]
    apply log2_of_bounds
    · rw [← hkE, two_zpow_add]
      apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (two_zpow_pos _))
      rw [two_zpow_natCast]
      exact Rat.le_trans (by exact_mod_cast hr1) hy1
    · rw [show E + 1 = ((k + 1 : Nat) : Int) + T by lia, two_zpow_add]
      apply Rat.mul_lt_mul_of_pos_right _ (two_zpow_pos _)
      rw [two_zpow_natCast]
      refine Std.lt_of_lt_of_le hy2 ?_
      have : Nat.sqrt Nc + 1 ≤ 2 ^ (k + 1) := hr2
      exact_mod_cast this
  have hk' : T ≤ f.quantumExp (Ref.log2 (4 * Nat.sqrt Nc + sqrtDelta Nc) 4 T) := by
    rw [hlogy, hQ]; exact hTQ
  have h := pack_roundWithAccuracy (f := f) false hn (by decide : 0 < 4) hk'
  rw [sqrtDelta_div, sqrtDelta_acc, show sgn false = Sign.positive from rfl] at h
  erw [h]
  unfold Spec.sqrtPos
  simp only
  rw [hlogx, hE, hQ, Ref.sqrtChoose_eq]
  rw [roundBits_def]
  simp only
  rw [Ref.round_eq _ _ _ _ _ _ (by decide)]
  rw [sqrtChoose_rescale M e Q T hT2 hTQ hcase, hNc]
  generalize hj : (Q - T).toNat = j
  have hjk : j ≤ k := by lia
  have hjI : (j : Int) = Q - T := by lia
  have hJ : 0 < 2 ^ j := Nat.two_pow_pos j
  have hJ2 : 2 ^ j = 1 ∨ 2 ^ j % 2 = 0 := by
    rcases j with _ | j
    · left; rfl
    · right; rw [Nat.pow_succ]; lia
  -- the candidate quotient
  have hm1 : 1 ≤ Nat.sqrt Nc / 2 ^ j :=
    (Nat.le_div_iff_mul_le hJ).2 (by
      rw [Nat.one_mul]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hjk) hr1)
  have hm2 : Nat.sqrt Nc / 2 ^ j < 2 ^ (f.fracBits + 1) := by
    apply (Nat.div_lt_iff_lt_mul hJ).2
    rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hr2 (Nat.pow_le_pow_right (by decide) (by lia))
  -- no tie
  have hnt : 4 * Nc ≠ (2 * (Nat.sqrt Nc / 2 ^ j) + 1) * (2 * (Nat.sqrt Nc / 2 ^ j) + 1) *
      (2 ^ j * 2 ^ j) := by
    intro heq
    have hsig : M < 2 ^ (f.fracBits + 1) := by rw [← Grid.p_eq hwf]; exact hMp
    have hq : f.emin - f.fracBits ≤ e := he
    have hQ' : Q = f.quantumExp (Int.fdiv (floorLog2 ((M : Rat) * 2 ^ e)) 2) ∨
        Q = Int.fdiv (floorLog2 ((M : Rat) * 2 ^ e)) 2 - f.fracBits := by
      left; rw [hlogx, hE, hQ]
    apply Spec.sqrtNoTie_core f hM hsig hq Q hQ' (Nat.sqrt Nc / 2 ^ j)
    rw [Spec.sqrtNoTie_midpoint]
    generalize (2 * (Nat.sqrt Nc / 2 ^ j) + 1) * (2 * (Nat.sqrt Nc / 2 ^ j) + 1) = X at heq
    have hx : (M : Rat) * 2 ^ e = (Nc : Rat) * 2 ^ (2 * T) := by
      rw [← hNc, Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add]
      congr 2; lia
    have hq4 : ((4 * Nc : Nat) : Rat) = ((X * (2 ^ j * 2 ^ j) : Nat) : Rat) := by rw [heq]
    simp only [Rat.natCast_mul, natCast_two_pow] at hq4
    rw [hx]
    have e1 : (2 : Rat) ^ (2 * T) = 4 * 2 ^ (2 * T - 2) := by
      rw [show 2 * T = 2 + (2 * T - 2) by lia, two_zpow_add]
      simp only [show 2 + (2 * T - 2) - 2 = 2 * T - 2 by lia]; rfl
    have e2 : (2 : Rat) ^ (2 * Q - 2) = 2 ^ (j : Int) * 2 ^ (j : Int) * 2 ^ (2 * T - 2) := by
      rw [← two_zpow_add, ← two_zpow_add]; congr 1; lia
    rw [e1, e2]
    have : ((4 : Nat) : Rat) = 4 := rfl
    rw [this] at hq4
    grind
  rw [← sqrt_pick Nc (2 ^ j) hJ hJ2 hnt]
  have hrc := Ref.roundDiv_fst_cases .nearestEven false (4 * Nat.sqrt Nc + sqrtDelta Nc) (4 * 2 ^ j)
  have hdiv : (4 * Nat.sqrt Nc + sqrtDelta Nc) / (4 * 2 ^ j) = Nat.sqrt Nc / 2 ^ j := by
    rw [← Nat.div_div_eq_div_mul, sqrtDelta_div]
  rw [hdiv] at hrc
  have hrmag : Grid.rmag f .nearestEven false
      (((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) * 2 ^ T) =
      ((Ref.roundDiv .nearestEven false (4 * Nat.sqrt Nc + sqrtDelta Nc) (4 * 2 ^ j)).1 : Rat) * 2 ^ Q := by
    have hl2 : floorLog2 (((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) * 2 ^ T) = E := by
      rw [← Ref.log2_eq _ _ _ hn (by decide), hlogy]
    unfold Grid.rmag Grid.cellQ
    rw [hl2, hQ, Ref.roundDiv_fst _ _ _ _ (by lia)]
    congr 3
    rw [Rat.natCast_mul, natCast_two_pow, hjI, show Q = T + (Q - T) by lia, two_zpow_add]
    simp only [show T + (Q - T) - T = Q - T by lia]
    have := two_zpow_pos T
    have := two_zpow_pos (Q - T)
    grind
  generalize (Ref.roundDiv .nearestEven false (4 * Nat.sqrt Nc + sqrtDelta Nc) (4 * 2 ^ j)).1 = r at hrc hrmag
  have hr0 : 0 < r := by lia
  have hrp : r ≤ 2 ^ f.p := by rw [Grid.p_eq hwf]; lia
  have hpos1 : 0 < ((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) * 2 ^ T :=
    Rat.mul_pos (Ref.natDiv_pos hn (by decide)) (two_zpow_pos _)
  have hpos2 : 0 < (r : Rat) * 2 ^ Q := Grid.natMul_pow_pos hr0 Q
  have hgrid := Grid.onGrid_natMul hwf hrp hQmin
  congr 1
  apply round_fst_eq_of_rmag_eq hwf
  · simp [Value.signRat]; grind
  · grind
  · simp [Value.signRat]; constructor <;> grind
  · simp only [Value.signRat, Rat.one_mul, ite_false, Bool.false_eq_true]
    rw [show decide ((r : Rat) * 2 ^ Q < 0) = false by simp; grind,
      show decide (((4 * Nat.sqrt Nc + sqrtDelta Nc : Nat) : Rat) / ((4 : Nat) : Rat) * 2 ^ T < 0) = false by
        simp; grind,
      Grid.abs_of_pos hpos1, Grid.abs_of_pos hpos2, hrmag,
      Grid.rmag_of_onGrid hwf hpos2 hgrid]

end Core
end IEEEFloat

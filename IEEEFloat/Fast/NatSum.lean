/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.NatRound
public import IEEEFloat.Fast.RtoArith

@[expose] public section

/-!
# The sum of two signed terms, compressed, in `Nat` arithmetic

`Fast.N.sum2 W sa A ka sb B kb` computes the sum `(-1)^sa · A · 2^ka +
(-1)^sb · B · 2^kb` as an integer `S` at an exponent `j` with the sign of the
sum, without ever forming `2^(ka - kb)` when the exponents are far apart:

* when the leading bits of the two terms are within three binades of each
  other, the sum is exact, at the smaller exponent (the shifts are then
  bounded by the widths of `A` and `B` plus three);
* otherwise the larger term dominates: it is placed `W + 3` bits or more
  above `j` (an even multiple of `2^j`), the smaller term is aligned to `j`
  rounding to odd (`align`, a sticky bit when it lies wholly below `2^j`),
  and since round-to-odd commutes with adding an even integer, `S` is the
  round-to-odd compression of the exact sum, with at least `W + 1` bits.

`sum2_spec` states this against the exact sum `sumI` at the smaller exponent,
in the form `roundBitsP_of_rto` needs with `W = p`.  Addition takes `A`, `B`
to be the operands' significands, `fma` the product and the addend.
-/

namespace IEEEFloat
namespace Fast
namespace N

open Ref

/-- Round to odd of `B / 2^sh`; a shift that leaves nothing gives the sticky
bit without forming `2^sh`. -/
@[inline] def stickyShr (B sh : Nat) : Nat :=
  let t := B >>> sh
  if t = 0 then (if B = 0 then 0 else 1)
  else if B = t <<< sh then t else t ||| 1

private theorem stickyShr_eq (B sh : Nat) : stickyShr B sh = rto B (2 ^ sh) := by
  unfold stickyShr
  rw [rto_eq]
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hD := Nat.two_pow_pos sh
  have e := Nat.div_add_mod B (2 ^ sh)
  have hr := Nat.mod_lt B hD
  by_cases h0 : B / 2 ^ sh = 0
  · simp only [h0, ite_true]
    have : B % 2 ^ sh = B := by lia
    by_cases hB : B = 0 <;> simp [hB, this]
  · simp only [h0, ite_false]
    by_cases hx : B = B / 2 ^ sh * 2 ^ sh
    · have : B % 2 ^ sh = 0 := by lia
      simp [hx.symm, this]
    · have : B % 2 ^ sh ≠ 0 := by intro h; apply hx; lia
      simp only [hx, ite_false, this, false_or, lor_one]
      split <;> lia

/-- `B · 2^(kb - j)` rounded to odd to an integer. -/
@[inline] def align (B : Nat) (kb j : Int) : Nat :=
  if j ≤ kb then B <<< (kb - j).toNat else stickyShr B (j - kb).toNat

theorem rto_le' (N D : Nat) : rto N D ≤ N / D + 1 := by
  rw [rto_eq]; split <;> lia

theorem rto_one' (N : Nat) : rto N 1 = N := by rw [rto_eq]; simp [Nat.mod_one]

theorem align_eq (B : Nat) (kb j : Int) : align B kb j = rtoAt B 1 (kb - j) := by
  unfold align rtoAt
  rw [scale_eq]
  split
  · have : (-(kb - j)).toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.mul_one, rto_one', Nat.shiftLeft_eq]
  · have h1 : (kb - j).toNat = 0 := by lia
    have h2 : (-(kb - j)).toNat = (j - kb).toNat := by lia
    rw [h1, h2, Nat.pow_zero, Nat.mul_one, Nat.one_mul, stickyShr_eq]

/-- The signed integer `(-1)^s · A`. -/
def sgn (s : Bool) (A : Nat) : Int := if s then -(A : Int) else A

/-- The exact sum at the smaller exponent `min ka kb`, as `Ref.sumExact`
forms it. -/
def sumI (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int) : Int :=
  sgn sa A * 2 ^ (ka - min ka kb).toNat + sgn sb B * 2 ^ (kb - min ka kb).toNat

/-- The dominant term `A` (leading bit `la`) plus the far smaller `B`. -/
@[inline] def sumFar (W : Nat) (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int)
    (la : Int) : Nat × Bool × Int :=
  let j := min (ka - 1) (la - (W + 3 : Nat))
  let X := A <<< (ka - j).toNat
  let Y := align B kb j
  if sa == sb then (X + Y, sa, j) else (X - Y, sa, j)

/-- **The compressed sum**: `(S, neg, j)` (see the module documentation). -/
@[inline] def sum2 (W : Nat) (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int) :
    Nat × Bool × Int :=
  if A = 0 then (B, sb, kb) else if B = 0 then (A, sa, ka) else
  let la : Int := (Nat.log2 A : Int) + ka
  let lb : Int := (Nat.log2 B : Int) + kb
  if la - lb ≤ 3 ∧ lb - la ≤ 3 then
    let k := min ka kb
    let X := A <<< (ka - k).toNat
    let Y := B <<< (kb - k).toNat
    if sa == sb then (X + Y, sa, k) else if Y ≤ X then (X - Y, sa, k) else (Y - X, sb, k)
  else if lb < la then sumFar W sa A ka sb B kb la
  else sumFar W sb B kb sa A ka lb

/-- What `sum2` guarantees: the result is zero exactly when the sum is, and
otherwise has the sum's sign and is the round-to-odd compression of its
magnitude, with at least `W + 1` bits or exact. -/
def SumSpec (W : Nat) (s k : Int) (r : Nat × Bool × Int) : Prop :=
  (r.1 = 0 ↔ s = 0) ∧ (s ≠ 0 → r.2.1 = decide (s < 0) ∧ r.1 = rtoAt s.natAbs 1 (k - r.2.2) ∧
    (2 ^ (W + 1) ≤ r.1 ∨ (scale s.natAbs 1 (k - r.2.2)).1 % (scale s.natAbs 1 (k - r.2.2)).2 = 0))

private theorem sgn_mul_pow (s : Bool) (A n : Nat) : sgn s A * 2 ^ n = sgn s (A * 2 ^ n) := by
  unfold sgn; cases s <;> simp [Int.neg_mul]

private theorem natAbs_sgn (s : Bool) (A : Nat) : (sgn s A).natAbs = A := by
  unfold sgn; cases s <;> simp

theorem sgn_eq_zero (s : Bool) (A : Nat) : sgn s A = 0 ↔ A = 0 := by
  unfold sgn; cases s <;> simp

theorem sgn_neg (s : Bool) (A : Nat) (hA : 0 < A) : decide (sgn s A < 0) = s := by
  unfold sgn; cases s <;> simp <;> lia

theorem neg_iff_mul_pos (s P : Int) (hP : 0 < P) : s < 0 ↔ s * P < 0 := by
  constructor
  · intro h; have := Int.mul_lt_mul_of_pos_right h hP; simpa using this
  · intro h; false_or_by_contra; rename_i hc
    have : 0 ≤ s * P := Int.mul_nonneg (by lia) (by lia)
    lia

theorem rto_zero_iff (N D : Nat) : rto N D = 0 ↔ N = 0 := by
  rw [rto_eq]
  have := Nat.div_add_mod N D
  constructor
  · intro h; split at h
    · rename_i h'; rcases h' with h' | h'
      · rw [h] at this; lia
      · lia
    · lia
  · intro h; subst h; simp

/-- `SumSpec` when the result is at or below the exponent `k` of the exact
sum (`k - j = u ≥ 0`): exact. -/
private theorem spec_up (W : Nat) (s k j : Int) (σ : Bool) (S u : Nat) (hu : k - j = (u : Int))
    (hs : s * 2 ^ u = sgn σ S) : SumSpec W s k (S, σ, j) := by
  have hP : (0 : Int) < 2 ^ u := Int.pow_pos (by decide)
  have hn : s.natAbs * 2 ^ u = S := by
    have := congrArg Int.natAbs hs
    rw [Int.natAbs_mul, natAbs_sgn] at this
    rw [← this]; simp
  unfold SumSpec
  simp only
  rw [hu]
  refine ⟨?_, fun h => ⟨?_, ?_, Or.inr ?_⟩⟩
  · rw [← hn, Nat.mul_eq_zero]; simp
  · have hS : 0 < S := by
      rw [← hn]; exact Nat.mul_pos (by lia) (Nat.two_pow_pos _)
    rw [← sgn_neg σ S hS, ← hs]
    simp only [decide_eq_decide]
    exact (neg_iff_mul_pos s _ hP).symm
  · unfold rtoAt; rw [scale_eq]
    have h1 : (-((u : Nat) : Int)).toNat = 0 := by lia
    simp only [Int.toNat_natCast, h1, Nat.pow_zero, Nat.mul_one, rto_one', hn]
  · rw [scale_eq]; simp [Nat.mod_one]

/-- `SumSpec` when the result is above the exponent `k` of the exact sum
(`j - k = v`): the magnitude `N` rounded to odd at `2^v`. -/
private theorem spec_down (W : Nat) (s k j : Int) (σ : Bool) (S N v : Nat) (hv : k - j = -(v : Int))
    (hs : s = sgn σ N) (hS : S = rto N (2 ^ v)) (hbig : 2 ^ (W + 1) ≤ S ∨ N % 2 ^ v = 0) :
    SumSpec W s k (S, σ, j) := by
  have hD := Nat.two_pow_pos v
  subst hs
  unfold SumSpec
  simp only
  rw [hv, natAbs_sgn]
  have hsc : scale N 1 (-(v : Int)) = (N, 2 ^ v) := by
    rw [scale_eq]
    have h1 : (-(v : Int)).toNat = 0 := by lia
    have h2 : (-(-(v : Int))).toNat = v := by lia
    rw [h1, h2]; simp
  refine ⟨?_, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [hS, rto_zero_iff, sgn_eq_zero]
  · have : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; simp [sgn] at h
      · exact h0
    rw [sgn_neg σ N this]
  · unfold rtoAt; rw [hsc, hS]
  · rw [hsc]; exact hbig

/-- A single term `(-1)^s · A · 2^ka` at a lower exponent `k`. -/
private theorem single_spec (W : Nat) (s : Bool) (A : Nat) (ka k : Int) (hk : k ≤ ka) :
    SumSpec W (sgn s A * 2 ^ (ka - k).toNat) k (A, s, ka) := by
  rw [sgn_mul_pow]
  apply spec_down W _ k ka s A (A * 2 ^ (ka - k).toNat) (ka - k).toNat (by lia) rfl
  · rw [rto_eq, Nat.mul_mod_left, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]; simp
  · right; exact Nat.mul_mod_left _ _

theorem log2_bounds (A : Nat) (hA : 0 < A) : 2 ^ Nat.log2 A ≤ A ∧ A < 2 ^ (Nat.log2 A + 1) :=
  ⟨Nat.log2_self_le (by lia), Nat.lt_log2_self⟩

private theorem sgn_shift (s : Bool) (M m u : Nat) : sgn s M * 2 ^ m * 2 ^ u = sgn s (M * 2 ^ (m + u)) := by
  rw [Int.mul_assoc, ← Int.pow_add, sgn_mul_pow]

private theorem sgn_add_same (s : Bool) (X Y : Nat) : sgn s X + sgn s Y = sgn s (X + Y) := by
  unfold sgn; cases s <;> simp <;> lia

/-- Same-sign or dominant-first sum of two signed magnitudes. -/
theorem sgn_add (sa sb : Bool) (X Y : Nat) (h : Y ≤ X) :
    sgn sa X + sgn sb Y = sgn sa (if sa == sb then X + Y else X - Y) := by
  unfold sgn; cases sa <;> cases sb <;> simp <;> lia

/-- The far case, `A` dominant. -/
private theorem sumFar_spec (W : Nat) (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int)
    (hA : 0 < A) (hB : 0 < B) (hfar : (Nat.log2 B : Int) + kb + 4 ≤ (Nat.log2 A : Int) + ka) :
    SumSpec W (sumI sa A ka sb B kb) (min ka kb)
      (sumFar W sa A ka sb B kb ((Nat.log2 A : Int) + ka)) := by
  obtain ⟨hA1, hA2⟩ := log2_bounds A hA
  obtain ⟨hB1, hB2⟩ := log2_bounds B hB
  unfold sumFar
  generalize hj : min (ka - 1) ((Nat.log2 A : Int) + ka - ((W + 3 : Nat) : Int)) = j
  have hjka : j + 1 ≤ ka := by lia
  have hjla : j + (W + 3 : Nat) ≤ (Nat.log2 A : Int) + ka := by lia
  -- the dominant term at `j`
  obtain ⟨a, ha⟩ : ∃ a : Nat, (ka - j).toNat = a + 1 := ⟨(ka - j).toNat - 1, by lia⟩
  have hX : A <<< (ka - j).toNat = A * 2 ^ (a + 1) := by rw [Nat.shiftLeft_eq, ha]
  have hXe : (A * 2 ^ (a + 1)) % 2 = 0 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ _
  -- `X ≥ 2^T` with `T = log₂ A + a + 1 ≥ W + 3`
  have hT : W + 3 ≤ Nat.log2 A + (a + 1) := by lia
  have hXT : 2 ^ (Nat.log2 A + (a + 1)) ≤ A * 2 ^ (a + 1) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hA1
  generalize hT' : Nat.log2 A + (a + 1) = T at hT hXT
  have hT3 : 2 ^ T = 8 * 2 ^ (T - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_add]; congr 1; lia
  have hW : 2 ^ (W + 1) * 4 ≤ 2 ^ T := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)
  simp only [hX]
  by_cases hkb : j ≤ kb
  · -- everything is exact at `j`
    have hY' : align B kb j = B * 2 ^ (kb - j).toNat := by
      unfold align; rw [ite_eq_left hkb, Nat.shiftLeft_eq]
    have hY : B * 2 ^ (kb - j).toNat ≤ 2 ^ (T - 3) := by
      have : 2 ^ (Nat.log2 B + 1) * 2 ^ (kb - j).toNat ≤ 2 ^ (T - 3) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)
      have := Nat.mul_lt_mul_of_pos_right hB2 (Nat.two_pow_pos (kb - j).toNat)
      lia
    rw [hY']
    obtain ⟨u, hu⟩ : ∃ u : Nat, (min ka kb - j) = u := ⟨(min ka kb - j).toNat, by lia⟩
    have hs : sumI sa A ka sb B kb * 2 ^ u =
        sgn sa (A * 2 ^ (a + 1)) + sgn sb (B * 2 ^ (kb - j).toNat) := by
      unfold sumI
      rw [Int.add_mul, sgn_shift, sgn_shift,
        show (ka - min ka kb).toNat + u = a + 1 by lia,
        show (kb - min ka kb).toNat + u = (kb - j).toNat by lia]
    rw [sgn_add _ _ _ _ (by lia)] at hs
    have := spec_up W _ _ j sa _ u hu hs
    split <;> rename_i hss <;> simp only [hss] at this <;> exact this
  · -- `kb < j`: the smaller term is compressed; the sum is in units of `2^kb`
    have hk : min ka kb = kb := by lia
    obtain ⟨v, hv⟩ : ∃ v : Nat, j - kb = v := ⟨(j - kb).toNat, by lia⟩
    have hY' : align B kb j = rto B (2 ^ v) := by
      unfold align; rw [ite_eq_right hkb, stickyShr_eq]; congr 2; lia
    rw [hY']
    have hBv : B < 2 ^ (T - 3) * 2 ^ v := by
      have : 2 ^ (Nat.log2 B + 1) ≤ 2 ^ (T - 3) * 2 ^ v := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by lia)
      lia
    have hY : rto B (2 ^ v) ≤ 2 ^ (T - 3) := by
      have h1 := rto_le' B (2 ^ v)
      have h3 : B / 2 ^ v < 2 ^ (T - 3) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 hBv
      lia
    have hs : sumI sa A ka sb B kb = sgn sa (A * 2 ^ (a + 1) * 2 ^ v) + sgn sb B := by
      unfold sumI
      rw [hk, sgn_mul_pow, sgn_mul_pow, Nat.mul_assoc, ← Nat.pow_add,
        show (ka - kb).toNat = a + 1 + v by lia]
      simp
    rw [hk, hs]
    have hD := Nat.two_pow_pos v
    generalize A * 2 ^ (a + 1) = X at *
    have hBle : B ≤ X * 2 ^ v := by
      have := Nat.mul_le_mul_right (2 ^ v) (show 2 ^ (T - 3) ≤ X by lia)
      lia
    have hkj : kb - j = -(v : Int) := by lia
    rw [sgn_add _ _ _ _ hBle]
    split
    · apply spec_down W _ kb j sa _ _ v hkj rfl
      · rw [rto_add_even _ _ _ hD hXe]
      · left; lia
    · apply spec_down W _ kb j sa _ _ v hkj rfl
      · rw [rto_sub_even _ _ _ hD hXe hBle]
      · left; lia

private theorem sumI_comm (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int) :
    sumI sa A ka sb B kb = sumI sb B kb sa A ka := by
  unfold sumI; rw [Int.min_comm, Int.add_comm]

/-- **`sum2` meets `SumSpec`** at the smaller exponent. -/
theorem sum2_spec (W : Nat) (sa : Bool) (A : Nat) (ka : Int) (sb : Bool) (B : Nat) (kb : Int) :
    SumSpec W (sumI sa A ka sb B kb) (min ka kb) (sum2 W sa A ka sb B kb) := by
  unfold sum2
  by_cases hA : A = 0
  · subst hA
    rw [ite_eq_left rfl]
    have : sumI sa 0 ka sb B kb = sgn sb B * 2 ^ (kb - min ka kb).toNat := by
      unfold sumI sgn; cases sa <;> simp
    rw [this]; exact single_spec W sb B kb _ (by lia)
  rw [ite_eq_right hA]
  by_cases hB : B = 0
  · subst hB
    rw [ite_eq_left rfl]
    have : sumI sa A ka sb 0 kb = sgn sa A * 2 ^ (ka - min ka kb).toNat := by
      unfold sumI sgn; cases sb <;> simp
    rw [this]; exact single_spec W sa A ka _ (by lia)
  rw [ite_eq_right hB]
  simp only
  split
  · -- close: exact at `k = min ka kb`
    have hs : sumI sa A ka sb B kb * 2 ^ 0 =
        sgn sa (A <<< (ka - min ka kb).toNat) + sgn sb (B <<< (kb - min ka kb).toNat) := by
      unfold sumI; rw [sgn_mul_pow, sgn_mul_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; simp
    generalize A <<< (ka - min ka kb).toNat = X at hs
    generalize B <<< (kb - min ka kb).toNat = Y at hs
    have hu : min ka kb - min ka kb = ((0 : Nat) : Int) := by lia
    split
    · rename_i hss
      have : sa = sb := by simpa using hss
      subst this
      rw [sgn_add_same] at hs
      exact spec_up W _ _ _ sa _ 0 hu hs
    · rename_i hss
      have hss' : (sa == sb) = false := by simpa using hss
      split
      · rename_i hYX
        rw [sgn_add sa sb X Y hYX, hss'] at hs
        exact spec_up W _ _ _ sa _ 0 hu hs
      · rename_i hYX
        have hss'' : (sb == sa) = false := by rw [Bool.beq_comm]; exact hss'
        rw [Int.add_comm, sgn_add sb sa Y X (by lia), hss''] at hs
        exact spec_up W _ _ _ sb _ 0 hu hs
  · rename_i hfar
    split
    · exact sumFar_spec W sa A ka sb B kb (by lia) (by lia) (by lia)
    · rw [sumI_comm, Int.min_comm]
      exact sumFar_spec W sb B kb sa A ka (by lia) (by lia) (by lia)

end N
end Fast
end IEEEFloat

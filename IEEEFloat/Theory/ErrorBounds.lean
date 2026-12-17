/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Monotone

@[expose] public section

/-!
# Error bounds

For `q ≠ 0` whose rounding does not overflow, with `E = log₂ |q|` and the spacing
`2^Q`, `Q = quantumExp E`, of `q`'s binade:

* every mode is within one spacing: `|round q - q| < 2^Q` (`round_error_lt_ulp`);
* the nearest modes are within half a spacing: `|round q - q| ≤ 2^(Q-1)`
  (`round_error_le_half_ulp`).

In the normal range (`emin ≤ E`), `Q = E - (p-1)`, giving the relative bounds
`|round q - q| ≤ 2^(E-p) ≤ |q| · 2^(-p)` for nearest and `< 2^(E-p+1) ≤ |q| · 2^(1-p)` for the
directed modes (`round_error_normal_*`).  In the subnormal range (`E < emin`) the bounds are
absolute: `2^(emin-p)` (half the subnormal spacing) for nearest and `2^(emin-p+1)` for the
directed modes (`round_error_subnormal_*`).
-/

namespace IEEEFloat

open RatPow Grid

variable {f : Format}

theorem Grid.abs_signRat_sub (s : Bool) (a b : Rat) :
    (Value.signRat s * a - Value.signRat s * b).abs = (a - b).abs := by
  cases s
  · simp [Value.signRat]
  · simp only [Value.signRat, ↓reduceIte]
    rw [show (-1 : Rat) * a - (-1) * b = -(a - b) by grind, Rat.abs_neg]

/-- Without overflow, the rounded magnitude is in range. -/
theorem rmag_le_of_no_overflow (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (ho : (round f rm q).2.overflow = false) :
    rmag f rm (decide (q < 0)) q.abs ≤ f.maxFiniteRat := by
  false_or_by_contra
  rename_i h
  rw [(round_cases hf rm hq).1 (Rat.not_le.mp h)] at ho
  simp at ho

/-- The error of `round`, as the distance of `rmag` from `|q|`. -/
theorem round_error_eq (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧
      (r - q).abs = (rmag f rm (decide (q < 0)) q.abs - q.abs).abs := by
  refine ⟨_, round_toRat?_eq hf rm hq (rmag_le_of_no_overflow hf rm hq ho), ?_⟩
  have := abs_signRat_sub (decide (q < 0)) (rmag f rm (decide (q < 0)) q.abs) q.abs
  rwa [signRat_mul_abs] at this

/-- **One spacing**: in every mode, without overflow, `|round q - q| < 2^quantumExp (log₂ |q|)`. -/
theorem round_error_lt_ulp (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧
      (r - q).abs < 2 ^ f.quantumExp (floorLog2 q.abs) := by
  obtain ⟨r, h1, h2⟩ := round_error_eq hf rm hq ho
  refine ⟨r, h1, ?_⟩
  rw [h2]
  have ha := abs_pos_of_ne hq
  have l1 := lo_le (f := f) ha
  have l2 := lt_hi (f := f) ha
  have hd := hi_sub_lo (f := f) (x := q.abs)
  unfold cellQ at hd
  rcases rmag_eq_lo_or_hi (f := f) (x := q.abs) rm (decide (q < 0)) with e | e <;> rw [e]
  · rw [abs_sub_of_le' l1]
    have : lo f q.abs ≠ q.abs ∨ lo f q.abs = q.abs := by grind
    grind
  · rw [abs_sub_of_le (Rat.le_of_lt l2)]
    -- `rmag = hi` only happens off the grid
    have : lo f q.abs ≠ q.abs := by
      intro h'
      have := rmag_of_onGrid hf ha ((lo_eq_iff hf ha).mp h') rm (decide (q < 0))
      grind
    have : lo f q.abs < q.abs := by grind
    grind

/-- **Half a spacing**: for the nearest modes, without overflow,
`|round q - q| ≤ 2^(quantumExp (log₂ |q|) - 1)`. -/
theorem round_error_le_half_ulp (hf : f.WF) {rm : RoundingMode}
    (hrm : rm = .nearestEven ∨ rm = .nearestAway) {q : Rat} (hq : q ≠ 0)
    (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧
      (r - q).abs ≤ 2 ^ (f.quantumExp (floorLog2 q.abs) - 1) := by
  obtain ⟨r, h1, h2⟩ := round_error_eq hf rm hq ho
  refine ⟨r, h1, ?_⟩
  rw [h2]
  have ha := abs_pos_of_ne hq
  have hN : NearestPick f q.abs (rmag f rm (decide (q < 0)) q.abs) := by
    rcases hrm with rfl | rfl
    · exact nearestPick_rmag_even _
    · exact nearestPick_rmag_away _
  have hd := nearestPick_dist ha hN
  have hs := hi_sub_lo (f := f) (x := q.abs)
  unfold cellQ at hs
  have e : (2 : Rat) ^ f.quantumExp (floorLog2 q.abs) =
      2 ^ (f.quantumExp (floorLog2 q.abs) - 1) + 2 ^ (f.quantumExp (floorLog2 q.abs) - 1) := by
    have := two_zpow_add (f.quantumExp (floorLog2 q.abs) - 1) 1
    rw [Int.sub_add_cancel, show (2 : Rat) ^ (1 : Int) = 2 from rfl] at this
    rw [this]; grind
  grind

/-! ## Normal range: relative bounds -/

theorem pow_sub_le_mul {x : Rat} (hx : 0 < x) (k : Int) :
    (2 : Rat) ^ (floorLog2 x - k) ≤ x * 2 ^ (-k) := by
  rw [Int.sub_eq_add_neg, two_zpow_add]
  exact Rat.mul_le_mul_of_nonneg_right (floorLog2_spec hx).1 (Rat.le_of_lt (RatPow.two_zpow_pos _))

/-- **Nearest, normal range**: `|round q - q| ≤ 2^(E - p) ≤ |q| · 2^(-p)`, `E = log₂ |q|`. -/
theorem round_error_normal_nearest (hf : f.WF) {rm : RoundingMode}
    (hrm : rm = .nearestEven ∨ rm = .nearestAway) {q : Rat} (hq : q ≠ 0)
    (hn : f.emin ≤ floorLog2 q.abs) (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧
      (r - q).abs ≤ 2 ^ (floorLog2 q.abs - f.p) ∧
      (2 : Rat) ^ (floorLog2 q.abs - f.p) ≤ q.abs * 2 ^ (-(f.p : Int)) := by
  obtain ⟨r, h1, h2⟩ := round_error_le_half_ulp hf hrm hq ho
  refine ⟨r, h1, ?_, pow_sub_le_mul (abs_pos_of_ne hq) _⟩
  rw [quantumExp_of_le hn] at h2
  rw [show floorLog2 q.abs - (f.p : Int) = floorLog2 q.abs - f.fracBits - 1 by
    have := fracBits_add_one hf; lia]
  exact h2

/-- **Directed (any) mode, normal range**: `|round q - q| < 2^(E - p + 1) ≤ |q| · 2^(1 - p)`. -/
theorem round_error_normal (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (hn : f.emin ≤ floorLog2 q.abs) (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧
      (r - q).abs < 2 ^ (floorLog2 q.abs - f.fracBits) ∧
      (2 : Rat) ^ (floorLog2 q.abs - f.fracBits) ≤ q.abs * 2 ^ (-(f.fracBits : Int)) := by
  obtain ⟨r, h1, h2⟩ := round_error_lt_ulp hf rm hq ho
  refine ⟨r, h1, ?_, pow_sub_le_mul (abs_pos_of_ne hq) _⟩
  rw [quantumExp_of_le hn] at h2
  exact h2

/-! ## Subnormal range: absolute bounds -/

/-- **Nearest, subnormal range**: `|round q - q| ≤ 2^(emin - p)`, half the subnormal spacing. -/
theorem round_error_subnormal_nearest (hf : f.WF) {rm : RoundingMode}
    (hrm : rm = .nearestEven ∨ rm = .nearestAway) {q : Rat} (hq : q ≠ 0)
    (hs : floorLog2 q.abs < f.emin) :
    ∃ r, (round f rm q).1.toRat? = some r ∧ (r - q).abs ≤ 2 ^ (f.emin - f.p) := by
  have ho : (round f rm q).2.overflow = false := by
    have ha := abs_pos_of_ne hq
    have := lt_pow_of_floorLog2_lt ha hs
    have h1 := RatPow.two_zpow_le_iff.mpr (show f.emin ≤ f.emax by exact emin_le_emax hf)
    have h2 := pow_emax_le_maxFiniteRat hf
    obtain ⟨be, m, -, -, -, -, ho, -⟩ := (round_cases hf rm hq).2 (by
      -- in the subnormal range the rounded magnitude is at most `2^emin`
      have ht := cellT_lt_sub (f := f) ha hs
      have hQ : cellQ f q.abs = f.minQuantumExp := quantumExp_of_lt hs
      have : rmag f rm (decide (q < 0)) q.abs ≤ 2 ^ f.emin := by
        have := rmag_le_hi (f := f) rm (decide (q < 0)) (x := q.abs)
        have hh : hi f q.abs ≤ 2 ^ (cellQ f q.abs + (f.fracBits : Nat)) :=
          (natMul_le_pow _).mpr (by lia)
        rw [hQ, show f.minQuantumExp + (f.fracBits : Nat) = f.emin by
          unfold Format.minQuantumExp; lia] at hh
        grind
      grind)
    exact ho
  obtain ⟨r, h1, h2⟩ := round_error_le_half_ulp hf hrm hq ho
  refine ⟨r, h1, ?_⟩
  rw [quantumExp_of_lt hs] at h2
  rw [show f.emin - (f.p : Int) = f.minQuantumExp - 1 by
    unfold Format.minQuantumExp; have := fracBits_add_one hf; lia]
  exact h2

/-- **Any mode, subnormal range**: `|round q - q| < 2^(emin - p + 1)`, the subnormal spacing. -/
theorem round_error_subnormal (hf : f.WF) (rm : RoundingMode) {q : Rat} (hq : q ≠ 0)
    (hs : floorLog2 q.abs < f.emin) (ho : (round f rm q).2.overflow = false) :
    ∃ r, (round f rm q).1.toRat? = some r ∧ (r - q).abs < 2 ^ f.minQuantumExp := by
  obtain ⟨r, h1, h2⟩ := round_error_lt_ulp hf rm hq ho
  rw [quantumExp_of_lt hs] at h2
  exact ⟨r, h1, h2⟩

end IEEEFloat

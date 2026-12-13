/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Monotone

@[expose] public section

/-!
# `round` is constant on rounding cells

* `round_fst_eq_of_rmag_eq`: nonzero rationals of the same sign with the same rounded
  magnitude round to the same value.
* `rmag_eq_of_same_cell`: two positive rationals strictly inside the same grid cell
  `(lo, hi)` have the same rounded magnitude in the directed modes and round-to-odd, and in
  the nearest modes when they lie strictly on the same side of the cell's midpoint.
* `round_fst_eq_of_same_cell`, `round_fst_eq_of_same_cell_nearest`: the signed versions.
* `round_down_eq_of_no_representable` (and `up`, `towardZero`): if no representable value
  lies in `[q₁, q₂]`, the directed roundings of `q₁` and `q₂` agree (this also covers the
  region beyond `maxFinite`).
-/

namespace IEEEFloat

open RatPow Grid

variable {f : Format}

/-- Nonzero rationals of the same sign with the same rounded magnitude give the same value. -/
theorem round_fst_eq_of_rmag_eq (hf : f.WF) (rm : RoundingMode) {q₁ q₂ : Rat} (h1 : q₁ ≠ 0)
    (h2 : q₂ ≠ 0) (hs : decide (q₁ < 0) = decide (q₂ < 0))
    (hr : rmag f rm (decide (q₁ < 0)) q₁.abs = rmag f rm (decide (q₂ < 0)) q₂.abs) :
    (round f rm q₁).1 = (round f rm q₂).1 := by
  have C1 := round_cases hf rm h1
  have C2 := round_cases hf rm h2
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q₁ < 0)) q₁.abs) with h | h
  · rw [C1.1 h, C2.1 (by rw [← hr]; exact h), hs]
  · exact eq_of_same_toRat hf (round_valid hf rm q₁) (round_valid hf rm q₂)
      (round_toRat?_eq hf rm h1 h) (round_toRat?_eq hf rm h2 (by rw [← hr]; exact h))
      (by rw [hr, hs]) (by rw [round_sign hf rm h1, round_sign hf rm h2, hs])

/-- Inside one open grid cell the rounded magnitude is constant: always for the directed modes
and round-to-odd, and for the nearest modes when both points are strictly on the same side of
the midpoint of the cell. -/
theorem rmag_eq_of_same_cell (hf : f.WF) (rm : RoundingMode) (neg : Bool) {x₁ x₂ : Rat}
    (h1 : 0 < x₁) (hlo : lo f x₁ < x₁) (h : x₁ ≤ x₂) (h2 : x₂ < hi f x₁)
    (hmid : rm = .nearestEven ∨ rm = .nearestAway →
      (x₁ - lo f x₁ < hi f x₁ - x₁ ↔ x₂ - lo f x₁ < hi f x₁ - x₂) ∧
      (hi f x₁ - x₁ < x₁ - lo f x₁ ↔ hi f x₁ - x₂ < x₂ - lo f x₁)) :
    rmag f rm neg x₁ = rmag f rm neg x₂ := by
  obtain ⟨elo, ehi, -, et⟩ := same_cell hf h1 h h2
  have n1 : lo f x₁ ≠ x₁ := by grind
  have n2 : lo f x₂ ≠ x₂ := by rw [elo]; grind
  cases rm
  · obtain ⟨a, b⟩ := hmid (Or.inl rfl)
    rw [rmag_nearestEven, rmag_nearestEven, elo, ehi, et]
    simp only [a, b]
  · obtain ⟨a, -⟩ := hmid (Or.inr rfl)
    rw [rmag_nearestAway, rmag_nearestAway, elo, ehi]
    simp only [a]
  · cases neg
    · rw [rmag_up_false, rmag_up_false]; simp only [n1, n2, ↓reduceIte, ehi]
    · rw [rmag_up_true, rmag_up_true, elo]
  · cases neg
    · rw [rmag_down_false, rmag_down_false, elo]
    · rw [rmag_down_true, rmag_down_true]; simp only [n1, n2, ↓reduceIte, ehi]
  · rw [rmag_towardZero, rmag_towardZero, elo]
  · rw [rmag_odd, rmag_odd]; simp only [n1, n2, false_or]; rw [et, elo, ehi]

/-- **Cell lemma (directed modes and odd)**: if `|q₁| ≤ |q₂|` lie strictly inside the same grid
cell and `q₁, q₂` have the same sign, then `round q₁ = round q₂` (as values) in the directed
modes and round-to-odd. -/
theorem round_fst_eq_of_same_cell (hf : f.WF) {rm : RoundingMode}
    (hrm : rm ≠ .nearestEven ∧ rm ≠ .nearestAway) {q₁ q₂ : Rat} (h1 : q₁ ≠ 0)
    (hs : decide (q₁ < 0) = decide (q₂ < 0)) (hlo : lo f q₁.abs < q₁.abs) (h : q₁.abs ≤ q₂.abs)
    (h2 : q₂.abs < hi f q₁.abs) : (round f rm q₁).1 = (round f rm q₂).1 := by
  have ha := abs_pos_of_ne h1
  have hq2 : q₂ ≠ 0 := by intro e; subst e; simp [Rat.abs] at h; grind
  apply round_fst_eq_of_rmag_eq hf rm h1 hq2 hs
  rw [← hs]
  exact rmag_eq_of_same_cell hf rm _ ha hlo h h2 (fun h' => by rcases h' with h' | h' <;> simp_all)

/-- **Cell lemma (nearest modes)**: as `round_fst_eq_of_same_cell`, for points strictly on the
same side of the midpoint `(lo + hi) / 2` of the cell. -/
theorem round_fst_eq_of_same_cell_nearest (hf : f.WF) (rm : RoundingMode) {q₁ q₂ : Rat}
    (h1 : q₁ ≠ 0) (hs : decide (q₁ < 0) = decide (q₂ < 0)) (hlo : lo f q₁.abs < q₁.abs)
    (h : q₁.abs ≤ q₂.abs) (h2 : q₂.abs < hi f q₁.abs)
    (hside : (q₂.abs < (lo f q₁.abs + hi f q₁.abs) / 2) ∨ ((lo f q₁.abs + hi f q₁.abs) / 2 < q₁.abs)) :
    (round f rm q₁).1 = (round f rm q₂).1 := by
  have ha := abs_pos_of_ne h1
  have hq2 : q₂ ≠ 0 := by intro e; subst e; simp [Rat.abs] at h; grind
  apply round_fst_eq_of_rmag_eq hf rm h1 hq2 hs
  rw [← hs]
  refine rmag_eq_of_same_cell hf rm _ ha hlo h h2 (fun _ => ?_)
  rcases hside with hside | hside <;> constructor <;> constructor <;> intro <;> grind

/-! ## Directed modes: intervals free of representable values -/

theorem isDown_of_no_representable {q₁ q₂ r : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) (hr : IsDown f q₂ r) : IsDown f q₁ r := by
  refine ⟨hr.1, ?_, fun y hy hy' => hr.2.2 y hy (Rat.le_trans hy' h)⟩
  rcases rat_lt_or_le r q₁ with h' | h'
  · exact Rat.le_of_lt h'
  · exact absurd ⟨h', hr.2.1⟩ (hno r hr.1)

theorem isUp_of_no_representable {q₁ q₂ r : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) (hr : IsUp f q₁ r) : IsUp f q₂ r := by
  refine ⟨hr.1, ?_, fun y hy hy' => hr.2.2 y hy (Rat.le_trans h hy')⟩
  rcases rat_lt_or_le q₂ r with h' | h'
  · exact Rat.le_of_lt h'
  · exact absurd ⟨hr.2.1, h'⟩ (hno r hr.1)

theorem sign_eq_of_no_representable (hf : f.WF) {q₁ q₂ : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) :
    q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ decide (q₁ < 0) = decide (q₂ < 0) := by
  have h0 := hno 0 (representable_zero hf)
  refine ⟨fun e => h0 ⟨by grind, by grind⟩, fun e => h0 ⟨by grind, by grind⟩, ?_⟩
  by_cases a : q₁ < 0 <;> by_cases b : q₂ < 0 <;> simp [a, b]
  · exact h0 ⟨Rat.le_of_lt a, by grind⟩
  · grind

/-- If no representable value lies in `[q₁, q₂]`, rounding down gives the same value. -/
theorem round_down_eq_of_no_representable (hf : f.WF) {q₁ q₂ : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) :
    (round f .down q₁).1 = (round f .down q₂).1 := by
  have R := round_down_spec hf
  obtain ⟨n1, n2, hs⟩ := sign_eq_of_no_representable hf h hno
  have hm := hno _ (representable_neg.mpr (representable_maxFiniteRat hf))
  rcases rat_lt_or_le q₂ (-f.maxFiniteRat) with c | c
  · show (round f .down q₁).1 = (round f .down q₂).1
    rw [R.overflow q₁ (by grind), R.overflow q₂ c]
  · have c1 : -f.maxFiniteRat ≤ q₁ := by
      false_or_by_contra; exact hm ⟨by grind, c⟩
    obtain ⟨r1, a1, b1⟩ := R.finite q₁ c1
    obtain ⟨r2, a2, b2⟩ := R.finite q₂ c
    exact eq_of_same_toRat hf (R.valid q₁) (R.valid q₂) a1 a2
      (b1.unique (isDown_of_no_representable h hno b2))
      (by rw [R.sign q₁ n1, R.sign q₂ n2, hs])

/-- If no representable value lies in `[q₁, q₂]`, rounding up gives the same value. -/
theorem round_up_eq_of_no_representable (hf : f.WF) {q₁ q₂ : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) :
    (round f .up q₁).1 = (round f .up q₂).1 := by
  have R := round_up_spec hf
  obtain ⟨n1, n2, hs⟩ := sign_eq_of_no_representable hf h hno
  have hm := hno _ (representable_maxFiniteRat hf)
  rcases rat_lt_or_le f.maxFiniteRat q₁ with c | c
  · show (round f .up q₁).1 = (round f .up q₂).1
    rw [R.overflow q₁ c, R.overflow q₂ (by grind)]
  · have c2 : q₂ ≤ f.maxFiniteRat := by
      false_or_by_contra; exact hm ⟨c, by grind⟩
    obtain ⟨r1, a1, b1⟩ := R.finite q₁ c
    obtain ⟨r2, a2, b2⟩ := R.finite q₂ c2
    exact eq_of_same_toRat hf (R.valid q₁) (R.valid q₂) a1 a2
      ((isUp_of_no_representable h hno b1).unique b2)
      (by rw [R.sign q₁ n1, R.sign q₂ n2, hs])

/-- If no representable value lies in `[q₁, q₂]`, rounding toward zero gives the same value. -/
theorem round_towardZero_eq_of_no_representable (hf : f.WF) {q₁ q₂ : Rat} (h : q₁ ≤ q₂)
    (hno : ∀ y, Representable f y → ¬ (q₁ ≤ y ∧ y ≤ q₂)) :
    (round f .towardZero q₁).1 = (round f .towardZero q₂).1 := by
  have R := round_towardZero_spec hf
  obtain ⟨n1, n2, hs⟩ := sign_eq_of_no_representable hf h hno
  obtain ⟨r1, a1, b1, c1⟩ := R.finite q₁
  obtain ⟨r2, a2, b2, c2⟩ := R.finite q₂
  refine eq_of_same_toRat hf (R.valid q₁) (R.valid q₂) a1 a2 ?_
    (by rw [R.sign q₁ n1, R.sign q₂ n2, hs])
  rcases rat_lt_or_le 0 q₁ with p | p
  · exact (b1 (Rat.le_of_lt p)).unique (isDown_of_no_representable h hno (b2 (by grind)))
  · have : q₂ < 0 := by
      by_cases a : q₂ < 0
      · exact a
      · have : q₁ < 0 := by grind
        simp [this, a] at hs
    exact (isUp_of_no_representable h hno (c1 p)).unique (c2 (Rat.le_of_lt this))

end IEEEFloat

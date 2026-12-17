/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Characterisation

@[expose] public section

/-!
# Monotonicity of `round`

`round f rm` is monotone in every mode (`round_mono`).  Results are compared in the extended
rationals `ExtRat` (`-∞ < finite values < +∞`; `round` never produces a NaN), via
`Value.toExt`.  For finite results this is the ordinary order of their rational values
(`round_toRat?_mono`).

The proof: the rounded magnitude `rmag` is monotone on positive rationals (inside a cell every
mode switches from the lower to the upper end at most once), so the signed unbounded rounding
`rnd` is monotone, and `round` is `rnd` followed by a monotone clamp to the range.
-/

namespace IEEEFloat

open RatPow Grid

/-- The extended rationals. -/
inductive ExtRat where
  | negInf
  | fin (q : Rat)
  | posInf
deriving DecidableEq, Repr

namespace ExtRat

/-- The order of the extended rationals. -/
def le : ExtRat → ExtRat → Prop
  | negInf, _ => True
  | _, posInf => True
  | fin a, fin b => a ≤ b
  | _, _ => False

instance : LE ExtRat := ⟨le⟩

theorem le_refl (a : ExtRat) : a ≤ a := by
  cases a <;> first | trivial | exact Rat.le_refl

theorem le_trans {a b c : ExtRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact Rat.le_trans h1 h2 | exact h1.elim |
    exact h2.elim

theorem fin_le_fin {a b : Rat} : (fin a ≤ fin b) ↔ a ≤ b := Iff.rfl

end ExtRat

variable {f : Format}

/-- A value as an extended rational: finite values by their rational value, `±∞`.  NaNs are
sent to `0` by convention; `round` never produces one (`round_not_nan`). -/
def Value.toExt : Value f → ExtRat
  | .finite s be m => .fin (Value.finite s be m : Value f).rat
  | .inf true => .negInf
  | .inf false => .posInf
  | .nan _ _ => .fin 0

theorem Value.toExt_of_toRat? {v : Value f} {r : Rat} (h : v.toRat? = some r) : v.toExt = .fin r := by
  cases v with
  | finite s be m => simp only [toExt, Value.rat, h]; rfl
  | inf _ => simp [Value.toRat?] at h
  | nan _ _ => simp [Value.toRat?] at h

namespace Grid

/-! ## Monotonicity of the rounded magnitude -/

theorem lo_le_rmag (rm : RoundingMode) (neg : Bool) {x : Rat} : lo f x ≤ rmag f rm neg x := by
  rcases rmag_eq_lo_or_hi (f := f) (x := x) rm neg with h | h <;> rw [h]
  · exact Rat.le_refl
  · have := hi_eq (f := f) (x := x); have := RatPow.two_zpow_pos (cellQ f x); grind

theorem rmag_le_hi (rm : RoundingMode) (neg : Bool) {x : Rat} : rmag f rm neg x ≤ hi f x := by
  rcases rmag_eq_lo_or_hi (f := f) (x := x) rm neg with h | h <;> rw [h]
  · have := hi_eq (f := f) (x := x); have := RatPow.two_zpow_pos (cellQ f x); grind
  · exact Rat.le_refl

/-- Two points of the same cell have the same cell data. -/
theorem same_cell (hf : f.WF) {x₁ x₂ : Rat} (h1 : 0 < x₁) (h : x₁ ≤ x₂) (h2 : x₂ < hi f x₁) :
    lo f x₂ = lo f x₁ ∧ hi f x₂ = hi f x₁ ∧ cellQ f x₂ = cellQ f x₁ ∧ cellT f x₂ = cellT f x₁ := by
  have hx2 : 0 < x₂ := by grind
  have a1 := le_lo hf hx2 (onGrid_lo (x := x₁) hf) (Rat.le_trans (lo_le h1) h)
  have a2 : lo f x₂ ≤ lo f x₁ := by
    rcases rat_lt_or_le 0 (lo f x₂) with hp | hp
    · rcases le_lo_or_hi_le hf h1 (onGrid_lo (x := x₂) hf) hp with h' | h'
      · exact h'
      · have := lo_le (f := f) hx2; grind
    · have := lo_nonneg (f := f) (x := x₁); grind
  have hlo : lo f x₂ = lo f x₁ := Rat.le_antisymm a2 a1
  have b1 := hi_le hf hx2 (onGrid_hi hf h1) h2
  have b2 := hi_le hf h1 (onGrid_hi hf hx2) (by have := lt_hi (f := f) hx2; grind)
  have hhi : hi f x₂ = hi f x₁ := Rat.le_antisymm b1 b2
  have hQ : cellQ f x₂ = cellQ f x₁ := by
    have e1 := hi_sub_lo (f := f) (x := x₁)
    have e2 := hi_sub_lo (f := f) (x := x₂)
    rw [hlo, hhi, e1] at e2
    have a := RatPow.two_zpow_le_iff.mp (show (2 : Rat) ^ cellQ f x₂ ≤ 2 ^ cellQ f x₁ by rw [e2]; exact Rat.le_refl)
    have b := RatPow.two_zpow_le_iff.mp (show (2 : Rat) ^ cellQ f x₁ ≤ 2 ^ cellQ f x₂ by rw [e2]; exact Rat.le_refl)
    lia
  refine ⟨hlo, hhi, hQ, ?_⟩
  have := hlo
  unfold lo at this
  rw [hQ, mul_pow_inj] at this
  exact_mod_cast this

/-- **The rounded magnitude is monotone** on positive rationals, in every mode. -/
theorem rmag_mono (hf : f.WF) (rm : RoundingMode) (neg : Bool) {x₁ x₂ : Rat} (h1 : 0 < x₁)
    (h : x₁ ≤ x₂) : rmag f rm neg x₁ ≤ rmag f rm neg x₂ := by
  have hx2 : 0 < x₂ := by grind
  rcases rat_lt_or_le x₂ (hi f x₁) with h2 | h2
  · obtain ⟨hlo, hhi, -, ht⟩ := same_cell hf h1 h h2
    have hl1 := lo_le (f := f) h1
    have hh1 := lt_hi (f := f) h1
    have hlh := hi_eq (f := f) (x := x₁)
    have hp := RatPow.two_zpow_pos (cellQ f x₁)
    cases rm
    · rw [rmag_nearestEven, rmag_nearestEven, hlo, hhi, ht]
      repeat' split
      all_goals first | exact Rat.le_refl | grind
    · rw [rmag_nearestAway, rmag_nearestAway, hlo, hhi]
      repeat' split
      all_goals first | exact Rat.le_refl | grind
    · cases neg
      · rw [rmag_up_false, rmag_up_false, hlo, hhi]
        repeat' split
        all_goals first | exact Rat.le_refl | grind
      · rw [rmag_up_true, rmag_up_true, hlo]; exact Rat.le_refl
    · cases neg
      · rw [rmag_down_false, rmag_down_false, hlo]; exact Rat.le_refl
      · rw [rmag_down_true, rmag_down_true, hlo, hhi]
        repeat' split
        all_goals first | exact Rat.le_refl | grind
    · rw [rmag_towardZero, rmag_towardZero, hlo]; exact Rat.le_refl
    · rw [rmag_odd, rmag_odd, hlo, hhi, ht]
      repeat' split
      all_goals first | exact Rat.le_refl | grind
  · have a := rmag_le_hi (f := f) rm neg (x := x₁)
    have b := le_lo hf hx2 (onGrid_hi hf h1) h2
    have c := lo_le_rmag (f := f) rm neg (x := x₂)
    exact Rat.le_trans a (Rat.le_trans b c)

end Grid

/-! ## Signed unbounded rounding and the clamp -/

/-- `round` with an unbounded exponent range above: `± rmag`, and `0` at `0`. -/
def Grid.rnd (f : Format) (rm : RoundingMode) (q : Rat) : Rat :=
  if q = 0 then 0 else Value.signRat (decide (q < 0)) * rmag f rm (decide (q < 0)) q.abs

/-- The clamp of a signed rounded value to the range, as an extended rational. -/
def Grid.clampExt (f : Format) (rm : RoundingMode) (x : Rat) : ExtRat :=
  if f.maxFiniteRat < x then (overflowValue f rm false).toExt
  else if x < -f.maxFiniteRat then (overflowValue f rm true).toExt
  else .fin x

theorem Grid.round_toExt (hf : f.WF) (rm : RoundingMode) (q : Rat) :
    (round f rm q).1.toExt = clampExt f rm (rnd f rm q) := by
  have hM := maxFiniteRat_pos hf
  unfold rnd clampExt
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, round_zero]
    have a : ¬ f.maxFiniteRat < 0 := by grind
    have b : ¬ (0 : Rat) < -f.maxFiniteRat := by grind
    simp only [a, b, ↓reduceIte]
    simp [Value.toExt, Value.zero, Value.rat, Value.toRat?, Value.sig]
  simp only [hq, ↓reduceIte]
  have C := round_cases hf rm hq
  have hr := rmag_nonneg (f := f) rm (decide (q < 0)) (x := q.abs)
  rcases rat_lt_or_le f.maxFiniteRat (rmag f rm (decide (q < 0)) q.abs) with h | h
  · rw [C.1 h]
    cases hs : decide (q < 0)
    · rw [hs] at h; rw [signRat_false_mul]; simp [h]
    · rw [hs] at h; rw [signRat_true_mul]
      have a : ¬ f.maxFiniteRat < -rmag f rm true q.abs := by grind
      have b : -rmag f rm true q.abs < -f.maxFiniteRat := by grind
      simp [a, b]
  · rw [Value.toExt_of_toRat? (round_toRat?_eq hf rm hq h)]
    cases hs : decide (q < 0) <;> rw [hs] at h hr
    · rw [signRat_false_mul]
      have a : ¬ f.maxFiniteRat < rmag f rm false q.abs := by grind
      have b : ¬ rmag f rm false q.abs < -f.maxFiniteRat := by grind
      simp [a, b]
    · rw [signRat_true_mul]
      have a : ¬ f.maxFiniteRat < -rmag f rm true q.abs := by grind
      have b : ¬ -rmag f rm true q.abs < -f.maxFiniteRat := by grind
      simp [a, b]

theorem Grid.rnd_mono (hf : f.WF) (rm : RoundingMode) {q₁ q₂ : Rat} (h : q₁ ≤ q₂) :
    rnd f rm q₁ ≤ rnd f rm q₂ := by
  unfold rnd
  have n1 := rmag_nonneg (f := f) rm (decide (q₁ < 0)) (x := q₁.abs)
  have n2 := rmag_nonneg (f := f) rm (decide (q₂ < 0)) (x := q₂.abs)
  by_cases h1 : q₁ = 0 <;> by_cases h2 : q₂ = 0 <;> simp only [h1, h2, ↓reduceIte]
  · exact Rat.le_refl
  · have : 0 < q₂ := by grind
    rw [signRat_of_pos this, signRat_false_mul]; rw [signRat_of_pos this] at n2; exact n2
  · have : q₁ < 0 := by grind
    rw [signRat_of_neg this, signRat_true_mul]; rw [signRat_of_neg this] at n1; grind
  · rcases rat_lt_or_le 0 q₁ with p1 | p1
    · have p2 : 0 < q₂ := by grind
      rw [signRat_of_pos p1, signRat_of_pos p2, signRat_false_mul, signRat_false_mul,
        abs_of_pos p1, abs_of_pos p2]
      exact rmag_mono hf rm false p1 h
    · have m1 : q₁ < 0 := by grind
      rw [signRat_of_neg m1, signRat_true_mul] at *
      rcases rat_lt_or_le q₂ 0 with m2 | m2
      · rw [signRat_of_neg m2, signRat_true_mul, abs_of_neg' m1, abs_of_neg' m2]
        have := rmag_mono hf rm true (x₁ := -q₂) (x₂ := -q₁) (by grind) (by grind)
        grind
      · have p2 : 0 < q₂ := by grind
        rw [signRat_of_pos p2, signRat_false_mul]; rw [signRat_of_pos p2] at n2; grind

theorem Grid.clampExt_mono (hf : f.WF) (rm : RoundingMode) {x y : Rat} (h : x ≤ y) :
    clampExt f rm x ≤ clampExt f rm y := by
  have hM := maxFiniteRat_pos hf
  have tA : ∀ z : Rat, -f.maxFiniteRat ≤ z → (overflowValue f rm true).toExt ≤ .fin z := by
    intro z hz
    cases rm <;> first | trivial |
      (show ExtRat.fin _ ≤ ExtRat.fin z
       rw [Value.toExt_of_toRat? (maxFinite_toRat? hf true)] at *
       exact ExtRat.fin_le_fin.mpr (by rw [signRat_true_mul]; exact hz)) |
      (simp only [overflowValue, ↓reduceIte]
       rw [Value.toExt_of_toRat? (maxFinite_toRat? hf true)]
       exact ExtRat.fin_le_fin.mpr (by rw [signRat_true_mul]; exact hz))
  have tB : ∀ z : Rat, z ≤ f.maxFiniteRat → .fin z ≤ (overflowValue f rm false).toExt := by
    intro z hz
    cases rm <;> first | trivial |
      (simp only [overflowValue, Bool.false_eq_true, ↓reduceIte]
       rw [Value.toExt_of_toRat? (maxFinite_toRat? hf false)]
       exact ExtRat.fin_le_fin.mpr (by rw [signRat_false_mul]; exact hz))
  have tAB := ExtRat.le_trans (tA 0 (by grind)) (tB 0 (by grind))
  unfold clampExt
  repeat' split
  all_goals first
    | exact ExtRat.le_refl _
    | exact tAB
    | exact tA _ (by grind)
    | exact tB _ (by grind)
    | exact ExtRat.fin_le_fin.mpr h
    | (exfalso; grind)

/-- **Monotonicity**: `q₁ ≤ q₂` implies `round q₁ ≤ round q₂` in the extended rationals, in
every rounding mode. -/
theorem round_mono (hf : f.WF) (rm : RoundingMode) {q₁ q₂ : Rat} (h : q₁ ≤ q₂) :
    (round f rm q₁).1.toExt ≤ (round f rm q₂).1.toExt := by
  rw [round_toExt hf, round_toExt hf]
  exact clampExt_mono hf rm (rnd_mono hf rm h)

/-- Monotonicity for finite results. -/
theorem round_toRat?_mono (hf : f.WF) (rm : RoundingMode) {q₁ q₂ r₁ r₂ : Rat} (h : q₁ ≤ q₂)
    (h1 : (round f rm q₁).1.toRat? = some r₁) (h2 : (round f rm q₂).1.toRat? = some r₂) :
    r₁ ≤ r₂ := by
  have := round_mono hf rm h
  rw [Value.toExt_of_toRat? h1, Value.toExt_of_toRat? h2] at this
  exact this

end IEEEFloat

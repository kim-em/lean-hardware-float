/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Theory.BitFields
public import IEEEFloat.Spec.Generic

@[expose] public section

/-!
# Float to integer: truncation and the specification form

Architecture-independent facts about `Spec.truncate`, `Spec.roundInt` and
the specification form `Spec.toIntRound? f rm lo hi` (`toInt?` in
`.towardZero`):

* `truncate` is truncation toward zero (`truncate_eq_iff`): for a finite
  value `q`, `t = truncate q` is the integer with `|t| ≤ |q| < |t| + 1`
  and the sign of `q` (or zero);
* `roundInt` keeps the sign: nonnegative for a positive-signed value,
  nonpositive for a negative-signed one (`roundInt_nonneg`,
  `roundInt_nonpos`), and the zeros round to `0` (`roundInt_zero`);
* `toIntRound? f rm lo hi a` is `some t` exactly for a finite `a` whose
  rounded integer `t` is in `[lo, hi]` (`toIntRound?_eq_some_iff`), and
  `none` exactly for a NaN, an infinity or a finite input whose rounded
  integer is out of range (`toIntRound?_eq_none_iff`).
-/

namespace IEEEFloat
namespace Spec

open RatPow

variable {f : Format}

/-! ## Truncation -/

private theorem truncate_rat_sign_false {v : Value f} (h : v.sign = false) : 0 ≤ v.rat := by
  rw [Ref.rat_eq, h]
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := v.sig)) (Rat.le_of_lt (two_zpow_pos v.qexp))
  simp [Value.signRat]; grind

private theorem truncate_rat_sign_true {v : Value f} (h : v.sign = true) : v.rat ≤ 0 := by
  rw [Ref.rat_eq, h]
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := v.sig)) (Rat.le_of_lt (two_zpow_pos v.qexp))
  simp [Value.signRat]; grind

/-- For a nonnegative value, truncation is the floor. -/
theorem truncate_of_nonneg {v : Value f} (h : 0 ≤ v.rat) : truncate f v = v.rat.floor := by
  unfold truncate
  cases hs : v.sign
  · rfl
  · have h0 : v.rat = 0 := Rat.le_antisymm (truncate_rat_sign_true hs) h
    simp [h0]; decide

/-- For a nonpositive value, truncation is `-⌊-q⌋` (the ceiling). -/
theorem truncate_of_nonpos {v : Value f} (h : v.rat ≤ 0) :
    truncate f v = -((-v.rat).floor) := by
  unfold truncate
  cases hs : v.sign
  · have h0 : v.rat = 0 := Rat.le_antisymm h (truncate_rat_sign_false hs)
    simp [h0]; decide
  · rfl

/-- The integer `t` is the truncation toward zero of the rational value `q`
of `v` exactly when `|t| ≤ |q| < |t| + 1` with `t` of the sign of `q`
(or zero); written without absolute values. -/
theorem truncate_eq_iff (v : Value f) (t : Int) :
    truncate f v = t ↔
      (0 ≤ v.rat ∧ 0 ≤ t ∧ (t : Rat) ≤ v.rat ∧ v.rat < t + 1) ∨
      (v.rat ≤ 0 ∧ t ≤ 0 ∧ v.rat ≤ t ∧ (t : Rat) < v.rat + 1) := by
  constructor
  · rintro rfl
    by_cases h : 0 ≤ v.rat
    · left
      rw [truncate_of_nonneg h]
      refine ⟨h, Rat.le_floor_iff.2 (by simpa using h), Rat.floor_le _, ?_⟩
      have := Rat.lt_floor_add_one v.rat; simpa using this
    · right
      have h' : v.rat ≤ 0 := Rat.le_of_lt (Rat.not_le.1 h)
      rw [truncate_of_nonpos h']
      have h1 := Rat.floor_le (-v.rat)
      have h2 := Rat.lt_floor_add_one (-v.rat)
      have h3 : (0 : Int) ≤ (-v.rat).floor := Rat.le_floor_iff.2 (by simp; grind)
      refine ⟨h', by omega, ?_, ?_⟩
      · rw [Rat.intCast_neg]; grind
      · rw [Rat.intCast_neg]; simp at h2; grind
  · rintro (⟨h, _, h1, h2⟩ | ⟨h, _, h1, h2⟩)
    · rw [truncate_of_nonneg h, floor_eq_of_bounds h1 h2]
    · rw [truncate_of_nonpos h]
      have : (-v.rat).floor = -t :=
        floor_eq_of_bounds (by rw [Rat.intCast_neg]; grind) (by rw [Rat.intCast_neg]; grind)
      omega

/-- Truncation of an exact integer value is that integer. -/
theorem truncate_of_rat_eq_int {v : Value f} {n : Int} (h : v.rat = n) : truncate f v = n := by
  rw [truncate_eq_iff, h]
  by_cases hn : 0 ≤ n
  · left
    have : (0 : Rat) ≤ n := by exact_mod_cast hn
    exact ⟨this, hn, Rat.le_refl, by grind⟩
  · right
    have : (n : Rat) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    exact ⟨this, by omega, Rat.le_refl, by grind⟩


/-! ## Rounding to an integer -/

theorem rat_nonneg_of_sign_false {v : Value f} (h : v.sign = false) : 0 ≤ v.rat :=
  truncate_rat_sign_false h

theorem rat_nonpos_of_sign_true {v : Value f} (h : v.sign = true) : v.rat ≤ 0 :=
  truncate_rat_sign_true h

theorem roundToInt_zero (rm : RoundingMode) (s : Bool) : roundToInt rm s 0 = 0 := by
  cases rm <;> cases s <;> decide +kernel

/-- A value with sign bit 0 rounds to a nonnegative integer, in every mode. -/
theorem roundInt_nonneg (rm : RoundingMode) {v : Value f} (h : v.sign = false) :
    0 ≤ roundInt f rm v := by
  have h0 := rat_nonneg_of_sign_false h
  cases rm <;> simp only [roundInt, h, Bool.false_eq_true, ite_false] <;> try omega
  rw [truncate_of_nonneg h0]; exact Rat.le_floor_iff.2 (by simpa using h0)

/-- A value with sign bit 1 rounds to a nonpositive integer, in every mode. -/
theorem roundInt_nonpos (rm : RoundingMode) {v : Value f} (h : v.sign = true) :
    roundInt f rm v ≤ 0 := by
  have h0 := rat_nonpos_of_sign_true h
  cases rm <;> simp only [roundInt, h, ite_true] <;> try omega
  rw [truncate_of_nonpos h0]
  have : (0 : Int) ≤ (-v.rat).floor := Rat.le_floor_iff.2 (by simp; grind)
  omega

/-- A zero rounds to `0` in every mode. -/
theorem roundInt_zero (rm : RoundingMode) (s : Bool) : roundInt f rm (Value.zero s) = 0 := by
  have h0 : (Value.finite s 0 0 : Value f).rat = 0 := by
    rw [Ref.rat_eq]; simp [Value.sig]
  unfold Value.zero
  cases rm <;> cases s <;> simp [roundInt, truncate, h0, Value.sign, roundToInt_zero] <;> decide

/-! ## The specification form -/

/-- `toIntRound?` returns `some t` exactly for a finite input whose rounded
integer `t` is in range. -/
theorem toIntRound?_eq_some_iff (rm : RoundingMode) (lo hi : Int) (a : Bits f) (t : Int) :
    toIntRound? f rm lo hi a = some t ↔
      a.isFinite = true ∧ roundInt f rm (decode a) = t ∧ lo ≤ t ∧ t ≤ hi := by
  unfold toIntRound?
  show _ ↔ (decode a).isFinite = true ∧ _
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, true_and]
    split
    · constructor
      · intro h; cases h; exact ⟨rfl, ‹_ ∧ _›⟩
      · rintro ⟨rfl, _⟩; rfl
    · constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact absurd h ‹_›
  | inf => simp [Value.isFinite]
  | nan => simp [Value.isFinite]

/-- `toIntRound?` returns `none` exactly for a NaN, an infinity, or a finite
input whose rounded integer is out of range. -/
theorem toIntRound?_eq_none_iff (rm : RoundingMode) (lo hi : Int) (a : Bits f) :
    toIntRound? f rm lo hi a = none ↔
      a.isNaN = true ∨ a.isInf = true ∨
      (a.isFinite = true ∧ (roundInt f rm (decode a) < lo ∨ hi < roundInt f rm (decode a))) := by
  unfold toIntRound?
  show _ ↔ (decode a).isNaN = true ∨ (decode a).isInf = true ∨ ((decode a).isFinite = true ∧ _)
  generalize decode a = v
  cases v with
  | finite =>
    simp only [Value.isFinite, Value.isNaN, Value.isInf, true_and]
    split
    · simp only [reduceCtorEq, false_iff, Bool.false_eq_true, false_or]; omega
    · simp only [true_iff, Bool.false_eq_true, false_or]; omega
  | inf => simp [Value.isInf]
  | nan => simp [Value.isNaN]

end Spec
end IEEEFloat

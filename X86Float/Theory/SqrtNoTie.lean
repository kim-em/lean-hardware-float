/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.SqrtNoTie
public import X86Float.Ref.Correct
public import X86Float.Spec.Bijection

@[expose] public section

/-! The pre-split module `X86Float.Theory.SqrtNoTie`: its architecture-neutral content is in `IEEEFloat.Theory.SqrtNoTie`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Spec.sqrtNoTieExp.eq_1
  trivial
namespace X86Float.Spec
export IEEEFloat.Spec (sqrtNoTie sqrtNoTieExp sqrtNoTie_E_bounds sqrtNoTie_cancel sqrtNoTie_core sqrtNoTie_midpoint sqrtNoTie_two_adic sqrtNoTie_value)
export IEEEFloat.Spec (sqrt_nearest_choose_cases sqrt_nearest_lo_lt sqrt_nearest_noHalf sqrt_nearest_round sqrt_nearest_roundBits sqrt_nearest_roundToInt sqrt_nearest_sqrtPos sqrtNoTieExp.eq_1)
end X86Float.Spec
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.sqrtNoTieExp.eq_def : type_of% (by have h : ∀ (x : Rat), @Eq.{1} Int (IEEEFloat.Spec.sqrtNoTieExp x) (IEEEFloat.Spec.sqrtNoTieExp x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Spec.sqrtNoTieExp); exact @h) := by intros; rfl
-- END GENERATED ALIASES

namespace X86Float
namespace Spec
open RatPow

/-- **Square root does not depend on the tie rule**: `sqrt` in ties-to-even
and in ties-to-away agree on every encoding, bits and flags.  (The nearest
branch of `Spec.sqrtChoose` never meets an exact tie by `sqrtNoTie`, and the
final rounding of the chosen root is never a tie either.) -/
theorem sqrt_nearestEven_eq_nearestAway (f : Format) (a : Bits f) :
    sqrt f .nearestEven a = sqrt f .nearestAway a := by
  simp only [Spec.sqrt_eq_legacy]; unfold Legacy.sqrt
  cases hp : NaN.propagate [a] with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := Ref.propagate_none hp a (by simp)
    simp only
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩
    · simp only
      split
      · rfl
      · rename_i hz
        cases s
        · simp only [Value.sign, Bool.false_eq_true, ite_false]
          have hsig := Ref.sig_ne_zero_of_not_isZero (f := f) (s := false) (be := be) (m := m)
            (by simpa using hz)
          have hpos : 0 < (Value.finite false be m : Value f).rat := by
            rw [Ref.rat_eq]
            simp only [Value.sign, Value.signRat]
            have : (0 : Rat) < (Value.finite false be m : Value f).sig := by
              exact_mod_cast Nat.pos_of_ne_zero hsig
            have := Rat.mul_pos this (two_zpow_pos (Value.finite false be m : Value f).qexp)
            grind
          rw [sqrt_nearest_sqrtPos f hpos]
        · rfl
    · rfl
    · rfl
    · simp [Value.isNaN] at ha

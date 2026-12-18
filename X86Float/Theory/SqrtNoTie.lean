/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.SqrtNoTie
public import X86Float.Ref.Correct
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Value

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Theory.SqrtNoTie`; this module has the x86-specific rest. -/

namespace X86Float
namespace SSE
open IEEEFloat.Spec
open RatPow

/-- **Square root does not depend on the tie rule**: `sqrt` in ties-to-even
and in ties-to-away agree on every encoding, bits and flags.  (The nearest
branch of `Spec.sqrtChoose` never meets an exact tie by `sqrtNoTie`, and the
final rounding of the chosen root is never a tie either.) -/
theorem sqrt_nearestEven_eq_nearestAway (f : Format) (a : Bits f) :
    Spec.sqrt x86Policy f .nearestEven a = Spec.sqrt x86Policy f .nearestAway a := by
  simp only [SSE.sqrt_eq_cases]
  cases hp : NaN.propagate [a] with
  | some r => rfl
  | none =>
    have ha : (decode a).isNaN = false := NaN.propagate_none hp a (by simp)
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

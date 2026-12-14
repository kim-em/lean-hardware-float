/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.Round
public import X86Float.Spec.Round

@[expose] public section

/-! The pre-split module `X86Float.Ref.Round`: its architecture-neutral content is in `IEEEFloat.Ref.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Ref.round.eq_1
  have := @IEEEFloat.Ref.roundBits.eq_1
  have := @IEEEFloat.Ref.roundDiv.eq_1
  have := @IEEEFloat.Ref.roundDiv.eq_2
  have := @IEEEFloat.Ref.roundDiv.eq_3
  have := @IEEEFloat.Ref.roundDiv.eq_4
  have := @IEEEFloat.Ref.roundDiv.eq_5
  have := @IEEEFloat.Ref.roundDiv.eq_6
  have := @IEEEFloat.Ref.log2.eq_1
  have := @IEEEFloat.Ref.scale.eq_1
  trivial
namespace X86Float.Ref
export IEEEFloat.Ref (log2 round roundBits roundDiv scale round.eq_1 roundBits.eq_1 roundDiv.eq_1)
export IEEEFloat.Ref (roundDiv.eq_2 roundDiv.eq_3 roundDiv.eq_4 roundDiv.eq_5 roundDiv.eq_6 log2.eq_1 scale.eq_1)
end X86Float.Ref
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Ref.log2.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Nat) (b_2 : Int), @Eq.{1} Int (IEEEFloat.Ref.log2 b_0 b_1 b_2) (IEEEFloat.Ref.log2 b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Ref.log2); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.round.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 b_4 : Nat) (b_5 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value b_0) IEEEFloat.Flags) (IEEEFloat.Ref.round b_0 b_1 b_2 b_3 b_4 b_5)     (IEEEFloat.Ref.round b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Ref.round); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.roundBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 b_4 : Nat) (b_5 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.Ref.roundBits b_0 b_1 b_2 b_3 b_4 b_5)     (IEEEFloat.Ref.roundBits b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Ref.roundBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.roundDiv.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 b_3 : Nat),   @Eq.{1} (Prod.{0, 0} Nat Bool) (IEEEFloat.Ref.roundDiv b_0 b_1 b_2 b_3) (IEEEFloat.Ref.roundDiv b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Ref.roundDiv); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Ref.scale.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Nat) (b_2 : Int),   @Eq.{1} (Prod.{0, 0} Nat Nat) (IEEEFloat.Ref.scale b_0 b_1 b_2) (IEEEFloat.Ref.scale b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Ref.scale); exact @h) := by intros; rfl
-- END GENERATED ALIASES

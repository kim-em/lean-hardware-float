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
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Ref.log2.eq_def : type_of% (by have h : ∀ (n d : Nat) (k : Int), @Eq.{1} Int (IEEEFloat.Ref.log2 n d k) (IEEEFloat.Ref.log2 n d k) := (by intros; rfl); (conv at h => ext n d k; rhs; delta IEEEFloat.Ref.log2); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Ref.round.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (n d : Nat) (k : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value f) IEEEFloat.Flags) (IEEEFloat.Ref.round f rm neg n d k)     (IEEEFloat.Ref.round f rm neg n d k) := (by intros; rfl); (conv at h => ext f rm neg n d k; rhs; delta IEEEFloat.Ref.round); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Ref.roundBits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (n d : Nat) (k : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.Ref.roundBits f rm neg n d k)     (IEEEFloat.Ref.roundBits f rm neg n d k) := (by intros; rfl); (conv at h => ext f rm neg n d k; rhs; delta IEEEFloat.Ref.roundBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Ref.roundDiv.eq_def : type_of% (by have h : ∀ (rm : IEEEFloat.RoundingMode) (neg : Bool) (N D : Nat),   @Eq.{1} (Prod.{0, 0} Nat Bool) (IEEEFloat.Ref.roundDiv rm neg N D) (IEEEFloat.Ref.roundDiv rm neg N D) := (by intros; rfl); (conv at h => ext rm neg N D; rhs; delta IEEEFloat.Ref.roundDiv); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Ref.scale.eq_def : type_of% (by have h : ∀ (n d : Nat) (s : Int), @Eq.{1} (Prod.{0, 0} Nat Nat) (IEEEFloat.Ref.scale n d s) (IEEEFloat.Ref.scale n d s) := (by intros; rfl); (conv at h => ext n d s; rhs; delta IEEEFloat.Ref.scale); exact @h) := by intros; rfl
-- END GENERATED ALIASES

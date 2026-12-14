/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.RoundNat
public import X86Float.Theory.RoundBasic

@[expose] public section

/-! The pre-split module `X86Float.Literal.RoundNat`: its architecture-neutral content is in `IEEEFloat.Literal.RoundNat`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.LitConv.divRound.eq_1
  have := @IEEEFloat.LitConv.divRound.eq_2
  have := @IEEEFloat.LitConv.divRound.eq_3
  have := @IEEEFloat.LitConv.divRound.eq_4
  have := @IEEEFloat.LitConv.divRound.eq_5
  have := @IEEEFloat.LitConv.divRound.eq_6
  have := @IEEEFloat.LitConv.log2Q.eq_1
  have := @IEEEFloat.LitConv.ratOf.eq_1
  have := @IEEEFloat.LitConv.roundQ.eq_1
  have := @IEEEFloat.LitConv.roundQBits.eq_1
  have := @IEEEFloat.LitConv.scale.eq_1
  have := @IEEEFloat.LitConv.tinyQ.eq_1
  trivial
namespace X86Float.LitConv
export IEEEFloat.LitConv (divRound log2Q ratOf roundQ roundQBits scale tinyQ divRound.eq_1)
export IEEEFloat.LitConv (divRound.eq_2 divRound.eq_3 divRound.eq_4 divRound.eq_5 divRound.eq_6 log2Q.eq_1 ratOf.eq_1 roundQ.eq_1)
export IEEEFloat.LitConv (roundQBits.eq_1 scale.eq_1 tinyQ.eq_1)
end X86Float.LitConv
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.divRound.eq_def : type_of% (by have h : ∀ (rm : IEEEFloat.RoundingMode) (neg : Bool) (N D : Nat),   @Eq.{1} (Prod.{0, 0} Nat Bool) (IEEEFloat.LitConv.divRound rm neg N D) (IEEEFloat.LitConv.divRound rm neg N D) := (by intros; rfl); (conv at h => ext rm neg N D; rhs; delta IEEEFloat.LitConv.divRound); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.log2Q.eq_def : type_of% (by have h : ∀ (n d : Nat) (k : Int), @Eq.{1} Int (IEEEFloat.LitConv.log2Q n d k) (IEEEFloat.LitConv.log2Q n d k) := (by intros; rfl); (conv at h => ext n d k; rhs; delta IEEEFloat.LitConv.log2Q); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.ratOf.eq_def : type_of% (by have h : ∀ (neg : Bool) (n d : Nat) (k : Int),   @Eq.{1} Rat (IEEEFloat.LitConv.ratOf neg n d k) (IEEEFloat.LitConv.ratOf neg n d k) := (by intros; rfl); (conv at h => ext neg n d k; rhs; delta IEEEFloat.LitConv.ratOf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.roundQ.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (n d : Nat) (k : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value f) IEEEFloat.Flags) (IEEEFloat.LitConv.roundQ f rm neg n d k)     (IEEEFloat.LitConv.roundQ f rm neg n d k) := (by intros; rfl); (conv at h => ext f rm neg n d k; rhs; delta IEEEFloat.LitConv.roundQ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.roundQBits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (n d : Nat) (k : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.LitConv.roundQBits f rm neg n d k)     (IEEEFloat.LitConv.roundQBits f rm neg n d k) := (by intros; rfl); (conv at h => ext f rm neg n d k; rhs; delta IEEEFloat.LitConv.roundQBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.scale.eq_def : type_of% (by have h : ∀ (n d : Nat) (s : Int), @Eq.{1} (Prod.{0, 0} Nat Nat) (IEEEFloat.LitConv.scale n d s) (IEEEFloat.LitConv.scale n d s) := (by intros; rfl); (conv at h => ext n d s; rhs; delta IEEEFloat.LitConv.scale); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.LitConv.tinyQ.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (n d : Nat) (k E : Int),   @Eq.{1} Bool (IEEEFloat.LitConv.tinyQ f rm neg n d k E) (IEEEFloat.LitConv.tinyQ f rm neg n d k E) := (by intros; rfl); (conv at h => ext f rm neg n d k E; rhs; delta IEEEFloat.LitConv.tinyQ); exact @h) := by intros; rfl
-- END GENERATED ALIASES

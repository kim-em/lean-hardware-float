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
set_option backward.proofsInPublic true in theorem X86Float.LitConv.divRound.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 b_3 : Nat),   @Eq.{1} (Prod.{0, 0} Nat Bool) (IEEEFloat.LitConv.divRound b_0 b_1 b_2 b_3)     (IEEEFloat.LitConv.divRound b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.LitConv.divRound); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.log2Q.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Nat) (b_2 : Int), @Eq.{1} Int (IEEEFloat.LitConv.log2Q b_0 b_1 b_2) (IEEEFloat.LitConv.log2Q b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.LitConv.log2Q); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.ratOf.eq_def : type_of% (by have h : ∀ (b_0 : Bool) (b_1 b_2 : Nat) (b_3 : Int),   @Eq.{1} Rat (IEEEFloat.LitConv.ratOf b_0 b_1 b_2 b_3) (IEEEFloat.LitConv.ratOf b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.LitConv.ratOf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.roundQ.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 b_4 : Nat) (b_5 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.roundQ b_0 b_1 b_2 b_3 b_4 b_5)     (IEEEFloat.LitConv.roundQ b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.LitConv.roundQ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.roundQBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 b_4 : Nat) (b_5 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.roundQBits b_0 b_1 b_2 b_3 b_4 b_5)     (IEEEFloat.LitConv.roundQBits b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.LitConv.roundQBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.scale.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Nat) (b_2 : Int),   @Eq.{1} (Prod.{0, 0} Nat Nat) (IEEEFloat.LitConv.scale b_0 b_1 b_2) (IEEEFloat.LitConv.scale b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.LitConv.scale); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.tinyQ.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 b_4 : Nat) (b_5 b_6 : Int),   @Eq.{1} Bool (IEEEFloat.LitConv.tinyQ b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (IEEEFloat.LitConv.tinyQ b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.LitConv.tinyQ); exact @h) := by intros; rfl
-- END GENERATED ALIASES

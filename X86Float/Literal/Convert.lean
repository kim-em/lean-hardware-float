/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Convert
public import X86Float.Literal.Spec
public import X86Float.Literal.RoundNat

@[expose] public section

/-! The pre-split module `X86Float.Literal.Convert`: its architecture-neutral content is in `IEEEFloat.Literal.Convert`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.LitConv.exactDec.eq_1
  have := @IEEEFloat.LitConv.ofDecimalImpl.eq_1
  have := @IEEEFloat.LitConv.ofHexImpl.eq_1
  have := @IEEEFloat.LitConv.overflowBits.eq_1
  have := @IEEEFloat.LitConv.tinyBits.eq_1
  have := @IEEEFloat.LitConv.tinyMant.eq_1
  have := @IEEEFloat.LitConv.tinyMant.eq_2
  have := @IEEEFloat.LitConv.tinyMant.eq_3
  have := @IEEEFloat.LitConv.tinyShift.eq_1
  trivial
namespace X86Float.LitConv
export IEEEFloat.LitConv (exactDec ofDecimalImpl ofHexImpl overflowBits tinyBits tinyMant tinyShift exactDec.eq_1)
export IEEEFloat.LitConv (ofDecimalImpl.eq_1 ofHexImpl.eq_1 overflowBits.eq_1 tinyBits.eq_1 tinyMant.eq_1 tinyMant.eq_2 tinyMant.eq_3 tinyShift.eq_1)
end X86Float.LitConv
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.LitConv.exactDec.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.exactDec b_0 b_1 b_2 b_3)     (IEEEFloat.LitConv.exactDec b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.LitConv.exactDec); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.ofDecimalImpl.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.ofDecimalImpl b_0 b_1 b_2 b_3)     (IEEEFloat.LitConv.ofDecimalImpl b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.LitConv.ofDecimalImpl); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.ofHexImpl.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.ofHexImpl b_0 b_1 b_2 b_3)     (IEEEFloat.LitConv.ofHexImpl b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.LitConv.ofHexImpl); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.overflowBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.overflowBits b_0 b_1)     (IEEEFloat.LitConv.overflowBits b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.LitConv.overflowBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.tinyBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.LitConv.tinyBits b_0 b_1)     (IEEEFloat.LitConv.tinyBits b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.LitConv.tinyBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.tinyMant.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode), @Eq.{1} Nat (IEEEFloat.LitConv.tinyMant b_0) (IEEEFloat.LitConv.tinyMant b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.LitConv.tinyMant); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.LitConv.tinyShift.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.LitConv.tinyShift b_0) (IEEEFloat.LitConv.tinyShift b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.LitConv.tinyShift); exact @h) := by intros; rfl
-- END GENERATED ALIASES

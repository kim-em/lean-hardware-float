/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Spec
public import X86Float.Spec.Round

@[expose] public section

/-! The pre-split module `X86Float.Literal.Spec`: its architecture-neutral content is in `IEEEFloat.Literal.Spec`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.ofDecimal.eq_1
  have := @IEEEFloat.ofHex.eq_1
  trivial
namespace X86Float
export IEEEFloat (ofDecimal ofHex ofDecimal.eq_1 ofHex.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.ofDecimal.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.ofDecimal b_0 b_1 b_2 b_3)     (IEEEFloat.ofDecimal b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ofDecimal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ofHex.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Nat) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.ofHex b_0 b_1 b_2 b_3)     (IEEEFloat.ofHex b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ofHex); exact @h) := by intros; rfl
-- END GENERATED ALIASES

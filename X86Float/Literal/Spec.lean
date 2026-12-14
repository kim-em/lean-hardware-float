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
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.ofDecimal.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (m : Nat) (e : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.ofDecimal f rm m e) (IEEEFloat.ofDecimal f rm m e) := (by intros; rfl); (conv at h => ext f rm m e; rhs; delta IEEEFloat.ofDecimal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.ofHex.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (m : Nat) (e : Int),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.ofHex f rm m e) (IEEEFloat.ofHex f rm m e) := (by intros; rfl); (conv at h => ext f rm m e; rhs; delta IEEEFloat.ofHex); exact @h) := by intros; rfl
-- END GENERATED ALIASES

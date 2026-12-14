/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Value
public import X86Float.Spec.Ops
public import X86Float.Literal.Spec

@[expose] public section

/-! The pre-split module `X86Float.Literal.Value`: its architecture-neutral content is in `IEEEFloat.Literal.Value`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.decimalValue.eq_1
  have := @IEEEFloat.Literal.hexValue.eq_1
  have := @IEEEFloat.Literal.readSigned.eq_1
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (decimalValue hexValue readSigned readSigned_false_decimal readSigned_false_hex decimalValue.eq_1 hexValue.eq_1 readSigned.eq_1)
end X86Float.Literal
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.decimalValue.eq_def : type_of% (by have h : ∀ (m : Nat) (e : Int), @Eq.{1} Rat (IEEEFloat.Literal.decimalValue m e) (IEEEFloat.Literal.decimalValue m e) := (by intros; rfl); (conv at h => ext m e; rhs; delta IEEEFloat.Literal.decimalValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexValue.eq_def : type_of% (by have h : ∀ (m : Nat) (e : Int), @Eq.{1} Rat (IEEEFloat.Literal.hexValue m e) (IEEEFloat.Literal.hexValue m e) := (by intros; rfl); (conv at h => ext m e; rhs; delta IEEEFloat.Literal.hexValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.readSigned.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (neg : Bool) (q : Rat),   @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Literal.readSigned f neg q) (IEEEFloat.Literal.readSigned f neg q) := (by intros; rfl); (conv at h => ext f neg q; rhs; delta IEEEFloat.Literal.readSigned); exact @h) := by intros; rfl
-- END GENERATED ALIASES

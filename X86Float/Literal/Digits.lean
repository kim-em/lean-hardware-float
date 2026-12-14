/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Digits

@[expose] public section

/-! The pre-split module `X86Float.Literal.Digits`: its architecture-neutral content is in `IEEEFloat.Literal.Digits`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.NoDigitStart.eq_1
  have := @IEEEFloat.Literal.NoDigitStart.eq_2
  have := @IEEEFloat.Literal.digitsW.eq_1
  have := @IEEEFloat.Literal.digitsW.eq_2
  have := @IEEEFloat.Literal.digitsW.eq_def
  have := @IEEEFloat.Literal.numDigitsAux.eq_1
  have := @IEEEFloat.Literal.numDigitsAux.eq_2
  have := @IEEEFloat.Literal.numDigitsAux.eq_def
  have := @IEEEFloat.Literal.ofDigits.eq_1
  have := @IEEEFloat.Literal.spanDigits.eq_1
  have := @IEEEFloat.Literal.spanDigits.eq_2
  have := @IEEEFloat.Literal.spanDigits.eq_def
  have := @IEEEFloat.Literal.charVal.eq_1
  have := @IEEEFloat.Literal.digitChar.eq_1
  have := @IEEEFloat.Literal.digitChars.eq_1
  have := @IEEEFloat.Literal.natChars.eq_1
  have := @IEEEFloat.Literal.numDigits.eq_1
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (NoDigitStart charVal charVal_digitChar charVal_digitChar_aux digitChar digitChars digitsW digitsW_lt)
export IEEEFloat.Literal (foldl_lt length_digitsW lt_pow_iff_numDigits_le lt_pow_numDigits natChars numDigits numDigitsAux numDigitsAux_spec)
export IEEEFloat.Literal (numDigits_pos ofDigits ofDigits_append_single ofDigits_digitsW ofDigits_lt ofDigits_natChars_aux spanDigits spanDigits_map)
export IEEEFloat.Literal (NoDigitStart.eq_1 NoDigitStart.eq_2 digitsW.eq_1 digitsW.eq_2 digitsW.eq_def numDigitsAux.eq_1 numDigitsAux.eq_2 numDigitsAux.eq_def)
export IEEEFloat.Literal (ofDigits.eq_1 spanDigits.eq_1 spanDigits.eq_2 spanDigits.eq_def charVal.eq_1 digitChar.eq_1 digitChars.eq_1 natChars.eq_1)
export IEEEFloat.Literal (numDigits.eq_1)
end X86Float.Literal
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.NoDigitStart.eq_def : type_of% (by have h : ∀ (base : Nat) (b_1 : List.{0} Char),   @Eq.{1} Prop (IEEEFloat.Literal.NoDigitStart base b_1) (IEEEFloat.Literal.NoDigitStart base b_1) := (by intros; rfl); (conv at h => ext base b_1; rhs; delta IEEEFloat.Literal.NoDigitStart); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.charVal.eq_def : type_of% (by have h : ∀ (base : Nat) (c : Char),   @Eq.{1} (Option.{0} Nat) (IEEEFloat.Literal.charVal base c) (IEEEFloat.Literal.charVal base c) := (by intros; rfl); (conv at h => ext base c; rhs; delta IEEEFloat.Literal.charVal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.digitChar.eq_def : type_of% (by have h : ∀ (d : Nat), @Eq.{1} Char (IEEEFloat.Literal.digitChar d) (IEEEFloat.Literal.digitChar d) := (by intros; rfl); (conv at h => ext d; rhs; delta IEEEFloat.Literal.digitChar); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.digitChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.digitChars IEEEFloat.Literal.digitChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.digitChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.natChars.eq_def : type_of% (by have h : ∀ (b n : Nat), @Eq.{1} (List.{0} Char) (IEEEFloat.Literal.natChars b n) (IEEEFloat.Literal.natChars b n) := (by intros; rfl); (conv at h => ext b n; rhs; delta IEEEFloat.Literal.natChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.numDigits.eq_def : type_of% (by have h : ∀ (b n : Nat), @Eq.{1} Nat (IEEEFloat.Literal.numDigits b n) (IEEEFloat.Literal.numDigits b n) := (by intros; rfl); (conv at h => ext b n; rhs; delta IEEEFloat.Literal.numDigits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.ofDigits.eq_def : type_of% (by have h : ∀ (b : Nat) (l : List.{0} Nat), @Eq.{1} Nat (IEEEFloat.Literal.ofDigits b l) (IEEEFloat.Literal.ofDigits b l) := (by intros; rfl); (conv at h => ext b l; rhs; delta IEEEFloat.Literal.ofDigits); exact @h) := by intros; rfl
-- END GENERATED ALIASES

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
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (NoDigitStart NoDigitStart.eq_1 NoDigitStart.eq_2 charVal charVal_digitChar charVal_digitChar_aux digitChar digitChars)
export IEEEFloat.Literal (digitsW digitsW.eq_1 digitsW.eq_2 digitsW.eq_def digitsW_lt foldl_lt length_digitsW lt_pow_iff_numDigits_le)
export IEEEFloat.Literal (lt_pow_numDigits natChars numDigits numDigitsAux numDigitsAux.eq_1 numDigitsAux.eq_2 numDigitsAux.eq_def numDigitsAux_spec)
export IEEEFloat.Literal (numDigits_pos ofDigits ofDigits.eq_1 ofDigits_append_single ofDigits_digitsW ofDigits_lt ofDigits_natChars_aux spanDigits)
export IEEEFloat.Literal (spanDigits.eq_1 spanDigits.eq_2 spanDigits.eq_def spanDigits_map)
end X86Float.Literal
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Digits

@[expose] public section

/-! The pre-split module `X86Float.Literal.Digits`: its architecture-neutral content is in `IEEEFloat.Literal.Digits`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Literal
export IEEEFloat.Literal (NoDigitStart charVal charVal_digitChar charVal_digitChar_aux digitChar digitChars digitsW digitsW_lt)
export IEEEFloat.Literal (foldl_lt length_digitsW lt_pow_iff_numDigits_le lt_pow_numDigits natChars numDigits numDigitsAux numDigitsAux_spec)
export IEEEFloat.Literal (numDigits_pos ofDigits ofDigits_append_single ofDigits_digitsW ofDigits_lt ofDigits_natChars_aux spanDigits spanDigits_map)
end X86Float.Literal
-- END GENERATED ALIASES

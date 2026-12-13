/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ParseCorrect
public import X86Float.Literal.Parse

@[expose] public section

/-! The pre-split module `X86Float.Literal.ParseCorrect`: its architecture-neutral content is in `IEEEFloat.Literal.ParseCorrect`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Parse
export IEEEFloat.Parse (NoDigitHead NoSignHead chars_longDouble_iff chars_ok_iff core_complete core_iff core_sound decimal_sound)
export IEEEFloat.Parse (expPart_head foldl_step foldl_step_zero hex_sound isDigit_X isDigit_dot isDigit_minus isDigit_plus)
export IEEEFloat.Parse (isDigit_x isHexPrefix_false isHexPrefix_true ne_of_isDigit noDigitHead_suffix noSignHead_append noSignHead_of_digits noSignHead_of_floatingConstant)
export IEEEFloat.Parse (noX_digits noX_exp noX_suffix scanBody_frac scanBody_int scanBody_sound scanDigits_append scanDigits_split)
export IEEEFloat.Parse (scanExp_complete scanExp_sound scanExp_suffix scanSign_complete scanSign_sound scanSuffix_long scanSuffix_ok suffixOpt_cases)
end X86Float.Parse
namespace X86Float
export IEEEFloat (parseCFloat_error parseCFloat_longDouble_iff parseCFloat_ok_iff parseSigned_ok_iff)
end X86Float
-- END GENERATED ALIASES

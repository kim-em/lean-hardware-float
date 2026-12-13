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
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.CType.toSuffix.eq_1
  have := @IEEEFloat.CType.toSuffix.eq_2
  have := @IEEEFloat.Grammar.SignOpt.eq_1
  have := @IEEEFloat.Grammar.SuffixOpt.eq_1
  have := @IEEEFloat.Grammar.SuffixOpt.eq_2
  have := @IEEEFloat.Grammar.SuffixOpt.eq_3
  have := @IEEEFloat.Grammar.SuffixOpt.eq_4
  have := @IEEEFloat.Grammar.SuffixOpt.eq_def
  have := @IEEEFloat.Parse.NoDigitHead.eq_1
  have := @IEEEFloat.Parse.NoDigitHead.eq_2
  have := @IEEEFloat.Parse.NoSignHead.eq_1
  have := @IEEEFloat.Parse.NoSignHead.eq_2
  have := @IEEEFloat.Parse.core.eq_1
  have := @IEEEFloat.Parse.decimal.eq_1
  have := @IEEEFloat.Parse.hex.eq_1
  have := @IEEEFloat.Parse.isHexPrefix.eq_1
  have := @IEEEFloat.Parse.isHexPrefix.eq_2
  have := @IEEEFloat.Parse.isHexPrefix.eq_def
  have := @IEEEFloat.Parse.scanExp.eq_1
  have := @IEEEFloat.Parse.scanExp.eq_2
  have := @IEEEFloat.Parse.scanSign.eq_1
  have := @IEEEFloat.Parse.scanSign.eq_2
  have := @IEEEFloat.Parse.scanSuffix.eq_1
  have := @IEEEFloat.Parse.scanSuffix.eq_2
  have := @IEEEFloat.Parse.scanSuffix.eq_3
  trivial
namespace X86Float.CType
export IEEEFloat.CType (toSuffix.eq_1 toSuffix.eq_2)
end X86Float.CType
namespace X86Float.Grammar
export IEEEFloat.Grammar (SignOpt.eq_1 SuffixOpt.eq_1 SuffixOpt.eq_2 SuffixOpt.eq_3 SuffixOpt.eq_4 SuffixOpt.eq_def)
end X86Float.Grammar
namespace X86Float.Parse
export IEEEFloat.Parse (NoDigitHead NoDigitHead.eq_1 NoDigitHead.eq_2 NoSignHead NoSignHead.eq_1 NoSignHead.eq_2 chars_longDouble_iff chars_ok_iff)
export IEEEFloat.Parse (core.eq_1 core_complete core_iff core_sound decimal.eq_1 decimal_sound expPart_head foldl_step)
export IEEEFloat.Parse (foldl_step_zero hex.eq_1 hex_sound isDigit_X isDigit_dot isDigit_minus isDigit_plus isDigit_x)
export IEEEFloat.Parse (isHexPrefix.eq_1 isHexPrefix.eq_2 isHexPrefix.eq_def isHexPrefix_false isHexPrefix_true ne_of_isDigit noDigitHead_suffix noSignHead_append)
export IEEEFloat.Parse (noSignHead_of_digits noSignHead_of_floatingConstant noX_digits noX_exp noX_suffix scanBody_frac scanBody_int scanBody_sound)
export IEEEFloat.Parse (scanDigits_append scanDigits_split scanExp.eq_1 scanExp.eq_2 scanExp_complete scanExp_sound scanExp_suffix scanSign.eq_1)
export IEEEFloat.Parse (scanSign.eq_2 scanSign_complete scanSign_sound scanSuffix.eq_1 scanSuffix.eq_2 scanSuffix.eq_3 scanSuffix_long scanSuffix_ok)
export IEEEFloat.Parse (suffixOpt_cases)
end X86Float.Parse
namespace X86Float
export IEEEFloat (parseCFloat_error parseCFloat_longDouble_iff parseCFloat_ok_iff parseSigned_ok_iff)
end X86Float
-- END GENERATED ALIASES

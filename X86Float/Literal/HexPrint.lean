/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.HexPrint
public import X86Float.Literal.Digits
public import X86Float.Literal.Value
public import X86Float.Theory.RoundInterval

@[expose] public section

/-! The pre-split module `X86Float.Literal.HexPrint`: its architecture-neutral content is in `IEEEFloat.Literal.HexPrint`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.expChars.eq_1
  have := @IEEEFloat.Literal.hexSuffixChars.eq_1
  have := @IEEEFloat.Literal.infChars.eq_1
  have := @IEEEFloat.Literal.parseAfterFrac.eq_1
  have := @IEEEFloat.Literal.parseAfterFrac.eq_2
  have := @IEEEFloat.Literal.parseAfterLead.eq_1
  have := @IEEEFloat.Literal.parseAfterLead.eq_2
  have := @IEEEFloat.Literal.parseExp.eq_1
  have := @IEEEFloat.Literal.parseExp.eq_2
  have := @IEEEFloat.Literal.parseHexBody.eq_1
  have := @IEEEFloat.Literal.parseHexBody.eq_2
  have := @IEEEFloat.Literal.parseHexBody.eq_def
  have := @IEEEFloat.Literal.parseHexNum.eq_1
  have := @IEEEFloat.Literal.parseHexNum.eq_2
  have := @IEEEFloat.Literal.parseSpecial.eq_1
  have := @IEEEFloat.Literal.qnanChars.eq_1
  have := @IEEEFloat.Literal.snanChars.eq_1
  have := @IEEEFloat.Literal.splitSign.eq_1
  have := @IEEEFloat.Literal.splitSign.eq_2
  have := @IEEEFloat.Literal.strip16.eq_1
  have := @IEEEFloat.Literal.strip16.eq_2
  have := @IEEEFloat.Literal.strip16.eq_def
  have := @IEEEFloat.Literal.toHexNum.eq_1
  have := @IEEEFloat.decode.eq_1
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (HexNum decode_of_finite expChars expChars.eq_1 hexNumToBits hexNumToBits_toHexNum hexShift hexStringValue)
export IEEEFloat.Literal (hexStringValue_toHexString hexSuffixChars hexSuffixChars.eq_1 hexSuffixChars_false hexWidth infChars infChars.eq_1 instDecidableEqHexNum)
export IEEEFloat.Literal (instReprHexNum natCast_div_eq_iff noDigitStart_p parseAfterFrac parseAfterFrac.eq_1 parseAfterFrac.eq_2 parseAfterLead parseAfterLead.eq_1)
export IEEEFloat.Literal (parseAfterLead.eq_2 parseExp parseExp.eq_1 parseExp.eq_2 parseExp_expChars parseHexBody parseHexBody.eq_1 parseHexBody.eq_2)
export IEEEFloat.Literal (parseHexBody.eq_def parseHexChars parseHexChars_render parseHexChars_toHexChars parseHexNum parseHexNum.eq_1 parseHexNum.eq_2 parseHexNum_render)
export IEEEFloat.Literal (parseHexOutput parseHexOutput_toHexString parseNaN parseNaN_natChars parseNatDigits parseNatDigits_natChars parseSpecial parseSpecial.eq_1)
export IEEEFloat.Literal (parseSpecial_hex parseSpecial_inf parseSpecial_qnan parseSpecial_snan qnanChars qnanChars.eq_1 readSigned_exact readSigned_toHexNum)
export IEEEFloat.Literal (roundBits_toHexNum_value snanChars snanChars.eq_1 splitSign splitSign.eq_1 splitSign.eq_2 splitSign_signed strip16)
export IEEEFloat.Literal (strip16.eq_1 strip16.eq_2 strip16.eq_def strip16_spec toHexChars toHexNum toHexNum.eq_1 toHexNum_frac_lt)
export IEEEFloat.Literal (toHexNum_frac_value toHexNum_lead_lt toHexNum_magnitude toHexNum_render_eq toHexString toRat?_eq_hexNum_value)
end X86Float.Literal
namespace X86Float.Literal.HexNum
export IEEEFloat.Literal.HexNum (casesOn ctorIdx exp frac lead magnitude mk neg)
export IEEEFloat.Literal.HexNum (noConfusion noConfusionType rec recOn render value)
end X86Float.Literal.HexNum
namespace X86Float.Literal.HexNum.mk
export IEEEFloat.Literal.HexNum.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Literal.HexNum.mk
namespace X86Float.Literal.instDecidableEqHexNum
export IEEEFloat.Literal.instDecidableEqHexNum (decEq)
end X86Float.Literal.instDecidableEqHexNum
namespace X86Float.Literal.instReprHexNum
export IEEEFloat.Literal.instReprHexNum (repr)
end X86Float.Literal.instReprHexNum
namespace X86Float
export IEEEFloat (decode.eq_1)
end X86Float
-- END GENERATED ALIASES

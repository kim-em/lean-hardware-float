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
namespace X86Float.Literal
export IEEEFloat.Literal (HexNum decode_of_finite expChars hexNumToBits hexNumToBits_toHexNum hexShift hexStringValue hexStringValue_toHexString)
export IEEEFloat.Literal (hexSuffixChars hexSuffixChars_false hexWidth infChars instDecidableEqHexNum instReprHexNum natCast_div_eq_iff noDigitStart_p)
export IEEEFloat.Literal (parseAfterFrac parseAfterLead parseExp parseExp_expChars parseHexBody parseHexChars parseHexChars_render parseHexChars_toHexChars)
export IEEEFloat.Literal (parseHexNum parseHexNum_render parseHexOutput parseHexOutput_toHexString parseNaN parseNaN_natChars parseNatDigits parseNatDigits_natChars)
export IEEEFloat.Literal (parseSpecial parseSpecial_hex parseSpecial_inf parseSpecial_qnan parseSpecial_snan qnanChars readSigned_exact readSigned_toHexNum)
export IEEEFloat.Literal (roundBits_toHexNum_value snanChars splitSign splitSign_signed strip16 strip16_spec toHexChars toHexNum)
export IEEEFloat.Literal (toHexNum_frac_lt toHexNum_frac_value toHexNum_lead_lt toHexNum_magnitude toHexNum_render_eq toHexString toRat?_eq_hexNum_value)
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
-- END GENERATED ALIASES

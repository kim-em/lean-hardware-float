/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Shortest
public import X86Float.Literal.HexPrint

@[expose] public section

/-! The pre-split module `X86Float.Literal.Shortest`: its architecture-neutral content is in `IEEEFloat.Literal.Shortest`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Literal
export IEEEFloat.Literal (CandSpec Decimal absDiff absValue absValue_nz candAt candAt_closest candAt_ne_none)
export IEEEFloat.Literal (candAt_none candAt_some core_facts decExp decExpChars decExp_spec decimalValue_nonneg decimalValue_zero)
export IEEEFloat.Literal (digitsW_ne_nil dyadic_grid encode_absValue_sign floor_grid grid_above grid_below grid_multiple inInterval_convex)
export IEEEFloat.Literal (instDecidableEqDecimal instReprDecimal magnitude magnitude_in magnitude_pos natCast_lt_of_mul_lt noDigitStart_dot noDigitStart_e)
export IEEEFloat.Literal (noDigitStart_sfx not_inInterval_of_le numDigits_lower out_facts parseAfterMantissa parseDecimalChars parseDecimalChars_render parseDecimalOutput)
export IEEEFloat.Literal (parseDecimalOutput_toShortestDecimal parseExpTail parseExpTail_render readDecimalString readDecimalString_toShortestDecimal readSigned_iff readSigned_toShortestDec roundBits_toShortestDec)
export IEEEFloat.Literal (roundLo_pos searchK searchK_ne_none searchK_spec shortestCore shortestCore_spec shortestCore_zero small_lt_pow)
export IEEEFloat.Literal (strip10 strip10_spec ten_zpow_add_nat ten_zpow_le_iff ten_zpow_le_two_zpow ten_zpow_lt_iff ten_zpow_pos ten_zpow_sub_nat)
export IEEEFloat.Literal (toRat?_eq_magnitude toShortestDec toShortestDec_closest toShortestDec_m toShortestDec_minimal toShortestDecimal)
end X86Float.Literal
namespace X86Float.Literal.CandSpec
export IEEEFloat.Literal.CandSpec (casesOn in_c mk near1 near2 rec recOn tie)
export IEEEFloat.Literal.CandSpec (which)
end X86Float.Literal.CandSpec
namespace X86Float.Literal.Decimal
export IEEEFloat.Literal.Decimal (casesOn ctorIdx e m magnitude mk neg noConfusion)
export IEEEFloat.Literal.Decimal (noConfusionType rec recOn render value)
end X86Float.Literal.Decimal
namespace X86Float.Literal.Decimal.mk
export IEEEFloat.Literal.Decimal.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Literal.Decimal.mk
namespace X86Float.Literal.instDecidableEqDecimal
export IEEEFloat.Literal.instDecidableEqDecimal (decEq)
end X86Float.Literal.instDecidableEqDecimal
namespace X86Float.Literal.instReprDecimal
export IEEEFloat.Literal.instReprDecimal (repr)
end X86Float.Literal.instReprDecimal
-- END GENERATED ALIASES

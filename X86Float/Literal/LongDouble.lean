/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Literal.Bridge
public import IEEEFloat.Literal.LongDouble

@[expose] public section

/-!
# The `long double` signed parser, for any format, under `X86Float.Literal`

The format-generic `long double` bridge lemmas live in
`IEEEFloat/Literal/LongDouble.lean`; this module re-exports them under
`X86Float.Literal`, where the x87 printers use them.
-/

namespace X86Float
namespace Literal

export IEEEFloat.Literal.Bridge (signedLiteralL signedLiteralL_ok_iff floatingConstant_retype suffixOpt_L decimalLiteralL? sigDigitsL decimalMagnitudeL decimalLiteralL?_strip signedLiteralL_decimal)

end Literal
end X86Float

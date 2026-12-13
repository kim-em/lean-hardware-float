/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.ErrorBounds
public import X86Float.Theory.Monotone

@[expose] public section

/-! The pre-split module `X86Float.Theory.ErrorBounds`: its architecture-neutral content is in `IEEEFloat.Theory.ErrorBounds`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Grid
export IEEEFloat.Grid (abs_signRat_sub)
end X86Float.Grid
namespace X86Float
export IEEEFloat (pow_sub_le_mul rmag_le_of_no_overflow round_error_eq round_error_le_half_ulp round_error_lt_ulp round_error_normal round_error_normal_nearest round_error_subnormal)
export IEEEFloat (round_error_subnormal_nearest)
end X86Float
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Log2

@[expose] public section

/-! The pre-split module `X86Float.Fast.Log2`: its architecture-neutral content is in `IEEEFloat.Fast.Log2`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Fast
export IEEEFloat.Fast (log2Step log2Step_spec log2U log2U_eq log2_eq_log2U nat_log2_lt4 nat_log2_split shr_toNat')
export IEEEFloat.Fast (toNat_log2U)
end X86Float.Fast
-- END GENERATED ALIASES

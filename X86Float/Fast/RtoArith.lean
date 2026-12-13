/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.RtoArith
public import X86Float.Fast.Round

@[expose] public section

/-! The pre-split module `X86Float.Fast.RtoArith`: its architecture-neutral content is in `IEEEFloat.Fast.RtoArith`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Fast
export IEEEFloat.Fast (divmod_of rto_add_even rto_sub_even)
end X86Float.Fast
-- END GENERATED ALIASES

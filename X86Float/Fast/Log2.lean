/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Log2

@[expose] public section

/-! The pre-split module `X86Float.Fast.Log2`: its architecture-neutral content is in `IEEEFloat.Fast.Log2`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.log2Step.eq_1
  have := @IEEEFloat.Fast.log2U.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (log2Step log2Step_spec log2U log2U_eq log2_eq_log2U nat_log2_lt4 nat_log2_split shr_toNat')
export IEEEFloat.Fast (toNat_log2U log2Step.eq_1 log2U.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Fast.log2Step.eq_def : type_of% @IEEEFloat.Fast.log2Step.eq_1 := @IEEEFloat.Fast.log2Step.eq_1
theorem X86Float.Fast.log2U.eq_def : type_of% @IEEEFloat.Fast.log2U.eq_1 := @IEEEFloat.Fast.log2U.eq_1
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Cells
public import X86Float.Theory.Monotone

@[expose] public section

/-! The pre-split module `X86Float.Theory.Cells`: its architecture-neutral content is in `IEEEFloat.Theory.Cells`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float
export IEEEFloat (isDown_of_no_representable isUp_of_no_representable rmag_eq_of_same_cell round_down_eq_of_no_representable round_fst_eq_of_rmag_eq round_fst_eq_of_same_cell round_fst_eq_of_same_cell_nearest round_towardZero_eq_of_no_representable)
export IEEEFloat (round_up_eq_of_no_representable sign_eq_of_no_representable)
end X86Float
-- END GENERATED ALIASES

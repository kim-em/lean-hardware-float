/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.RoundBasic
public import X86Float.Spec.Round
public import X86Float.Ref.Correct

@[expose] public section

/-! The pre-split module `X86Float.Theory.RoundBasic`: its architecture-neutral content is in `IEEEFloat.Theory.RoundBasic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Rat'
export IEEEFloat.Rat' (log2_eq_of_bounds)
end X86Float.Rat'
namespace X86Float
export IEEEFloat (cellRound cell_scale div_mul_eq_div_div div_pos_two_zpow div_two_zpow_lt div_two_zpow_lt_iff floor_toNat_le_roundToInt floor_toNat_lt_of_lt)
export IEEEFloat (floor_toNat_of_cell fracBits_int isTiny_signed lt_div_two_zpow_iff mul_two_zpow_ne_of_ne natCast_bounds_log2 natCast_half_split natCast_ne_of_cell)
export IEEEFloat (num_div_den_rat one_le_two_zpow_of_nonneg roundFinish roundFinish_overflow roundFinish_subnormal roundToInt_le_floor_toNat_add_one roundToInt_le_of_lt roundToInt_of_cell)
export IEEEFloat (round_eq_of_cell round_of_huge round_of_tiny round_pos round_signed signed signed_abs signed_ne_zero)
export IEEEFloat (signed_neg_iff tinyOf two_le_two_zpow_of_pos two_ne_zero_rat two_zpow_add two_zpow_le_div two_zpow_le_two_zpow two_zpow_le_two_zpow_iff)
export IEEEFloat (two_zpow_lt_two_zpow two_zpow_lt_two_zpow_iff two_zpow_natCast two_zpow_ne_zero two_zpow_neg_one two_zpow_pos two_zpow_sub)
end X86Float
-- END GENERATED ALIASES

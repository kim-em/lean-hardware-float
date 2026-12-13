/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Characterisation
public import X86Float.Theory.Representable

@[expose] public section

/-! The pre-split module `X86Float.Theory.Characterisation`: its architecture-neutral content is in `IEEEFloat.Theory.Characterisation`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.overflowValue.eq_1
  have := @IEEEFloat.overflowValue.eq_2
  have := @IEEEFloat.overflowValue.eq_3
  have := @IEEEFloat.overflowValue.eq_4
  have := @IEEEFloat.overflowValue.eq_5
  have := @IEEEFloat.overflowValue.eq_6
  trivial
namespace X86Float
export IEEEFloat (DownSpec FlagSpec IsDown IsNearest IsNeighbour IsUp NearestAwaySpec NearestEvenSpec)
export IEEEFloat (NearestPick OddSpec TowardZeroSpec UpSpec abs_lt_of_neg abs_of_neg' abs_of_signRat_pick cellQ_canon)
export IEEEFloat (dist_ge_of_onGrid eq_of_same_toRat isDown_lo isDown_maxFiniteRat isDown_neg isDown_of_neg isDown_zero isNearest_abs)
export IEEEFloat (isNearest_neg isNearest_of_pick isNearest_zero isNearest_zero_eq isNeighbour_abs isTiny_false_of_overflow isUp_neg isUp_of_neg)
export IEEEFloat (isUp_ru isUp_zero maxFinite_sig maxFinite_toRat? maxFinite_valid nearestPick_dist nearestPick_nonneg nearestPick_rmag_away)
export IEEEFloat (nearestPick_rmag_even nearest_overflow_iff not_representable_ge overflowThreshold_eq overflowValue.eq_1 overflowValue.eq_2 overflowValue.eq_3 overflowValue.eq_4)
export IEEEFloat (overflowValue.eq_5 overflowValue.eq_6 overflowValue_sign overflowValue_toRat?_ne overflowValue_valid pick_of_isNearest picks_tie round_down_spec)
export IEEEFloat (round_flagSpec round_lo_case round_nearestAway_spec round_nearestEven_spec round_nearest_core round_not_nan round_odd_spec round_ru_case)
export IEEEFloat (round_sign round_toRat?_eq round_towardZero_spec round_up_spec round_valid round_zero_toRat? sig_hi sig_lo)
export IEEEFloat (sig_of_toRat?_canon signRat_false_mul signRat_mul_eq_iff signRat_mul_signRat_mul signRat_of_neg signRat_of_pos signRat_true_mul tie_rmag_away)
export IEEEFloat (tie_rmag_even top_cell two_pow_sub_one_odd)
end X86Float
namespace X86Float.DownSpec
export IEEEFloat.DownSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.DownSpec (sign valid zero)
end X86Float.DownSpec
namespace X86Float.FlagSpec
export IEEEFloat.FlagSpec (casesOn denormal divByZero eq_round invalid mk overflow precision)
export IEEEFloat.FlagSpec (rec recOn underflow)
end X86Float.FlagSpec
namespace X86Float.Format
export IEEEFloat.Format (overflowThreshold)
end X86Float.Format
namespace X86Float.Grid
export IEEEFloat.Grid (abs_sub_of_le abs_sub_of_le' le_ru maxFiniteRat_lt_ru_iff maxFiniteRat_onGrid onGrid_ru pow_emax_succ_sub pow_le_of_onGrid_gt)
export IEEEFloat.Grid (pow_onGrid representable_maxFiniteRat representable_of_onGrid_nonneg rmag_down_true_eq rmag_up_false_eq ru ru_le ru_pos)
end X86Float.Grid
namespace X86Float.IsDown
export IEEEFloat.IsDown (unique)
end X86Float.IsDown
namespace X86Float.IsUp
export IEEEFloat.IsUp (unique)
end X86Float.IsUp
namespace X86Float.NearestAwaySpec
export IEEEFloat.NearestAwaySpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.NearestAwaySpec (sign valid zero)
end X86Float.NearestAwaySpec
namespace X86Float.NearestEvenSpec
export IEEEFloat.NearestEvenSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.NearestEvenSpec (sign valid zero)
end X86Float.NearestEvenSpec
namespace X86Float.OddSpec
export IEEEFloat.OddSpec (casesOn eq_round eq_round_flags finite mk rec recOn sign)
export IEEEFloat.OddSpec (valid zero)
end X86Float.OddSpec
namespace X86Float.Representable
export IEEEFloat.Representable (le_maxFiniteRat neg_maxFiniteRat_le onGrid_pos)
end X86Float.Representable
namespace X86Float.TowardZeroSpec
export IEEEFloat.TowardZeroSpec (casesOn eq_round eq_round_flags finite mk rec recOn sign)
export IEEEFloat.TowardZeroSpec (valid zero)
end X86Float.TowardZeroSpec
namespace X86Float.UpSpec
export IEEEFloat.UpSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.UpSpec (sign valid zero)
end X86Float.UpSpec
namespace X86Float.Value
export IEEEFloat.Value (eq_of_toRat?_eq)
end X86Float.Value
-- END GENERATED ALIASES

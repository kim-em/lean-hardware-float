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
  have := @IEEEFloat.DownSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.DownSpec.recOn.eq_1.{0}
  have := @IEEEFloat.FlagSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.FlagSpec.recOn.eq_1.{0}
  have := @IEEEFloat.Format.overflowThreshold.eq_1
  have := @IEEEFloat.Grid.ru.eq_1
  have := @IEEEFloat.IsDown.eq_1
  have := @IEEEFloat.IsNearest.eq_1
  have := @IEEEFloat.IsNeighbour.eq_1
  have := @IEEEFloat.IsUp.eq_1
  have := @IEEEFloat.NearestAwaySpec.casesOn.eq_1.{0}
  have := @IEEEFloat.NearestAwaySpec.recOn.eq_1.{0}
  have := @IEEEFloat.NearestEvenSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.NearestEvenSpec.recOn.eq_1.{0}
  have := @IEEEFloat.NearestPick.eq_1
  have := @IEEEFloat.OddSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.OddSpec.recOn.eq_1.{0}
  have := @IEEEFloat.TowardZeroSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.TowardZeroSpec.recOn.eq_1.{0}
  have := @IEEEFloat.UpSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.UpSpec.recOn.eq_1.{0}
  trivial
namespace X86Float
export IEEEFloat (DownSpec FlagSpec IsDown IsNearest IsNeighbour IsUp NearestAwaySpec NearestEvenSpec)
export IEEEFloat (NearestPick OddSpec TowardZeroSpec UpSpec abs_lt_of_neg abs_of_neg' abs_of_signRat_pick cellQ_canon)
export IEEEFloat (dist_ge_of_onGrid eq_of_same_toRat isDown_lo isDown_maxFiniteRat isDown_neg isDown_of_neg isDown_zero isNearest_abs)
export IEEEFloat (isNearest_neg isNearest_of_pick isNearest_zero isNearest_zero_eq isNeighbour_abs isTiny_false_of_overflow isUp_neg isUp_of_neg)
export IEEEFloat (isUp_ru isUp_zero maxFinite_sig maxFinite_toRat? maxFinite_valid nearestPick_dist nearestPick_nonneg nearestPick_rmag_away)
export IEEEFloat (nearestPick_rmag_even nearest_overflow_iff not_representable_ge overflowThreshold_eq overflowValue_sign overflowValue_toRat?_ne overflowValue_valid pick_of_isNearest)
export IEEEFloat (picks_tie round_down_spec round_flagSpec round_lo_case round_nearestAway_spec round_nearestEven_spec round_nearest_core round_not_nan)
export IEEEFloat (round_odd_spec round_ru_case round_sign round_toRat?_eq round_towardZero_spec round_up_spec round_valid round_zero_toRat?)
export IEEEFloat (sig_hi sig_lo sig_of_toRat?_canon signRat_false_mul signRat_mul_eq_iff signRat_mul_signRat_mul signRat_of_neg signRat_of_pos)
export IEEEFloat (signRat_true_mul tie_rmag_away tie_rmag_even top_cell two_pow_sub_one_odd overflowValue.eq_1 overflowValue.eq_2 overflowValue.eq_3)
export IEEEFloat (overflowValue.eq_4 overflowValue.eq_5 overflowValue.eq_6 IsDown.eq_1 IsNearest.eq_1 IsNeighbour.eq_1 IsUp.eq_1 NearestPick.eq_1)
end X86Float
namespace X86Float.DownSpec
export IEEEFloat.DownSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.DownSpec (sign valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.DownSpec
namespace X86Float.FlagSpec
export IEEEFloat.FlagSpec (casesOn denormal divByZero eq_round invalid mk overflow precision)
export IEEEFloat.FlagSpec (rec recOn underflow casesOn.eq_1 recOn.eq_1)
end X86Float.FlagSpec
namespace X86Float.Format
export IEEEFloat.Format (overflowThreshold overflowThreshold.eq_1)
end X86Float.Format
namespace X86Float.Grid
export IEEEFloat.Grid (abs_sub_of_le abs_sub_of_le' le_ru maxFiniteRat_lt_ru_iff maxFiniteRat_onGrid onGrid_ru pow_emax_succ_sub pow_le_of_onGrid_gt)
export IEEEFloat.Grid (pow_onGrid representable_maxFiniteRat representable_of_onGrid_nonneg rmag_down_true_eq rmag_up_false_eq ru ru_le ru_pos)
export IEEEFloat.Grid (ru.eq_1)
end X86Float.Grid
namespace X86Float.IsDown
export IEEEFloat.IsDown (unique)
end X86Float.IsDown
namespace X86Float.IsUp
export IEEEFloat.IsUp (unique)
end X86Float.IsUp
namespace X86Float.NearestAwaySpec
export IEEEFloat.NearestAwaySpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.NearestAwaySpec (sign valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.NearestAwaySpec
namespace X86Float.NearestEvenSpec
export IEEEFloat.NearestEvenSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.NearestEvenSpec (sign valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.NearestEvenSpec
namespace X86Float.OddSpec
export IEEEFloat.OddSpec (casesOn eq_round eq_round_flags finite mk rec recOn sign)
export IEEEFloat.OddSpec (valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.OddSpec
namespace X86Float.Representable
export IEEEFloat.Representable (le_maxFiniteRat neg_maxFiniteRat_le onGrid_pos)
end X86Float.Representable
namespace X86Float.TowardZeroSpec
export IEEEFloat.TowardZeroSpec (casesOn eq_round eq_round_flags finite mk rec recOn sign)
export IEEEFloat.TowardZeroSpec (valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.TowardZeroSpec
namespace X86Float.UpSpec
export IEEEFloat.UpSpec (casesOn eq_round eq_round_flags finite mk overflow rec recOn)
export IEEEFloat.UpSpec (sign valid zero casesOn.eq_1 recOn.eq_1)
end X86Float.UpSpec
namespace X86Float.Value
export IEEEFloat.Value (eq_of_toRat?_eq)
end X86Float.Value
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.DownSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.DownSpec.casesOn.eq_1.{u_1} := @IEEEFloat.DownSpec.casesOn.eq_1.{u_1}
theorem X86Float.DownSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.DownSpec.recOn.eq_1.{u_1} := @IEEEFloat.DownSpec.recOn.eq_1.{u_1}
theorem X86Float.FlagSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.FlagSpec.casesOn.eq_1.{u_1} := @IEEEFloat.FlagSpec.casesOn.eq_1.{u_1}
theorem X86Float.FlagSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.FlagSpec.recOn.eq_1.{u_1} := @IEEEFloat.FlagSpec.recOn.eq_1.{u_1}
theorem X86Float.Format.overflowThreshold.eq_def : type_of% @IEEEFloat.Format.overflowThreshold.eq_1 := @IEEEFloat.Format.overflowThreshold.eq_1
theorem X86Float.Grid.ru.eq_def : type_of% @IEEEFloat.Grid.ru.eq_1 := @IEEEFloat.Grid.ru.eq_1
theorem X86Float.IsDown.eq_def : type_of% @IEEEFloat.IsDown.eq_1 := @IEEEFloat.IsDown.eq_1
theorem X86Float.IsNearest.eq_def : type_of% @IEEEFloat.IsNearest.eq_1 := @IEEEFloat.IsNearest.eq_1
theorem X86Float.IsNeighbour.eq_def : type_of% @IEEEFloat.IsNeighbour.eq_1 := @IEEEFloat.IsNeighbour.eq_1
theorem X86Float.IsUp.eq_def : type_of% @IEEEFloat.IsUp.eq_1 := @IEEEFloat.IsUp.eq_1
theorem X86Float.NearestAwaySpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.NearestAwaySpec.casesOn.eq_1.{u_1} := @IEEEFloat.NearestAwaySpec.casesOn.eq_1.{u_1}
theorem X86Float.NearestAwaySpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.NearestAwaySpec.recOn.eq_1.{u_1} := @IEEEFloat.NearestAwaySpec.recOn.eq_1.{u_1}
theorem X86Float.NearestEvenSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.NearestEvenSpec.casesOn.eq_1.{u_1} := @IEEEFloat.NearestEvenSpec.casesOn.eq_1.{u_1}
theorem X86Float.NearestEvenSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.NearestEvenSpec.recOn.eq_1.{u_1} := @IEEEFloat.NearestEvenSpec.recOn.eq_1.{u_1}
theorem X86Float.NearestPick.eq_def : type_of% @IEEEFloat.NearestPick.eq_1 := @IEEEFloat.NearestPick.eq_1
theorem X86Float.OddSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.OddSpec.casesOn.eq_1.{u_1} := @IEEEFloat.OddSpec.casesOn.eq_1.{u_1}
theorem X86Float.OddSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.OddSpec.recOn.eq_1.{u_1} := @IEEEFloat.OddSpec.recOn.eq_1.{u_1}
theorem X86Float.TowardZeroSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.TowardZeroSpec.casesOn.eq_1.{u_1} := @IEEEFloat.TowardZeroSpec.casesOn.eq_1.{u_1}
theorem X86Float.TowardZeroSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.TowardZeroSpec.recOn.eq_1.{u_1} := @IEEEFloat.TowardZeroSpec.recOn.eq_1.{u_1}
theorem X86Float.UpSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.UpSpec.casesOn.eq_1.{u_1} := @IEEEFloat.UpSpec.casesOn.eq_1.{u_1}
theorem X86Float.UpSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.UpSpec.recOn.eq_1.{u_1} := @IEEEFloat.UpSpec.recOn.eq_1.{u_1}
-- END GENERATED ALIASES

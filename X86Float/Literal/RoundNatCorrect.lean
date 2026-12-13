/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.RoundNatCorrect
public import X86Float.Literal.RoundNat

@[expose] public section

/-! The pre-split module `X86Float.Literal.RoundNatCorrect`: its architecture-neutral content is in `IEEEFloat.Literal.RoundNatCorrect`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.LitConv.divRound.eq_1
  have := @IEEEFloat.LitConv.divRound.eq_2
  have := @IEEEFloat.LitConv.divRound.eq_3
  have := @IEEEFloat.LitConv.divRound.eq_4
  have := @IEEEFloat.LitConv.divRound.eq_5
  have := @IEEEFloat.LitConv.divRound.eq_6
  trivial
namespace X86Float.LitConv
export IEEEFloat.LitConv (divRound_inexact floor_toNat_natDiv le_div_iff_mul_le le_mul_two_zpow log2Q_eq mul_two_zpow_eq_iff mul_two_zpow_lt natDiv_bounds_log2)
export IEEEFloat.LitConv (natDiv_sub_floor roundQBits_eq_roundBits roundQ_eq_round roundToInt_natDiv scale_snd_pos scale_val scale_val_div tinyQ_eq)
export IEEEFloat.LitConv (divRound.eq_1 divRound.eq_2 divRound.eq_3 divRound.eq_4 divRound.eq_5 divRound.eq_6)
end X86Float.LitConv
-- END GENERATED ALIASES

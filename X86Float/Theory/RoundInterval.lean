/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.RoundInterval
public import X86Float.Spec.Round
public import X86Float.Spec.Bijection
public import X86Float.Spec.Ops

@[expose] public section

/-! The pre-split module `X86Float.Theory.RoundInterval`: its architecture-neutral content is in `IEEEFloat.Theory.RoundInterval`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.RoundInterval.qOf.eq_1
  have := @IEEEFloat.Value.Valid.eq_1
  have := @IEEEFloat.Value.Valid.eq_2
  have := @IEEEFloat.Value.Valid.eq_3
  have := @IEEEFloat.Value.lowerGapHalf.eq_1
  have := @IEEEFloat.Value.lowerGapHalf.eq_2
  have := @IEEEFloat.Value.lowerGapHalf.eq_def
  have := @IEEEFloat.Value.negate.eq_1
  have := @IEEEFloat.Value.negate.eq_2
  have := @IEEEFloat.Value.negate.eq_3
  have := @IEEEFloat.Value.roundClosed.eq_1
  have := @IEEEFloat.Value.roundHi.eq_1
  have := @IEEEFloat.Value.roundLo.eq_1
  trivial
namespace X86Float.RoundInterval.Fmt
export IEEEFloat.RoundInterval.Fmt (maxBExp_eq p_eq pow_p)
end X86Float.RoundInterval.Fmt
namespace X86Float.RoundInterval
export IEEEFloat.RoundInterval (NearEven bexp_neg decode_neg encode_negate eq_natNum_div_den eq_num_div_den floor_toNat_le frac_neg)
export IEEEFloat.RoundInterval (inInterval_scale inInterval_self le_natCast_of_add_half log2_eq log2_spec lt_floor_toNat_add_one mul_two_zpow_le_iff mul_two_zpow_lt_iff)
export IEEEFloat.RoundInterval (natCast_div_le_iff natCast_div_lt_iff natCast_le_of_le_add_half natCast_le_of_lt_add_one nearEven_roundToInt neg_neg neg_toNat negate_negate)
export IEEEFloat.RoundInterval (negate_valid num_toNat_pos pow_nat_ge_one qOf qOf.eq_1 qOf_eq_iff roundBits_eq_iff_round_eq roundBits_exact)
export IEEEFloat.RoundInterval (roundBits_fst roundBits_ne_eq_iff roundBits_ne_neg roundBits_zero roundToInt_ne_eq_iff round_ne_eq_iff round_ne_neg round_ne_valid)
export IEEEFloat.RoundInterval (round_neg_eq round_pos_eq round_pos_eq_finite_iff round_pos_facts round_sign_of_neg signMask_toNat sign_neg testBit_eq_div_mod)
export IEEEFloat.RoundInterval (two_zpow_add_nat two_zpow_eq two_zpow_le_iff two_zpow_lt_iff two_zpow_pos two_zpow_sub_nat two_zpow_sub_one zpow_add')
export IEEEFloat.RoundInterval (zpow_le_zpow zpow_le_zpow_iff zpow_lt_zpow zpow_lt_zpow_iff zpow_natCast' zpow_neg_natCast zpow_pos' zpow_sub')
end X86Float.RoundInterval
namespace X86Float.RoundInterval.NearEven
export IEEEFloat.RoundInterval.NearEven (le_add_half sub_half_le unique)
end X86Float.RoundInterval.NearEven
namespace X86Float.Value
export IEEEFloat.Value (Valid.eq_1 Valid.eq_2 Valid.eq_3 lowerGapHalf lowerGapHalf.eq_1 lowerGapHalf.eq_2 lowerGapHalf.eq_def negate)
export IEEEFloat.Value (negate.eq_1 negate.eq_2 negate.eq_3 roundClosed roundClosed.eq_1 roundHi roundHi.eq_1 roundLo)
export IEEEFloat.Value (roundLo.eq_1)
end X86Float.Value
namespace X86Float
export IEEEFloat (inInterval)
end X86Float
-- END GENERATED ALIASES

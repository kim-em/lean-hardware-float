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
  have := @IEEEFloat.RoundInterval.NearEven.eq_1
  have := @IEEEFloat.inInterval.eq_1
  trivial
namespace X86Float.RoundInterval.Fmt
export IEEEFloat.RoundInterval.Fmt (maxBExp_eq p_eq pow_p)
end X86Float.RoundInterval.Fmt
namespace X86Float.RoundInterval
export IEEEFloat.RoundInterval (NearEven bexp_neg decode_neg encode_negate eq_natNum_div_den eq_num_div_den floor_toNat_le frac_neg)
export IEEEFloat.RoundInterval (inInterval_scale inInterval_self le_natCast_of_add_half log2_eq log2_spec lt_floor_toNat_add_one mul_two_zpow_le_iff mul_two_zpow_lt_iff)
export IEEEFloat.RoundInterval (natCast_div_le_iff natCast_div_lt_iff natCast_le_of_le_add_half natCast_le_of_lt_add_one nearEven_roundToInt neg_neg neg_toNat negate_negate)
export IEEEFloat.RoundInterval (negate_valid num_toNat_pos pow_nat_ge_one qOf qOf_eq_iff roundBits_eq_iff_round_eq roundBits_exact roundBits_fst)
export IEEEFloat.RoundInterval (roundBits_ne_eq_iff roundBits_ne_neg roundBits_zero roundToInt_ne_eq_iff round_ne_eq_iff round_ne_neg round_ne_valid round_neg_eq)
export IEEEFloat.RoundInterval (round_pos_eq round_pos_eq_finite_iff round_pos_facts round_sign_of_neg signMask_toNat sign_neg testBit_eq_div_mod two_zpow_add_nat)
export IEEEFloat.RoundInterval (two_zpow_eq two_zpow_le_iff two_zpow_lt_iff two_zpow_pos two_zpow_sub_nat two_zpow_sub_one zpow_add' zpow_le_zpow)
export IEEEFloat.RoundInterval (zpow_le_zpow_iff zpow_lt_zpow zpow_lt_zpow_iff zpow_natCast' zpow_neg_natCast zpow_pos' zpow_sub' qOf.eq_1)
export IEEEFloat.RoundInterval (NearEven.eq_1)
end X86Float.RoundInterval
namespace X86Float.RoundInterval.NearEven
export IEEEFloat.RoundInterval.NearEven (le_add_half sub_half_le unique)
end X86Float.RoundInterval.NearEven
namespace X86Float.Value
export IEEEFloat.Value (lowerGapHalf negate roundClosed roundHi roundLo Valid.eq_1 Valid.eq_2 Valid.eq_3)
export IEEEFloat.Value (lowerGapHalf.eq_1 lowerGapHalf.eq_2 lowerGapHalf.eq_def negate.eq_1 negate.eq_2 negate.eq_3 roundClosed.eq_1 roundHi.eq_1)
export IEEEFloat.Value (roundLo.eq_1)
end X86Float.Value
namespace X86Float
export IEEEFloat (inInterval inInterval.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.RoundInterval.NearEven.eq_def : type_of% @IEEEFloat.RoundInterval.NearEven.eq_1 := @IEEEFloat.RoundInterval.NearEven.eq_1
theorem X86Float.RoundInterval.qOf.eq_def : type_of% @IEEEFloat.RoundInterval.qOf.eq_1 := @IEEEFloat.RoundInterval.qOf.eq_1
theorem X86Float.Value.roundClosed.eq_def : type_of% @IEEEFloat.Value.roundClosed.eq_1 := @IEEEFloat.Value.roundClosed.eq_1
theorem X86Float.Value.roundHi.eq_def : type_of% @IEEEFloat.Value.roundHi.eq_1 := @IEEEFloat.Value.roundHi.eq_1
theorem X86Float.Value.roundLo.eq_def : type_of% @IEEEFloat.Value.roundLo.eq_1 := @IEEEFloat.Value.roundLo.eq_1
theorem X86Float.inInterval.eq_def : type_of% @IEEEFloat.inInterval.eq_1 := @IEEEFloat.inInterval.eq_1
set_option linter.unusedVariables false in theorem X86Float.Value.negate.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.negate b_0 b_1)     (@IEEEFloat.Value.negate.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => IEEEFloat.Value b_0) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) => @IEEEFloat.Value.finite b_0 (Bool.not b_2) b_3 b_4)       (fun (b_2 : Bool) => @IEEEFloat.Value.inf b_0 (Bool.not b_2)) fun (b_2 : Bool) (b_3 : Nat) =>       @IEEEFloat.Value.nan b_0 (Bool.not b_2) b_3) := by intros; rfl
-- END GENERATED ALIASES

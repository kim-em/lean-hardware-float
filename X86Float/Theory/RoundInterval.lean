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
export IEEEFloat.Value (lowerGapHalf negate roundClosed roundHi roundLo lowerGapHalf.eq_1 lowerGapHalf.eq_2 lowerGapHalf.eq_def)
export IEEEFloat.Value (negate.eq_1 negate.eq_2 negate.eq_3 roundClosed.eq_1 roundHi.eq_1 roundLo.eq_1)
end X86Float.Value
namespace X86Float
export IEEEFloat (inInterval inInterval.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.RoundInterval.NearEven.eq_def : type_of% (by have h : ∀ (x : Rat) (n : Nat), @Eq.{1} Prop (IEEEFloat.RoundInterval.NearEven x n) (IEEEFloat.RoundInterval.NearEven x n) := (by intros; rfl); (conv at h => ext x n; rhs; delta IEEEFloat.RoundInterval.NearEven); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.RoundInterval.qOf.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (q : Rat), @Eq.{1} Int (IEEEFloat.RoundInterval.qOf f q) (IEEEFloat.RoundInterval.qOf f q) := (by intros; rfl); (conv at h => ext f q; rhs; delta IEEEFloat.RoundInterval.qOf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.negate.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.Value.negate f b_1) (@IEEEFloat.Value.negate f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.negate); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.roundClosed.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.roundClosed f v) (@IEEEFloat.Value.roundClosed f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.roundClosed); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.roundHi.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Rat (@IEEEFloat.Value.roundHi f v) (@IEEEFloat.Value.roundHi f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.roundHi); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.roundLo.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Rat (@IEEEFloat.Value.roundLo f v) (@IEEEFloat.Value.roundLo f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.roundLo); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.inInterval.eq_def : type_of% (by have h : ∀ (lo hi : Rat) (closed : Bool) (q : Rat),   @Eq.{1} Bool (IEEEFloat.inInterval lo hi closed q) (IEEEFloat.inInterval lo hi closed q) := (by intros; rfl); (conv at h => ext lo hi closed q; rhs; delta IEEEFloat.inInterval); exact @h) := by intros; rfl
-- END GENERATED ALIASES

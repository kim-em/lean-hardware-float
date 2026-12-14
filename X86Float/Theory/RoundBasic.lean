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
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.cellRound.eq_1
  have := @IEEEFloat.cellRound.eq_2
  have := @IEEEFloat.cellRound.eq_3
  have := @IEEEFloat.cellRound.eq_4
  have := @IEEEFloat.cellRound.eq_5
  have := @IEEEFloat.cellRound.eq_6
  have := @IEEEFloat.signed.eq_1
  have := @IEEEFloat.roundFinish.eq_1
  have := @IEEEFloat.tinyOf.eq_1
  trivial
namespace X86Float.Rat'
export IEEEFloat.Rat' (log2_eq_of_bounds)
end X86Float.Rat'
namespace X86Float
export IEEEFloat (cellRound cell_scale div_mul_eq_div_div div_pos_two_zpow div_two_zpow_lt div_two_zpow_lt_iff floor_toNat_le_roundToInt floor_toNat_lt_of_lt)
export IEEEFloat (floor_toNat_of_cell fracBits_int isTiny_signed lt_div_two_zpow_iff mul_two_zpow_ne_of_ne natCast_bounds_log2 natCast_half_split natCast_ne_of_cell)
export IEEEFloat (num_div_den_rat one_le_two_zpow_of_nonneg roundFinish roundFinish_overflow roundFinish_subnormal roundToInt_le_floor_toNat_add_one roundToInt_le_of_lt roundToInt_of_cell)
export IEEEFloat (round_eq_of_cell round_of_huge round_of_tiny round_pos round_signed signed signed_abs signed_ne_zero)
export IEEEFloat (signed_neg_iff tinyOf two_le_two_zpow_of_pos two_ne_zero_rat two_zpow_add two_zpow_le_div two_zpow_le_two_zpow two_zpow_le_two_zpow_iff)
export IEEEFloat (two_zpow_lt_two_zpow two_zpow_lt_two_zpow_iff two_zpow_natCast two_zpow_ne_zero two_zpow_neg_one two_zpow_pos two_zpow_sub cellRound.eq_1)
export IEEEFloat (cellRound.eq_2 cellRound.eq_3 cellRound.eq_4 cellRound.eq_5 cellRound.eq_6 signed.eq_1 roundFinish.eq_1 tinyOf.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.cellRound.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : Nat),   @Eq.{1} Nat (IEEEFloat.cellRound b_0 b_1 b_2) (IEEEFloat.cellRound b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.cellRound); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.roundFinish.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 : Nat) (b_4 : Int) (b_5 b_6 : Bool),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value b_0) IEEEFloat.Flags) (IEEEFloat.roundFinish b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (IEEEFloat.roundFinish b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.roundFinish); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.signed.eq_def : type_of% (by have h : ∀ (b_0 : Bool) (b_1 : Rat), @Eq.{1} Rat (IEEEFloat.signed b_0 b_1) (IEEEFloat.signed b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.signed); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.tinyOf.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 : Rat),   @Eq.{1} Bool (IEEEFloat.tinyOf b_0 b_1 b_2 b_3) (IEEEFloat.tinyOf b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.tinyOf); exact @h) := by intros; rfl
-- END GENERATED ALIASES

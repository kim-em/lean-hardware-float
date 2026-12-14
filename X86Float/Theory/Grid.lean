/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Grid
public import X86Float.Ref.Correct

@[expose] public section

/-! The pre-split module `X86Float.Theory.Grid`: its architecture-neutral content is in `IEEEFloat.Theory.Grid`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Format.minQuantumExp.eq_1
  have := @IEEEFloat.Format.maxFiniteRat.eq_1
  have := @IEEEFloat.Grid.cellQ.eq_1
  have := @IEEEFloat.Grid.cellT.eq_1
  have := @IEEEFloat.Grid.hi.eq_1
  have := @IEEEFloat.Grid.lo.eq_1
  have := @IEEEFloat.Grid.rmag.eq_1
  have := @IEEEFloat.OnGrid.eq_1
  trivial
namespace X86Float.Format
export IEEEFloat.Format (maxFiniteRat minQuantumExp minQuantumExp.eq_1 maxFiniteRat.eq_1)
end X86Float.Format
namespace X86Float.Grid.OnGrid
export IEEEFloat.Grid.OnGrid (canonical)
end X86Float.Grid.OnGrid
namespace X86Float.Grid
export IEEEFloat.Grid (abs_of_pos bias_eq canon_unique cellQ cellT cellT_cast cellT_def cellT_ge)
export IEEEFloat.Grid (cellT_lt cellT_lt_sub div_mul_pow emin_eq emin_le_emax fracBits_add_one frac_eq_zero_iff frac_lt_half_iff)
export IEEEFloat.Grid (half_lt_frac_iff hi hi_eq hi_le hi_pos hi_sub_eq hi_sub_lo le_lo)
export IEEEFloat.Grid (le_lo_or_hi_le le_log2_of_pow_le le_maxFiniteRat_of_onGrid lo lo_eq_iff lo_le lo_nonneg log2_le_of_lt_pow)
export IEEEFloat.Grid (log2_mono log2_pow lt_hi lt_pow_of_log2_lt maxFiniteRat_lt maxFiniteRat_pos minQuantumExp_le minQuantumExp_le_maxQuantumExp)
export IEEEFloat.Grid (mul_pow_inj mul_pow_le_iff mul_pow_lt_iff natMul_le_pow natMul_lt_pow natMul_pow_eq_shift natMul_pow_nonneg natMul_pow_pos)
export IEEEFloat.Grid (onGrid_hi onGrid_iff_natMul onGrid_lo onGrid_natMul onGrid_natMul_lt onGrid_neg onGrid_rmag onGrid_zero)
export IEEEFloat.Grid (one_le_fracBits p_eq pow_add_nat pow_emax_le_maxFiniteRat pow_le_natMul pow_le_of_le_log2 pow_le_pow_iff pow_lt_natMul)
export IEEEFloat.Grid (pow_lt_pow_iff pow_nonneg pow_pos pow_shift quantumExp_mono quantumExp_of_le quantumExp_of_lt rat_lt_or_le)
export IEEEFloat.Grid (rmag rmag_down_false rmag_down_true rmag_eq_lo_or_hi rmag_eq_self_iff rmag_nearestAway rmag_nearestEven rmag_nonneg)
export IEEEFloat.Grid (rmag_odd rmag_of_ite rmag_of_onGrid rmag_towardZero rmag_up_false rmag_up_true roundToInt_cases sub_lo_eq)
export IEEEFloat.Grid (two_pow_p cellQ.eq_1 cellT.eq_1 hi.eq_1 lo.eq_1 rmag.eq_1)
end X86Float.Grid
namespace X86Float
export IEEEFloat (OnGrid OnGrid.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.maxFiniteRat.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Rat (IEEEFloat.Format.maxFiniteRat f) (IEEEFloat.Format.maxFiniteRat f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.maxFiniteRat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.minQuantumExp.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Int (IEEEFloat.Format.minQuantumExp f) (IEEEFloat.Format.minQuantumExp f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.minQuantumExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.cellQ.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (x : Rat), @Eq.{1} Int (IEEEFloat.Grid.cellQ f x) (IEEEFloat.Grid.cellQ f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.Grid.cellQ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.cellT.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (x : Rat), @Eq.{1} Nat (IEEEFloat.Grid.cellT f x) (IEEEFloat.Grid.cellT f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.Grid.cellT); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.hi.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (x : Rat), @Eq.{1} Rat (IEEEFloat.Grid.hi f x) (IEEEFloat.Grid.hi f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.Grid.hi); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.lo.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (x : Rat), @Eq.{1} Rat (IEEEFloat.Grid.lo f x) (IEEEFloat.Grid.lo f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.Grid.lo); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.rmag.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (neg : Bool) (x : Rat),   @Eq.{1} Rat (IEEEFloat.Grid.rmag f rm neg x) (IEEEFloat.Grid.rmag f rm neg x) := (by intros; rfl); (conv at h => ext f rm neg x; rhs; delta IEEEFloat.Grid.rmag); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.OnGrid.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (x : Rat), @Eq.{1} Prop (IEEEFloat.OnGrid f x) (IEEEFloat.OnGrid f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.OnGrid); exact @h) := by intros; rfl
-- END GENERATED ALIASES

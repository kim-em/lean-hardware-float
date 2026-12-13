/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.U128
public import X86Float.Fast.Core

@[expose] public section

/-! The pre-split module `X86Float.Fast.U128`: its architecture-neutral content is in `IEEEFloat.Fast.U128`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.U128.toNat.eq_1
  have := @IEEEFloat.Fast.U128.add.eq_1
  have := @IEEEFloat.Fast.U128.ble.eq_1
  have := @IEEEFloat.Fast.U128.casesOn.eq_1.{0}
  have := @IEEEFloat.Fast.U128.ctorIdx.eq_1
  have := @IEEEFloat.Fast.U128.hi.eq_1
  have := @IEEEFloat.Fast.U128.lo.eq_1
  have := @IEEEFloat.Fast.U128.log2.eq_1
  have := @IEEEFloat.Fast.U128.lowNZ.eq_1
  have := @IEEEFloat.Fast.U128.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Fast.U128.mul64.eq_1
  have := @IEEEFloat.Fast.U128.noConfusion.eq_1.{0}
  have := @IEEEFloat.Fast.U128.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Fast.U128.oddify.eq_1
  have := @IEEEFloat.Fast.U128.recOn.eq_1.{0}
  have := @IEEEFloat.Fast.U128.shl1.eq_1
  have := @IEEEFloat.Fast.U128.shr.eq_1
  have := @IEEEFloat.Fast.U128.shrSticky.eq_1
  have := @IEEEFloat.Fast.U128.shrStickyF.eq_1
  have := @IEEEFloat.Fast.U128.sub.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (U128)
end X86Float.Fast
namespace X86Float.Fast.U128
export IEEEFloat.Fast.U128 (add add_toNat ble ble_eq casesOn ctorIdx hi isZero_eq)
export IEEEFloat.Fast.U128 (lo lo_toNat_of_lt log2 log2_eq lowNZ lowNZ_eq mask32 mask_toNat)
export IEEEFloat.Fast.U128 (mk mul32_lt mul64 mul64_toNat mul_split mul_toNat_of_lt noConfusion noConfusionType)
export IEEEFloat.Fast.U128 (oddify oddify_eq oddify_toNat rec recOn shl1 shl1_toNat shr)
export IEEEFloat.Fast.U128 (shr32 shrSticky shrStickyF shrStickyF_eq shrSticky_toNat shr_nat shr_toNat sub)
export IEEEFloat.Fast.U128 (sub_toNat toNat toNat_lt toNat_mk toNat.eq_1 add.eq_1 ble.eq_1 casesOn.eq_1)
export IEEEFloat.Fast.U128 (ctorIdx.eq_1 hi.eq_1 lo.eq_1 log2.eq_1 lowNZ.eq_1 mul64.eq_1 noConfusion.eq_1 noConfusionType.eq_1)
export IEEEFloat.Fast.U128 (oddify.eq_1 recOn.eq_1 shl1.eq_1 shr.eq_1 shrSticky.eq_1 shrStickyF.eq_1 sub.eq_1)
end X86Float.Fast.U128
namespace X86Float.Fast.U128.mk
export IEEEFloat.Fast.U128.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Fast.U128.mk
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Fast.U128.add.eq_def : type_of% @IEEEFloat.Fast.U128.add.eq_1 := @IEEEFloat.Fast.U128.add.eq_1
theorem X86Float.Fast.U128.ble.eq_def : type_of% @IEEEFloat.Fast.U128.ble.eq_1 := @IEEEFloat.Fast.U128.ble.eq_1
theorem X86Float.Fast.U128.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.U128.casesOn.eq_1.{u_1} := @IEEEFloat.Fast.U128.casesOn.eq_1.{u_1}
theorem X86Float.Fast.U128.hi.eq_def : type_of% @IEEEFloat.Fast.U128.hi.eq_1 := @IEEEFloat.Fast.U128.hi.eq_1
theorem X86Float.Fast.U128.lo.eq_def : type_of% @IEEEFloat.Fast.U128.lo.eq_1 := @IEEEFloat.Fast.U128.lo.eq_1
theorem X86Float.Fast.U128.log2.eq_def : type_of% @IEEEFloat.Fast.U128.log2.eq_1 := @IEEEFloat.Fast.U128.log2.eq_1
theorem X86Float.Fast.U128.lowNZ.eq_def : type_of% @IEEEFloat.Fast.U128.lowNZ.eq_1 := @IEEEFloat.Fast.U128.lowNZ.eq_1
theorem X86Float.Fast.U128.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Fast.U128.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Fast.U128.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Fast.U128.mul64.eq_def : type_of% @IEEEFloat.Fast.U128.mul64.eq_1 := @IEEEFloat.Fast.U128.mul64.eq_1
theorem X86Float.Fast.U128.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Fast.U128.noConfusion.eq_1.{u_1} := @IEEEFloat.Fast.U128.noConfusion.eq_1.{u_1}
theorem X86Float.Fast.U128.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Fast.U128.noConfusionType.eq_1.{u_1} := @IEEEFloat.Fast.U128.noConfusionType.eq_1.{u_1}
theorem X86Float.Fast.U128.oddify.eq_def : type_of% @IEEEFloat.Fast.U128.oddify.eq_1 := @IEEEFloat.Fast.U128.oddify.eq_1
theorem X86Float.Fast.U128.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.U128.recOn.eq_1.{u_1} := @IEEEFloat.Fast.U128.recOn.eq_1.{u_1}
theorem X86Float.Fast.U128.shl1.eq_def : type_of% @IEEEFloat.Fast.U128.shl1.eq_1 := @IEEEFloat.Fast.U128.shl1.eq_1
theorem X86Float.Fast.U128.shr.eq_def : type_of% @IEEEFloat.Fast.U128.shr.eq_1 := @IEEEFloat.Fast.U128.shr.eq_1
theorem X86Float.Fast.U128.shrSticky.eq_def : type_of% @IEEEFloat.Fast.U128.shrSticky.eq_1 := @IEEEFloat.Fast.U128.shrSticky.eq_1
theorem X86Float.Fast.U128.shrStickyF.eq_def : type_of% @IEEEFloat.Fast.U128.shrStickyF.eq_1 := @IEEEFloat.Fast.U128.shrStickyF.eq_1
theorem X86Float.Fast.U128.sub.eq_def : type_of% @IEEEFloat.Fast.U128.sub.eq_1 := @IEEEFloat.Fast.U128.sub.eq_1
theorem X86Float.Fast.U128.toNat.eq_def : type_of% @IEEEFloat.Fast.U128.toNat.eq_1 := @IEEEFloat.Fast.U128.toNat.eq_1
set_option linter.unusedVariables false in theorem X86Float.Fast.U128.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.ctorIdx b_0) (nat_lit 0) := by intros; rfl
-- END GENERATED ALIASES

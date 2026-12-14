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
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.add.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Fast.U128),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.add b_0 b_1) (IEEEFloat.Fast.U128.add b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.add); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.ble.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Fast.U128), @Eq.{1} Bool (IEEEFloat.Fast.U128.ble b_0 b_1) (IEEEFloat.Fast.U128.ble b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.ble); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Fast.U128 → Sort u_1} (b_1 : IEEEFloat.Fast.U128)   (b_2 : (b_2 b_3 : UInt64) → b_0 (IEEEFloat.Fast.U128.mk b_2 b_3)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Fast.U128.casesOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Fast.U128.casesOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.U128.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.ctorIdx b_0) (IEEEFloat.Fast.U128.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.hi.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} UInt64 (IEEEFloat.Fast.U128.hi b_0) (IEEEFloat.Fast.U128.hi b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.hi); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.lo.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} UInt64 (IEEEFloat.Fast.U128.lo b_0) (IEEEFloat.Fast.U128.lo b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.lo); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.log2.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.log2 b_0) (IEEEFloat.Fast.U128.log2 b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.log2); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.lowNZ.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128) (b_1 : Nat),   @Eq.{1} Bool (IEEEFloat.Fast.U128.lowNZ b_0 b_1) (IEEEFloat.Fast.U128.lowNZ b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.lowNZ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 b_3 b_4 : UInt64}   (b_5 : @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.mk b_1 b_2) (IEEEFloat.Fast.U128.mk b_3 b_4))   (b_6 : @Eq.{1} UInt64 b_1 b_3 → @Eq.{1} UInt64 b_2 b_4 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.Fast.U128.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (@IEEEFloat.Fast.U128.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.Fast.U128.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.mul64.eq_def : type_of% (by have h : ∀ (b_0 b_1 : UInt64),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.mul64 b_0 b_1) (IEEEFloat.Fast.U128.mul64 b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.mul64); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Fast.U128} (b_3 : @Eq.{1} IEEEFloat.Fast.U128 b_1 b_2),   @Eq.{u_1} (IEEEFloat.Fast.U128.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Fast.U128.noConfusion.{u_1} b_0 b_1 b_2 b_3) (@IEEEFloat.Fast.U128.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Fast.U128.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Fast.U128),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Fast.U128.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Fast.U128.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.U128.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.oddify.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128) (b_1 : Bool),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.oddify b_0 b_1) (IEEEFloat.Fast.U128.oddify b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.oddify); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Fast.U128 → Sort u_1} (b_1 : IEEEFloat.Fast.U128)   (b_2 : (b_2 b_3 : UInt64) → b_0 (IEEEFloat.Fast.U128.mk b_2 b_3)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Fast.U128.recOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Fast.U128.recOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.U128.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.shl1.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shl1 b_0) (IEEEFloat.Fast.U128.shl1 b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.shl1); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.shr.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128) (b_1 : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shr b_0 b_1) (IEEEFloat.Fast.U128.shr b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.shr); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.shrSticky.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128) (b_1 : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shrSticky b_0 b_1) (IEEEFloat.Fast.U128.shrSticky b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.shrSticky); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.shrStickyF.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128) (b_1 : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shrStickyF b_0 b_1) (IEEEFloat.Fast.U128.shrStickyF b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.shrStickyF); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.sub.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Fast.U128),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.sub b_0 b_1) (IEEEFloat.Fast.U128.sub b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.U128.sub); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.U128.toNat.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.toNat b_0) (IEEEFloat.Fast.U128.toNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.U128.toNat); exact @h) := by intros; rfl
-- END GENERATED ALIASES

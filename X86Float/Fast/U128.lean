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
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.add.eq_def : type_of% (by have h : ∀ (a b : IEEEFloat.Fast.U128), @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.add a b) (IEEEFloat.Fast.U128.add a b) := (by intros; rfl); (conv at h => ext a b; rhs; delta IEEEFloat.Fast.U128.add); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.ble.eq_def : type_of% (by have h : ∀ (a b : IEEEFloat.Fast.U128), @Eq.{1} Bool (IEEEFloat.Fast.U128.ble a b) (IEEEFloat.Fast.U128.ble a b) := (by intros; rfl); (conv at h => ext a b; rhs; delta IEEEFloat.Fast.U128.ble); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Fast.U128 → Sort u_1} (t : IEEEFloat.Fast.U128)   (mk : (b_2 b_3 : UInt64) → motive (IEEEFloat.Fast.U128.mk b_2 b_3)),   @Eq.{u_1} (motive t) (@IEEEFloat.Fast.U128.casesOn.{u_1} motive t mk) (@IEEEFloat.Fast.U128.casesOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Fast.U128.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.ctorIdx x) (IEEEFloat.Fast.U128.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Fast.U128.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.hi.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Fast.U128), @Eq.{1} UInt64 (IEEEFloat.Fast.U128.hi self) (IEEEFloat.Fast.U128.hi self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Fast.U128.hi); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.lo.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Fast.U128), @Eq.{1} UInt64 (IEEEFloat.Fast.U128.lo self) (IEEEFloat.Fast.U128.lo self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Fast.U128.lo); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.log2.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.log2 v) (IEEEFloat.Fast.U128.log2 v) := (by intros; rfl); (conv at h => ext v; rhs; delta IEEEFloat.Fast.U128.log2); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.lowNZ.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128) (d : Nat), @Eq.{1} Bool (IEEEFloat.Fast.U128.lowNZ v d) (IEEEFloat.Fast.U128.lowNZ v d) := (by intros; rfl); (conv at h => ext v d; rhs; delta IEEEFloat.Fast.U128.lowNZ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {hi lo hi' lo' : UInt64}   (eq : @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.mk hi lo) (IEEEFloat.Fast.U128.mk hi' lo'))   (k : @Eq.{1} UInt64 hi hi' → @Eq.{1} UInt64 lo lo' → P),   @Eq.{u_1} P (@IEEEFloat.Fast.U128.mk.noConfusion.{u_1} P hi lo hi' lo' eq k)     (@IEEEFloat.Fast.U128.mk.noConfusion.{u_1} P hi lo hi' lo' eq k) := (by intros; rfl); (conv at h => ext P hi lo hi' lo' eq k; rhs; delta IEEEFloat.Fast.U128.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.mul64.eq_def : type_of% (by have h : ∀ (x y : UInt64), @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.mul64 x y) (IEEEFloat.Fast.U128.mul64 x y) := (by intros; rfl); (conv at h => ext x y; rhs; delta IEEEFloat.Fast.U128.mul64); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {t t' : IEEEFloat.Fast.U128} (eq : @Eq.{1} IEEEFloat.Fast.U128 t t'),   @Eq.{u_1} (IEEEFloat.Fast.U128.noConfusionType.{u_1} P t t') (@IEEEFloat.Fast.U128.noConfusion.{u_1} P t t' eq)     (@IEEEFloat.Fast.U128.noConfusion.{u_1} P t t' eq) := (by intros; rfl); (conv at h => ext P t t' eq; rhs; delta IEEEFloat.Fast.U128.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (t t' : IEEEFloat.Fast.U128),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Fast.U128.noConfusionType.{u_1} P t t')     (IEEEFloat.Fast.U128.noConfusionType.{u_1} P t t') := (by intros; rfl); (conv at h => ext P t t'; rhs; delta IEEEFloat.Fast.U128.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.oddify.eq_def : type_of% (by have h : ∀ (t : IEEEFloat.Fast.U128) (s : Bool),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.oddify t s) (IEEEFloat.Fast.U128.oddify t s) := (by intros; rfl); (conv at h => ext t s; rhs; delta IEEEFloat.Fast.U128.oddify); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Fast.U128.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Fast.U128 → Sort u_1} (t : IEEEFloat.Fast.U128)   (mk : (b_2 b_3 : UInt64) → motive (IEEEFloat.Fast.U128.mk b_2 b_3)),   @Eq.{u_1} (motive t) (@IEEEFloat.Fast.U128.recOn.{u_1} motive t mk) (@IEEEFloat.Fast.U128.recOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Fast.U128.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.shl1.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128), @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shl1 v) (IEEEFloat.Fast.U128.shl1 v) := (by intros; rfl); (conv at h => ext v; rhs; delta IEEEFloat.Fast.U128.shl1); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.shr.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128) (d : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shr v d) (IEEEFloat.Fast.U128.shr v d) := (by intros; rfl); (conv at h => ext v d; rhs; delta IEEEFloat.Fast.U128.shr); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.shrSticky.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128) (d : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shrSticky v d) (IEEEFloat.Fast.U128.shrSticky v d) := (by intros; rfl); (conv at h => ext v d; rhs; delta IEEEFloat.Fast.U128.shrSticky); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.shrStickyF.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128) (d : Nat),   @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.shrStickyF v d) (IEEEFloat.Fast.U128.shrStickyF v d) := (by intros; rfl); (conv at h => ext v d; rhs; delta IEEEFloat.Fast.U128.shrStickyF); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.sub.eq_def : type_of% (by have h : ∀ (a b : IEEEFloat.Fast.U128), @Eq.{1} IEEEFloat.Fast.U128 (IEEEFloat.Fast.U128.sub a b) (IEEEFloat.Fast.U128.sub a b) := (by intros; rfl); (conv at h => ext a b; rhs; delta IEEEFloat.Fast.U128.sub); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.U128.toNat.eq_def : type_of% (by have h : ∀ (v : IEEEFloat.Fast.U128), @Eq.{1} Nat (IEEEFloat.Fast.U128.toNat v) (IEEEFloat.Fast.U128.toNat v) := (by intros; rfl); (conv at h => ext v; rhs; delta IEEEFloat.Fast.U128.toNat); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Bijection
public import X86Float.Spec.Value

@[expose] public section

/-! The pre-split module `X86Float.Spec.Bijection`: its architecture-neutral content is in `IEEEFloat.Spec.Bijection`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bijection.Equiv.casesOn.eq_1.{0}
  have := @IEEEFloat.Bijection.Equiv.ctorIdx.eq_1
  have := @IEEEFloat.Bijection.Equiv.invFun.eq_1
  have := @IEEEFloat.Bijection.Equiv.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Bijection.Equiv.noConfusion.eq_1.{0}
  have := @IEEEFloat.Bijection.Equiv.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Bijection.Equiv.recOn.eq_1.{0}
  have := @IEEEFloat.Bijection.Equiv.toFun.eq_1
  have := @IEEEFloat.ValidValue.eq_1
  have := @IEEEFloat.bitsEquivValid.eq_1
  have := @IEEEFloat.decodeValid.eq_1
  have := @IEEEFloat.encodeValid.eq_1
  trivial
namespace X86Float.Bijection
export IEEEFloat.Bijection (Equiv div_mod_layout maxBExp_lt two_pow_sign two_pow_width)
end X86Float.Bijection
namespace X86Float.Bijection.Equiv
export IEEEFloat.Bijection.Equiv (casesOn ctorIdx invFun left_inv mk noConfusion noConfusionType rec)
export IEEEFloat.Bijection.Equiv (recOn right_inv toFun casesOn.eq_1 ctorIdx.eq_1 invFun.eq_1 noConfusion.eq_1 noConfusionType.eq_1)
export IEEEFloat.Bijection.Equiv (recOn.eq_1 toFun.eq_1)
end X86Float.Bijection.Equiv
namespace X86Float.Bijection.Equiv.mk
export IEEEFloat.Bijection.Equiv.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Bijection.Equiv.mk
namespace X86Float.Bits
export IEEEFloat.Bits (bexp_lt bexp_ofFields cls_eq ext_fields frac_lt frac_ofFields isFinite_iff isInf_iff)
export IEEEFloat.Bits (isNaN_iff isNormal_iff isQNaN_iff isSNaN_iff isSubnormal_iff isZero_iff ofFields_fields sign_ofFields)
export IEEEFloat.Bits (toNat_eq_fields toNat_ofFields zero_ne_maxBExp)
end X86Float.Bits
namespace X86Float
export IEEEFloat (ValidValue bitsEquivValid decodeValid decodeValid_encodeValid decode_encode decode_injective decode_surjective_on_valid decode_valid)
export IEEEFloat (encodeValid encodeValid_decodeValid encode_decode encode_injective_on_valid encode_surjective ValidValue.eq_1 bitsEquivValid.eq_1 decodeValid.eq_1)
export IEEEFloat (encodeValid.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {α β : Type} {motive : IEEEFloat.Bijection.Equiv α β → Sort u_1} (t : IEEEFloat.Bijection.Equiv α β)   (mk :     (b_4 : α → β) →       (b_5 : β → α) →         (b_6 : ∀ (b_6 : α), @Eq.{1} α (b_5 (b_4 b_6)) b_6) →           (b_7 : ∀ (b_7 : β), @Eq.{1} β (b_4 (b_5 b_7)) b_7) →             motive (@IEEEFloat.Bijection.Equiv.mk α β b_4 b_5 b_6 b_7)),   @Eq.{u_1} (motive t) (@IEEEFloat.Bijection.Equiv.casesOn.{u_1} α β motive t mk)     (@IEEEFloat.Bijection.Equiv.casesOn.{u_1} α β motive t mk) := (by intros; rfl); (conv at h => ext α β motive t mk; rhs; delta IEEEFloat.Bijection.Equiv.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bijection.Equiv.ctorIdx.eq_def : type_of% (by have h : ∀ {α β : Type} (x : IEEEFloat.Bijection.Equiv α β),   @Eq.{1} Nat (@IEEEFloat.Bijection.Equiv.ctorIdx α β x) (@IEEEFloat.Bijection.Equiv.ctorIdx α β x) := (by intros; rfl); (conv at h => ext α β x; rhs; delta IEEEFloat.Bijection.Equiv.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.invFun.eq_def : type_of% (by have h : ∀ (α β : Type) (self : IEEEFloat.Bijection.Equiv α β),   @Eq.{1} (β → α) (@IEEEFloat.Bijection.Equiv.invFun α β self) (@IEEEFloat.Bijection.Equiv.invFun α β self) := (by intros; rfl); (conv at h => ext α β self; rhs; delta IEEEFloat.Bijection.Equiv.invFun); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {α β : Type} {P : Sort u_1} {toFun : α → β} {invFun : β → α}   {left_inv : ∀ (b_5 : α), @Eq.{1} α (invFun (toFun b_5)) b_5}   {right_inv : ∀ (b_6 : β), @Eq.{1} β (toFun (invFun b_6)) b_6} {toFun' : α → β} {invFun' : β → α}   {left_inv' : ∀ (b_9 : α), @Eq.{1} α (invFun' (toFun' b_9)) b_9}   {right_inv' : ∀ (b_10 : β), @Eq.{1} β (toFun' (invFun' b_10)) b_10}   (eq :     @Eq.{1} (IEEEFloat.Bijection.Equiv α β) (@IEEEFloat.Bijection.Equiv.mk α β toFun invFun left_inv right_inv)       (@IEEEFloat.Bijection.Equiv.mk α β toFun' invFun' left_inv' right_inv'))   (k : @HEq.{1} (α → β) toFun (α → β) toFun' → @HEq.{1} (β → α) invFun (β → α) invFun' → P),   @Eq.{u_1} P     (@IEEEFloat.Bijection.Equiv.mk.noConfusion.{u_1} α β P toFun invFun left_inv right_inv toFun' invFun' left_inv'       right_inv' eq k)     (@IEEEFloat.Bijection.Equiv.mk.noConfusion.{u_1} α β P toFun invFun left_inv right_inv toFun' invFun' left_inv'       right_inv' eq k) := (by intros; rfl); (conv at h => ext α β P toFun invFun left_inv right_inv toFun' invFun' left_inv' right_inv' eq k; rhs; delta IEEEFloat.Bijection.Equiv.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {α β : Type} {t : IEEEFloat.Bijection.Equiv α β} {α' β' : Type} {t' : IEEEFloat.Bijection.Equiv α' β'}   (eq_1 : @Eq.{2} Type α α') (eq_2 : @Eq.{2} Type β β')   (eq_3 : @HEq.{1} (IEEEFloat.Bijection.Equiv α β) t (IEEEFloat.Bijection.Equiv α' β') t'),   @Eq.{u_1} (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} P α β t α' β' t')     (@IEEEFloat.Bijection.Equiv.noConfusion.{u_1} P α β t α' β' t' eq_1 eq_2 eq_3)     (@IEEEFloat.Bijection.Equiv.noConfusion.{u_1} P α β t α' β' t' eq_1 eq_2 eq_3) := (by intros; rfl); (conv at h => ext P α β t α' β' t' eq_1 eq_2 eq_3; rhs; delta IEEEFloat.Bijection.Equiv.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) {α β : Type} (t : IEEEFloat.Bijection.Equiv α β) {α' β' : Type} (t' : IEEEFloat.Bijection.Equiv α' β'),   @Eq.{u_1 + 1} (Sort u_1) (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} P α β t α' β' t')     (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} P α β t α' β' t') := (by intros; rfl); (conv at h => ext P α β t α' β' t'; rhs; delta IEEEFloat.Bijection.Equiv.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {α β : Type} {motive : IEEEFloat.Bijection.Equiv α β → Sort u_1} (t : IEEEFloat.Bijection.Equiv α β)   (mk :     (b_4 : α → β) →       (b_5 : β → α) →         (b_6 : ∀ (b_6 : α), @Eq.{1} α (b_5 (b_4 b_6)) b_6) →           (b_7 : ∀ (b_7 : β), @Eq.{1} β (b_4 (b_5 b_7)) b_7) →             motive (@IEEEFloat.Bijection.Equiv.mk α β b_4 b_5 b_6 b_7)),   @Eq.{u_1} (motive t) (@IEEEFloat.Bijection.Equiv.recOn.{u_1} α β motive t mk)     (@IEEEFloat.Bijection.Equiv.recOn.{u_1} α β motive t mk) := (by intros; rfl); (conv at h => ext α β motive t mk; rhs; delta IEEEFloat.Bijection.Equiv.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bijection.Equiv.toFun.eq_def : type_of% (by have h : ∀ (α β : Type) (self : IEEEFloat.Bijection.Equiv α β),   @Eq.{1} (α → β) (@IEEEFloat.Bijection.Equiv.toFun α β self) (@IEEEFloat.Bijection.Equiv.toFun α β self) := (by intros; rfl); (conv at h => ext α β self; rhs; delta IEEEFloat.Bijection.Equiv.toFun); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ValidValue.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{2} Type (IEEEFloat.ValidValue f) (IEEEFloat.ValidValue f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.ValidValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.bitsEquivValid.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format),   @Eq.{1} (IEEEFloat.Bijection.Equiv (IEEEFloat.Bits f) (IEEEFloat.ValidValue f)) (IEEEFloat.bitsEquivValid f)     (IEEEFloat.bitsEquivValid f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.bitsEquivValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.decodeValid.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} (IEEEFloat.ValidValue f) (@IEEEFloat.decodeValid f b) (@IEEEFloat.decodeValid f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.decodeValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.encodeValid.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.ValidValue f),   @Eq.{1} (IEEEFloat.Bits f) (@IEEEFloat.encodeValid f v) (@IEEEFloat.encodeValid f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.encodeValid); exact @h) := by intros; rfl
-- END GENERATED ALIASES

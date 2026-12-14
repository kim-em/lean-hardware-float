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
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 b_1 : Type} {b_2 : IEEEFloat.Bijection.Equiv b_0 b_1 → Sort u_1} (b_3 : IEEEFloat.Bijection.Equiv b_0 b_1)   (b_4 :     (b_4 : b_0 → b_1) →       (b_5 : b_1 → b_0) →         (b_6 : ∀ (b_6 : b_0), @Eq.{1} b_0 (b_5 (b_4 b_6)) b_6) →           (b_7 : ∀ (b_7 : b_1), @Eq.{1} b_1 (b_4 (b_5 b_7)) b_7) →             b_2 (@IEEEFloat.Bijection.Equiv.mk b_0 b_1 b_4 b_5 b_6 b_7)),   @Eq.{u_1} (b_2 b_3) (@IEEEFloat.Bijection.Equiv.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Bijection.Equiv.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Bijection.Equiv.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.ctorIdx.eq_def : type_of% (by have h : ∀ {b_0 b_1 : Type} (b_2 : IEEEFloat.Bijection.Equiv b_0 b_1),   @Eq.{1} Nat (@IEEEFloat.Bijection.Equiv.ctorIdx b_0 b_1 b_2) (@IEEEFloat.Bijection.Equiv.ctorIdx b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Bijection.Equiv.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.invFun.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Type) (b_2 : IEEEFloat.Bijection.Equiv b_0 b_1),   @Eq.{1} (b_1 → b_0) (@IEEEFloat.Bijection.Equiv.invFun b_0 b_1 b_2) (@IEEEFloat.Bijection.Equiv.invFun b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Bijection.Equiv.invFun); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 b_1 : Type} {b_2 : Sort u_1} {b_3 : b_0 → b_1} {b_4 : b_1 → b_0}   {b_5 : ∀ (b_5 : b_0), @Eq.{1} b_0 (b_4 (b_3 b_5)) b_5} {b_6 : ∀ (b_6 : b_1), @Eq.{1} b_1 (b_3 (b_4 b_6)) b_6}   {b_7 : b_0 → b_1} {b_8 : b_1 → b_0} {b_9 : ∀ (b_9 : b_0), @Eq.{1} b_0 (b_8 (b_7 b_9)) b_9}   {b_10 : ∀ (b_10 : b_1), @Eq.{1} b_1 (b_7 (b_8 b_10)) b_10}   (b_11 :     @Eq.{1} (IEEEFloat.Bijection.Equiv b_0 b_1) (@IEEEFloat.Bijection.Equiv.mk b_0 b_1 b_3 b_4 b_5 b_6)       (@IEEEFloat.Bijection.Equiv.mk b_0 b_1 b_7 b_8 b_9 b_10))   (b_12 : @HEq.{1} (b_0 → b_1) b_3 (b_0 → b_1) b_7 → @HEq.{1} (b_1 → b_0) b_4 (b_1 → b_0) b_8 → b_2),   @Eq.{u_1} b_2 (@IEEEFloat.Bijection.Equiv.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12)     (@IEEEFloat.Bijection.Equiv.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12; rhs; delta IEEEFloat.Bijection.Equiv.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : Type} {b_3 : IEEEFloat.Bijection.Equiv b_1 b_2} {b_4 b_5 : Type}   {b_6 : IEEEFloat.Bijection.Equiv b_4 b_5} (b_7 : @Eq.{2} Type b_1 b_4) (b_8 : @Eq.{2} Type b_2 b_5)   (b_9 : @HEq.{1} (IEEEFloat.Bijection.Equiv b_1 b_2) b_3 (IEEEFloat.Bijection.Equiv b_4 b_5) b_6),   @Eq.{u_1} (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (@IEEEFloat.Bijection.Equiv.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9)     (@IEEEFloat.Bijection.Equiv.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9; rhs; delta IEEEFloat.Bijection.Equiv.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) {b_1 b_2 : Type} (b_3 : IEEEFloat.Bijection.Equiv b_1 b_2) {b_4 b_5 : Type}   (b_6 : IEEEFloat.Bijection.Equiv b_4 b_5),   @Eq.{u_1 + 1} (Sort u_1) (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (@IEEEFloat.Bijection.Equiv.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.Bijection.Equiv.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 b_1 : Type} {b_2 : IEEEFloat.Bijection.Equiv b_0 b_1 → Sort u_1} (b_3 : IEEEFloat.Bijection.Equiv b_0 b_1)   (b_4 :     (b_4 : b_0 → b_1) →       (b_5 : b_1 → b_0) →         (b_6 : ∀ (b_6 : b_0), @Eq.{1} b_0 (b_5 (b_4 b_6)) b_6) →           (b_7 : ∀ (b_7 : b_1), @Eq.{1} b_1 (b_4 (b_5 b_7)) b_7) →             b_2 (@IEEEFloat.Bijection.Equiv.mk b_0 b_1 b_4 b_5 b_6 b_7)),   @Eq.{u_1} (b_2 b_3) (@IEEEFloat.Bijection.Equiv.recOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Bijection.Equiv.recOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Bijection.Equiv.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bijection.Equiv.toFun.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Type) (b_2 : IEEEFloat.Bijection.Equiv b_0 b_1),   @Eq.{1} (b_0 → b_1) (@IEEEFloat.Bijection.Equiv.toFun b_0 b_1 b_2) (@IEEEFloat.Bijection.Equiv.toFun b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Bijection.Equiv.toFun); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ValidValue.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{2} Type (IEEEFloat.ValidValue b_0) (IEEEFloat.ValidValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.ValidValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.bitsEquivValid.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format),   @Eq.{1} (IEEEFloat.Bijection.Equiv (IEEEFloat.Bits b_0) (IEEEFloat.ValidValue b_0)) (IEEEFloat.bitsEquivValid b_0)     (IEEEFloat.bitsEquivValid b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.bitsEquivValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.decodeValid.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} (IEEEFloat.ValidValue b_0) (@IEEEFloat.decodeValid b_0 b_1) (@IEEEFloat.decodeValid b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.decodeValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.encodeValid.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.ValidValue b_0),   @Eq.{1} (IEEEFloat.Bits b_0) (@IEEEFloat.encodeValid b_0 b_1) (@IEEEFloat.encodeValid b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.encodeValid); exact @h) := by intros; rfl
-- END GENERATED ALIASES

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
  have := @IEEEFloat.Format.width.eq_1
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
namespace X86Float.Format
export IEEEFloat.Format (width.eq_1)
end X86Float.Format
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Bijection.Equiv.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Bijection.Equiv.casesOn.eq_1.{u_1} := @IEEEFloat.Bijection.Equiv.casesOn.eq_1.{u_1}
theorem X86Float.Bijection.Equiv.invFun.eq_def : type_of% @IEEEFloat.Bijection.Equiv.invFun.eq_1 := @IEEEFloat.Bijection.Equiv.invFun.eq_1
theorem X86Float.Bijection.Equiv.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Bijection.Equiv.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Bijection.Equiv.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Bijection.Equiv.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Bijection.Equiv.noConfusion.eq_1.{u_1} := @IEEEFloat.Bijection.Equiv.noConfusion.eq_1.{u_1}
theorem X86Float.Bijection.Equiv.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Bijection.Equiv.noConfusionType.eq_1.{u_1} := @IEEEFloat.Bijection.Equiv.noConfusionType.eq_1.{u_1}
theorem X86Float.Bijection.Equiv.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Bijection.Equiv.recOn.eq_1.{u_1} := @IEEEFloat.Bijection.Equiv.recOn.eq_1.{u_1}
theorem X86Float.Bijection.Equiv.toFun.eq_def : type_of% @IEEEFloat.Bijection.Equiv.toFun.eq_1 := @IEEEFloat.Bijection.Equiv.toFun.eq_1
theorem X86Float.ValidValue.eq_def : type_of% @IEEEFloat.ValidValue.eq_1 := @IEEEFloat.ValidValue.eq_1
theorem X86Float.bitsEquivValid.eq_def : type_of% @IEEEFloat.bitsEquivValid.eq_1 := @IEEEFloat.bitsEquivValid.eq_1
theorem X86Float.decodeValid.eq_def : type_of% @IEEEFloat.decodeValid.eq_1 := @IEEEFloat.decodeValid.eq_1
theorem X86Float.encodeValid.eq_def : type_of% @IEEEFloat.encodeValid.eq_1 := @IEEEFloat.encodeValid.eq_1
set_option linter.unusedVariables false in theorem X86Float.Bijection.Equiv.ctorIdx.eq_def : ∀ {b_0 b_1 : Type} (b_2 : IEEEFloat.Bijection.Equiv b_0 b_1),   @Eq.{1} Nat (@IEEEFloat.Bijection.Equiv.ctorIdx b_0 b_1 b_2) (nat_lit 0) := by intros; rfl
-- END GENERATED ALIASES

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
  trivial
namespace X86Float.Bijection
export IEEEFloat.Bijection (Equiv div_mod_layout maxBExp_lt two_pow_sign two_pow_width)
end X86Float.Bijection
namespace X86Float.Bijection.Equiv
export IEEEFloat.Bijection.Equiv (casesOn ctorIdx invFun left_inv mk noConfusion noConfusionType rec)
export IEEEFloat.Bijection.Equiv (recOn right_inv toFun)
end X86Float.Bijection.Equiv
namespace X86Float.Bijection.Equiv.mk
export IEEEFloat.Bijection.Equiv.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Bijection.Equiv.mk
namespace X86Float.Bits
export IEEEFloat.Bits (bexp_lt bexp_ofFields cls_eq ext_fields frac_lt frac_ofFields isFinite_iff isInf_iff)
export IEEEFloat.Bits (isNaN_iff isNormal_iff isQNaN_iff isSNaN_iff isSubnormal_iff isZero_iff ofFields_fields sign_ofFields)
export IEEEFloat.Bits (toNat_eq_fields toNat_ofFields zero_ne_maxBExp)
end X86Float.Bits
namespace X86Float.Format
export IEEEFloat.Format (width.eq_1)
end X86Float.Format
namespace X86Float
export IEEEFloat (ValidValue bitsEquivValid decodeValid decodeValid_encodeValid decode_encode decode_injective decode_surjective_on_valid decode_valid)
export IEEEFloat (encodeValid encodeValid_decodeValid encode_decode encode_injective_on_valid encode_surjective)
end X86Float
-- END GENERATED ALIASES

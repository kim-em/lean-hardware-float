/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Value
public import X86Float.Format

@[expose] public section

/-! The pre-split module `X86Float.Spec.Value`: its architecture-neutral content is in `IEEEFloat.Spec.Value`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.bexp.eq_1
  have := @IEEEFloat.Bits.frac.eq_1
  have := @IEEEFloat.Bits.isFinite.eq_1
  have := @IEEEFloat.Bits.isNaN.eq_1
  have := @IEEEFloat.Bits.isSNaN.eq_1
  have := @IEEEFloat.Bits.isSubnormal.eq_1
  have := @IEEEFloat.Bits.isZero.eq_1
  have := @IEEEFloat.Bits.quiet.eq_1
  have := @IEEEFloat.Bits.sign.eq_1
  have := @IEEEFloat.Value.Valid.eq_1
  have := @IEEEFloat.Value.Valid.eq_2
  have := @IEEEFloat.Value.Valid.eq_3
  have := @IEEEFloat.Value.cls.eq_1
  have := @IEEEFloat.Value.cls.eq_2
  have := @IEEEFloat.Value.cls.eq_3
  have := @IEEEFloat.Value.isFinite.eq_1
  have := @IEEEFloat.Value.isFinite.eq_2
  have := @IEEEFloat.Value.isFinite.eq_def
  have := @IEEEFloat.Value.isInf.eq_1
  have := @IEEEFloat.Value.isInf.eq_2
  have := @IEEEFloat.Value.isInf.eq_def
  have := @IEEEFloat.Value.isNaN.eq_1
  have := @IEEEFloat.Value.isNaN.eq_2
  have := @IEEEFloat.Value.isNaN.eq_def
  have := @IEEEFloat.Value.isQNaN.eq_1
  have := @IEEEFloat.Value.isSNaN.eq_1
  have := @IEEEFloat.Value.isSubnormal.eq_1
  have := @IEEEFloat.Value.isZero.eq_1
  have := @IEEEFloat.Value.maxFinite.eq_1
  have := @IEEEFloat.Value.qexp.eq_1
  have := @IEEEFloat.Value.qexp.eq_2
  have := @IEEEFloat.Value.qexp.eq_def
  have := @IEEEFloat.Value.quietBit.eq_1
  have := @IEEEFloat.Value.sig.eq_1
  have := @IEEEFloat.Value.sig.eq_2
  have := @IEEEFloat.Value.sig.eq_def
  have := @IEEEFloat.Value.sign.eq_1
  have := @IEEEFloat.Value.sign.eq_2
  have := @IEEEFloat.Value.sign.eq_3
  have := @IEEEFloat.Value.signRat.eq_1
  have := @IEEEFloat.Value.toRat?.eq_1
  have := @IEEEFloat.Value.toRat?.eq_2
  have := @IEEEFloat.Value.toRat?.eq_def
  have := @IEEEFloat.Value.zero.eq_1
  have := @IEEEFloat.decode.eq_1
  have := @IEEEFloat.encode.eq_1
  have := @IEEEFloat.encode.eq_2
  have := @IEEEFloat.encode.eq_3
  have := @IEEEFloat.Bits.eq_1
  have := @IEEEFloat.Bits.cls.eq_1
  have := @IEEEFloat.Bits.isInf.eq_1
  have := @IEEEFloat.Bits.isQNaN.eq_1
  have := @IEEEFloat.Bits.ofFields.eq_1
  have := @IEEEFloat.Bits.quietMask.eq_1
  have := @IEEEFloat.Bits.signMask.eq_1
  have := @IEEEFloat.Bits.toRat?.eq_1
  have := @IEEEFloat.FpClass.casesOn.eq_1.{0}
  have := @IEEEFloat.FpClass.ctorElim.eq_1.{0}
  have := @IEEEFloat.FpClass.ctorElimType.eq_1.{0}
  have := @IEEEFloat.FpClass.ctorIdx.eq_1
  have := @IEEEFloat.FpClass.infinite.elim.eq_1.{0}
  have := @IEEEFloat.FpClass.noConfusion.eq_1.{0}
  have := @IEEEFloat.FpClass.noConfusionType.eq_1.{0}
  have := @IEEEFloat.FpClass.normal.elim.eq_1.{0}
  have := @IEEEFloat.FpClass.ofNat.eq_1
  have := @IEEEFloat.FpClass.qnan.elim.eq_1.{0}
  have := @IEEEFloat.FpClass.recOn.eq_1.{0}
  have := @IEEEFloat.FpClass.snan.elim.eq_1.{0}
  have := @IEEEFloat.FpClass.subnormal.elim.eq_1.{0}
  have := @IEEEFloat.FpClass.zero.elim.eq_1.{0}
  have := @IEEEFloat.Value.casesOn.eq_1.{0}
  have := @IEEEFloat.Value.ctorElim.eq_1.{0}
  have := @IEEEFloat.Value.ctorElimType.eq_1.{0}
  have := @IEEEFloat.Value.ctorIdx.eq_1
  have := @IEEEFloat.Value.finite.elim.eq_1.{0}
  have := @IEEEFloat.Value.finite.noConfusion.eq_1.{0}
  have := @IEEEFloat.Value.inf.elim.eq_1.{0}
  have := @IEEEFloat.Value.inf.noConfusion.eq_1.{0}
  have := @IEEEFloat.Value.instDecidableValid.eq_1
  have := @IEEEFloat.Value.instDecidableValid.eq_2
  have := @IEEEFloat.Value.instDecidableValid.eq_3
  have := @IEEEFloat.Value.nan.elim.eq_1.{0}
  have := @IEEEFloat.Value.nan.noConfusion.eq_1.{0}
  have := @IEEEFloat.Value.noConfusion.eq_1.{0}
  have := @IEEEFloat.Value.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Value.recOn.eq_1.{0}
  have := @IEEEFloat.instDecidableEqFpClass.eq_1
  have := @IEEEFloat.instDecidableEqValue.eq_1
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_1
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_2
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_3
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_4
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_5
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_6
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_7
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_8
  have := @IEEEFloat.instDecidableEqValue.decEq.eq_9
  have := @IEEEFloat.instInhabitedFpClass.eq_1
  have := @IEEEFloat.instInhabitedFpClass.default.eq_1
  have := @IEEEFloat.instInhabitedValue.eq_1
  have := @IEEEFloat.instInhabitedValue.default.eq_1
  have := @IEEEFloat.instReprFpClass.eq_1
  have := @IEEEFloat.instReprValue.eq_1
  trivial
namespace X86Float
export IEEEFloat (Bits FpClass Value decode encode instDecidableEqFpClass instDecidableEqValue instInhabitedFpClass)
export IEEEFloat (instInhabitedValue instReprFpClass instReprValue decode.eq_1 encode.eq_1 encode.eq_2 encode.eq_3 Bits.eq_1)
export IEEEFloat (instDecidableEqFpClass.eq_1 instDecidableEqValue.eq_1 instInhabitedFpClass.eq_1 instInhabitedValue.eq_1 instReprFpClass.eq_1 instReprValue.eq_1)
end X86Float
namespace X86Float.Bits
export IEEEFloat.Bits (bexp cls frac isFinite isInf isNaN isQNaN isSNaN)
export IEEEFloat.Bits (isSubnormal isZero ofFields quiet quietMask sign signMask toRat?)
export IEEEFloat.Bits (bexp.eq_1 frac.eq_1 isFinite.eq_1 isNaN.eq_1 isSNaN.eq_1 isSubnormal.eq_1 isZero.eq_1 quiet.eq_1)
export IEEEFloat.Bits (sign.eq_1 cls.eq_1 isInf.eq_1 isQNaN.eq_1 ofFields.eq_1 quietMask.eq_1 signMask.eq_1 toRat?.eq_1)
end X86Float.Bits
namespace X86Float.FpClass
export IEEEFloat.FpClass (casesOn ctorElim ctorElimType ctorIdx infinite noConfusion noConfusionType normal)
export IEEEFloat.FpClass (ofNat ofNat_ctorIdx qnan rec recOn snan subnormal zero)
export IEEEFloat.FpClass (casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.FpClass
namespace X86Float.FpClass.infinite
export IEEEFloat.FpClass.infinite (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.infinite
namespace X86Float.FpClass.normal
export IEEEFloat.FpClass.normal (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.normal
namespace X86Float.FpClass.qnan
export IEEEFloat.FpClass.qnan (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.qnan
namespace X86Float.FpClass.snan
export IEEEFloat.FpClass.snan (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.snan
namespace X86Float.FpClass.subnormal
export IEEEFloat.FpClass.subnormal (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.subnormal
namespace X86Float.FpClass.zero
export IEEEFloat.FpClass.zero (elim sizeOf_spec elim.eq_1)
end X86Float.FpClass.zero
namespace X86Float.Value
export IEEEFloat.Value (Valid casesOn cls ctorElim ctorElimType ctorIdx finite inf)
export IEEEFloat.Value (instDecidableValid isFinite isInf isNaN isQNaN isSNaN isSubnormal isZero)
export IEEEFloat.Value (maxFinite nan noConfusion noConfusionType qexp quietBit rec recOn)
export IEEEFloat.Value (sig sign signRat toRat? zero Valid.eq_1 Valid.eq_2 Valid.eq_3)
export IEEEFloat.Value (cls.eq_1 cls.eq_2 cls.eq_3 isFinite.eq_1 isFinite.eq_2 isFinite.eq_def isInf.eq_1 isInf.eq_2)
export IEEEFloat.Value (isInf.eq_def isNaN.eq_1 isNaN.eq_2 isNaN.eq_def isQNaN.eq_1 isSNaN.eq_1 isSubnormal.eq_1 isZero.eq_1)
export IEEEFloat.Value (maxFinite.eq_1 qexp.eq_1 qexp.eq_2 qexp.eq_def quietBit.eq_1 sig.eq_1 sig.eq_2 sig.eq_def)
export IEEEFloat.Value (sign.eq_1 sign.eq_2 sign.eq_3 signRat.eq_1 toRat?.eq_1 toRat?.eq_2 toRat?.eq_def zero.eq_1)
export IEEEFloat.Value (casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 instDecidableValid.eq_1 instDecidableValid.eq_2 instDecidableValid.eq_3 noConfusion.eq_1)
export IEEEFloat.Value (noConfusionType.eq_1 recOn.eq_1)
end X86Float.Value
namespace X86Float.Value.finite
export IEEEFloat.Value.finite (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.Value.finite
namespace X86Float.Value.inf
export IEEEFloat.Value.inf (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.Value.inf
namespace X86Float.Value.nan
export IEEEFloat.Value.nan (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.Value.nan
namespace X86Float.instDecidableEqValue
export IEEEFloat.instDecidableEqValue (decEq decEq.eq_1 decEq.eq_2 decEq.eq_3 decEq.eq_4 decEq.eq_5 decEq.eq_6 decEq.eq_7)
export IEEEFloat.instDecidableEqValue (decEq.eq_8 decEq.eq_9)
end X86Float.instDecidableEqValue
namespace X86Float.instInhabitedFpClass
export IEEEFloat.instInhabitedFpClass (default default.eq_1)
end X86Float.instInhabitedFpClass
namespace X86Float.instInhabitedValue
export IEEEFloat.instInhabitedValue (default default.eq_1)
end X86Float.instInhabitedValue
namespace X86Float.instReprFpClass
export IEEEFloat.instReprFpClass (repr)
end X86Float.instReprFpClass
namespace X86Float.instReprValue
export IEEEFloat.instReprValue (repr)
end X86Float.instReprValue
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Bits.eq_def : type_of% @IEEEFloat.Bits.eq_1 := @IEEEFloat.Bits.eq_1
theorem X86Float.Bits.bexp.eq_def : type_of% @IEEEFloat.Bits.bexp.eq_1 := @IEEEFloat.Bits.bexp.eq_1
theorem X86Float.Bits.cls.eq_def : type_of% @IEEEFloat.Bits.cls.eq_1 := @IEEEFloat.Bits.cls.eq_1
theorem X86Float.Bits.frac.eq_def : type_of% @IEEEFloat.Bits.frac.eq_1 := @IEEEFloat.Bits.frac.eq_1
theorem X86Float.Bits.isFinite.eq_def : type_of% @IEEEFloat.Bits.isFinite.eq_1 := @IEEEFloat.Bits.isFinite.eq_1
theorem X86Float.Bits.isInf.eq_def : type_of% @IEEEFloat.Bits.isInf.eq_1 := @IEEEFloat.Bits.isInf.eq_1
theorem X86Float.Bits.isNaN.eq_def : type_of% @IEEEFloat.Bits.isNaN.eq_1 := @IEEEFloat.Bits.isNaN.eq_1
theorem X86Float.Bits.isQNaN.eq_def : type_of% @IEEEFloat.Bits.isQNaN.eq_1 := @IEEEFloat.Bits.isQNaN.eq_1
theorem X86Float.Bits.isSNaN.eq_def : type_of% @IEEEFloat.Bits.isSNaN.eq_1 := @IEEEFloat.Bits.isSNaN.eq_1
theorem X86Float.Bits.isSubnormal.eq_def : type_of% @IEEEFloat.Bits.isSubnormal.eq_1 := @IEEEFloat.Bits.isSubnormal.eq_1
theorem X86Float.Bits.isZero.eq_def : type_of% @IEEEFloat.Bits.isZero.eq_1 := @IEEEFloat.Bits.isZero.eq_1
theorem X86Float.Bits.ofFields.eq_def : type_of% @IEEEFloat.Bits.ofFields.eq_1 := @IEEEFloat.Bits.ofFields.eq_1
theorem X86Float.Bits.quiet.eq_def : type_of% @IEEEFloat.Bits.quiet.eq_1 := @IEEEFloat.Bits.quiet.eq_1
theorem X86Float.Bits.quietMask.eq_def : type_of% @IEEEFloat.Bits.quietMask.eq_1 := @IEEEFloat.Bits.quietMask.eq_1
theorem X86Float.Bits.sign.eq_def : type_of% @IEEEFloat.Bits.sign.eq_1 := @IEEEFloat.Bits.sign.eq_1
theorem X86Float.Bits.signMask.eq_def : type_of% @IEEEFloat.Bits.signMask.eq_1 := @IEEEFloat.Bits.signMask.eq_1
theorem X86Float.Bits.toRat?.eq_def : type_of% @IEEEFloat.Bits.toRat?.eq_1 := @IEEEFloat.Bits.toRat?.eq_1
theorem X86Float.FpClass.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.casesOn.eq_1.{u_1} := @IEEEFloat.FpClass.casesOn.eq_1.{u_1}
theorem X86Float.FpClass.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.ctorElim.eq_1.{u_1} := @IEEEFloat.FpClass.ctorElim.eq_1.{u_1}
theorem X86Float.FpClass.infinite.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.infinite.elim.eq_1.{u_1} := @IEEEFloat.FpClass.infinite.elim.eq_1.{u_1}
theorem X86Float.FpClass.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.noConfusion.eq_1.{u_1} := @IEEEFloat.FpClass.noConfusion.eq_1.{u_1}
theorem X86Float.FpClass.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.noConfusionType.eq_1.{u_1} := @IEEEFloat.FpClass.noConfusionType.eq_1.{u_1}
theorem X86Float.FpClass.normal.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.normal.elim.eq_1.{u_1} := @IEEEFloat.FpClass.normal.elim.eq_1.{u_1}
theorem X86Float.FpClass.qnan.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.qnan.elim.eq_1.{u_1} := @IEEEFloat.FpClass.qnan.elim.eq_1.{u_1}
theorem X86Float.FpClass.recOn.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.recOn.eq_1.{u_1} := @IEEEFloat.FpClass.recOn.eq_1.{u_1}
theorem X86Float.FpClass.snan.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.snan.elim.eq_1.{u_1} := @IEEEFloat.FpClass.snan.elim.eq_1.{u_1}
theorem X86Float.FpClass.subnormal.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.subnormal.elim.eq_1.{u_1} := @IEEEFloat.FpClass.subnormal.elim.eq_1.{u_1}
theorem X86Float.FpClass.zero.elim.eq_def.{u_1} : type_of% @IEEEFloat.FpClass.zero.elim.eq_1.{u_1} := @IEEEFloat.FpClass.zero.elim.eq_1.{u_1}
theorem X86Float.Value.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Value.casesOn.eq_1.{u_1} := @IEEEFloat.Value.casesOn.eq_1.{u_1}
theorem X86Float.Value.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.Value.ctorElim.eq_1.{u_1} := @IEEEFloat.Value.ctorElim.eq_1.{u_1}
theorem X86Float.Value.finite.elim.eq_def.{u_1} : type_of% @IEEEFloat.Value.finite.elim.eq_1.{u_1} := @IEEEFloat.Value.finite.elim.eq_1.{u_1}
theorem X86Float.Value.finite.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Value.finite.noConfusion.eq_1.{u_1} := @IEEEFloat.Value.finite.noConfusion.eq_1.{u_1}
theorem X86Float.Value.inf.elim.eq_def.{u_1} : type_of% @IEEEFloat.Value.inf.elim.eq_1.{u_1} := @IEEEFloat.Value.inf.elim.eq_1.{u_1}
theorem X86Float.Value.inf.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Value.inf.noConfusion.eq_1.{u_1} := @IEEEFloat.Value.inf.noConfusion.eq_1.{u_1}
theorem X86Float.Value.isQNaN.eq_def : type_of% @IEEEFloat.Value.isQNaN.eq_1 := @IEEEFloat.Value.isQNaN.eq_1
theorem X86Float.Value.isSNaN.eq_def : type_of% @IEEEFloat.Value.isSNaN.eq_1 := @IEEEFloat.Value.isSNaN.eq_1
theorem X86Float.Value.isSubnormal.eq_def : type_of% @IEEEFloat.Value.isSubnormal.eq_1 := @IEEEFloat.Value.isSubnormal.eq_1
theorem X86Float.Value.isZero.eq_def : type_of% @IEEEFloat.Value.isZero.eq_1 := @IEEEFloat.Value.isZero.eq_1
theorem X86Float.Value.maxFinite.eq_def : type_of% @IEEEFloat.Value.maxFinite.eq_1 := @IEEEFloat.Value.maxFinite.eq_1
theorem X86Float.Value.nan.elim.eq_def.{u_1} : type_of% @IEEEFloat.Value.nan.elim.eq_1.{u_1} := @IEEEFloat.Value.nan.elim.eq_1.{u_1}
theorem X86Float.Value.nan.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Value.nan.noConfusion.eq_1.{u_1} := @IEEEFloat.Value.nan.noConfusion.eq_1.{u_1}
theorem X86Float.Value.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Value.noConfusion.eq_1.{u_1} := @IEEEFloat.Value.noConfusion.eq_1.{u_1}
theorem X86Float.Value.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Value.noConfusionType.eq_1.{u_1} := @IEEEFloat.Value.noConfusionType.eq_1.{u_1}
theorem X86Float.Value.quietBit.eq_def : type_of% @IEEEFloat.Value.quietBit.eq_1 := @IEEEFloat.Value.quietBit.eq_1
theorem X86Float.Value.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Value.recOn.eq_1.{u_1} := @IEEEFloat.Value.recOn.eq_1.{u_1}
theorem X86Float.Value.signRat.eq_def : type_of% @IEEEFloat.Value.signRat.eq_1 := @IEEEFloat.Value.signRat.eq_1
theorem X86Float.Value.zero.eq_def : type_of% @IEEEFloat.Value.zero.eq_1 := @IEEEFloat.Value.zero.eq_1
theorem X86Float.decode.eq_def : type_of% @IEEEFloat.decode.eq_1 := @IEEEFloat.decode.eq_1
theorem X86Float.instDecidableEqFpClass.eq_def : type_of% @IEEEFloat.instDecidableEqFpClass.eq_1 := @IEEEFloat.instDecidableEqFpClass.eq_1
theorem X86Float.instDecidableEqValue.eq_def : type_of% @IEEEFloat.instDecidableEqValue.eq_1 := @IEEEFloat.instDecidableEqValue.eq_1
theorem X86Float.instInhabitedFpClass.eq_def : type_of% @IEEEFloat.instInhabitedFpClass.eq_1 := @IEEEFloat.instInhabitedFpClass.eq_1
theorem X86Float.instInhabitedFpClass.default.eq_def : type_of% @IEEEFloat.instInhabitedFpClass.default.eq_1 := @IEEEFloat.instInhabitedFpClass.default.eq_1
theorem X86Float.instInhabitedValue.eq_def : type_of% @IEEEFloat.instInhabitedValue.eq_1 := @IEEEFloat.instInhabitedValue.eq_1
theorem X86Float.instInhabitedValue.default.eq_def : type_of% @IEEEFloat.instInhabitedValue.default.eq_1 := @IEEEFloat.instInhabitedValue.default.eq_1
theorem X86Float.instReprFpClass.eq_def : type_of% @IEEEFloat.instReprFpClass.eq_1 := @IEEEFloat.instReprFpClass.eq_1
theorem X86Float.instReprValue.eq_def : type_of% @IEEEFloat.instReprValue.eq_1 := @IEEEFloat.instReprValue.eq_1
set_option linter.unusedVariables false in theorem X86Float.FpClass.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.FpClass → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.FpClass.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 2))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0)) (PULift.{u, u} (b_0 IEEEFloat.FpClass.zero))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1))           (PULift.{u, u} (b_0 IEEEFloat.FpClass.subnormal)) (PULift.{u, u} (b_0 IEEEFloat.FpClass.normal))))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 3)) (PULift.{u, u} (b_0 IEEEFloat.FpClass.infinite))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 4)) (PULift.{u, u} (b_0 IEEEFloat.FpClass.qnan))           (PULift.{u, u} (b_0 IEEEFloat.FpClass.snan))))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.FpClass.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.FpClass),   @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_0)     (@IEEEFloat.FpClass.casesOn.{1} (fun (b_1 : IEEEFloat.FpClass) => Nat) b_0 (nat_lit 0) (nat_lit 1) (nat_lit 2)       (nat_lit 3) (nat_lit 4) (nat_lit 5)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.FpClass.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.FpClass (IEEEFloat.FpClass.ofNat b_0)     (@cond.{1} IEEEFloat.FpClass (Nat.ble b_0 (nat_lit 2))       (@cond.{1} IEEEFloat.FpClass (Nat.ble b_0 (nat_lit 0)) IEEEFloat.FpClass.zero         (@cond.{1} IEEEFloat.FpClass (Nat.ble b_0 (nat_lit 1)) IEEEFloat.FpClass.subnormal IEEEFloat.FpClass.normal))       (@cond.{1} IEEEFloat.FpClass (Nat.ble b_0 (nat_lit 3)) IEEEFloat.FpClass.infinite         (@cond.{1} IEEEFloat.FpClass (Nat.ble b_0 (nat_lit 4)) IEEEFloat.FpClass.qnan IEEEFloat.FpClass.snan))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.Valid.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Prop (@IEEEFloat.Value.Valid b_0 b_1)     (@IEEEFloat.Value.Valid.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => Prop) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) =>         And (@LT.lt.{0} Nat instLTNat b_3 (IEEEFloat.Format.maxBExp b_0))           (@LT.lt.{0} Nat instLTNat b_4             (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))               (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0))))       (fun (b_2 : Bool) => True) fun (b_2 : Bool) (b_3 : Nat) =>       And (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) b_3)         (@LT.lt.{0} Nat instLTNat b_3           (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))             (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0)))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.cls.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} IEEEFloat.FpClass (@IEEEFloat.Value.cls b_0 b_1)     (@IEEEFloat.Value.Valid.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => IEEEFloat.FpClass) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) =>         @ite.{1} IEEEFloat.FpClass (@Eq.{1} Nat b_3 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))           (instDecidableEqNat b_3 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))           (@ite.{1} IEEEFloat.FpClass (@Eq.{1} Nat b_4 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))             (instDecidableEqNat b_4 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))             IEEEFloat.FpClass.zero IEEEFloat.FpClass.subnormal)           IEEEFloat.FpClass.normal)       (fun (b_2 : Bool) => IEEEFloat.FpClass.infinite) fun (b_2 : Bool) (b_3 : Nat) =>       @ite.{1} IEEEFloat.FpClass         (@Eq.{1} Nat           (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod)             (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) b_3 (IEEEFloat.Value.quietBit b_0))             (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))           (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))         (instDecidableEqNat           (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod)             (@HDiv.hDiv.{0, 0, 0} Nat Nat Nat (@instHDiv.{0} Nat Nat.instDiv) b_3 (IEEEFloat.Value.quietBit b_0))             (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))           (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))         IEEEFloat.FpClass.qnan IEEEFloat.FpClass.snan) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u} (b_2 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.Value.ctorElimType.{u} b_0 b_1 b_2)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_2 (nat_lit 0))       (PULift.{u, u} ((b_3 : Bool) → (b_4 b_5 : Nat) → b_1 (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_2 (nat_lit 1))         (PULift.{u, u} ((b_3 : Bool) → b_1 (@IEEEFloat.Value.inf b_0 b_3)))         (PULift.{u, u} ((b_3 : Bool) → (b_4 : Nat) → b_1 (@IEEEFloat.Value.nan b_0 b_3 b_4))))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.ctorIdx.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx b_0 b_1)     (@IEEEFloat.Value.casesOn.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => Nat) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) => nat_lit 0) (fun (b_2 : Bool) => nat_lit 1) fun (b_2 : Bool) (b_3 : Nat) =>       nat_lit 2) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.instDecidableValid.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (Decidable (@IEEEFloat.Value.Valid b_0 b_1)) (@IEEEFloat.Value.instDecidableValid b_0 b_1)     (@IEEEFloat.Value.Valid.match_1.{1} b_0       (fun (b_2 : IEEEFloat.Value b_0) => Decidable (@IEEEFloat.Value.Valid b_0 b_2)) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) =>         @Decidable.intro (@IEEEFloat.Value.Valid b_0 (@IEEEFloat.Value.finite b_0 b_2 b_3 b_4))           (Bool.and             (@Decidable.decide (@LT.lt.{0} Nat instLTNat b_3 (IEEEFloat.Format.maxBExp b_0))               (Nat.decLt b_3 (IEEEFloat.Format.maxBExp b_0)))             (@Decidable.decide               (@LT.lt.{0} Nat instLTNat b_4                 (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0)))               (Nat.decLt b_4                 (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0)))))           (@IEEEFloat.Value.instDecidableValid._proof_1 b_0 b_2 b_3 b_4))       (fun (b_2 : Bool) =>         @Decidable.intro (@IEEEFloat.Value.Valid b_0 (@IEEEFloat.Value.inf b_0 b_2)) Bool.true           (@IEEEFloat.Value.instDecidableValid._proof_2 b_0 b_2))       fun (b_2 : Bool) (b_3 : Nat) =>       @Decidable.intro (@IEEEFloat.Value.Valid b_0 (@IEEEFloat.Value.nan b_0 b_2 b_3))         (Bool.and           (@Decidable.decide             (@LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) b_3)             (Nat.decLt (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) b_3))           (@Decidable.decide             (@LT.lt.{0} Nat instLTNat b_3               (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))                 (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0)))             (Nat.decLt b_3               (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@instPowNat.{0} Nat instNatPowNat))                 (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (IEEEFloat.Format.fracBits b_0)))))         (@IEEEFloat.Value.instDecidableValid._proof_3 b_0 b_2 b_3)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.sign.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.sign b_0 b_1)     (@IEEEFloat.Value.Valid.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => Bool) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) => b_2) (fun (b_2 : Bool) => b_2) fun (b_2 : Bool) (b_3 : Nat) => b_2) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.encode.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (IEEEFloat.Bits b_0) (@IEEEFloat.encode b_0 b_1)     (@IEEEFloat.Value.Valid.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => IEEEFloat.Bits b_0) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) => @IEEEFloat.Bits.ofFields b_0 b_2 b_3 b_4)       (fun (b_2 : Bool) =>         @IEEEFloat.Bits.ofFields b_0 b_2 (IEEEFloat.Format.maxBExp b_0)           (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))       fun (b_2 : Bool) (b_3 : Nat) => @IEEEFloat.Bits.ofFields b_0 b_2 (IEEEFloat.Format.maxBExp b_0) b_3) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqValue.decEq.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 b_2 : IEEEFloat.Value b_0),   @Eq.{1} (Decidable (@Eq.{1} (IEEEFloat.Value b_0) b_1 b_2)) (@IEEEFloat.instDecidableEqValue.decEq b_0 b_1 b_2)     (@IEEEFloat.instDecidableEqValue.decEq.match_1.{1} b_0       (fun (b_3 b_4 : IEEEFloat.Value b_0) => Decidable (@Eq.{1} (IEEEFloat.Value b_0) b_3 b_4)) b_1 b_2       (fun (b_3 : Bool) (b_4 b_5 : Nat) (b_6 : Bool) (b_7 b_8 : Nat) =>         @dite.{1}           (Decidable             (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)               (@IEEEFloat.Value.finite b_0 b_6 b_7 b_8)))           (@Eq.{1} Bool b_3 b_6) (instDecidableEqBool b_3 b_6)           (fun (b_9 : @Eq.{1} Bool b_3 b_6) =>             @Eq.ndrec.{1, 1} Bool b_3               (fun (b_10 : Bool) =>                 Decidable                   (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                     (@IEEEFloat.Value.finite b_0 b_10 b_7 b_8)))               (@dite.{1}                 (Decidable                   (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                     (@IEEEFloat.Value.finite b_0 b_3 b_7 b_8)))                 (@Eq.{1} Nat b_4 b_7) (instDecidableEqNat b_4 b_7)                 (fun (b_10 : @Eq.{1} Nat b_4 b_7) =>                   @Eq.ndrec.{1, 1} Nat b_4                     (fun (b_11 : Nat) =>                       Decidable                         (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                           (@IEEEFloat.Value.finite b_0 b_3 b_11 b_8)))                     (@dite.{1}                       (Decidable                         (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                           (@IEEEFloat.Value.finite b_0 b_3 b_4 b_8)))                       (@Eq.{1} Nat b_5 b_8) (instDecidableEqNat b_5 b_8)                       (fun (b_11 : @Eq.{1} Nat b_5 b_8) =>                         @Eq.ndrec.{1, 1} Nat b_5                           (fun (b_12 : Nat) =>                             Decidable                               (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                                 (@IEEEFloat.Value.finite b_0 b_3 b_4 b_12)))                           (@Decidable.isTrue                             (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                               (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5))                             (@IEEEFloat.instDecidableEqValue.decEq._proof_1 b_0 b_3 b_4 b_5))                           b_8 b_11)                       fun (b_11 : Not (@Eq.{1} Nat b_5 b_8)) =>                       @Decidable.isFalse                         (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                           (@IEEEFloat.Value.finite b_0 b_3 b_4 b_8))                         (@IEEEFloat.instDecidableEqValue.decEq._proof_3 b_0 b_3 b_4 b_5 b_8 b_11))                     b_7 b_10)                 fun (b_10 : Not (@Eq.{1} Nat b_4 b_7)) =>                 @Decidable.isFalse                   (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)                     (@IEEEFloat.Value.finite b_0 b_3 b_7 b_8))                   (@IEEEFloat.instDecidableEqValue.decEq._proof_4 b_0 b_3 b_4 b_5 b_7 b_8 b_10))               b_6 b_9)           fun (b_9 : Not (@Eq.{1} Bool b_3 b_6)) =>           @Decidable.isFalse             (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5)               (@IEEEFloat.Value.finite b_0 b_6 b_7 b_8))             (@IEEEFloat.instDecidableEqValue.decEq._proof_5 b_0 b_3 b_4 b_5 b_6 b_7 b_8 b_9))       (fun (b_3 : Bool) (b_4 b_5 : Nat) (b_6 : Bool) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5) (@IEEEFloat.Value.inf b_0 b_6))           (@IEEEFloat.instDecidableEqValue.decEq._proof_6 b_0 b_3 b_4 b_5 b_6))       (fun (b_3 : Bool) (b_4 b_5 : Nat) (b_6 : Bool) (b_7 : Nat) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5) (@IEEEFloat.Value.nan b_0 b_6 b_7))           (@IEEEFloat.instDecidableEqValue.decEq._proof_7 b_0 b_3 b_4 b_5 b_6 b_7))       (fun (b_3 b_4 : Bool) (b_5 b_6 : Nat) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.finite b_0 b_4 b_5 b_6))           (@IEEEFloat.instDecidableEqValue.decEq._proof_8 b_0 b_3 b_4 b_5 b_6))       (fun (b_3 b_4 : Bool) =>         @dite.{1}           (Decidable (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.inf b_0 b_4)))           (@Eq.{1} Bool b_3 b_4) (instDecidableEqBool b_3 b_4)           (fun (b_5 : @Eq.{1} Bool b_3 b_4) =>             @Eq.ndrec.{1, 1} Bool b_3               (fun (b_6 : Bool) =>                 Decidable (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.inf b_0 b_6)))               (@Decidable.isTrue                 (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.inf b_0 b_3))                 (@IEEEFloat.instDecidableEqValue.decEq._proof_2 b_0 b_3))               b_4 b_5)           fun (b_5 : Not (@Eq.{1} Bool b_3 b_4)) =>           @Decidable.isFalse             (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.inf b_0 b_4))             (@IEEEFloat.instDecidableEqValue.decEq._proof_9 b_0 b_3 b_4 b_5))       (fun (b_3 b_4 : Bool) (b_5 : Nat) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_3) (@IEEEFloat.Value.nan b_0 b_4 b_5))           (@IEEEFloat.instDecidableEqValue.decEq._proof_10 b_0 b_3 b_4 b_5))       (fun (b_3 : Bool) (b_4 : Nat) (b_5 : Bool) (b_6 b_7 : Nat) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.finite b_0 b_5 b_6 b_7))           (@IEEEFloat.instDecidableEqValue.decEq._proof_11 b_0 b_3 b_4 b_5 b_6 b_7))       (fun (b_3 : Bool) (b_4 : Nat) (b_5 : Bool) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.inf b_0 b_5))           (@IEEEFloat.instDecidableEqValue.decEq._proof_12 b_0 b_3 b_4 b_5))       fun (b_3 : Bool) (b_4 : Nat) (b_5 : Bool) (b_6 : Nat) =>       @dite.{1}         (Decidable           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.nan b_0 b_5 b_6)))         (@Eq.{1} Bool b_3 b_5) (instDecidableEqBool b_3 b_5)         (fun (b_7 : @Eq.{1} Bool b_3 b_5) =>           @Eq.ndrec.{1, 1} Bool b_3             (fun (b_8 : Bool) =>               Decidable                 (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.nan b_0 b_8 b_6)))             (@dite.{1}               (Decidable                 (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.nan b_0 b_3 b_6)))               (@Eq.{1} Nat b_4 b_6) (instDecidableEqNat b_4 b_6)               (fun (b_8 : @Eq.{1} Nat b_4 b_6) =>                 @Eq.ndrec.{1, 1} Nat b_4                   (fun (b_9 : Nat) =>                     Decidable                       (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4)                         (@IEEEFloat.Value.nan b_0 b_3 b_9)))                   (@Decidable.isTrue                     (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4)                       (@IEEEFloat.Value.nan b_0 b_3 b_4))                     (@IEEEFloat.instDecidableEqValue.decEq._proof_15 b_0 b_3 b_4))                   b_6 b_8)               fun (b_8 : Not (@Eq.{1} Nat b_4 b_6)) =>               @Decidable.isFalse                 (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.nan b_0 b_3 b_6))                 (@IEEEFloat.instDecidableEqValue.decEq._proof_13 b_0 b_3 b_4 b_6 b_8))             b_5 b_7)         fun (b_7 : Not (@Eq.{1} Bool b_3 b_5)) =>         @Decidable.isFalse           (@Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_3 b_4) (@IEEEFloat.Value.nan b_0 b_5 b_6))           (@IEEEFloat.instDecidableEqValue.decEq._proof_14 b_0 b_3 b_4 b_5 b_6 b_7)) := by intros; rfl
-- END GENERATED ALIASES

namespace X86Float

/-- QNaN floating-point indefinite, the x86 default NaN: sign 1, quiet bit
set, payload 0. -/
def Value.defaultNaN (f : Format) : Value f := .nan true (Value.quietBit f)

/-- The x86 default NaN encoding. -/
def Bits.defaultNaN (f : Format) : Bits f := encode (Value.defaultNaN f)

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Bits
export X86Float.Bits (defaultNaN)
end IEEEFloat.Bits
namespace IEEEFloat.Value
export X86Float.Value (defaultNaN)
end IEEEFloat.Value
-- END GENERATED METHOD ALIASES

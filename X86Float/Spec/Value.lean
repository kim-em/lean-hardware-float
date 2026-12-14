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
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Bits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{2} Type (IEEEFloat.Bits b_0) (IEEEFloat.Bits b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Bits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.bexp.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Nat (@IEEEFloat.Bits.bexp b_0 b_1) (@IEEEFloat.Bits.bexp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.bexp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.cls.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} IEEEFloat.FpClass (@IEEEFloat.Bits.cls b_0 b_1) (@IEEEFloat.Bits.cls b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.cls); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.frac.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Nat (@IEEEFloat.Bits.frac b_0 b_1) (@IEEEFloat.Bits.frac b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.frac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isFinite.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isFinite b_0 b_1) (@IEEEFloat.Bits.isFinite b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isFinite); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isInf.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isInf b_0 b_1) (@IEEEFloat.Bits.isInf b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isInf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isNaN.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isNaN b_0 b_1) (@IEEEFloat.Bits.isNaN b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isQNaN.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isQNaN b_0 b_1) (@IEEEFloat.Bits.isQNaN b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isQNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isSNaN.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isSNaN b_0 b_1) (@IEEEFloat.Bits.isSNaN b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isSNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isSubnormal.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isSubnormal b_0 b_1) (@IEEEFloat.Bits.isSubnormal b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isSubnormal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.isZero.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.isZero b_0 b_1) (@IEEEFloat.Bits.isZero b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.isZero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.ofFields.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : Bool) (b_2 b_3 : Nat),   @Eq.{1} (IEEEFloat.Bits b_0) (@IEEEFloat.Bits.ofFields b_0 b_1 b_2 b_3) (@IEEEFloat.Bits.ofFields b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Bits.ofFields); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.quiet.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} (IEEEFloat.Bits b_0) (@IEEEFloat.Bits.quiet b_0 b_1) (@IEEEFloat.Bits.quiet b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.quiet); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.quietMask.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} (IEEEFloat.Bits b_0) (IEEEFloat.Bits.quietMask b_0) (IEEEFloat.Bits.quietMask b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Bits.quietMask); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.sign.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} Bool (@IEEEFloat.Bits.sign b_0 b_1) (@IEEEFloat.Bits.sign b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.sign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.signMask.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} (IEEEFloat.Bits b_0) (IEEEFloat.Bits.signMask b_0) (IEEEFloat.Bits.signMask b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Bits.signMask); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Bits.toRat?.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} (Option.{0} Rat) (@IEEEFloat.Bits.toRat? b_0 b_1) (@IEEEFloat.Bits.toRat? b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Bits.toRat?); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass) (b_2 : b_0 IEEEFloat.FpClass.zero)   (b_3 : b_0 IEEEFloat.FpClass.subnormal) (b_4 : b_0 IEEEFloat.FpClass.normal) (b_5 : b_0 IEEEFloat.FpClass.infinite)   (b_6 : b_0 IEEEFloat.FpClass.qnan) (b_7 : b_0 IEEEFloat.FpClass.snan),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7)     (@IEEEFloat.FpClass.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7; rhs; delta IEEEFloat.FpClass.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.FpClass)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.FpClass.ctorIdx b_2)) (b_4 : @IEEEFloat.FpClass.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.FpClass.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.FpClass.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.FpClass.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.FpClass.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.FpClass.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.FpClass.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.FpClass), @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_0) (IEEEFloat.FpClass.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.FpClass.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.infinite.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 3)) (b_3 : b_0 IEEEFloat.FpClass.infinite),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.infinite.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.infinite.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.infinite.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.FpClass} (b_3 : @Eq.{1} IEEEFloat.FpClass b_1 b_2),   @Eq.{u_1} (IEEEFloat.FpClass.noConfusionType.{u_1} b_0 b_1 b_2) (@IEEEFloat.FpClass.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.FpClass),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.FpClass.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.FpClass.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.FpClass.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.normal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 2)) (b_3 : b_0 IEEEFloat.FpClass.normal),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.normal.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.normal.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.normal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.ofNat.eq_def : type_of% (by have h : ∀ (b_0 : Nat), @Eq.{1} IEEEFloat.FpClass (IEEEFloat.FpClass.ofNat b_0) (IEEEFloat.FpClass.ofNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.FpClass.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.qnan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 4)) (b_3 : b_0 IEEEFloat.FpClass.qnan),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.qnan.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.qnan.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.qnan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass) (b_2 : b_0 IEEEFloat.FpClass.zero)   (b_3 : b_0 IEEEFloat.FpClass.subnormal) (b_4 : b_0 IEEEFloat.FpClass.normal) (b_5 : b_0 IEEEFloat.FpClass.infinite)   (b_6 : b_0 IEEEFloat.FpClass.qnan) (b_7 : b_0 IEEEFloat.FpClass.snan),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7)     (@IEEEFloat.FpClass.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7; rhs; delta IEEEFloat.FpClass.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.snan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 5)) (b_3 : b_0 IEEEFloat.FpClass.snan),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.snan.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.snan.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.snan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.subnormal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.FpClass.subnormal),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.subnormal.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.subnormal.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.subnormal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.FpClass.zero.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.FpClass → Sort u_1} (b_1 : IEEEFloat.FpClass)   (b_2 : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx b_1) (nat_lit 0)) (b_3 : b_0 IEEEFloat.FpClass.zero),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.FpClass.zero.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.FpClass.zero.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.FpClass.zero.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.Valid.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Prop (@IEEEFloat.Value.Valid b_0 b_1) (@IEEEFloat.Value.Valid b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.Valid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : IEEEFloat.Value b_0)   (b_3 : (b_3 : Bool) → (b_4 b_5 : Nat) → b_1 (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5))   (b_4 : (b_4 : Bool) → b_1 (@IEEEFloat.Value.inf b_0 b_4))   (b_5 : (b_5 : Bool) → (b_6 : Nat) → b_1 (@IEEEFloat.Value.nan b_0 b_5 b_6)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Value.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5)     (@IEEEFloat.Value.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Value.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.cls.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} IEEEFloat.FpClass (@IEEEFloat.Value.cls b_0 b_1) (@IEEEFloat.Value.cls b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.cls); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : Nat) (b_3 : IEEEFloat.Value b_0)   (b_4 : @Eq.{1} Nat b_2 (@IEEEFloat.Value.ctorIdx b_0 b_3)) (b_5 : @IEEEFloat.Value.ctorElimType.{u_1} b_0 b_1 b_2),   @Eq.{u_1} (b_1 b_3) (@IEEEFloat.Value.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4 b_5)     (@IEEEFloat.Value.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Value.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Value.ctorElimType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Value.ctorElimType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Value.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.ctorIdx.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx b_0 b_1) (@IEEEFloat.Value.ctorIdx b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.finite.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : IEEEFloat.Value b_0)   (b_3 : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx b_0 b_2) (nat_lit 0))   (b_4 : (b_4 : Bool) → (b_5 b_6 : Nat) → b_1 (@IEEEFloat.Value.finite b_0 b_4 b_5 b_6)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Value.finite.elim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Value.finite.elim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Value.finite.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.finite.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : Sort u_1} {b_2 : Bool} {b_3 b_4 : Nat} {b_5 : Bool} {b_6 b_7 : Nat}   (b_8 :     @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.finite b_0 b_2 b_3 b_4) (@IEEEFloat.Value.finite b_0 b_5 b_6 b_7))   (b_9 : @Eq.{1} Bool b_2 b_5 → @Eq.{1} Nat b_3 b_6 → @Eq.{1} Nat b_4 b_7 → b_1),   @Eq.{u_1} b_1 (@IEEEFloat.Value.finite.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9)     (@IEEEFloat.Value.finite.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9; rhs; delta IEEEFloat.Value.finite.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.inf.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : IEEEFloat.Value b_0)   (b_3 : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx b_0 b_2) (nat_lit 1))   (b_4 : (b_4 : Bool) → b_1 (@IEEEFloat.Value.inf b_0 b_4)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Value.inf.elim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Value.inf.elim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Value.inf.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.inf.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : Sort u_1} {b_2 b_3 : Bool}   (b_4 : @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.inf b_0 b_2) (@IEEEFloat.Value.inf b_0 b_3))   (b_5 : @Eq.{1} Bool b_2 b_3 → b_1),   @Eq.{u_1} b_1 (@IEEEFloat.Value.inf.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5)     (@IEEEFloat.Value.inf.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Value.inf.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.instDecidableValid.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (Decidable (@IEEEFloat.Value.Valid b_0 b_1)) (@IEEEFloat.Value.instDecidableValid b_0 b_1)     (@IEEEFloat.Value.instDecidableValid b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.instDecidableValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.isQNaN.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.isQNaN b_0 b_1) (@IEEEFloat.Value.isQNaN b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.isQNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.isSNaN.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.isSNaN b_0 b_1) (@IEEEFloat.Value.isSNaN b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.isSNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.isSubnormal.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.isSubnormal b_0 b_1) (@IEEEFloat.Value.isSubnormal b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.isSubnormal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.isZero.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.isZero b_0 b_1) (@IEEEFloat.Value.isZero b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.isZero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.maxFinite.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : Bool),   @Eq.{1} (IEEEFloat.Value b_0) (IEEEFloat.Value.maxFinite b_0 b_1) (IEEEFloat.Value.maxFinite b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.maxFinite); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.nan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : IEEEFloat.Value b_0)   (b_3 : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx b_0 b_2) (nat_lit 2))   (b_4 : (b_4 : Bool) → (b_5 : Nat) → b_1 (@IEEEFloat.Value.nan b_0 b_4 b_5)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Value.nan.elim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Value.nan.elim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Value.nan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.nan.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : Sort u_1} {b_2 : Bool} {b_3 : Nat} {b_4 : Bool} {b_5 : Nat}   (b_6 : @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.nan b_0 b_2 b_3) (@IEEEFloat.Value.nan b_0 b_4 b_5))   (b_7 : @Eq.{1} Bool b_2 b_4 → @Eq.{1} Nat b_3 b_5 → b_1),   @Eq.{u_1} b_1 (@IEEEFloat.Value.nan.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7)     (@IEEEFloat.Value.nan.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7; rhs; delta IEEEFloat.Value.nan.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 : IEEEFloat.Format} {b_2 : IEEEFloat.Value b_1} {b_3 : IEEEFloat.Format}   {b_4 : IEEEFloat.Value b_3} (b_5 : @Eq.{1} IEEEFloat.Format b_1 b_3)   (b_6 : @HEq.{1} (IEEEFloat.Value b_1) b_2 (IEEEFloat.Value b_3) b_4),   @Eq.{u_1} (@IEEEFloat.Value.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Value.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (@IEEEFloat.Value.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.Value.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) {b_1 : IEEEFloat.Format} (b_2 : IEEEFloat.Value b_1) {b_3 : IEEEFloat.Format}   (b_4 : IEEEFloat.Value b_3),   @Eq.{u_1 + 1} (Sort u_1) (@IEEEFloat.Value.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Value.noConfusionType.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Value.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.quietBit.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Value.quietBit b_0) (IEEEFloat.Value.quietBit b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Value.quietBit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Value b_0 → Sort u_1} (b_2 : IEEEFloat.Value b_0)   (b_3 : (b_3 : Bool) → (b_4 b_5 : Nat) → b_1 (@IEEEFloat.Value.finite b_0 b_3 b_4 b_5))   (b_4 : (b_4 : Bool) → b_1 (@IEEEFloat.Value.inf b_0 b_4))   (b_5 : (b_5 : Bool) → (b_6 : Nat) → b_1 (@IEEEFloat.Value.nan b_0 b_5 b_6)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Value.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5)     (@IEEEFloat.Value.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Value.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.sign.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} Bool (@IEEEFloat.Value.sign b_0 b_1) (@IEEEFloat.Value.sign b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.sign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.signRat.eq_def : type_of% (by have h : ∀ (b_0 : Bool), @Eq.{1} Rat (IEEEFloat.Value.signRat b_0) (IEEEFloat.Value.signRat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Value.signRat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Value.zero.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : Bool),   @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.zero b_0 b_1) (@IEEEFloat.Value.zero b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Value.zero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.decode.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.decode b_0 b_1) (@IEEEFloat.decode b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.decode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.encode.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (IEEEFloat.Bits b_0) (@IEEEFloat.encode b_0 b_1) (@IEEEFloat.encode b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.encode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqFpClass.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.FpClass),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.FpClass b_0 b_1)) (IEEEFloat.instDecidableEqFpClass b_0 b_1)     (IEEEFloat.instDecidableEqFpClass b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (DecidableEq.{1} (IEEEFloat.Value b_0)) (@IEEEFloat.instDecidableEqValue b_0)     (@IEEEFloat.instDecidableEqValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instDecidableEqValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqValue.decEq.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 b_2 : IEEEFloat.Value b_0),   @Eq.{1} (Decidable (@Eq.{1} (IEEEFloat.Value b_0) b_1 b_2)) (@IEEEFloat.instDecidableEqValue.decEq b_0 b_1 b_2)     (@IEEEFloat.instDecidableEqValue.decEq b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.instDecidableEqValue.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedFpClass.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.FpClass) IEEEFloat.instInhabitedFpClass IEEEFloat.instInhabitedFpClass := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedFpClass.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.FpClass IEEEFloat.instInhabitedFpClass.default IEEEFloat.instInhabitedFpClass.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFpClass.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (Inhabited.{1} (IEEEFloat.Value b_0)) (@IEEEFloat.instInhabitedValue b_0) (@IEEEFloat.instInhabitedValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instInhabitedValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedValue.default.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.instInhabitedValue.default b_0) (@IEEEFloat.instInhabitedValue.default b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instInhabitedValue.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprFpClass.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.FpClass) IEEEFloat.instReprFpClass IEEEFloat.instReprFpClass := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (Repr.{0} (IEEEFloat.Value b_0)) (@IEEEFloat.instReprValue b_0) (@IEEEFloat.instReprValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instReprValue); exact @h) := by intros; rfl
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

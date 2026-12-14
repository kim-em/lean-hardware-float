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
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Bits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{2} Type (IEEEFloat.Bits f) (IEEEFloat.Bits f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Bits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.bexp.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Nat (@IEEEFloat.Bits.bexp f b) (@IEEEFloat.Bits.bexp f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.bexp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.cls.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} IEEEFloat.FpClass (@IEEEFloat.Bits.cls f b) (@IEEEFloat.Bits.cls f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.cls); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.frac.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Nat (@IEEEFloat.Bits.frac f b) (@IEEEFloat.Bits.frac f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.frac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isFinite.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} Bool (@IEEEFloat.Bits.isFinite f b) (@IEEEFloat.Bits.isFinite f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isFinite); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isInf.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.isInf f b) (@IEEEFloat.Bits.isInf f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isInf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isNaN.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.isNaN f b) (@IEEEFloat.Bits.isNaN f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isQNaN.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.isQNaN f b) (@IEEEFloat.Bits.isQNaN f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isQNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isSNaN.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.isSNaN f b) (@IEEEFloat.Bits.isSNaN f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isSNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isSubnormal.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} Bool (@IEEEFloat.Bits.isSubnormal f b) (@IEEEFloat.Bits.isSubnormal f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isSubnormal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.isZero.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.isZero f b) (@IEEEFloat.Bits.isZero f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.isZero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.ofFields.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (s : Bool) (be m : Nat),   @Eq.{1} (IEEEFloat.Bits f) (@IEEEFloat.Bits.ofFields f s be m) (@IEEEFloat.Bits.ofFields f s be m) := (by intros; rfl); (conv at h => ext f s be m; rhs; delta IEEEFloat.Bits.ofFields); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.quiet.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} (IEEEFloat.Bits f) (@IEEEFloat.Bits.quiet f b) (@IEEEFloat.Bits.quiet f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.quiet); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.quietMask.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Bits.quietMask f) (IEEEFloat.Bits.quietMask f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Bits.quietMask); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.sign.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f), @Eq.{1} Bool (@IEEEFloat.Bits.sign f b) (@IEEEFloat.Bits.sign f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.sign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.signMask.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Bits.signMask f) (IEEEFloat.Bits.signMask f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Bits.signMask); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Bits.toRat?.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} (Option.{0} Rat) (@IEEEFloat.Bits.toRat? f b) (@IEEEFloat.Bits.toRat? f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Bits.toRat?); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass) (zero : motive IEEEFloat.FpClass.zero)   (subnormal : motive IEEEFloat.FpClass.subnormal) (normal : motive IEEEFloat.FpClass.normal)   (infinite : motive IEEEFloat.FpClass.infinite) (qnan : motive IEEEFloat.FpClass.qnan)   (snan : motive IEEEFloat.FpClass.snan),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.casesOn.{u_1} motive t zero subnormal normal infinite qnan snan)     (@IEEEFloat.FpClass.casesOn.{u_1} motive t zero subnormal normal infinite qnan snan) := (by intros; rfl); (conv at h => ext motive t zero subnormal normal infinite qnan snan; rhs; delta IEEEFloat.FpClass.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.FpClass.ctorIdx t)) (k : @IEEEFloat.FpClass.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.FpClass.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.FpClass.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.FpClass.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.FpClass.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.FpClass.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.FpClass.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.FpClass), @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx x) (IEEEFloat.FpClass.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.FpClass.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.infinite.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 3)) (infinite : motive IEEEFloat.FpClass.infinite),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.infinite.elim.{u_1} motive t h infinite)     (@IEEEFloat.FpClass.infinite.elim.{u_1} motive t h infinite) := (by intros; rfl); (conv at h => ext motive t h infinite; rhs; delta IEEEFloat.FpClass.infinite.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.FpClass} (h : @Eq.{1} IEEEFloat.FpClass x y),   @Eq.{u_1} (IEEEFloat.FpClass.noConfusionType.{u_1} P x y) (@IEEEFloat.FpClass.noConfusion.{u_1} P x y h)     (@IEEEFloat.FpClass.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.FpClass.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.FpClass),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.FpClass.noConfusionType.{u_1} P x y)     (IEEEFloat.FpClass.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.FpClass.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.normal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 2)) (normal : motive IEEEFloat.FpClass.normal),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.normal.elim.{u_1} motive t h normal)     (@IEEEFloat.FpClass.normal.elim.{u_1} motive t h normal) := (by intros; rfl); (conv at h => ext motive t h normal; rhs; delta IEEEFloat.FpClass.normal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.FpClass.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.FpClass (IEEEFloat.FpClass.ofNat n) (IEEEFloat.FpClass.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.FpClass.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.qnan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 4)) (qnan : motive IEEEFloat.FpClass.qnan),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.qnan.elim.{u_1} motive t h qnan)     (@IEEEFloat.FpClass.qnan.elim.{u_1} motive t h qnan) := (by intros; rfl); (conv at h => ext motive t h qnan; rhs; delta IEEEFloat.FpClass.qnan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass) (zero : motive IEEEFloat.FpClass.zero)   (subnormal : motive IEEEFloat.FpClass.subnormal) (normal : motive IEEEFloat.FpClass.normal)   (infinite : motive IEEEFloat.FpClass.infinite) (qnan : motive IEEEFloat.FpClass.qnan)   (snan : motive IEEEFloat.FpClass.snan),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.recOn.{u_1} motive t zero subnormal normal infinite qnan snan)     (@IEEEFloat.FpClass.recOn.{u_1} motive t zero subnormal normal infinite qnan snan) := (by intros; rfl); (conv at h => ext motive t zero subnormal normal infinite qnan snan; rhs; delta IEEEFloat.FpClass.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.snan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 5)) (snan : motive IEEEFloat.FpClass.snan),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.snan.elim.{u_1} motive t h snan)     (@IEEEFloat.FpClass.snan.elim.{u_1} motive t h snan) := (by intros; rfl); (conv at h => ext motive t h snan; rhs; delta IEEEFloat.FpClass.snan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.subnormal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 1)) (subnormal : motive IEEEFloat.FpClass.subnormal),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.subnormal.elim.{u_1} motive t h subnormal)     (@IEEEFloat.FpClass.subnormal.elim.{u_1} motive t h subnormal) := (by intros; rfl); (conv at h => ext motive t h subnormal; rhs; delta IEEEFloat.FpClass.subnormal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.FpClass.zero.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.FpClass → Sort u_1} (t : IEEEFloat.FpClass)   (h : @Eq.{1} Nat (IEEEFloat.FpClass.ctorIdx t) (nat_lit 0)) (zero : motive IEEEFloat.FpClass.zero),   @Eq.{u_1} (motive t) (@IEEEFloat.FpClass.zero.elim.{u_1} motive t h zero)     (@IEEEFloat.FpClass.zero.elim.{u_1} motive t h zero) := (by intros; rfl); (conv at h => ext motive t h zero; rhs; delta IEEEFloat.FpClass.zero.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.Valid.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} Prop (@IEEEFloat.Value.Valid f b_1) (@IEEEFloat.Value.Valid f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.Valid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (t : IEEEFloat.Value f)   (finite : (b_3 : Bool) → (b_4 b_5 : Nat) → motive (@IEEEFloat.Value.finite f b_3 b_4 b_5))   (inf : (b_4 : Bool) → motive (@IEEEFloat.Value.inf f b_4))   (nan : (b_5 : Bool) → (b_6 : Nat) → motive (@IEEEFloat.Value.nan f b_5 b_6)),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.casesOn.{u_1} f motive t finite inf nan)     (@IEEEFloat.Value.casesOn.{u_1} f motive t finite inf nan) := (by intros; rfl); (conv at h => ext f motive t finite inf nan; rhs; delta IEEEFloat.Value.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.cls.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} IEEEFloat.FpClass (@IEEEFloat.Value.cls f b_1) (@IEEEFloat.Value.cls f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.cls); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.Value f)   (h : @Eq.{1} Nat ctorIdx (@IEEEFloat.Value.ctorIdx f t)) (k : @IEEEFloat.Value.ctorElimType.{u_1} f motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.ctorElim.{u_1} f motive ctorIdx t h k)     (@IEEEFloat.Value.ctorElim.{u_1} f motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext f motive ctorIdx t h k; rhs; delta IEEEFloat.Value.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Value.ctorElimType.{u_1} f motive ctorIdx)     (@IEEEFloat.Value.ctorElimType.{u_1} f motive ctorIdx) := (by intros; rfl); (conv at h => ext f motive ctorIdx; rhs; delta IEEEFloat.Value.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.ctorIdx.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (x : IEEEFloat.Value f),   @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx f x) (@IEEEFloat.Value.ctorIdx f x) := (by intros; rfl); (conv at h => ext f x; rhs; delta IEEEFloat.Value.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.finite.elim.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (t : IEEEFloat.Value f)   (h : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx f t) (nat_lit 0))   (finite : (b_4 : Bool) → (b_5 b_6 : Nat) → motive (@IEEEFloat.Value.finite f b_4 b_5 b_6)),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.finite.elim.{u_1} f motive t h finite)     (@IEEEFloat.Value.finite.elim.{u_1} f motive t h finite) := (by intros; rfl); (conv at h => ext f motive t h finite; rhs; delta IEEEFloat.Value.finite.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.finite.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {P : Sort u_1} {s : Bool} {be m : Nat} {s' : Bool} {be' m' : Nat}   (eq : @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.Value.finite f s be m) (@IEEEFloat.Value.finite f s' be' m'))   (k : @Eq.{1} Bool s s' → @Eq.{1} Nat be be' → @Eq.{1} Nat m m' → P),   @Eq.{u_1} P (@IEEEFloat.Value.finite.noConfusion.{u_1} f P s be m s' be' m' eq k)     (@IEEEFloat.Value.finite.noConfusion.{u_1} f P s be m s' be' m' eq k) := (by intros; rfl); (conv at h => ext f P s be m s' be' m' eq k; rhs; delta IEEEFloat.Value.finite.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.inf.elim.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (t : IEEEFloat.Value f)   (h : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx f t) (nat_lit 1))   (inf : (b_4 : Bool) → motive (@IEEEFloat.Value.inf f b_4)),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.inf.elim.{u_1} f motive t h inf)     (@IEEEFloat.Value.inf.elim.{u_1} f motive t h inf) := (by intros; rfl); (conv at h => ext f motive t h inf; rhs; delta IEEEFloat.Value.inf.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.inf.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {P : Sort u_1} {s s' : Bool}   (eq : @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.Value.inf f s) (@IEEEFloat.Value.inf f s')) (k : @Eq.{1} Bool s s' → P),   @Eq.{u_1} P (@IEEEFloat.Value.inf.noConfusion.{u_1} f P s s' eq k)     (@IEEEFloat.Value.inf.noConfusion.{u_1} f P s s' eq k) := (by intros; rfl); (conv at h => ext f P s s' eq k; rhs; delta IEEEFloat.Value.inf.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.instDecidableValid.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} (Decidable (@IEEEFloat.Value.Valid f b_1)) (@IEEEFloat.Value.instDecidableValid f b_1)     (@IEEEFloat.Value.instDecidableValid f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.instDecidableValid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.isQNaN.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.isQNaN f v) (@IEEEFloat.Value.isQNaN f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.isQNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.isSNaN.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.isSNaN f v) (@IEEEFloat.Value.isSNaN f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.isSNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.isSubnormal.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.isSubnormal f v) (@IEEEFloat.Value.isSubnormal f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.isSubnormal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.isZero.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.isZero f v) (@IEEEFloat.Value.isZero f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.isZero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.maxFinite.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (s : Bool),   @Eq.{1} (IEEEFloat.Value f) (IEEEFloat.Value.maxFinite f s) (IEEEFloat.Value.maxFinite f s) := (by intros; rfl); (conv at h => ext f s; rhs; delta IEEEFloat.Value.maxFinite); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.nan.elim.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (t : IEEEFloat.Value f)   (h : @Eq.{1} Nat (@IEEEFloat.Value.ctorIdx f t) (nat_lit 2))   (nan : (b_4 : Bool) → (b_5 : Nat) → motive (@IEEEFloat.Value.nan f b_4 b_5)),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.nan.elim.{u_1} f motive t h nan)     (@IEEEFloat.Value.nan.elim.{u_1} f motive t h nan) := (by intros; rfl); (conv at h => ext f motive t h nan; rhs; delta IEEEFloat.Value.nan.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.nan.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {P : Sort u_1} {s : Bool} {m : Nat} {s' : Bool} {m' : Nat}   (eq : @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.Value.nan f s m) (@IEEEFloat.Value.nan f s' m'))   (k : @Eq.{1} Bool s s' → @Eq.{1} Nat m m' → P),   @Eq.{u_1} P (@IEEEFloat.Value.nan.noConfusion.{u_1} f P s m s' m' eq k)     (@IEEEFloat.Value.nan.noConfusion.{u_1} f P s m s' m' eq k) := (by intros; rfl); (conv at h => ext f P s m s' m' eq k; rhs; delta IEEEFloat.Value.nan.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {f : IEEEFloat.Format} {t : IEEEFloat.Value f} {f' : IEEEFloat.Format} {t' : IEEEFloat.Value f'}   (eq_1 : @Eq.{1} IEEEFloat.Format f f') (eq_2 : @HEq.{1} (IEEEFloat.Value f) t (IEEEFloat.Value f') t'),   @Eq.{u_1} (@IEEEFloat.Value.noConfusionType.{u_1} P f t f' t')     (@IEEEFloat.Value.noConfusion.{u_1} P f t f' t' eq_1 eq_2)     (@IEEEFloat.Value.noConfusion.{u_1} P f t f' t' eq_1 eq_2) := (by intros; rfl); (conv at h => ext P f t f' t' eq_1 eq_2; rhs; delta IEEEFloat.Value.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) {f : IEEEFloat.Format} (t : IEEEFloat.Value f) {f' : IEEEFloat.Format} (t' : IEEEFloat.Value f'),   @Eq.{u_1 + 1} (Sort u_1) (@IEEEFloat.Value.noConfusionType.{u_1} P f t f' t')     (@IEEEFloat.Value.noConfusionType.{u_1} P f t f' t') := (by intros; rfl); (conv at h => ext P f t f' t'; rhs; delta IEEEFloat.Value.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.quietBit.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Value.quietBit f) (IEEEFloat.Value.quietBit f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Value.quietBit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Value.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {f : IEEEFloat.Format} {motive : IEEEFloat.Value f → Sort u_1} (t : IEEEFloat.Value f)   (finite : (b_3 : Bool) → (b_4 b_5 : Nat) → motive (@IEEEFloat.Value.finite f b_3 b_4 b_5))   (inf : (b_4 : Bool) → motive (@IEEEFloat.Value.inf f b_4))   (nan : (b_5 : Bool) → (b_6 : Nat) → motive (@IEEEFloat.Value.nan f b_5 b_6)),   @Eq.{u_1} (motive t) (@IEEEFloat.Value.recOn.{u_1} f motive t finite inf nan)     (@IEEEFloat.Value.recOn.{u_1} f motive t finite inf nan) := (by intros; rfl); (conv at h => ext f motive t finite inf nan; rhs; delta IEEEFloat.Value.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.sign.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} Bool (@IEEEFloat.Value.sign f b_1) (@IEEEFloat.Value.sign f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.sign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.signRat.eq_def : type_of% (by have h : ∀ (s : Bool), @Eq.{1} Rat (IEEEFloat.Value.signRat s) (IEEEFloat.Value.signRat s) := (by intros; rfl); (conv at h => ext s; rhs; delta IEEEFloat.Value.signRat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.zero.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (s : Bool), @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.Value.zero f s) (@IEEEFloat.Value.zero f s) := (by intros; rfl); (conv at h => ext f s; rhs; delta IEEEFloat.Value.zero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.decode.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.decode f b) (@IEEEFloat.decode f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.decode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.encode.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} (IEEEFloat.Bits f) (@IEEEFloat.encode f b_1) (@IEEEFloat.encode f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.encode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instDecidableEqFpClass.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.FpClass),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.FpClass b_0 b_1)) (IEEEFloat.instDecidableEqFpClass b_0 b_1)     (IEEEFloat.instDecidableEqFpClass b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instDecidableEqValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (DecidableEq.{1} (IEEEFloat.Value b_0)) (@IEEEFloat.instDecidableEqValue b_0)     (@IEEEFloat.instDecidableEqValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instDecidableEqValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instDecidableEqValue.decEq.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 b_2 : IEEEFloat.Value b_0),   @Eq.{1} (Decidable (@Eq.{1} (IEEEFloat.Value b_0) b_1 b_2)) (@IEEEFloat.instDecidableEqValue.decEq b_0 b_1 b_2)     (@IEEEFloat.instDecidableEqValue.decEq b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.instDecidableEqValue.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instInhabitedFpClass.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.FpClass) IEEEFloat.instInhabitedFpClass IEEEFloat.instInhabitedFpClass := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instInhabitedFpClass.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.FpClass IEEEFloat.instInhabitedFpClass.default IEEEFloat.instInhabitedFpClass.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFpClass.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instInhabitedValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (Inhabited.{1} (IEEEFloat.Value b_0)) (@IEEEFloat.instInhabitedValue b_0) (@IEEEFloat.instInhabitedValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instInhabitedValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instInhabitedValue.default.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format},   @Eq.{1} (IEEEFloat.Value f) (@IEEEFloat.instInhabitedValue.default f) (@IEEEFloat.instInhabitedValue.default f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.instInhabitedValue.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instReprFpClass.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.FpClass) IEEEFloat.instReprFpClass IEEEFloat.instReprFpClass := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprFpClass); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instReprValue.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format},   @Eq.{1} (Repr.{0} (IEEEFloat.Value b_0)) (@IEEEFloat.instReprValue b_0) (@IEEEFloat.instReprValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.instReprValue); exact @h) := by intros; rfl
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

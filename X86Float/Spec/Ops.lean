/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import X86Float.Spec.NaN
public import X86Float.Legacy

@[expose] public section

/-! The pre-split module `X86Float.Spec.Ops`: its architecture-neutral content is in `IEEEFloat.Spec.Basic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Spec.abs.eq_1
  have := @IEEEFloat.Spec.denormalFlag.eq_1
  have := @IEEEFloat.Spec.finite.eq_1
  have := @IEEEFloat.Spec.inf.eq_1
  have := @IEEEFloat.Spec.neg.eq_1
  have := @IEEEFloat.Spec.sumZeroSign.eq_1
  have := @IEEEFloat.Spec.zero.eq_1
  have := @IEEEFloat.Value.rat.eq_1
  have := @IEEEFloat.Spec.Cmp.casesOn.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.ctorElim.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.ctorElimType.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.ctorIdx.eq_1
  have := @IEEEFloat.Spec.Cmp.eq.elim.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.gt.elim.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.lt.elim.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.noConfusion.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.ofNat.eq_1
  have := @IEEEFloat.Spec.Cmp.recOn.eq_1.{0}
  have := @IEEEFloat.Spec.Cmp.unordered.elim.eq_1.{0}
  have := @IEEEFloat.Spec.cmp.eq_1
  have := @IEEEFloat.Spec.instDecidableEqCmp.eq_1
  have := @IEEEFloat.Spec.instInhabitedCmp.eq_1
  have := @IEEEFloat.Spec.instInhabitedCmp.default.eq_1
  have := @IEEEFloat.Spec.instReprCmp.eq_1
  have := @IEEEFloat.Spec.sqrtCandidates.eq_1
  have := @IEEEFloat.Spec.sqrtChoose.eq_1
  have := @IEEEFloat.Spec.sqrtPos.eq_1
  have := @IEEEFloat.Spec.toInt?.eq_1
  have := @IEEEFloat.Spec.truncate.eq_1
  trivial
namespace X86Float.Spec
export IEEEFloat.Spec (Cmp abs cmp denormalFlag finite inf instDecidableEqCmp instInhabitedCmp)
export IEEEFloat.Spec (instReprCmp neg sqrtCandidates sqrtChoose sqrtPos sumZeroSign toInt? truncate)
export IEEEFloat.Spec (zero abs.eq_1 denormalFlag.eq_1 finite.eq_1 inf.eq_1 neg.eq_1 sumZeroSign.eq_1 zero.eq_1)
export IEEEFloat.Spec (cmp.eq_1 instDecidableEqCmp.eq_1 instInhabitedCmp.eq_1 instReprCmp.eq_1 sqrtCandidates.eq_1 sqrtChoose.eq_1 sqrtPos.eq_1 toInt?.eq_1)
export IEEEFloat.Spec (truncate.eq_1)
end X86Float.Spec
namespace X86Float.Spec.Cmp
export IEEEFloat.Spec.Cmp (casesOn ctorElim ctorElimType ctorIdx eq gt lt noConfusion)
export IEEEFloat.Spec.Cmp (noConfusionType ofNat ofNat_ctorIdx rec recOn unordered casesOn.eq_1 ctorElim.eq_1)
export IEEEFloat.Spec.Cmp (ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.Spec.Cmp
namespace X86Float.Spec.Cmp.eq
export IEEEFloat.Spec.Cmp.eq (elim sizeOf_spec elim.eq_1)
end X86Float.Spec.Cmp.eq
namespace X86Float.Spec.Cmp.gt
export IEEEFloat.Spec.Cmp.gt (elim sizeOf_spec elim.eq_1)
end X86Float.Spec.Cmp.gt
namespace X86Float.Spec.Cmp.lt
export IEEEFloat.Spec.Cmp.lt (elim sizeOf_spec elim.eq_1)
end X86Float.Spec.Cmp.lt
namespace X86Float.Spec.Cmp.unordered
export IEEEFloat.Spec.Cmp.unordered (elim sizeOf_spec elim.eq_1)
end X86Float.Spec.Cmp.unordered
namespace X86Float.Spec.instInhabitedCmp
export IEEEFloat.Spec.instInhabitedCmp (default default.eq_1)
end X86Float.Spec.instInhabitedCmp
namespace X86Float.Spec.instReprCmp
export IEEEFloat.Spec.instReprCmp (repr)
end X86Float.Spec.instReprCmp
namespace X86Float.Value
export IEEEFloat.Value (rat rat.eq_1)
end X86Float.Value
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp) (lt : motive IEEEFloat.Spec.Cmp.lt)   (eq : motive IEEEFloat.Spec.Cmp.eq) (gt : motive IEEEFloat.Spec.Cmp.gt)   (unordered : motive IEEEFloat.Spec.Cmp.unordered),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.casesOn.{u_1} motive t lt eq gt unordered)     (@IEEEFloat.Spec.Cmp.casesOn.{u_1} motive t lt eq gt unordered) := (by intros; rfl); (conv at h => ext motive t lt eq gt unordered; rhs; delta IEEEFloat.Spec.Cmp.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.Spec.Cmp)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.Spec.Cmp.ctorIdx t)) (k : @IEEEFloat.Spec.Cmp.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.Spec.Cmp.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.Spec.Cmp.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Spec.Cmp.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.Spec.Cmp.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.Spec.Cmp.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.Cmp.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Spec.Cmp), @Eq.{1} Nat (IEEEFloat.Spec.Cmp.ctorIdx x) (IEEEFloat.Spec.Cmp.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Spec.Cmp.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.eq.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp)   (h : @Eq.{1} Nat (IEEEFloat.Spec.Cmp.ctorIdx t) (nat_lit 1)) (eq : motive IEEEFloat.Spec.Cmp.eq),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.eq.elim.{u_1} motive t h eq)     (@IEEEFloat.Spec.Cmp.eq.elim.{u_1} motive t h eq) := (by intros; rfl); (conv at h => ext motive t h eq; rhs; delta IEEEFloat.Spec.Cmp.eq.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.gt.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp)   (h : @Eq.{1} Nat (IEEEFloat.Spec.Cmp.ctorIdx t) (nat_lit 2)) (gt : motive IEEEFloat.Spec.Cmp.gt),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.gt.elim.{u_1} motive t h gt)     (@IEEEFloat.Spec.Cmp.gt.elim.{u_1} motive t h gt) := (by intros; rfl); (conv at h => ext motive t h gt; rhs; delta IEEEFloat.Spec.Cmp.gt.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.lt.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp)   (h : @Eq.{1} Nat (IEEEFloat.Spec.Cmp.ctorIdx t) (nat_lit 0)) (lt : motive IEEEFloat.Spec.Cmp.lt),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.lt.elim.{u_1} motive t h lt)     (@IEEEFloat.Spec.Cmp.lt.elim.{u_1} motive t h lt) := (by intros; rfl); (conv at h => ext motive t h lt; rhs; delta IEEEFloat.Spec.Cmp.lt.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.Spec.Cmp} (h : @Eq.{1} IEEEFloat.Spec.Cmp x y),   @Eq.{u_1} (IEEEFloat.Spec.Cmp.noConfusionType.{u_1} P x y) (@IEEEFloat.Spec.Cmp.noConfusion.{u_1} P x y h)     (@IEEEFloat.Spec.Cmp.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.Spec.Cmp.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.Spec.Cmp),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Spec.Cmp.noConfusionType.{u_1} P x y)     (IEEEFloat.Spec.Cmp.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.Spec.Cmp.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.Cmp.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Spec.Cmp.ofNat n) (IEEEFloat.Spec.Cmp.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.Spec.Cmp.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp) (lt : motive IEEEFloat.Spec.Cmp.lt)   (eq : motive IEEEFloat.Spec.Cmp.eq) (gt : motive IEEEFloat.Spec.Cmp.gt)   (unordered : motive IEEEFloat.Spec.Cmp.unordered),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.recOn.{u_1} motive t lt eq gt unordered)     (@IEEEFloat.Spec.Cmp.recOn.{u_1} motive t lt eq gt unordered) := (by intros; rfl); (conv at h => ext motive t lt eq gt unordered; rhs; delta IEEEFloat.Spec.Cmp.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.Cmp.unordered.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Spec.Cmp → Sort u_1} (t : IEEEFloat.Spec.Cmp)   (h : @Eq.{1} Nat (IEEEFloat.Spec.Cmp.ctorIdx t) (nat_lit 3)) (unordered : motive IEEEFloat.Spec.Cmp.unordered),   @Eq.{u_1} (motive t) (@IEEEFloat.Spec.Cmp.unordered.elim.{u_1} motive t h unordered)     (@IEEEFloat.Spec.Cmp.unordered.elim.{u_1} motive t h unordered) := (by intros; rfl); (conv at h => ext motive t h unordered; rhs; delta IEEEFloat.Spec.Cmp.unordered.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.abs.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (a : IEEEFloat.Bits f),   @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Spec.abs f a) (IEEEFloat.Spec.abs f a) := (by intros; rfl); (conv at h => ext f a; rhs; delta IEEEFloat.Spec.abs); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.cmp.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (a b : IEEEFloat.Bits f),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Spec.cmp f a b) (IEEEFloat.Spec.cmp f a b) := (by intros; rfl); (conv at h => ext f a b; rhs; delta IEEEFloat.Spec.cmp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.denormalFlag.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (ops : List.{0} (IEEEFloat.Bits f)),   @Eq.{1} IEEEFloat.Flags (IEEEFloat.Spec.denormalFlag f ops) (IEEEFloat.Spec.denormalFlag f ops) := (by intros; rfl); (conv at h => ext f ops; rhs; delta IEEEFloat.Spec.denormalFlag); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.finite.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (q : Rat) (zs : Bool),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.Spec.finite f rm q zs)     (IEEEFloat.Spec.finite f rm q zs) := (by intros; rfl); (conv at h => ext f rm q zs; rhs; delta IEEEFloat.Spec.finite); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.inf.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (s : Bool), @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Spec.inf f s) (IEEEFloat.Spec.inf f s) := (by intros; rfl); (conv at h => ext f s; rhs; delta IEEEFloat.Spec.inf); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.instDecidableEqCmp.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Spec.Cmp),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Spec.Cmp b_0 b_1)) (IEEEFloat.Spec.instDecidableEqCmp b_0 b_1)     (IEEEFloat.Spec.instDecidableEqCmp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Spec.instDecidableEqCmp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.instInhabitedCmp.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Spec.Cmp) IEEEFloat.Spec.instInhabitedCmp IEEEFloat.Spec.instInhabitedCmp := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Spec.instInhabitedCmp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.instInhabitedCmp.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Spec.Cmp IEEEFloat.Spec.instInhabitedCmp.default IEEEFloat.Spec.instInhabitedCmp.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Spec.instInhabitedCmp.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Spec.instReprCmp.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Spec.Cmp) IEEEFloat.Spec.instReprCmp IEEEFloat.Spec.instReprCmp := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Spec.instReprCmp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.neg.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (a : IEEEFloat.Bits f),   @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Spec.neg f a) (IEEEFloat.Spec.neg f a) := (by intros; rfl); (conv at h => ext f a; rhs; delta IEEEFloat.Spec.neg); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.sqrtCandidates.eq_def : type_of% (by have h : ∀ (x : Rat) (Q : Int),   @Eq.{1} (Prod.{0, 0} Rat (Prod.{0, 0} Rat Nat)) (IEEEFloat.Spec.sqrtCandidates x Q)     (IEEEFloat.Spec.sqrtCandidates x Q) := (by intros; rfl); (conv at h => ext x Q; rhs; delta IEEEFloat.Spec.sqrtCandidates); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.sqrtChoose.eq_def : type_of% (by have h : ∀ (rm : IEEEFloat.RoundingMode) (x : Rat) (Q : Int),   @Eq.{1} (Prod.{0, 0} Rat Bool) (IEEEFloat.Spec.sqrtChoose rm x Q) (IEEEFloat.Spec.sqrtChoose rm x Q) := (by intros; rfl); (conv at h => ext rm x Q; rhs; delta IEEEFloat.Spec.sqrtChoose); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.sqrtPos.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (x : Rat),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits f) IEEEFloat.Flags) (IEEEFloat.Spec.sqrtPos f rm x)     (IEEEFloat.Spec.sqrtPos f rm x) := (by intros; rfl); (conv at h => ext f rm x; rhs; delta IEEEFloat.Spec.sqrtPos); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.sumZeroSign.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (x y : IEEEFloat.Value f),   @Eq.{1} Bool (IEEEFloat.Spec.sumZeroSign f rm x y) (IEEEFloat.Spec.sumZeroSign f rm x y) := (by intros; rfl); (conv at h => ext f rm x y; rhs; delta IEEEFloat.Spec.sumZeroSign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.toInt?.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (lo hi : Int) (a : IEEEFloat.Bits f),   @Eq.{1} (Option.{0} Int) (IEEEFloat.Spec.toInt? f lo hi a) (IEEEFloat.Spec.toInt? f lo hi a) := (by intros; rfl); (conv at h => ext f lo hi a; rhs; delta IEEEFloat.Spec.toInt?); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.truncate.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (v : IEEEFloat.Value f),   @Eq.{1} Int (IEEEFloat.Spec.truncate f v) (IEEEFloat.Spec.truncate f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Spec.truncate); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Spec.zero.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (s : Bool), @Eq.{1} (IEEEFloat.Bits f) (IEEEFloat.Spec.zero f s) (IEEEFloat.Spec.zero f s) := (by intros; rfl); (conv at h => ext f s; rhs; delta IEEEFloat.Spec.zero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.rat.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (v : IEEEFloat.Value f), @Eq.{1} Rat (@IEEEFloat.Value.rat f v) (@IEEEFloat.Value.rat f v) := (by intros; rfl); (conv at h => ext f v; rhs; delta IEEEFloat.Value.rat); exact @h) := by intros; rfl
-- END GENERATED ALIASES

namespace X86Float.Spec

/-- The RFLAGS bits set by `ucomis*`/`comis*`: ZF (`0x40`), PF (`0x04`),
CF (`0x01`); OF, SF and AF are cleared. -/
def Cmp.rflags : Cmp → Nat
  | .unordered => 0x45
  | .gt => 0x00
  | .lt => 0x01
  | .eq => 0x40

end X86Float.Spec

/-!
# Specification of the operations

Each operation is an explicit case split on the classes of its operands,
then `round` of the exact rational result.  Results are bits; every
operation also returns the flags it raises with all exceptions masked and
neither DAZ nor FTZ (the environment layer adds those).

Exception priority (Intel SDM Vol. 1 §4.9.2), highest first:
1. invalid caused by a signalling NaN operand;
2. a quiet NaN operand (not an exception, but it suppresses the rest);
3. any other invalid operation, or divide-by-zero;
4. denormal operand;
5. overflow and underflow (with precision);
6. precision.
Only the denormal-operand condition lets lower-priority conditions be
reported as well, so the denormal flag is raised exactly when no condition
of priority 1–3 applies and some operand is subnormal.

Operand order: `add a b` is `addsd` with `a` in the destination register
(the first source) and `b` the second source; similarly for the others.
-/

namespace X86Float

namespace Spec

variable (f : Format) (rm : RoundingMode)

/-! ## Arithmetic -/

/-- Addition (`addss`/`addsd`). -/
def add (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.add x86Policy f rm a b

/-- Subtraction (`subss`/`subsd`): `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.sub x86Policy f rm a b

/-- Multiplication (`mulss`/`mulsd`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.mul x86Policy f rm a b

/-- Division (`divss`/`divsd`): `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.div x86Policy f rm a b
/-- Square root (`sqrtss`/`sqrtsd`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.sqrt x86Policy f rm a

/-- Fused multiply-add `x * y + z` with a single rounding.  NaN priority is
`x`, then `y`, then `z`.  If any operand is a NaN the result is the
propagated NaN, and invalid is raised only for a signalling NaN: in
particular `0 × ∞ + qNaN` returns `z` with no invalid flag (Intel SDM
Vol. 1 §14.5.2, Table 14-17; AMD Zen 4 agrees).  `0 × ∞` with a non-NaN
addend is invalid with the default NaN. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  IEEEFloat.Spec.fma x86Policy f rm x y z

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a
/-- The denormal flag of a comparison: no NaN operand and some subnormal. -/
def cmpDenormal (a b : Bits f) : Bool :=
  !(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)

/-- `ucomiss`/`ucomisd`: invalid only for a signalling NaN. -/
def ucomi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-- `comiss`/`comisd`: invalid for any NaN. -/
def comi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- IEEE `compareQuietEqual`. -/
def eq (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .eq, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLess`. -/
def lt (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt || cmp f a b == .eq,
    { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .unordered, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-! ## min and max -/

/-- `minss`/`minsd`: `a < b ? a : b`.  When either operand is a NaN, or
both are zeros, the second operand is returned unchanged.  Invalid for any
NaN operand. -/
def min (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .lt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- `maxss`/`maxsd`: `a > b ? a : b`, otherwise the second operand. -/
def max (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .gt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-! ## Conversions -/

/-- Conversion between formats (`cvtss2sd`, `cvtsd2ss`, and generically):
NaNs by `NaN.convert`, infinities and zeros keep their sign, finite values
are rounded. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  IEEEFloat.Spec.convert x86Policy rm src dst a

/-- Integer to float (`cvtsi2ss`/`cvtsi2sd` and the unsigned sequences):
round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := IEEEFloat.Spec.ofInt x86Policy f rm n

-- The pre-split equation lemma of `ofInt`.
private theorem realizeOfIntEqn : True := by
  have := @ofInt.eq_1
  trivial
/-- `cvttss2si`/`cvttsd2si` at width `w`: truncate; a NaN, an infinity or an
out-of-range input gives the integer indefinite value and raises invalid.
Inexact truncation raises precision.  (No denormal flag.) -/
def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  IEEEFloat.Spec.toInt x86Policy f .towardZero true w a

/-! ## The comparisons are the generic ones at `x86Policy`

`ucomi`/`comi` are `IEEEFloat.Spec.compare` at `x86Policy` (quiet and
signalling), and `eq`, `lt`, `le`, `unordered` the generic IEEE
predicates, by definition; the RFLAGS encoding (`Cmp.rflags`) and
`min`/`max` (which return an operand) are x86's. -/

section
variable (f : Format)
theorem ucomi_eq_generic (a b : Bits f) : ucomi f a b = IEEEFloat.Spec.compare x86Policy f false a b := rfl
theorem comi_eq_generic (a b : Bits f) : comi f a b = IEEEFloat.Spec.compare x86Policy f true a b := rfl
theorem eq_eq_generic (a b : Bits f) : eq f a b = IEEEFloat.Spec.eq x86Policy f a b := rfl
theorem lt_eq_generic (a b : Bits f) : lt f a b = IEEEFloat.Spec.lt x86Policy f a b := rfl
theorem le_eq_generic (a b : Bits f) : le f a b = IEEEFloat.Spec.le x86Policy f a b := rfl
theorem unordered_eq_generic (a b : Bits f) :
    unordered f a b = IEEEFloat.Spec.unordered x86Policy f a b := rfl
end

/-! ## The x86 instance is the pre-split specification

Each operation above is the generic operation at `x86Policy`; each is equal,
by definitional unfolding, to its pre-split definition in
`X86Float.Legacy`, for every format, rounding mode and operand, bits and
flags. -/

theorem add_eq_legacy (a b : Bits f) : add f rm a b = Legacy.add f rm a b := rfl
theorem sub_eq_legacy (a b : Bits f) : sub f rm a b = Legacy.sub f rm a b := rfl
theorem mul_eq_legacy (a b : Bits f) : mul f rm a b = Legacy.mul f rm a b := rfl
theorem div_eq_legacy (a b : Bits f) : div f rm a b = Legacy.div f rm a b := rfl
theorem sqrt_eq_legacy (a : Bits f) : sqrt f rm a = Legacy.sqrt f rm a := rfl
theorem fma_eq_legacy (x y z : Bits f) : fma f rm x y z = Legacy.fma f rm x y z := rfl
theorem fmadd132_eq_legacy (a b c : Bits f) : fmadd132 f rm a b c = Legacy.fmadd132 f rm a b c := rfl
theorem fmadd213_eq_legacy (a b c : Bits f) : fmadd213 f rm a b c = Legacy.fmadd213 f rm a b c := rfl
theorem fmadd231_eq_legacy (a b c : Bits f) : fmadd231 f rm a b c = Legacy.fmadd231 f rm a b c := rfl
theorem convert_eq_legacy (src dst : Format) (a : Bits src) :
    convert src dst rm a = Legacy.convert src dst rm a := rfl
theorem ofInt_eq_legacy (n : Int) : ofInt f rm n = Legacy.ofInt f rm n := rfl
theorem cvtt_eq_legacy (w : Nat) (a : Bits f) : cvtt f w a = Legacy.cvtt f w a := rfl

/-! The same, against the copies in `X86Float.Legacy.Frozen`, which share no
helper (NaN rules, integer indefinite, `finite`, `sqrtPos`, `toInt?`, …)
with the live specification: these pin the pre-split result bits and flags
even if a live helper changes. -/

end Spec

/-! Milestone 19 rebuilt `decode` on core's `UnpackedFloat`; the frozen
`decode` is the field reading, which is `IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields`.  The frozen helpers that
decode are rewritten to the live ones, and the rest is definitional. -/

namespace Legacy

theorem frozen_decode_eq : @Frozen.decode = @IEEEFloat.decode := by
  funext f b; rw [IEEEFloat.decode_eq_decodeFields]; rfl

theorem frozen_isNaN_eq : @Frozen.Bits.isNaN = @IEEEFloat.Bits.isNaN := by
  funext f b; show Frozen.Value.isNaN (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl
theorem frozen_isSNaN_eq : @Frozen.Bits.isSNaN = @IEEEFloat.Bits.isSNaN := by
  funext f b; show Frozen.Value.isSNaN (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl
theorem frozen_isSubnormal_eq : @Frozen.Bits.isSubnormal = @IEEEFloat.Bits.isSubnormal := by
  funext f b; show Frozen.Value.isSubnormal (Frozen.decode b) = _; rw [frozen_decode_eq]; rfl

theorem frozen_encode_eq : @Frozen.encode = @IEEEFloat.encode := by
  funext f v; rw [IEEEFloat.encode_eq_encodeFields]; cases v <;> rfl
theorem frozen_defaultNaN_eq : @Frozen.defaultNaN = @NaN.default := by
  funext f; unfold Frozen.defaultNaN; rw [frozen_encode_eq]; rfl
theorem frozen_invalid_eq : @Frozen.invalid = @NaN.invalid := by
  funext f; unfold Frozen.invalid; rw [frozen_defaultNaN_eq]; rfl
theorem frozen_roundBits_eq : @Frozen.roundBits = @IEEEFloat.roundBits := by
  funext f rm q; unfold Frozen.roundBits; rw [frozen_encode_eq]; rfl
theorem frozen_sqrtPos_eq : @Frozen.sqrtPos = @IEEEFloat.Spec.sqrtPos := by
  funext f rm x; unfold Frozen.sqrtPos; rw [frozen_roundBits_eq]; rfl
theorem frozen_finite_eq : @Frozen.finite = @IEEEFloat.Spec.finite := by
  funext f rm q zs; unfold Frozen.finite; rw [frozen_encode_eq, frozen_roundBits_eq]; rfl
theorem frozen_inf_eq : @Frozen.inf = @IEEEFloat.Spec.inf := by
  funext f s; unfold Frozen.inf; rw [frozen_encode_eq]; rfl
theorem frozen_zero_eq : @Frozen.zero = @IEEEFloat.Spec.zero := by
  funext f s; unfold Frozen.zero; rw [frozen_encode_eq]; rfl

theorem frozen_propagate_eq : @Frozen.propagate = @NaN.propagate := by
  funext f ops; unfold Frozen.propagate; rw [frozen_isNaN_eq, frozen_isSNaN_eq]; rfl
theorem frozen_denormalFlag_eq : @Frozen.denormalFlag = @IEEEFloat.Spec.denormalFlag := by
  funext f ops; unfold Frozen.denormalFlag; rw [frozen_isSubnormal_eq]; rfl
theorem frozen_convertNaN_eq : @Frozen.convertNaN = @NaN.convert := by
  funext src dst a; unfold Frozen.convertNaN; rw [frozen_isSNaN_eq, frozen_encode_eq]; rfl
theorem frozen_toInt?_eq : @Frozen.toInt? = @IEEEFloat.Spec.toInt? := by
  funext f lo hi a; unfold Frozen.toInt?; rw [frozen_decode_eq]; rfl

end Legacy

namespace Spec

variable (f : Format) (rm : RoundingMode)

/-- Unfold a frozen operation, rewrite its decoding helpers to the live ones,
and close by definitional unfolding. -/
local macro "frozen_eq" op:ident : tactic =>
  `(tactic| (unfold $op
             (try rw [Legacy.frozen_propagate_eq]); (try rw [Legacy.frozen_decode_eq])
             (try rw [Legacy.frozen_denormalFlag_eq]); (try rw [Legacy.frozen_convertNaN_eq])
             (try rw [Legacy.frozen_toInt?_eq]); (try rw [Legacy.frozen_finite_eq])
             (try rw [Legacy.frozen_roundBits_eq]); (try rw [Legacy.frozen_inf_eq])
             (try rw [Legacy.frozen_zero_eq]); (try rw [Legacy.frozen_invalid_eq])
             (try rw [Legacy.frozen_sqrtPos_eq])
             (try rw [Legacy.frozen_encode_eq]); rfl))

theorem add_eq_frozen (a b : Bits f) : add f rm a b = Legacy.Frozen.add f rm a b := by
  frozen_eq Legacy.Frozen.add
theorem sub_eq_frozen (a b : Bits f) : sub f rm a b = Legacy.Frozen.sub f rm a b := by
  frozen_eq Legacy.Frozen.sub
theorem mul_eq_frozen (a b : Bits f) : mul f rm a b = Legacy.Frozen.mul f rm a b := by
  frozen_eq Legacy.Frozen.mul
theorem div_eq_frozen (a b : Bits f) : div f rm a b = Legacy.Frozen.div f rm a b := by
  frozen_eq Legacy.Frozen.div
theorem sqrt_eq_frozen (a : Bits f) : sqrt f rm a = Legacy.Frozen.sqrt f rm a := by
  frozen_eq Legacy.Frozen.sqrt
theorem fma_eq_frozen (x y z : Bits f) : fma f rm x y z = Legacy.Frozen.fma f rm x y z := by
  frozen_eq Legacy.Frozen.fma
theorem fmadd132_eq_frozen (a b c : Bits f) :
    fmadd132 f rm a b c = Legacy.Frozen.fmadd132 f rm a b c :=
  fma_eq_frozen f rm a c b
theorem fmadd213_eq_frozen (a b c : Bits f) :
    fmadd213 f rm a b c = Legacy.Frozen.fmadd213 f rm a b c :=
  fma_eq_frozen f rm b a c
theorem fmadd231_eq_frozen (a b c : Bits f) :
    fmadd231 f rm a b c = Legacy.Frozen.fmadd231 f rm a b c :=
  fma_eq_frozen f rm b c a
theorem convert_eq_frozen (src dst : Format) (a : Bits src) :
    convert src dst rm a = Legacy.Frozen.convert src dst rm a := by
  frozen_eq Legacy.Frozen.convert
theorem ofInt_eq_frozen (n : Int) : ofInt f rm n = Legacy.Frozen.ofInt f rm n := by
  frozen_eq Legacy.Frozen.ofInt
theorem cvtt_eq_frozen (w : Nat) (a : Bits f) : cvtt f w a = Legacy.Frozen.cvtt f w a := by
  frozen_eq Legacy.Frozen.cvtt

end Spec

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Spec.Cmp
export X86Float.Spec.Cmp (rflags)
end IEEEFloat.Spec.Cmp
-- END GENERATED METHOD ALIASES

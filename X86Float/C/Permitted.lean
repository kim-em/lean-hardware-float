/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.NaNRel
public import X86Float.Theory.QuietNaN
public import IEEEFloat.C.Permitted
public import IEEEFloat.C.Conformance
public import X86Float.Theory.Policy

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.C.UnOp.isExact.eq_1
  have := @IEEEFloat.C.UnOp.isExact.eq_2
  have := @IEEEFloat.C.UnOp.isExact.eq_3
  have := @IEEEFloat.C.BinOp.Permitted.eq_1
  have := @IEEEFloat.C.BinOp.add.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.casesOn.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorElim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorElimType.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorIdx.eq_1
  have := @IEEEFloat.C.BinOp.decPermitted.eq_1
  have := @IEEEFloat.C.BinOp.div.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.fmax.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.fmin.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.mul.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.noConfusion.eq_1.{0}
  have := @IEEEFloat.C.BinOp.noConfusionType.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ofNat.eq_1
  have := @IEEEFloat.C.BinOp.recOn.eq_1.{0}
  have := @IEEEFloat.C.BinOp.sub.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.zeroTie.eq_1
  have := @IEEEFloat.C.ConvertPermitted.eq_1
  have := @IEEEFloat.C.FmaPermitted.eq_1
  have := @IEEEFloat.C.QuietRel.eq_1
  have := @IEEEFloat.C.UnOp.Permitted.eq_1
  have := @IEEEFloat.C.UnOp.casesOn.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorElim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorElimType.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorIdx.eq_1
  have := @IEEEFloat.C.UnOp.decPermitted.eq_1
  have := @IEEEFloat.C.UnOp.fabs.elim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.neg.elim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.noConfusion.eq_1.{0}
  have := @IEEEFloat.C.UnOp.noConfusionType.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ofNat.eq_1
  have := @IEEEFloat.C.UnOp.recOn.eq_1.{0}
  have := @IEEEFloat.C.UnOp.sqrt.elim.eq_1.{0}
  have := @IEEEFloat.C.decConvertPermitted.eq_1
  have := @IEEEFloat.C.decFmaPermitted.eq_1
  have := @IEEEFloat.C.instDecidableEqBinOp.eq_1
  have := @IEEEFloat.C.instDecidableEqUnOp.eq_1
  have := @IEEEFloat.C.instDecidableQuietRel.eq_1
  have := @IEEEFloat.C.instReprBinOp.eq_1
  have := @IEEEFloat.C.instReprUnOp.eq_1
  trivial
namespace X86Float.C
export IEEEFloat.C (BinOp ConvertPermitted FmaPermitted QuietRel UnOp convertPermitted_self_iff decConvertPermitted decFmaPermitted)
export IEEEFloat.C (instDecidableEqBinOp instDecidableEqUnOp instDecidableQuietRel instReprBinOp instReprUnOp permitted_iff ConvertPermitted.eq_1 FmaPermitted.eq_1)
export IEEEFloat.C (QuietRel.eq_1 decConvertPermitted.eq_1 decFmaPermitted.eq_1 instDecidableEqBinOp.eq_1 instDecidableEqUnOp.eq_1 instDecidableQuietRel.eq_1 instReprBinOp.eq_1 instReprUnOp.eq_1)
end X86Float.C
namespace X86Float.C.BinOp
export IEEEFloat.C.BinOp (Permitted add casesOn ctorElim ctorElimType ctorIdx decPermitted div)
export IEEEFloat.C.BinOp (fmax fmin isZero_of_zeroTie mul noConfusion noConfusionType ofNat ofNat_ctorIdx)
export IEEEFloat.C.BinOp (rec recOn sub zeroTie Permitted.eq_1 casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1)
export IEEEFloat.C.BinOp (ctorIdx.eq_1 decPermitted.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1 zeroTie.eq_1)
end X86Float.C.BinOp
namespace X86Float.C.BinOp.add
export IEEEFloat.C.BinOp.add (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.add
namespace X86Float.C.BinOp.div
export IEEEFloat.C.BinOp.div (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.div
namespace X86Float.C.BinOp.fmax
export IEEEFloat.C.BinOp.fmax (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.fmax
namespace X86Float.C.BinOp.fmin
export IEEEFloat.C.BinOp.fmin (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.fmin
namespace X86Float.C.BinOp.mul
export IEEEFloat.C.BinOp.mul (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.mul
namespace X86Float.C.BinOp.sub
export IEEEFloat.C.BinOp.sub (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.sub
namespace X86Float.C.UnOp
export IEEEFloat.C.UnOp (Permitted casesOn ctorElim ctorElimType ctorIdx decPermitted fabs isExact)
export IEEEFloat.C.UnOp (neg noConfusion noConfusionType ofNat ofNat_ctorIdx permitted_fabs_iff permitted_neg_iff rec)
export IEEEFloat.C.UnOp (recOn sqrt isExact.eq_1 isExact.eq_2 isExact.eq_3 Permitted.eq_1 casesOn.eq_1 ctorElim.eq_1)
export IEEEFloat.C.UnOp (ctorElimType.eq_1 ctorIdx.eq_1 decPermitted.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.C.UnOp
namespace X86Float.C.UnOp.fabs
export IEEEFloat.C.UnOp.fabs (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.fabs
namespace X86Float.C.UnOp.neg
export IEEEFloat.C.UnOp.neg (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.neg
namespace X86Float.C.UnOp.sqrt
export IEEEFloat.C.UnOp.sqrt (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.sqrt
namespace X86Float.C.instReprBinOp
export IEEEFloat.C.instReprBinOp (repr)
end X86Float.C.instReprBinOp
namespace X86Float.C.instReprUnOp
export IEEEFloat.C.instReprUnOp (repr)
end X86Float.C.instReprUnOp
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.BinOp.Permitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (op : IEEEFloat.C.BinOp) (a b r : IEEEFloat.Bits f),   @Eq.{1} Prop (@IEEEFloat.C.BinOp.Permitted f op a b r) (@IEEEFloat.C.BinOp.Permitted f op a b r) := (by intros; rfl); (conv at h => ext f op a b r; rhs; delta IEEEFloat.C.BinOp.Permitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.add.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 0)) (add : motive IEEEFloat.C.BinOp.add),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.add.elim.{u_1} motive t h add)     (@IEEEFloat.C.BinOp.add.elim.{u_1} motive t h add) := (by intros; rfl); (conv at h => ext motive t h add; rhs; delta IEEEFloat.C.BinOp.add.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp) (add : motive IEEEFloat.C.BinOp.add)   (sub : motive IEEEFloat.C.BinOp.sub) (mul : motive IEEEFloat.C.BinOp.mul) (div : motive IEEEFloat.C.BinOp.div)   (fmin : motive IEEEFloat.C.BinOp.fmin) (fmax : motive IEEEFloat.C.BinOp.fmax),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.casesOn.{u_1} motive t add sub mul div fmin fmax)     (@IEEEFloat.C.BinOp.casesOn.{u_1} motive t add sub mul div fmin fmax) := (by intros; rfl); (conv at h => ext motive t add sub mul div fmin fmax; rhs; delta IEEEFloat.C.BinOp.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.C.BinOp.ctorIdx t)) (k : @IEEEFloat.C.BinOp.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.C.BinOp.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.C.BinOp.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.C.BinOp.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.C.BinOp.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.C.BinOp.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.BinOp.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.C.BinOp), @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx x) (IEEEFloat.C.BinOp.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.C.BinOp.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.decPermitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (op : IEEEFloat.C.BinOp) (a b r : IEEEFloat.Bits f),   @Eq.{1} (Decidable (@IEEEFloat.C.BinOp.Permitted f op a b r)) (@IEEEFloat.C.BinOp.decPermitted f op a b r)     (@IEEEFloat.C.BinOp.decPermitted f op a b r) := (by intros; rfl); (conv at h => ext f op a b r; rhs; delta IEEEFloat.C.BinOp.decPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.div.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 3)) (div : motive IEEEFloat.C.BinOp.div),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.div.elim.{u_1} motive t h div)     (@IEEEFloat.C.BinOp.div.elim.{u_1} motive t h div) := (by intros; rfl); (conv at h => ext motive t h div; rhs; delta IEEEFloat.C.BinOp.div.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.fmax.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 5)) (fmax : motive IEEEFloat.C.BinOp.fmax),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.fmax.elim.{u_1} motive t h fmax)     (@IEEEFloat.C.BinOp.fmax.elim.{u_1} motive t h fmax) := (by intros; rfl); (conv at h => ext motive t h fmax; rhs; delta IEEEFloat.C.BinOp.fmax.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.fmin.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 4)) (fmin : motive IEEEFloat.C.BinOp.fmin),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.fmin.elim.{u_1} motive t h fmin)     (@IEEEFloat.C.BinOp.fmin.elim.{u_1} motive t h fmin) := (by intros; rfl); (conv at h => ext motive t h fmin; rhs; delta IEEEFloat.C.BinOp.fmin.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.mul.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 2)) (mul : motive IEEEFloat.C.BinOp.mul),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.mul.elim.{u_1} motive t h mul)     (@IEEEFloat.C.BinOp.mul.elim.{u_1} motive t h mul) := (by intros; rfl); (conv at h => ext motive t h mul; rhs; delta IEEEFloat.C.BinOp.mul.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.C.BinOp} (h : @Eq.{1} IEEEFloat.C.BinOp x y),   @Eq.{u_1} (IEEEFloat.C.BinOp.noConfusionType.{u_1} P x y) (@IEEEFloat.C.BinOp.noConfusion.{u_1} P x y h)     (@IEEEFloat.C.BinOp.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.C.BinOp.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.C.BinOp),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.C.BinOp.noConfusionType.{u_1} P x y)     (IEEEFloat.C.BinOp.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.C.BinOp.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.BinOp.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.C.BinOp (IEEEFloat.C.BinOp.ofNat n) (IEEEFloat.C.BinOp.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.C.BinOp.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp) (add : motive IEEEFloat.C.BinOp.add)   (sub : motive IEEEFloat.C.BinOp.sub) (mul : motive IEEEFloat.C.BinOp.mul) (div : motive IEEEFloat.C.BinOp.div)   (fmin : motive IEEEFloat.C.BinOp.fmin) (fmax : motive IEEEFloat.C.BinOp.fmax),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.recOn.{u_1} motive t add sub mul div fmin fmax)     (@IEEEFloat.C.BinOp.recOn.{u_1} motive t add sub mul div fmin fmax) := (by intros; rfl); (conv at h => ext motive t add sub mul div fmin fmax; rhs; delta IEEEFloat.C.BinOp.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.BinOp.sub.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.BinOp → Sort u_1} (t : IEEEFloat.C.BinOp)   (h : @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx t) (nat_lit 1)) (sub : motive IEEEFloat.C.BinOp.sub),   @Eq.{u_1} (motive t) (@IEEEFloat.C.BinOp.sub.elim.{u_1} motive t h sub)     (@IEEEFloat.C.BinOp.sub.elim.{u_1} motive t h sub) := (by intros; rfl); (conv at h => ext motive t h sub; rhs; delta IEEEFloat.C.BinOp.sub.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.BinOp.zeroTie.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (op : IEEEFloat.C.BinOp) (a b : IEEEFloat.Bits f),   @Eq.{1} Bool (@IEEEFloat.C.BinOp.zeroTie f op a b) (@IEEEFloat.C.BinOp.zeroTie f op a b) := (by intros; rfl); (conv at h => ext f op a b; rhs; delta IEEEFloat.C.BinOp.zeroTie); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.ConvertPermitted.eq_def : type_of% (by have h : ∀ (src dst : IEEEFloat.Format) (a : IEEEFloat.Bits src) (r : IEEEFloat.Bits dst),   @Eq.{1} Prop (IEEEFloat.C.ConvertPermitted src dst a r) (IEEEFloat.C.ConvertPermitted src dst a r) := (by intros; rfl); (conv at h => ext src dst a r; rhs; delta IEEEFloat.C.ConvertPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.FmaPermitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (x y z r : IEEEFloat.Bits f),   @Eq.{1} Prop (@IEEEFloat.C.FmaPermitted f x y z r) (@IEEEFloat.C.FmaPermitted f x y z r) := (by intros; rfl); (conv at h => ext f x y z r; rhs; delta IEEEFloat.C.FmaPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.QuietRel.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (r x : IEEEFloat.Bits f),   @Eq.{1} Prop (@IEEEFloat.C.QuietRel f r x) (@IEEEFloat.C.QuietRel f r x) := (by intros; rfl); (conv at h => ext f r x; rhs; delta IEEEFloat.C.QuietRel); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.UnOp.Permitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (op : IEEEFloat.C.UnOp) (a r : IEEEFloat.Bits f),   @Eq.{1} Prop (@IEEEFloat.C.UnOp.Permitted f op a r) (@IEEEFloat.C.UnOp.Permitted f op a r) := (by intros; rfl); (conv at h => ext f op a r; rhs; delta IEEEFloat.C.UnOp.Permitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (t : IEEEFloat.C.UnOp) (sqrt : motive IEEEFloat.C.UnOp.sqrt)   (neg : motive IEEEFloat.C.UnOp.neg) (fabs : motive IEEEFloat.C.UnOp.fabs),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.casesOn.{u_1} motive t sqrt neg fabs)     (@IEEEFloat.C.UnOp.casesOn.{u_1} motive t sqrt neg fabs) := (by intros; rfl); (conv at h => ext motive t sqrt neg fabs; rhs; delta IEEEFloat.C.UnOp.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.C.UnOp)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.C.UnOp.ctorIdx t)) (k : @IEEEFloat.C.UnOp.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.C.UnOp.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.C.UnOp.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.C.UnOp.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.C.UnOp.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.C.UnOp.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.UnOp.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.C.UnOp), @Eq.{1} Nat (IEEEFloat.C.UnOp.ctorIdx x) (IEEEFloat.C.UnOp.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.C.UnOp.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.decPermitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (op : IEEEFloat.C.UnOp) (a r : IEEEFloat.Bits f),   @Eq.{1} (Decidable (@IEEEFloat.C.UnOp.Permitted f op a r)) (@IEEEFloat.C.UnOp.decPermitted f op a r)     (@IEEEFloat.C.UnOp.decPermitted f op a r) := (by intros; rfl); (conv at h => ext f op a r; rhs; delta IEEEFloat.C.UnOp.decPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.fabs.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (t : IEEEFloat.C.UnOp)   (h : @Eq.{1} Nat (IEEEFloat.C.UnOp.ctorIdx t) (nat_lit 2)) (fabs : motive IEEEFloat.C.UnOp.fabs),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.fabs.elim.{u_1} motive t h fabs)     (@IEEEFloat.C.UnOp.fabs.elim.{u_1} motive t h fabs) := (by intros; rfl); (conv at h => ext motive t h fabs; rhs; delta IEEEFloat.C.UnOp.fabs.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.UnOp.isExact.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.C.UnOp), @Eq.{1} Bool (IEEEFloat.C.UnOp.isExact b_0) (IEEEFloat.C.UnOp.isExact b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.C.UnOp.isExact); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.neg.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (t : IEEEFloat.C.UnOp)   (h : @Eq.{1} Nat (IEEEFloat.C.UnOp.ctorIdx t) (nat_lit 1)) (neg : motive IEEEFloat.C.UnOp.neg),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.neg.elim.{u_1} motive t h neg)     (@IEEEFloat.C.UnOp.neg.elim.{u_1} motive t h neg) := (by intros; rfl); (conv at h => ext motive t h neg; rhs; delta IEEEFloat.C.UnOp.neg.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.C.UnOp} (h : @Eq.{1} IEEEFloat.C.UnOp x y),   @Eq.{u_1} (IEEEFloat.C.UnOp.noConfusionType.{u_1} P x y) (@IEEEFloat.C.UnOp.noConfusion.{u_1} P x y h)     (@IEEEFloat.C.UnOp.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.C.UnOp.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.C.UnOp),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.C.UnOp.noConfusionType.{u_1} P x y) (IEEEFloat.C.UnOp.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.C.UnOp.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.C.UnOp.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.C.UnOp (IEEEFloat.C.UnOp.ofNat n) (IEEEFloat.C.UnOp.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.C.UnOp.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (t : IEEEFloat.C.UnOp) (sqrt : motive IEEEFloat.C.UnOp.sqrt)   (neg : motive IEEEFloat.C.UnOp.neg) (fabs : motive IEEEFloat.C.UnOp.fabs),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.recOn.{u_1} motive t sqrt neg fabs)     (@IEEEFloat.C.UnOp.recOn.{u_1} motive t sqrt neg fabs) := (by intros; rfl); (conv at h => ext motive t sqrt neg fabs; rhs; delta IEEEFloat.C.UnOp.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.UnOp.sqrt.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.C.UnOp → Sort u_1} (t : IEEEFloat.C.UnOp)   (h : @Eq.{1} Nat (IEEEFloat.C.UnOp.ctorIdx t) (nat_lit 0)) (sqrt : motive IEEEFloat.C.UnOp.sqrt),   @Eq.{u_1} (motive t) (@IEEEFloat.C.UnOp.sqrt.elim.{u_1} motive t h sqrt)     (@IEEEFloat.C.UnOp.sqrt.elim.{u_1} motive t h sqrt) := (by intros; rfl); (conv at h => ext motive t h sqrt; rhs; delta IEEEFloat.C.UnOp.sqrt.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.decConvertPermitted.eq_def : type_of% (by have h : ∀ (src dst : IEEEFloat.Format) (a : IEEEFloat.Bits src) (r : IEEEFloat.Bits dst),   @Eq.{1} (Decidable (IEEEFloat.C.ConvertPermitted src dst a r)) (IEEEFloat.C.decConvertPermitted src dst a r)     (IEEEFloat.C.decConvertPermitted src dst a r) := (by intros; rfl); (conv at h => ext src dst a r; rhs; delta IEEEFloat.C.decConvertPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.decFmaPermitted.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (x y z r : IEEEFloat.Bits f),   @Eq.{1} (Decidable (@IEEEFloat.C.FmaPermitted f x y z r)) (@IEEEFloat.C.decFmaPermitted f x y z r)     (@IEEEFloat.C.decFmaPermitted f x y z r) := (by intros; rfl); (conv at h => ext f x y z r; rhs; delta IEEEFloat.C.decFmaPermitted); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.instDecidableEqBinOp.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.C.BinOp),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.C.BinOp b_0 b_1)) (IEEEFloat.C.instDecidableEqBinOp b_0 b_1)     (IEEEFloat.C.instDecidableEqBinOp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.C.instDecidableEqBinOp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.instDecidableEqUnOp.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.C.UnOp),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.C.UnOp b_0 b_1)) (IEEEFloat.C.instDecidableEqUnOp b_0 b_1)     (IEEEFloat.C.instDecidableEqUnOp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.C.instDecidableEqUnOp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.instDecidableQuietRel.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (r x : IEEEFloat.Bits f),   @Eq.{1} (Decidable (@IEEEFloat.C.QuietRel f r x)) (@IEEEFloat.C.instDecidableQuietRel f r x)     (@IEEEFloat.C.instDecidableQuietRel f r x) := (by intros; rfl); (conv at h => ext f r x; rhs; delta IEEEFloat.C.instDecidableQuietRel); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.instReprBinOp.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.C.BinOp) IEEEFloat.C.instReprBinOp IEEEFloat.C.instReprBinOp := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.C.instReprBinOp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.C.instReprUnOp.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.C.UnOp) IEEEFloat.C.instReprUnOp IEEEFloat.C.instReprUnOp := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.C.instReprUnOp); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Results C permits, at x86

The C contract is architecture-neutral and lives in the core
(`IEEEFloat/C/Permitted.lean`): `BinOp.Permitted`, `UnOp.Permitted`,
`FmaPermitted`, `ConvertPermitted`, `CopysignPermitted` and
`ToIntPermitted` compare a result with a **target-independent reference**
(the generic IEEE 754 operations under `IEEEFloat.C.refPolicy`, and the C
definitions of `fmin`, `fmax` and `copysign`), never with the x86 result.
This module proves that the x86 results are permitted.  The rules, in
priority order (see the core module for the details):

* **Signalling-NaN operands**: every result is permitted (C11 F.2.1).
* **Same-format conversions** are the identity.
* **`fmin`/`fmax` of two zeros of opposite signs**: either zero.
* **`-x`, `fabs` and `copysign`** are exact sign-bit operations, NaNs
  included.
* **Otherwise** a NaN result must be a quiet NaN, with any sign and payload,
  and a non-NaN result is the reference result exactly; in particular, if
  exactly one operand of `fmin`/`fmax` is a (quiet) NaN, the result is
  exactly the other operand, so the raw `minsd`/`maxsd` result is *not*
  permitted there.
* **Float to integer**: truncation; invalid and an unspecified value for a
  NaN, an infinity or an out-of-range operand (F.4).

**Encoding assumption.** "Quiet" is read with the encoding IEEE 754-2019
§6.2.1 recommends, which x86 uses: a NaN is quiet when the most significant
bit of its trailing significand is set (`Bits.isQNaN`).

For each predicate:

* `BinOp.eval`, `UnOp.eval`, `fmaEval`, `convertEval` are the x86 results
  in the default environment.  `eval_agree` says that they agree with the
  reference (a NaN exactly when the reference is, and equal to it
  otherwise): the x86 policy rounds as the reference does
  (`x86Policy_sameRounding`), so the bit-level policy independence of
  `IEEEFloat/Theory/PolicyBits.lean` applies, and a NaN operand gives a NaN
  (`X86Float/Theory/NaNRel.lean`).  `eval_permitted` says the evaluation is
  permitted; it rests in addition on the x86 operations never producing a
  signalling NaN, and on a same-format conversion of a non-signalling
  operand being the identity (`X86Float/Theory/QuietNaN.lean`).
* `permitted_iff` makes the predicate explicit in terms of the x86 result.
  It and `convertEval_permitted`, `ConvertPermitted.congr` keep their
  pre-split explicit arguments; the well-formedness of the format, which
  the comparison with the reference needs, is a trailing instance argument
  `[f.IsWF]`, found for every named format (`Format.binary64`, …), so the
  lemmas apply directly and as `simp` rules there as before; for a variable
  format with `hf : f.WF`, `haveI : f.IsWF := ⟨hf⟩`.  The core `…permitted_iff_ref` forms need no
  well-formedness.
* `Permitted.congr` makes it compositional. A result permitted on operands
  related by `NaNRel` is permitted, provided the related operands are not
  signalling NaNs (`NaNRel` forgets a NaN's kind). This holds for every
  operation except `-x`, `fabs` and same-format conversions, whose result
  keeps the operand's NaN sign and payload. For `-x` and `fabs`,
  compositionality is `NaNRel.neg`/`NaNRel.abs`: the results on related
  operands are related.
* `Double`/`Single` give the format-specialised predicates (`BinPermitted`,
  `UnPermitted`, `FmaPermitted`, `ToFloatPermitted`, `ToDoublePermitted`) on
  `C.Double.T`/`C.Single.T`. They are decidable, so `decide` and `if` work on
  concrete values such as `0#64`. `x86_permitted` says the SSE instructions'
  results are permitted; `copysign_permitted` and `annexF_permitted` say the
  same of `copysign` and of the Annex F conversions to integers.
* The generic predicates are decidable too. For concrete values, write the
  operands at type `Bits f` (`(0 : Bits Format.binary64)`) rather than as
  `BitVec` literals (`0#64`). Instance search does not reduce `f.width` to
  a numeral, so it does not match a `BitVec 64` against a `Bits Format.binary64`.
-/

namespace X86Float
namespace C

open IEEEFloat.C (BinOp.PermittedBy UnOp.PermittedBy FmaPermittedBy ConvertPermittedBy
  QuietRel.of_not_isSNaN Agree Agree.refl refPolicy BinOp.ref UnOp.ref fmaRef convertRef
  CopysignPermitted ToIntPermitted)

variable {f : Format}

/-! ## Quiet-NaN results -/

/-- An x86 result that is not a signalling NaN is permitted. -/
theorem QuietRel.self {x : Bits f} (hx : x.isSNaN = false) : QuietRel x x :=
  ⟨fun _ => rfl, fun h => Bits.isQNaN_of_isSNaN h hx⟩

/-- A permitted result is `NaNRel`-related to the x86 result. -/
theorem QuietRel.nanRel {r x : Bits f} (h : QuietRel r x) : NaNRel r x := by
  cases hx : x.isNaN
  · exact .inl (h.1 hx)
  · have := h.2 hx
    rw [Bits.isQNaN_eq] at this
    exact .inr ⟨by cases hn : r.isNaN <;> simp_all, hx⟩

/-- `QuietRel` depends on the x86 result only up to `NaNRel`. -/
theorem QuietRel.congr {r x y : Bits f} (h : QuietRel r x) (hxy : NaNRel x y) : QuietRel r y := by
  refine ⟨fun hy => ?_, fun hy => h.2 (hxy.isNaN_eq.trans hy)⟩
  have hx : x.isNaN = false := hxy.isNaN_eq.trans hy
  rw [h.1 hx]; exact hxy.eq_of_not_isNaN hx

theorem NaNRel.isZero_eq {a a' : Bits f} (h : NaNRel a a') : a.isZero = a'.isZero := by
  rcases h with rfl | ⟨ha, ha'⟩
  · rfl
  · have z : ∀ c : Bits f, c.isNaN = true → c.isZero = false := fun c hc => by
      cases hz : c.isZero
      · rfl
      · rw [Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hz)] at hc; cases hc
    rw [z a ha, z a' ha']

theorem NaNRel.eq_of_isZero {a a' : Bits f} (h : NaNRel a a') (ha : a.isZero = true) : a = a' :=
  h.eq_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha))

/-- Agreement with the reference implies `NaNRel`. -/
theorem Agree.nanRel {e x : Bits f} (h : Agree e x) : NaNRel e x := by
  cases hx : x.isNaN
  · exact .inl (h.2 hx)
  · exact .inr ⟨h.1.trans hx, hx⟩

/-! ## The operations -/

/-- The x86 result of a binary operation, in the default environment. -/
def BinOp.eval (f : Format) : BinOp → Bits f → Bits f → Bits f
  | .add, a, b => (Spec.add f .nearestEven a b).1
  | .sub, a, b => (Spec.sub f .nearestEven a b).1
  | .mul, a, b => (Spec.mul f .nearestEven a b).1
  | .div, a, b => (Spec.div f .nearestEven a b).1
  | .fmin, a, b => C.fmin a b
  | .fmax, a, b => C.fmax a b

/-- The x86 result of a unary operation, in the default environment. -/
def UnOp.eval (f : Format) : UnOp → Bits f → Bits f
  | .sqrt, a => (Spec.sqrt f .nearestEven a).1
  | .neg, a => Spec.neg f a
  | .fabs, a => Spec.abs f a

-- The pre-split equation lemmas of `UnOp.eval` (realized there by `simp`).
private theorem realizeEvalEqns : True := by
  have := @UnOp.eval.eq_1
  have := @UnOp.eval.eq_2
  have := @UnOp.eval.eq_3
  trivial

/-- The x86 result of `fma`, in the default environment. -/
def fmaEval (f : Format) (x y z : Bits f) : Bits f := (Spec.fma f .nearestEven x y z).1

/-- The x86 result of a conversion from `src` to `dst`, in the default
environment (`cvtsd2ss`, `cvtss2sd`). -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.convert src dst .nearestEven a).1

/-! ## The x86 results agree with the reference -/

/-- The x86 policy rounds and flushes as the reference does: no flushing,
no conversion hook. -/
theorem x86Policy_sameRounding : x86Policy.SameRounding refPolicy :=
  ⟨fun _ h => absurd rfl h, rfl, rfl, rfl⟩

theorem BinOp.eval_agree (hf : f.WF) (op : BinOp) (a b : Bits f) :
    Agree (BinOp.eval f op a b) (BinOp.ref f op a b) := by
  have hP := x86Policy_nan_lawful
  have hR := x86Policy_sameRounding
  cases op
  · exact IEEEFloat.C.add_agree hP hR hf .nearestEven a b fun h => by
      cases ha : a.isNaN
      · exact add_isNaN_right hf _ a b (by simpa [ha] using h)
      · exact add_isNaN_left hf _ a b ha
  · exact IEEEFloat.C.sub_agree hP hR hf .nearestEven a b fun h => by
      cases ha : a.isNaN
      · exact sub_isNaN_right hf _ a b (by simpa [ha] using h)
      · exact sub_isNaN_left hf _ a b ha
  · exact IEEEFloat.C.mul_agree hP hR hf .nearestEven a b fun h => by
      cases ha : a.isNaN
      · exact mul_isNaN_right hf _ a b (by simpa [ha] using h)
      · exact mul_isNaN_left hf _ a b ha
  · exact IEEEFloat.C.div_agree hP hR hf .nearestEven a b fun h => by
      cases ha : a.isNaN
      · exact div_isNaN_right hf _ a b (by simpa [ha] using h)
      · exact div_isNaN_left hf _ a b ha
  · exact Agree.refl _
  · exact Agree.refl _

theorem UnOp.eval_agree (hf : f.WF) (op : UnOp) (a : Bits f) :
    Agree (UnOp.eval f op a) (UnOp.ref f op a) := by
  cases op
  · exact IEEEFloat.C.sqrt_agree x86Policy_nan_lawful x86Policy_sameRounding hf .nearestEven a
      (sqrt_isNaN hf _ a)
  · exact Agree.refl _
  · exact Agree.refl _

theorem fmaEval_agree (hf : f.WF) (x y z : Bits f) : Agree (fmaEval f x y z) (fmaRef f x y z) :=
  IEEEFloat.C.fma_agree x86Policy_nan_lawful x86Policy_sameRounding hf .nearestEven x y z
    (fma_isNaN hf _ x y z)

theorem convertEval_agree {src dst : Format} (hsrc : src.WF) (hdst : dst.WF) (a : Bits src) :
    Agree (convertEval src dst a) (convertRef src dst a) :=
  IEEEFloat.C.convert_agree x86Policy_sameRounding hsrc hdst .nearestEven a fun h => by
    show (Spec.convert src dst .nearestEven a).1.isNaN = true
    rw [Spec.convert_nan src dst _ h]; exact NaN.convert_isNaN src dst hdst a

/-! ## The evaluations are permitted -/

/-- No binary operation returns a signalling NaN. -/
theorem BinOp.eval_isSNaN (hf : f.WF) (op : BinOp) (a b : Bits f) :
    (BinOp.eval f op a b).isSNaN = false := by
  cases op
  · exact Spec.add_isSNaN hf a b
  · exact Spec.sub_isSNaN hf a b
  · exact Spec.mul_isSNaN hf a b
  · exact Spec.div_isSNaN hf a b
  · exact C.fmin_isSNaN hf a b
  · exact C.fmax_isSNaN hf a b

theorem BinOp.eval_permitted (hf : f.WF) (op : BinOp) (a b : Bits f) :
    (BinOp.Permitted op) a b (BinOp.eval f op a b) := by
  refine IEEEFloat.C.BinOp.permitted_of_agree (BinOp.eval_isSNaN hf) (fun op a b h => ?_)
    (fun op a b _ _ => BinOp.eval_agree hf op a b) op a b
  have ⟨ha, hb⟩ := IEEEFloat.C.BinOp.isZero_of_zeroTie h
  unfold BinOp.zeroTie at h
  cases op <;> simp at h
  · exact C.fmin_zeros hf ha hb
  · exact C.fmax_zeros hf ha hb

theorem UnOp.eval_permitted (hf : f.WF) (op : UnOp) (a : Bits f) :
    (UnOp.Permitted op) a (UnOp.eval f op a) := by
  refine IEEEFloat.C.UnOp.permitted_of_agree (fun op a h => ?_) (fun op a h _ => ?_)
    (fun op a _ _ => UnOp.eval_agree hf op a) op a
  · cases op
    · exact Spec.sqrt_isSNaN hf a
    · cases h
    · cases h
  · cases op
    · cases h
    · rfl
    · rfl

theorem fmaEval_permitted (hf : f.WF) (x y z : Bits f) :
    FmaPermitted x y z (fmaEval f x y z) :=
  IEEEFloat.C.fmaPermitted_of_agree (Spec.fma_isSNaN hf x y z) fun _ => fmaEval_agree hf x y z

theorem convertEval_permitted (src dst : Format) (hdst : dst.WF) (a : Bits src)
    [hsrc : src.IsWF] :
    ConvertPermitted src dst a (convertEval src dst a) :=
  IEEEFloat.C.convertPermitted_of_agree (Spec.convert_isSNaN src dst hdst .nearestEven a)
    (fun h ha => by subst h; exact Spec.convert_self hdst _ ha)
    (fun _ _ => convertEval_agree hsrc.wf hdst a)

/-! ## Explicit forms -/

private theorem quiet_iff_of_agree {r e x : Bits f} (h : Agree e x) (P : Prop) :
    ((if x.isNaN then P else r = x) ↔ (if e.isNaN then P else r = e)) := by
  rw [h.1]
  cases hx : x.isNaN
  · simp [h.2 hx]
  · simp

theorem BinOp.permitted_iff (op : BinOp) (a b r : Bits f) [hf : f.IsWF] :
    (BinOp.Permitted op) a b r ↔
      if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (BinOp.eval f op a b).isNaN then r.isQNaN = true else r = BinOp.eval f op a b := by
  rw [IEEEFloat.C.BinOp.permitted_iff_ref]
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact quiet_iff_of_agree (BinOp.eval_agree hf.wf op a b) _

theorem UnOp.permitted_iff (op : UnOp) (a r : Bits f) [hf : f.IsWF] :
    (UnOp.Permitted op) a r ↔
      if a.isSNaN then True
      else if op.isExact then r = UnOp.eval f op a
      else if (UnOp.eval f op a).isNaN then r.isQNaN = true else r = UnOp.eval f op a := by
  rw [IEEEFloat.C.UnOp.permitted_iff_ref]
  split
  · exact Iff.rfl
  split
  · rename_i h; cases op <;> first | exact Iff.rfl | cases h
  · exact quiet_iff_of_agree (UnOp.eval_agree hf.wf op a) _

theorem fmaPermitted_iff (x y z r : Bits f) [hf : f.IsWF] :
    FmaPermitted x y z r ↔
      if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (fmaEval f x y z).isNaN then r.isQNaN = true else r = fmaEval f x y z := by
  rw [IEEEFloat.C.fmaPermitted_iff_ref]
  split
  · exact Iff.rfl
  · exact quiet_iff_of_agree (fmaEval_agree hf.wf x y z) _

theorem convertPermitted_iff (src dst : Format) (a : Bits src) (r : Bits dst)
    [hsrc : src.IsWF] [hdst : dst.IsWF] :
    ConvertPermitted src dst a r ↔
      if a.isSNaN then True
      else if h : src = dst then r = h ▸ a
      else if (convertEval src dst a).isNaN then r.isQNaN = true
      else r = convertEval src dst a := by
  rw [IEEEFloat.C.convertPermitted_iff_ref]
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact quiet_iff_of_agree (convertEval_agree hsrc.wf hdst.wf a) _

/-! ## Compositionality -/

/-- Evaluating on operands related by `NaNRel` gives `NaNRel`-related results. -/
theorem BinOp.eval_congr (hf : f.WF) (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : NaNRel (BinOp.eval f op a b) (BinOp.eval f op a' b') := by
  cases op
  · exact NaNRel.add hf _ ha hb
  · exact NaNRel.sub hf _ ha hb
  · exact NaNRel.mul hf _ ha hb
  · exact NaNRel.div hf _ ha hb
  · exact NaNRel.fmin hf ha hb
  · exact NaNRel.fmax hf ha hb

/-- Evaluating on `NaNRel`-related operands gives `NaNRel`-related results;
for `-x` and `fabs` this is `NaNRel.neg`/`NaNRel.abs`. -/
theorem UnOp.eval_congr (hf : f.WF) (op : UnOp) {a a' : Bits f} (ha : NaNRel a a') :
    NaNRel (UnOp.eval f op a) (UnOp.eval f op a') := by
  cases op
  · exact NaNRel.sqrt hf _ ha
  · exact NaNRel.neg ha
  · exact NaNRel.abs ha

theorem fmaEval_congr (hf : f.WF) {x x' y y' z z' : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z') :
    NaNRel (fmaEval f x y z) (fmaEval f x' y' z') :=
  NaNRel.fma hf _ hx hy hz

theorem convertEval_congr (src dst : Format) (hdst : dst.WF) {a a' : Bits src}
    (ha : NaNRel a a') : NaNRel (convertEval src dst a) (convertEval src dst a') :=
  NaNRel.convert src dst hdst _ ha

theorem BinOp.zeroTie_congr (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : op.zeroTie a b = op.zeroTie a' b' := by
  unfold BinOp.zeroTie
  by_cases hza : a.isZero = true
  · by_cases hzb : b.isZero = true
    · rw [← (NaNRel.eq_of_isZero ha hza), ← (NaNRel.eq_of_isZero hb hzb)]
    · simp [hzb, ← NaNRel.isZero_eq hb]
  · simp [hza, ← NaNRel.isZero_eq ha]

/-- Compositionality: a result permitted on `NaNRel`-related operands is
permitted. The related operands `a'`, `b'` must not be signalling NaNs, since
`NaNRel` forgets the kind of a NaN and every result is permitted on a
signalling operand. -/
theorem BinOp.Permitted.congr (hf : f.WF) {op : BinOp} {a a' b b' r : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') (hs : (a'.isSNaN || b'.isSNaN) = false)
    (h : (BinOp.Permitted op) a' b' r) : (BinOp.Permitted op) a b r := by
  unfold BinOp.Permitted BinOp.PermittedBy at h ⊢
  rw [ite_eq_right (by simp [hs])] at h
  by_cases hs0 : (a.isSNaN || b.isSNaN) = true
  · rw [ite_eq_left hs0]; trivial
  rw [ite_eq_right hs0]
  by_cases ht : op.zeroTie a b = true
  · rw [ite_eq_left ht]; rw [ite_eq_left (BinOp.zeroTie_congr op ha hb ▸ ht)] at h
    have hz := op.isZero_of_zeroTie ht
    rw [(NaNRel.eq_of_isZero ha hz.1), (NaNRel.eq_of_isZero hb hz.2)]; exact h
  · rw [ite_eq_right ht]; rw [ite_eq_right (BinOp.zeroTie_congr op ha hb ▸ ht)] at h
    exact QuietRel.congr h ((Agree.nanRel (BinOp.eval_agree hf op a' b')).symm.trans
      ((BinOp.eval_congr hf op ha hb).symm.trans (Agree.nanRel (BinOp.eval_agree hf op a b))))

/-- Compositionality for `sqrt`, the unary operation that is not exact, on a
non-signalling `a'`. It does not hold for `-x` and `fabs`: their permitted
result keeps the operand's NaN sign and payload. -/
theorem UnOp.Permitted.congr (hf : f.WF) {op : UnOp} (hop : op.isExact = false) {a a' r : Bits f}
    (ha : NaNRel a a') (hs : a'.isSNaN = false) (h : (UnOp.Permitted op) a' r) : (UnOp.Permitted op) a r := by
  unfold UnOp.Permitted UnOp.PermittedBy at h ⊢
  rw [hs, hop] at h
  rw [hop]
  split
  · trivial
  · exact QuietRel.congr h ((Agree.nanRel (UnOp.eval_agree hf op a')).symm.trans
      ((UnOp.eval_congr hf op ha).symm.trans (Agree.nanRel (UnOp.eval_agree hf op a))))

theorem FmaPermitted.congr (hf : f.WF) {x x' y y' z z' r : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z')
    (hs : (x'.isSNaN || y'.isSNaN || z'.isSNaN) = false) (h : FmaPermitted x' y' z' r) :
    FmaPermitted x y z r := by
  unfold FmaPermitted FmaPermittedBy at h ⊢
  rw [hs] at h
  split
  · trivial
  · exact QuietRel.congr h ((Agree.nanRel (fmaEval_agree hf x' y' z')).symm.trans
      ((fmaEval_congr hf hx hy hz).symm.trans (Agree.nanRel (fmaEval_agree hf x y z))))

/-- Compositionality for a conversion between different formats, on a
non-signalling `a'`. A same-format conversion is the identity, so it keeps
the operand's NaN sign and payload, and is not compositional. -/
theorem ConvertPermitted.congr (src dst : Format) (hdst : dst.WF) (hne : src ≠ dst)
    {a a' : Bits src} {r : Bits dst} (ha : NaNRel a a') (hs : a'.isSNaN = false)
    (h : ConvertPermitted src dst a' r) [hsrc : src.IsWF] :
    ConvertPermitted src dst a r := by
  unfold ConvertPermitted ConvertPermittedBy at h ⊢
  rw [hs] at h
  simp only [Bool.false_eq_true, ite_false, hne, dite_false] at h
  split
  · trivial
  · exact QuietRel.congr h ((Agree.nanRel (convertEval_agree hsrc.wf hdst a')).symm.trans
      ((convertEval_congr src dst hdst ha).symm.trans (Agree.nanRel (convertEval_agree hsrc.wf hdst a))))

/-! ## `copysign` and the Annex F conversions to integers -/

/-- `copysign` is permitted (it is the reference). -/
theorem copysign_permitted (x y : Bits f) : CopysignPermitted x y (C.copysign x y) :=
  IEEEFloat.C.copysign_permitted x y

/-- The x86 truncating conversion (`cvttsd2si`, `cvttss2si`; the generic
`Spec.toInt` at `x86Policy`, signed or not) is permitted: invalid with the
integer indefinite for a NaN, an infinity or an out-of-range operand. -/
theorem toInt_permitted (signed : Bool) (w : Nat) (a : Bits f) :
    ToIntPermitted signed w a (IEEEFloat.Spec.toInt x86Policy f .towardZero signed w a).1
      (IEEEFloat.Spec.toInt x86Policy f .towardZero signed w a).2 :=
  IEEEFloat.C.toInt_permitted x86Policy rfl (fun _ _ _ => ⟨rfl, rfl⟩) signed w a

private theorem lo_le_of_toInt? {lo hi t : Int} {a : Bits f} (h : Spec.toInt? f lo hi a = some t) :
    lo ≤ t := by
  unfold Spec.toInt? at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hr; cases h; exact hr.1
    · cases h
  · cases h

/-- The Annex F unsigned conversion `toUIntAnnexF` is permitted. -/
theorem toUIntAnnexF_permitted (w : Nat) (a : Bits f) :
    ToIntPermitted false w a (toUIntAnnexF w a).1 (toUIntAnnexF w a).2 := by
  unfold ToIntPermitted toUIntAnnexF
  split
  · trivial
  simp only [Bool.cond_false]
  split
  · rename_i h; simp only [h]; exact ⟨rfl, trivial⟩
  · rename_i t h
    have ht := lo_le_of_toInt? h
    simp only [h]
    refine ⟨rfl, ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
    simp

/-! ## `double` -/

namespace Double

/-- `BinOp.Permitted` on `double`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary64) op a b r
/-- `UnOp.Permitted` on `double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary64) op a r
/-- `C.FmaPermitted` on `double`. -/
abbrev FmaPermitted (x y z r : T) : Prop := C.FmaPermitted (f := Format.binary64) x y z r
/-- The results C permits for `(float)a`. -/
abbrev ToFloatPermitted (a : T) (r : Single.T) : Prop :=
  ConvertPermitted Format.binary64 Format.binary32 a r

-- `T` is `BitVec n`, not syntactically `Bits f`, so the generic instances
-- are not found by unification at instance transparency; these apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary64) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary64) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  decFmaPermitted (f := Format.binary64) x y z r
instance (a : T) (r : BitVec 32) : Decidable (ToFloatPermitted a r) :=
  decConvertPermitted Format.binary64 Format.binary32 a r

/-- The C `double` view of `BinOp.eval`, agreeing with `C.Double.add` etc. -/
theorem eval_add (a b : T) : BinOp.eval Format.binary64 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary64 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary64 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary64 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary64 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary64 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary64 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary64 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary64 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary64 x y z = fma x y z := rfl
theorem eval_toFloat (a : T) : convertEval Format.binary64 Format.binary32 a = toFloat a := rfl

/-- The SSE2 instructions' results (`addsd`, `subsd`, `mulsd`, `divsd`, `sqrtsd`,
`vfmadd`, `cvtsd2ss`, and the `xorpd`/`andpd` sign-bit operations) are
permitted results of the C operations. -/
theorem x86_permitted (a b c : T) :
    BinPermitted .add a b (F64.add a b) ∧ BinPermitted .sub a b (F64.sub a b) ∧
    BinPermitted .mul a b (F64.mul a b) ∧ BinPermitted .div a b (F64.div a b) ∧
    UnPermitted .sqrt a (F64.sqrt a) ∧ FmaPermitted a b c (F64.fma a b c) ∧
    UnPermitted .neg a (F64.neg a) ∧ UnPermitted .fabs a (F64.abs a) ∧
    ToFloatPermitted a (F64.toF32 a) :=
  have hf := Format.binary64_wf
  ⟨BinOp.eval_permitted hf .add a b, BinOp.eval_permitted hf .sub a b,
   BinOp.eval_permitted hf .mul a b, BinOp.eval_permitted hf .div a b,
   UnOp.eval_permitted hf .sqrt a, fmaEval_permitted hf a b c,
   UnOp.eval_permitted hf .neg a, UnOp.eval_permitted hf .fabs a,
   convertEval_permitted Format.binary64 Format.binary32 Format.binary32_wf a⟩

/-- `copysign` and the Annex F conversions to integers are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary64) a b (copysign a b) ∧
    ToIntPermitted (f := Format.binary64) true 32 a (toInt32AnnexF a).1 (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) true 64 a (toInt64AnnexF a).1 (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) false 32 a (toUInt32AnnexF a).1 (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary64) false 64 a (toUInt64AnnexF a).1 (toUInt64AnnexF a).2 :=
  ⟨C.copysign_permitted (f := Format.binary64) a b, C.toInt_permitted (f := Format.binary64) true 32 a,
   C.toInt_permitted (f := Format.binary64) true 64 a, toUIntAnnexF_permitted (f := Format.binary64) 32 a,
   toUIntAnnexF_permitted (f := Format.binary64) 64 a⟩

/-- `0.0 / 0.0`: any quiet NaN is permitted, e.g. the negative default NaN
x86 produces. -/
theorem zero_div_zero_permitted (r : T) (hr : Bits.isQNaN (f := Format.binary64) r = true) :
    BinPermitted .div 0#64 0#64 r :=
  ⟨fun h => absurd h (by decide), fun _ => hr⟩

end Double

/-! ## `float` -/

namespace Single

/-- `BinOp.Permitted` on `float`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary32) op a b r
/-- `UnOp.Permitted` on `float`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary32) op a r
/-- `C.FmaPermitted` on `float`. -/
abbrev FmaPermitted (x y z r : T) : Prop := C.FmaPermitted (f := Format.binary32) x y z r
/-- The results C permits for `(double)a`. -/
abbrev ToDoublePermitted (a : T) (r : Double.T) : Prop :=
  ConvertPermitted Format.binary32 Format.binary64 a r

-- `T` is `BitVec n`, not syntactically `Bits f`, so the generic instances
-- are not found by unification at instance transparency; these apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary32) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary32) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  decFmaPermitted (f := Format.binary32) x y z r
instance (a : T) (r : BitVec 64) : Decidable (ToDoublePermitted a r) :=
  decConvertPermitted Format.binary32 Format.binary64 a r

theorem eval_add (a b : T) : BinOp.eval Format.binary32 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary32 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary32 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary32 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary32 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary32 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary32 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary32 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary32 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary32 x y z = fma x y z := rfl
theorem eval_toDouble (a : T) : convertEval Format.binary32 Format.binary64 a = toDouble a := rfl

/-- The SSE instructions' results (`addss`, …, `vfmadd`, `cvtss2sd`, and the
sign-bit operations) are permitted. -/
theorem x86_permitted (a b c : T) :
    BinPermitted .add a b (F32.add a b) ∧ BinPermitted .sub a b (F32.sub a b) ∧
    BinPermitted .mul a b (F32.mul a b) ∧ BinPermitted .div a b (F32.div a b) ∧
    UnPermitted .sqrt a (F32.sqrt a) ∧ FmaPermitted a b c (F32.fma a b c) ∧
    UnPermitted .neg a (F32.neg a) ∧ UnPermitted .fabs a (F32.abs a) ∧
    ToDoublePermitted a (F32.toF64 a) :=
  have hf := Format.binary32_wf
  ⟨BinOp.eval_permitted hf .add a b, BinOp.eval_permitted hf .sub a b,
   BinOp.eval_permitted hf .mul a b, BinOp.eval_permitted hf .div a b,
   UnOp.eval_permitted hf .sqrt a, fmaEval_permitted hf a b c,
   UnOp.eval_permitted hf .neg a, UnOp.eval_permitted hf .fabs a,
   convertEval_permitted Format.binary32 Format.binary64 Format.binary64_wf a⟩

/-- `copysign` and the Annex F conversions to integers are permitted. -/
theorem annexF_permitted (a b : T) :
    CopysignPermitted (f := Format.binary32) a b (copysign a b) ∧
    ToIntPermitted (f := Format.binary32) true 32 a (toInt32AnnexF a).1 (toInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) true 64 a (toInt64AnnexF a).1 (toInt64AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) false 32 a (toUInt32AnnexF a).1 (toUInt32AnnexF a).2 ∧
    ToIntPermitted (f := Format.binary32) false 64 a (toUInt64AnnexF a).1 (toUInt64AnnexF a).2 :=
  ⟨C.copysign_permitted (f := Format.binary32) a b, C.toInt_permitted (f := Format.binary32) true 32 a,
   C.toInt_permitted (f := Format.binary32) true 64 a, toUIntAnnexF_permitted (f := Format.binary32) 32 a,
   toUIntAnnexF_permitted (f := Format.binary32) 64 a⟩

theorem zero_div_zero_permitted (r : T) (hr : Bits.isQNaN (f := Format.binary32) r = true) :
    BinPermitted .div 0#32 0#32 r :=
  ⟨fun h => absurd h (by decide), fun _ => hr⟩

end Single

/-! ## Deciding on concrete values -/

-- `0.0 / 0.0` permits the negative default NaN x86 produces, and any other
-- quiet NaN, but not a signalling NaN.
example : Double.BinPermitted .div 0#64 0#64 0xFFF8000000000000#64 := by decide
example : Double.BinPermitted .div 0#64 0#64 0x7FF8000000000001#64 := by decide
example : ¬ Double.BinPermitted .div 0#64 0#64 0x7FF0000000000001#64 := by decide
example : ¬ Double.BinPermitted .div 0#64 0#64 0#64 := by decide
example : Single.BinPermitted .div 0#32 0#32 0xFFC00000#32 := by decide
example : ¬ Single.BinPermitted .div 0#32 0#32 0x7F800001#32 := by decide

-- A non-NaN result is forced: `1.0 + 1.0` permits only `2.0`. (Rounding does
-- not reduce in the elaborator's `decide`, so these use `decide +kernel`.)
example : Double.BinPermitted .add 0x3FF0000000000000#64 0x3FF0000000000000#64
    0x4000000000000000#64 := by decide +kernel
example : ¬ Double.BinPermitted .add 0x3FF0000000000000#64 0x3FF0000000000000#64
    0x3FF0000000000000#64 := by decide +kernel

-- `fmin`/`fmax` of `−0` and `+0`, in either order, permit either zero, and
-- nothing else.
example : Double.BinPermitted .fmin 0x8000000000000000#64 0#64 0#64 := by decide
example : Double.BinPermitted .fmin 0x8000000000000000#64 0#64 0x8000000000000000#64 := by decide
example : Double.BinPermitted .fmin 0#64 0x8000000000000000#64 0#64 := by decide
example : Double.BinPermitted .fmax 0#64 0x8000000000000000#64 0x8000000000000000#64 := by decide
example : ¬ Double.BinPermitted .fmin 0#64 0x8000000000000000#64 0x7FF8000000000000#64 := by
  decide
example : Single.BinPermitted .fmax 0x80000000#32 0#32 0x80000000#32 := by decide
-- With exactly one (quiet) NaN operand, the result is exactly the other operand.
example : Double.BinPermitted .fmin 0x7FF8000000000001#64 0x8000000000000000#64
    0x8000000000000000#64 := by decide
example : ¬ Double.BinPermitted .fmin 0x7FF8000000000001#64 0x8000000000000000#64
    0#64 := by decide
-- A signalling NaN operand permits any result (C11 F.2.1).
example : Double.BinPermitted .fmin 0x7FF0000000000001#64 0x8000000000000000#64
    0#64 := by decide
example : Double.BinPermitted .add 0#64 0x7FF0000000000001#64 0x7FF0000000000001#64 := by decide

-- `-x` is exact: the negation of `+qNaN` is `−qNaN`, and no other NaN.
example : Double.UnPermitted .neg 0x7FF8000000000000#64 0xFFF8000000000000#64 := by decide
example : ¬ Double.UnPermitted .neg 0x7FF8000000000000#64 0x7FF8000000000000#64 := by decide
example : Single.UnPermitted .fabs 0xFFC00001#32 0x7FC00001#32 := by decide
example : ¬ Single.UnPermitted .fabs 0xFFC00001#32 0x7FC00000#32 := by decide
-- ... except on a signalling NaN, where anything is permitted.
example : Double.UnPermitted .neg 0x7FF0000000000001#64 0#64 := by decide

-- Conversions: `(float)` of a quiet NaN permits any quiet NaN, not a
-- signalling one; `(float)` of a signalling NaN permits anything.
example : Double.ToFloatPermitted 0x7FF8000000000001#64 0x7FC00000#32 := by decide
example : Double.ToFloatPermitted 0x7FF8000000000001#64 0xFFC00001#32 := by decide
example : ¬ Double.ToFloatPermitted 0x7FF8000000000001#64 0x7F800001#32 := by decide
example : Double.ToFloatPermitted 0x7FF0000000000001#64 0x7F800001#32 := by decide
example : Single.ToDoublePermitted 0x3F800000#32 0x3FF0000000000000#64 := by decide +kernel

-- The generic predicates on concrete values. `Bits f` is `BitVec f.width`, and
-- `f.width` does not reduce to a numeral during instance search, so a literal
-- such as `0#64` (of type `BitVec 64`) is not recognised as a `Bits
-- Format.binary64`. Write the operands at type `Bits f` instead, e.g.
-- `(0 : Bits Format.binary64)`, or use the `Double`/`Single` predicates.
example : ConvertPermitted Format.binary64 Format.binary128
    (0 : Bits Format.binary64) (0 : Bits Format.binary128) := by decide +kernel
example : ¬ ConvertPermitted Format.binary64 Format.binary128
    (0 : Bits Format.binary64) (1 : Bits Format.binary128) := by decide +kernel
example : BinOp.Permitted .div (0 : Bits Format.binary16) 0 0xFE00 := by decide
-- A same-format conversion is the identity, NaN payload and sign included.
example : ConvertPermitted Format.binary64 Format.binary64
    (0xFFF8000000000001 : Bits Format.binary64) 0xFFF8000000000001 := by decide
example : ¬ ConvertPermitted Format.binary64 Format.binary64
    (0xFFF8000000000001 : Bits Format.binary64) 0x7FF8000000000000 := by decide

/-! ## The contract is not the x86 result

The reference is target-independent, so x86 results that C does not permit
are rejected. -/

-- `minsd 1.0, qNaN` returns the NaN (its second operand); C `fmin(1.0, qNaN)`
-- is `1.0`, so the raw `minsd` result is not permitted, while `C.fmin` is.
example : (F64.minWith 0x3FF0000000000000#64 0x7FF8000000000000#64).1 = 0x7FF8000000000000#64 := by
  decide
example : ¬ Double.BinPermitted .fmin 0x3FF0000000000000#64 0x7FF8000000000000#64
    (F64.minWith 0x3FF0000000000000#64 0x7FF8000000000000#64).1 := by decide
example : ¬ Double.BinPermitted .fmax 0x3FF0000000000000#64 0x7FF8000000000000#64
    (F64.maxWith 0x3FF0000000000000#64 0x7FF8000000000000#64).1 := by decide
example : Double.BinPermitted .fmin 0x3FF0000000000000#64 0x7FF8000000000000#64
    (Double.fmin 0x3FF0000000000000#64 0x7FF8000000000000#64) := by decide
-- An evaluation of `-x` that does not flip the sign is not permitted, on a
-- number or on a quiet NaN.
example : ¬ ∀ a : Double.T, Double.UnPermitted .neg a a := fun h =>
  absurd (h 0x3FF0000000000000#64) (by decide)
example : ¬ ∀ a : Double.T, Double.UnPermitted .neg a a := fun h =>
  absurd (h 0x7FF8000000000000#64) (by decide)
-- `copysign` is exact on NaNs: `copysign(qNaN, -1.0)` is the negative NaN.
example : CopysignPermitted (0x7FF8000000000000 : Bits Format.binary64) 0xBFF0000000000000
    0xFFF8000000000000 := by decide
example : ¬ CopysignPermitted (0x7FF8000000000000 : Bits Format.binary64) 0xBFF0000000000000
    0x7FF8000000000000 := by decide
-- `(int)1.5` is `1`; `(int)NaN` must raise invalid (with any value).
example : ToIntPermitted true 32 (0x3FF8000000000000 : Bits Format.binary64)
    1#32 { precision := true } := by decide +kernel
example : ¬ ToIntPermitted true 32 (0x3FF8000000000000 : Bits Format.binary64)
    2#32 { precision := true } := by decide +kernel
example : ToIntPermitted true 32 (0x7FF8000000000000 : Bits Format.binary64)
    12345#32 { invalid := true } := by decide +kernel
example : ¬ ToIntPermitted true 32 (0x7FF8000000000000 : Bits Format.binary64)
    0x80000000#32 {} := by decide +kernel
-- `(int)1.0` is exact: it raises no exception, so not inexact either.
example : ToIntPermitted true 32 (0x3FF0000000000000 : Bits Format.binary64) 1#32 {} := by
  decide +kernel
example : ¬ ToIntPermitted true 32 (0x3FF0000000000000 : Bits Format.binary64) 1#32
    { precision := true } := by decide +kernel
example : ¬ ToIntPermitted true 32 (0x3F800000 : Bits Format.binary32) 1#32
    { precision := true } := by decide +kernel
-- `(uint32_t)-1.0` is out of range: invalid.
example : ¬ ToIntPermitted false 32 (0xBFF0000000000000 : Bits Format.binary64)
    0xFFFFFFFF#32 {} := by decide +kernel

-- `if` works on these predicates.
example : (if Double.BinPermitted .div 0#64 0#64 0xFFF8000000000000#64 then 1 else 0) = 1 := by
  decide

end C
end X86Float

-- Dot notation on the core types for the x86 methods added after the split.
namespace IEEEFloat.C.BinOp
export X86Float.C.BinOp (eval_agree)
end IEEEFloat.C.BinOp
namespace IEEEFloat.C.UnOp
export X86Float.C.UnOp (eval_agree)
end IEEEFloat.C.UnOp

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.C.BinOp.Permitted
export X86Float.C.BinOp.Permitted (congr)
end IEEEFloat.C.BinOp.Permitted
namespace IEEEFloat.C.BinOp
export X86Float.C.BinOp (eval eval_congr eval_isSNaN eval_permitted permitted_iff zeroTie_congr)
end IEEEFloat.C.BinOp
namespace IEEEFloat.C.ConvertPermitted
export X86Float.C.ConvertPermitted (congr)
end IEEEFloat.C.ConvertPermitted
namespace IEEEFloat.C.FmaPermitted
export X86Float.C.FmaPermitted (congr)
end IEEEFloat.C.FmaPermitted
namespace IEEEFloat.C.NaNRel
export X86Float.C.NaNRel (eq_of_isZero isZero_eq)
end IEEEFloat.C.NaNRel
namespace IEEEFloat.C.QuietRel
export X86Float.C.QuietRel (congr nanRel self)
end IEEEFloat.C.QuietRel
namespace IEEEFloat.C.UnOp.Permitted
export X86Float.C.UnOp.Permitted (congr)
end IEEEFloat.C.UnOp.Permitted
namespace IEEEFloat.C.UnOp
export X86Float.C.UnOp (eval eval_congr eval_permitted permitted_iff)
end IEEEFloat.C.UnOp
-- END GENERATED METHOD ALIASES

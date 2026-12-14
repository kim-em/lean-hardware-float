/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Monotone
public import X86Float.Theory.Characterisation

@[expose] public section

/-! The pre-split module `X86Float.Theory.Monotone`: its architecture-neutral content is in `IEEEFloat.Theory.Monotone`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Value.toExt.eq_1
  have := @IEEEFloat.Value.toExt.eq_2
  have := @IEEEFloat.Value.toExt.eq_3
  have := @IEEEFloat.Value.toExt.eq_4
  have := @IEEEFloat.ExtRat.casesOn.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorElim.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorElimType.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorIdx.eq_1
  have := @IEEEFloat.ExtRat.fin.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.fin.noConfusion.eq_1.{0}
  have := @IEEEFloat.ExtRat.instLE.eq_1
  have := @IEEEFloat.ExtRat.le.eq_1
  have := @IEEEFloat.ExtRat.le.eq_2
  have := @IEEEFloat.ExtRat.le.eq_3
  have := @IEEEFloat.ExtRat.le.eq_4
  have := @IEEEFloat.ExtRat.negInf.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.noConfusion.eq_1.{0}
  have := @IEEEFloat.ExtRat.noConfusionType.eq_1.{0}
  have := @IEEEFloat.ExtRat.posInf.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.recOn.eq_1.{0}
  have := @IEEEFloat.Grid.clampExt.eq_1
  have := @IEEEFloat.Grid.rnd.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_2
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_3
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_4
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_5
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_6
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_7
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_8
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_9
  have := @IEEEFloat.instReprExtRat.eq_1
  trivial
namespace X86Float
export IEEEFloat (ExtRat instDecidableEqExtRat instReprExtRat round_mono round_toRat?_mono instDecidableEqExtRat.eq_1 instReprExtRat.eq_1)
end X86Float
namespace X86Float.ExtRat
export IEEEFloat.ExtRat (casesOn ctorElim ctorElimType ctorIdx fin fin_le_fin instLE le)
export IEEEFloat.ExtRat (le_refl le_trans negInf noConfusion noConfusionType posInf rec recOn)
export IEEEFloat.ExtRat (casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 instLE.eq_1 le.eq_1 le.eq_2 le.eq_3)
export IEEEFloat.ExtRat (le.eq_4 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1)
end X86Float.ExtRat
namespace X86Float.ExtRat.fin
export IEEEFloat.ExtRat.fin (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.ExtRat.fin
namespace X86Float.ExtRat.negInf
export IEEEFloat.ExtRat.negInf (elim sizeOf_spec elim.eq_1)
end X86Float.ExtRat.negInf
namespace X86Float.ExtRat.posInf
export IEEEFloat.ExtRat.posInf (elim sizeOf_spec elim.eq_1)
end X86Float.ExtRat.posInf
namespace X86Float.Grid
export IEEEFloat.Grid (clampExt clampExt_mono lo_le_rmag rmag_le_hi rmag_mono rnd rnd_mono round_toExt)
export IEEEFloat.Grid (same_cell clampExt.eq_1 rnd.eq_1)
end X86Float.Grid
namespace X86Float.Value
export IEEEFloat.Value (toExt toExt_of_toRat? toExt.eq_1 toExt.eq_2 toExt.eq_3 toExt.eq_4)
end X86Float.Value
namespace X86Float.instDecidableEqExtRat
export IEEEFloat.instDecidableEqExtRat (decEq decEq.eq_1 decEq.eq_2 decEq.eq_3 decEq.eq_4 decEq.eq_5 decEq.eq_6 decEq.eq_7)
export IEEEFloat.instDecidableEqExtRat (decEq.eq_8 decEq.eq_9)
end X86Float.instDecidableEqExtRat
namespace X86Float.instReprExtRat
export IEEEFloat.instReprExtRat (repr)
end X86Float.instReprExtRat
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (t : IEEEFloat.ExtRat) (negInf : motive IEEEFloat.ExtRat.negInf)   (fin : (b_3 : Rat) → motive (IEEEFloat.ExtRat.fin b_3)) (posInf : motive IEEEFloat.ExtRat.posInf),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.casesOn.{u_1} motive t negInf fin posInf)     (@IEEEFloat.ExtRat.casesOn.{u_1} motive t negInf fin posInf) := (by intros; rfl); (conv at h => ext motive t negInf fin posInf; rhs; delta IEEEFloat.ExtRat.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.ExtRat)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.ExtRat.ctorIdx t)) (k : @IEEEFloat.ExtRat.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.ExtRat.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.ExtRat.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.ExtRat.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.ExtRat.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.ExtRat.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.ExtRat.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.ExtRat), @Eq.{1} Nat (IEEEFloat.ExtRat.ctorIdx x) (IEEEFloat.ExtRat.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.ExtRat.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.fin.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (t : IEEEFloat.ExtRat)   (h : @Eq.{1} Nat (IEEEFloat.ExtRat.ctorIdx t) (nat_lit 1)) (fin : (b_3 : Rat) → motive (IEEEFloat.ExtRat.fin b_3)),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.fin.elim.{u_1} motive t h fin)     (@IEEEFloat.ExtRat.fin.elim.{u_1} motive t h fin) := (by intros; rfl); (conv at h => ext motive t h fin; rhs; delta IEEEFloat.ExtRat.fin.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.fin.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {q q' : Rat} (eq : @Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin q) (IEEEFloat.ExtRat.fin q'))   (k : @Eq.{1} Rat q q' → P),   @Eq.{u_1} P (@IEEEFloat.ExtRat.fin.noConfusion.{u_1} P q q' eq k)     (@IEEEFloat.ExtRat.fin.noConfusion.{u_1} P q q' eq k) := (by intros; rfl); (conv at h => ext P q q' eq k; rhs; delta IEEEFloat.ExtRat.fin.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.instLE.eq_def : type_of% (by have h : @Eq.{1} (LE.{0} IEEEFloat.ExtRat) IEEEFloat.ExtRat.instLE IEEEFloat.ExtRat.instLE := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.ExtRat.instLE); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.ExtRat.le.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.ExtRat), @Eq.{1} Prop (IEEEFloat.ExtRat.le b_0 b_1) (IEEEFloat.ExtRat.le b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.ExtRat.le); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.negInf.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (t : IEEEFloat.ExtRat)   (h : @Eq.{1} Nat (IEEEFloat.ExtRat.ctorIdx t) (nat_lit 0)) (negInf : motive IEEEFloat.ExtRat.negInf),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.negInf.elim.{u_1} motive t h negInf)     (@IEEEFloat.ExtRat.negInf.elim.{u_1} motive t h negInf) := (by intros; rfl); (conv at h => ext motive t h negInf; rhs; delta IEEEFloat.ExtRat.negInf.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {t t' : IEEEFloat.ExtRat} (eq : @Eq.{1} IEEEFloat.ExtRat t t'),   @Eq.{u_1} (IEEEFloat.ExtRat.noConfusionType.{u_1} P t t') (@IEEEFloat.ExtRat.noConfusion.{u_1} P t t' eq)     (@IEEEFloat.ExtRat.noConfusion.{u_1} P t t' eq) := (by intros; rfl); (conv at h => ext P t t' eq; rhs; delta IEEEFloat.ExtRat.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (t t' : IEEEFloat.ExtRat),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.ExtRat.noConfusionType.{u_1} P t t')     (IEEEFloat.ExtRat.noConfusionType.{u_1} P t t') := (by intros; rfl); (conv at h => ext P t t'; rhs; delta IEEEFloat.ExtRat.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.posInf.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (t : IEEEFloat.ExtRat)   (h : @Eq.{1} Nat (IEEEFloat.ExtRat.ctorIdx t) (nat_lit 2)) (posInf : motive IEEEFloat.ExtRat.posInf),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.posInf.elim.{u_1} motive t h posInf)     (@IEEEFloat.ExtRat.posInf.elim.{u_1} motive t h posInf) := (by intros; rfl); (conv at h => ext motive t h posInf; rhs; delta IEEEFloat.ExtRat.posInf.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.ExtRat.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.ExtRat → Sort u_1} (t : IEEEFloat.ExtRat) (negInf : motive IEEEFloat.ExtRat.negInf)   (fin : (b_3 : Rat) → motive (IEEEFloat.ExtRat.fin b_3)) (posInf : motive IEEEFloat.ExtRat.posInf),   @Eq.{u_1} (motive t) (@IEEEFloat.ExtRat.recOn.{u_1} motive t negInf fin posInf)     (@IEEEFloat.ExtRat.recOn.{u_1} motive t negInf fin posInf) := (by intros; rfl); (conv at h => ext motive t negInf fin posInf; rhs; delta IEEEFloat.ExtRat.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.clampExt.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (x : Rat),   @Eq.{1} IEEEFloat.ExtRat (IEEEFloat.Grid.clampExt f rm x) (IEEEFloat.Grid.clampExt f rm x) := (by intros; rfl); (conv at h => ext f rm x; rhs; delta IEEEFloat.Grid.clampExt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grid.rnd.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (rm : IEEEFloat.RoundingMode) (q : Rat),   @Eq.{1} Rat (IEEEFloat.Grid.rnd f rm q) (IEEEFloat.Grid.rnd f rm q) := (by intros; rfl); (conv at h => ext f rm q; rhs; delta IEEEFloat.Grid.rnd); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Value.toExt.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b_1 : IEEEFloat.Value f),   @Eq.{1} IEEEFloat.ExtRat (@IEEEFloat.Value.toExt f b_1) (@IEEEFloat.Value.toExt f b_1) := (by intros; rfl); (conv at h => ext f b_1; rhs; delta IEEEFloat.Value.toExt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instDecidableEqExtRat.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.ExtRat) IEEEFloat.instDecidableEqExtRat IEEEFloat.instDecidableEqExtRat := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instDecidableEqExtRat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instDecidableEqExtRat.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.ExtRat),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.ExtRat b_0 b_1)) (IEEEFloat.instDecidableEqExtRat.decEq b_0 b_1)     (IEEEFloat.instDecidableEqExtRat.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqExtRat.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instReprExtRat.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.ExtRat) IEEEFloat.instReprExtRat IEEEFloat.instReprExtRat := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprExtRat); exact @h) := by intros; rfl
-- END GENERATED ALIASES

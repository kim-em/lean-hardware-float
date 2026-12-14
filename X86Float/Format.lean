/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Format

@[expose] public section

/-! The pre-split module `X86Float.Format`: its architecture-neutral content is in `IEEEFloat.Format`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Format.bias.eq_1
  have := @IEEEFloat.Format.emax.eq_1
  have := @IEEEFloat.Format.emin.eq_1
  have := @IEEEFloat.Format.maxBExp.eq_1
  have := @IEEEFloat.Format.width.eq_1
  have := @IEEEFloat.Format.WF.eq_1
  have := @IEEEFloat.Format.bfloat16.eq_1
  have := @IEEEFloat.Format.binary128.eq_1
  have := @IEEEFloat.Format.binary16.eq_1
  have := @IEEEFloat.Format.binary32.eq_1
  have := @IEEEFloat.Format.binary64.eq_1
  have := @IEEEFloat.Format.casesOn.eq_1.{0}
  have := @IEEEFloat.Format.ctorIdx.eq_1
  have := @IEEEFloat.Format.e.eq_1
  have := @IEEEFloat.Format.fracBits.eq_1
  have := @IEEEFloat.Format.instDecidableWF.eq_1
  have := @IEEEFloat.Format.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Format.noConfusion.eq_1.{0}
  have := @IEEEFloat.Format.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Format.p.eq_1
  have := @IEEEFloat.Format.recOn.eq_1.{0}
  have := @IEEEFloat.Format.tiny33.eq_1
  have := @IEEEFloat.instDecidableEqFormat.eq_1
  have := @IEEEFloat.instDecidableEqFormat.decEq.eq_1
  have := @IEEEFloat.instInhabitedFormat.eq_1
  have := @IEEEFloat.instInhabitedFormat.default.eq_1
  have := @IEEEFloat.instReprFormat.eq_1
  trivial
namespace X86Float
export IEEEFloat (Format instDecidableEqFormat instInhabitedFormat instReprFormat instDecidableEqFormat.eq_1 instInhabitedFormat.eq_1 instReprFormat.eq_1)
end X86Float
namespace X86Float.Format
export IEEEFloat.Format (WF bfloat16 bfloat16_wf bfloat16_width bias binary128 binary128_wf binary16)
export IEEEFloat.Format (binary16_wf binary16_width binary32 binary32_wf binary32_width binary64 binary64_wf binary64_width)
export IEEEFloat.Format (casesOn ctorIdx e emax emin fracBits instDecidableWF maxBExp)
export IEEEFloat.Format (mk noConfusion noConfusionType p rec recOn tiny33 tiny33_wf)
export IEEEFloat.Format (width bias.eq_1 emax.eq_1 emin.eq_1 maxBExp.eq_1 width.eq_1 WF.eq_1 bfloat16.eq_1)
export IEEEFloat.Format (binary128.eq_1 binary16.eq_1 binary32.eq_1 binary64.eq_1 casesOn.eq_1 ctorIdx.eq_1 e.eq_1 fracBits.eq_1)
export IEEEFloat.Format (instDecidableWF.eq_1 noConfusion.eq_1 noConfusionType.eq_1 p.eq_1 recOn.eq_1 tiny33.eq_1)
end X86Float.Format
namespace X86Float.Format.mk
export IEEEFloat.Format.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Format.mk
namespace X86Float.instDecidableEqFormat
export IEEEFloat.instDecidableEqFormat (decEq decEq.eq_1)
end X86Float.instDecidableEqFormat
namespace X86Float.instInhabitedFormat
export IEEEFloat.instInhabitedFormat (default default.eq_1)
end X86Float.instInhabitedFormat
namespace X86Float.instReprFormat
export IEEEFloat.instReprFormat (repr)
end X86Float.instReprFormat
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.WF.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Prop (IEEEFloat.Format.WF f) (IEEEFloat.Format.WF f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.WF); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.bfloat16.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.bfloat16 IEEEFloat.Format.bfloat16 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.bfloat16); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.bias.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.bias f) (IEEEFloat.Format.bias f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.bias); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.binary128.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.binary128 IEEEFloat.Format.binary128 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.binary128); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.binary16.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.binary16 IEEEFloat.Format.binary16 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.binary16); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.binary32.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.binary32 IEEEFloat.Format.binary32 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.binary32); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.binary64.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.binary64); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Format → Sort u_1} (t : IEEEFloat.Format)   (mk : (b_2 b_3 : Nat) → motive (IEEEFloat.Format.mk b_2 b_3)),   @Eq.{u_1} (motive t) (@IEEEFloat.Format.casesOn.{u_1} motive t mk) (@IEEEFloat.Format.casesOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Format.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.ctorIdx x) (IEEEFloat.Format.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Format.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.e.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.e self) (IEEEFloat.Format.e self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Format.e); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.emax.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Int (IEEEFloat.Format.emax f) (IEEEFloat.Format.emax f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.emax); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.emin.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Int (IEEEFloat.Format.emin f) (IEEEFloat.Format.emin f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.emin); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.fracBits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.fracBits f) (IEEEFloat.Format.fracBits f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.fracBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.instDecidableWF.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format),   @Eq.{1} (Decidable (IEEEFloat.Format.WF f)) (IEEEFloat.Format.instDecidableWF f) (IEEEFloat.Format.instDecidableWF f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.instDecidableWF); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.maxBExp.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.maxBExp f) (IEEEFloat.Format.maxBExp f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.maxBExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {e p e' p' : Nat} (eq : @Eq.{1} IEEEFloat.Format (IEEEFloat.Format.mk e p) (IEEEFloat.Format.mk e' p'))   (k : @Eq.{1} Nat e e' → @Eq.{1} Nat p p' → P),   @Eq.{u_1} P (@IEEEFloat.Format.mk.noConfusion.{u_1} P e p e' p' eq k)     (@IEEEFloat.Format.mk.noConfusion.{u_1} P e p e' p' eq k) := (by intros; rfl); (conv at h => ext P e p e' p' eq k; rhs; delta IEEEFloat.Format.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {t t' : IEEEFloat.Format} (eq : @Eq.{1} IEEEFloat.Format t t'),   @Eq.{u_1} (IEEEFloat.Format.noConfusionType.{u_1} P t t') (@IEEEFloat.Format.noConfusion.{u_1} P t t' eq)     (@IEEEFloat.Format.noConfusion.{u_1} P t t' eq) := (by intros; rfl); (conv at h => ext P t t' eq; rhs; delta IEEEFloat.Format.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (t t' : IEEEFloat.Format),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Format.noConfusionType.{u_1} P t t')     (IEEEFloat.Format.noConfusionType.{u_1} P t t') := (by intros; rfl); (conv at h => ext P t t'; rhs; delta IEEEFloat.Format.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.p.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.p self) (IEEEFloat.Format.p self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Format.p); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Format.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Format → Sort u_1} (t : IEEEFloat.Format)   (mk : (b_2 b_3 : Nat) → motive (IEEEFloat.Format.mk b_2 b_3)),   @Eq.{u_1} (motive t) (@IEEEFloat.Format.recOn.{u_1} motive t mk) (@IEEEFloat.Format.recOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Format.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.tiny33.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.Format.tiny33 IEEEFloat.Format.tiny33 := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Format.tiny33); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Format.width.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Format.width f) (IEEEFloat.Format.width f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Format.width); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instDecidableEqFormat.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.Format) IEEEFloat.instDecidableEqFormat IEEEFloat.instDecidableEqFormat := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instDecidableEqFormat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instDecidableEqFormat.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Format),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Format b_0 b_1)) (IEEEFloat.instDecidableEqFormat.decEq b_0 b_1)     (IEEEFloat.instDecidableEqFormat.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqFormat.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instInhabitedFormat.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Format) IEEEFloat.instInhabitedFormat IEEEFloat.instInhabitedFormat := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFormat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.instInhabitedFormat.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Format IEEEFloat.instInhabitedFormat.default IEEEFloat.instInhabitedFormat.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFormat.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.instReprFormat.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Format) IEEEFloat.instReprFormat IEEEFloat.instReprFormat := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprFormat); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Grammar

@[expose] public section

/-! The pre-split module `X86Float.Literal.Grammar`: its architecture-neutral content is in `IEEEFloat.Literal.Grammar`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Grammar.SignOpt.eq_1
  have := @IEEEFloat.Grammar.SuffixOpt.eq_1
  have := @IEEEFloat.Grammar.SuffixOpt.eq_2
  have := @IEEEFloat.Grammar.SuffixOpt.eq_3
  have := @IEEEFloat.Grammar.SuffixOpt.eq_4
  have := @IEEEFloat.Grammar.SuffixOpt.eq_def
  have := @IEEEFloat.Grammar.numeral.eq_1
  have := @IEEEFloat.Grammar.DigitSeq.eq_1
  have := @IEEEFloat.Grammar.DigitSeqOpt.eq_1
  have := @IEEEFloat.Grammar.ExpPart.eq_1
  have := @IEEEFloat.Grammar.ExpPartOpt.eq_1
  have := @IEEEFloat.Grammar.FracConst.eq_1
  have := @IEEEFloat.Grammar.Kind.casesOn.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.ctorElim.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.ctorElimType.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.ctorIdx.eq_1
  have := @IEEEFloat.Grammar.Kind.decimal.elim.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.hex.elim.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.noConfusion.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Grammar.Kind.ofNat.eq_1
  have := @IEEEFloat.Grammar.Kind.recOn.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.casesOn.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.ctorElim.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.ctorElimType.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.ctorIdx.eq_1
  have := @IEEEFloat.Grammar.Suffix.float.elim.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.long.elim.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.noConfusion.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.none.elim.eq_1.{0}
  have := @IEEEFloat.Grammar.Suffix.ofNat.eq_1
  have := @IEEEFloat.Grammar.Suffix.recOn.eq_1.{0}
  have := @IEEEFloat.Grammar.digitValue.eq_1
  have := @IEEEFloat.Grammar.instDecidableEqKind.eq_1
  have := @IEEEFloat.Grammar.instDecidableEqSuffix.eq_1
  have := @IEEEFloat.Grammar.instInhabitedKind.eq_1
  have := @IEEEFloat.Grammar.instInhabitedKind.default.eq_1
  have := @IEEEFloat.Grammar.instInhabitedSuffix.eq_1
  have := @IEEEFloat.Grammar.instInhabitedSuffix.default.eq_1
  have := @IEEEFloat.Grammar.instReprKind.eq_1
  have := @IEEEFloat.Grammar.instReprSuffix.eq_1
  have := @IEEEFloat.Grammar.isDecDigit.eq_1
  have := @IEEEFloat.Grammar.isDigit.eq_1
  have := @IEEEFloat.Grammar.isHexDigit.eq_1
  trivial
namespace X86Float.Grammar
export IEEEFloat.Grammar (DigitSeq DigitSeqOpt ExpPart ExpPartOpt FloatingConstant FracConst Kind SignOpt)
export IEEEFloat.Grammar (Suffix SuffixOpt digitValue foldl_numeral instDecidableEqKind instDecidableEqSuffix instInhabitedKind instInhabitedSuffix)
export IEEEFloat.Grammar (instReprKind instReprSuffix isDecDigit isDigit isHexDigit numeral numeral_append SignOpt.eq_1)
export IEEEFloat.Grammar (SuffixOpt.eq_1 SuffixOpt.eq_2 SuffixOpt.eq_3 SuffixOpt.eq_4 SuffixOpt.eq_def numeral.eq_1 DigitSeq.eq_1 DigitSeqOpt.eq_1)
export IEEEFloat.Grammar (ExpPart.eq_1 ExpPartOpt.eq_1 FracConst.eq_1 digitValue.eq_1 instDecidableEqKind.eq_1 instDecidableEqSuffix.eq_1 instInhabitedKind.eq_1 instInhabitedSuffix.eq_1)
export IEEEFloat.Grammar (instReprKind.eq_1 instReprSuffix.eq_1 isDecDigit.eq_1 isDigit.eq_1 isHexDigit.eq_1)
end X86Float.Grammar
namespace X86Float.Grammar.FloatingConstant
export IEEEFloat.Grammar.FloatingConstant (casesOn decFrac decInt hexFrac hexInt rec recOn)
end X86Float.Grammar.FloatingConstant
namespace X86Float.Grammar.Kind
export IEEEFloat.Grammar.Kind (casesOn ctorElim ctorElimType ctorIdx decimal hex noConfusion noConfusionType)
export IEEEFloat.Grammar.Kind (ofNat ofNat_ctorIdx rec recOn casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1)
export IEEEFloat.Grammar.Kind (noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.Grammar.Kind
namespace X86Float.Grammar.Kind.decimal
export IEEEFloat.Grammar.Kind.decimal (elim sizeOf_spec elim.eq_1)
end X86Float.Grammar.Kind.decimal
namespace X86Float.Grammar.Kind.hex
export IEEEFloat.Grammar.Kind.hex (elim sizeOf_spec elim.eq_1)
end X86Float.Grammar.Kind.hex
namespace X86Float.Grammar.Suffix
export IEEEFloat.Grammar.Suffix (casesOn ctorElim ctorElimType ctorIdx float long noConfusion noConfusionType)
export IEEEFloat.Grammar.Suffix (none ofNat ofNat_ctorIdx rec recOn casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1)
export IEEEFloat.Grammar.Suffix (ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.Grammar.Suffix
namespace X86Float.Grammar.Suffix.float
export IEEEFloat.Grammar.Suffix.float (elim sizeOf_spec elim.eq_1)
end X86Float.Grammar.Suffix.float
namespace X86Float.Grammar.Suffix.long
export IEEEFloat.Grammar.Suffix.long (elim sizeOf_spec elim.eq_1)
end X86Float.Grammar.Suffix.long
namespace X86Float.Grammar.Suffix.none
export IEEEFloat.Grammar.Suffix.none (elim sizeOf_spec elim.eq_1)
end X86Float.Grammar.Suffix.none
namespace X86Float.Grammar.instInhabitedKind
export IEEEFloat.Grammar.instInhabitedKind (default default.eq_1)
end X86Float.Grammar.instInhabitedKind
namespace X86Float.Grammar.instInhabitedSuffix
export IEEEFloat.Grammar.instInhabitedSuffix (default default.eq_1)
end X86Float.Grammar.instInhabitedSuffix
namespace X86Float.Grammar.instReprKind
export IEEEFloat.Grammar.instReprKind (repr)
end X86Float.Grammar.instReprKind
namespace X86Float.Grammar.instReprSuffix
export IEEEFloat.Grammar.instReprSuffix (repr)
end X86Float.Grammar.instReprSuffix
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.DigitSeq.eq_def : type_of% (by have h : ∀ (b : Nat) (ds : List.{0} Char), @Eq.{1} Prop (IEEEFloat.Grammar.DigitSeq b ds) (IEEEFloat.Grammar.DigitSeq b ds) := (by intros; rfl); (conv at h => ext b ds; rhs; delta IEEEFloat.Grammar.DigitSeq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.DigitSeqOpt.eq_def : type_of% (by have h : ∀ (b : Nat) (ds : List.{0} Char), @Eq.{1} Prop (IEEEFloat.Grammar.DigitSeqOpt b ds) (IEEEFloat.Grammar.DigitSeqOpt b ds) := (by intros; rfl); (conv at h => ext b ds; rhs; delta IEEEFloat.Grammar.DigitSeqOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.ExpPart.eq_def : type_of% (by have h : ∀ (letters s : List.{0} Char) (x : Int),   @Eq.{1} Prop (IEEEFloat.Grammar.ExpPart letters s x) (IEEEFloat.Grammar.ExpPart letters s x) := (by intros; rfl); (conv at h => ext letters s x; rhs; delta IEEEFloat.Grammar.ExpPart); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.ExpPartOpt.eq_def : type_of% (by have h : ∀ (letters s : List.{0} Char) (x : Int),   @Eq.{1} Prop (IEEEFloat.Grammar.ExpPartOpt letters s x) (IEEEFloat.Grammar.ExpPartOpt letters s x) := (by intros; rfl); (conv at h => ext letters s x; rhs; delta IEEEFloat.Grammar.ExpPartOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.FracConst.eq_def : type_of% (by have h : ∀ (b : Nat) (s ip fp : List.{0} Char),   @Eq.{1} Prop (IEEEFloat.Grammar.FracConst b s ip fp) (IEEEFloat.Grammar.FracConst b s ip fp) := (by intros; rfl); (conv at h => ext b s ip fp; rhs; delta IEEEFloat.Grammar.FracConst); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (t : IEEEFloat.Grammar.Kind)   (decimal : motive IEEEFloat.Grammar.Kind.decimal) (hex : motive IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Kind.casesOn.{u_1} motive t decimal hex)     (@IEEEFloat.Grammar.Kind.casesOn.{u_1} motive t decimal hex) := (by intros; rfl); (conv at h => ext motive t decimal hex; rhs; delta IEEEFloat.Grammar.Kind.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.Grammar.Kind)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.Grammar.Kind.ctorIdx t))   (k : @IEEEFloat.Grammar.Kind.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Kind.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.Grammar.Kind.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.Grammar.Kind.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Grammar.Kind.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.Grammar.Kind.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.Grammar.Kind.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.Kind.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Grammar.Kind), @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx x) (IEEEFloat.Grammar.Kind.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Grammar.Kind.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.decimal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (t : IEEEFloat.Grammar.Kind)   (h : @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx t) (nat_lit 0)) (decimal : motive IEEEFloat.Grammar.Kind.decimal),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Kind.decimal.elim.{u_1} motive t h decimal)     (@IEEEFloat.Grammar.Kind.decimal.elim.{u_1} motive t h decimal) := (by intros; rfl); (conv at h => ext motive t h decimal; rhs; delta IEEEFloat.Grammar.Kind.decimal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.hex.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (t : IEEEFloat.Grammar.Kind)   (h : @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx t) (nat_lit 1)) (hex : motive IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Kind.hex.elim.{u_1} motive t h hex)     (@IEEEFloat.Grammar.Kind.hex.elim.{u_1} motive t h hex) := (by intros; rfl); (conv at h => ext motive t h hex; rhs; delta IEEEFloat.Grammar.Kind.hex.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.Grammar.Kind} (h : @Eq.{1} IEEEFloat.Grammar.Kind x y),   @Eq.{u_1} (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} P x y) (@IEEEFloat.Grammar.Kind.noConfusion.{u_1} P x y h)     (@IEEEFloat.Grammar.Kind.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.Grammar.Kind.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.Grammar.Kind),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} P x y)     (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.Grammar.Kind.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.Kind.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.Grammar.Kind (IEEEFloat.Grammar.Kind.ofNat n) (IEEEFloat.Grammar.Kind.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.Grammar.Kind.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Kind.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Kind → Sort u_1} (t : IEEEFloat.Grammar.Kind)   (decimal : motive IEEEFloat.Grammar.Kind.decimal) (hex : motive IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Kind.recOn.{u_1} motive t decimal hex)     (@IEEEFloat.Grammar.Kind.recOn.{u_1} motive t decimal hex) := (by intros; rfl); (conv at h => ext motive t decimal hex; rhs; delta IEEEFloat.Grammar.Kind.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.SignOpt.eq_def : type_of% (by have h : ∀ (s : List.{0} Char) (neg : Bool), @Eq.{1} Prop (IEEEFloat.Grammar.SignOpt s neg) (IEEEFloat.Grammar.SignOpt s neg) := (by intros; rfl); (conv at h => ext s neg; rhs; delta IEEEFloat.Grammar.SignOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (t : IEEEFloat.Grammar.Suffix)   (none : motive IEEEFloat.Grammar.Suffix.none) (float : motive IEEEFloat.Grammar.Suffix.float)   (long : motive IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.casesOn.{u_1} motive t none float long)     (@IEEEFloat.Grammar.Suffix.casesOn.{u_1} motive t none float long) := (by intros; rfl); (conv at h => ext motive t none float long; rhs; delta IEEEFloat.Grammar.Suffix.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (ctorIdx : Nat) (t : IEEEFloat.Grammar.Suffix)   (h : @Eq.{1} Nat ctorIdx (IEEEFloat.Grammar.Suffix.ctorIdx t))   (k : @IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} motive ctorIdx),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.ctorElim.{u_1} motive ctorIdx t h k)     (@IEEEFloat.Grammar.Suffix.ctorElim.{u_1} motive ctorIdx t h k) := (by intros; rfl); (conv at h => ext motive ctorIdx t h k; rhs; delta IEEEFloat.Grammar.Suffix.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (ctorIdx : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} motive ctorIdx)     (@IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} motive ctorIdx) := (by intros; rfl); (conv at h => ext motive ctorIdx; rhs; delta IEEEFloat.Grammar.Suffix.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.Suffix.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Grammar.Suffix), @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx x) (IEEEFloat.Grammar.Suffix.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Grammar.Suffix.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.float.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (t : IEEEFloat.Grammar.Suffix)   (h : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx t) (nat_lit 1)) (float : motive IEEEFloat.Grammar.Suffix.float),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.float.elim.{u_1} motive t h float)     (@IEEEFloat.Grammar.Suffix.float.elim.{u_1} motive t h float) := (by intros; rfl); (conv at h => ext motive t h float; rhs; delta IEEEFloat.Grammar.Suffix.float.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.long.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (t : IEEEFloat.Grammar.Suffix)   (h : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx t) (nat_lit 2)) (long : motive IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.long.elim.{u_1} motive t h long)     (@IEEEFloat.Grammar.Suffix.long.elim.{u_1} motive t h long) := (by intros; rfl); (conv at h => ext motive t h long; rhs; delta IEEEFloat.Grammar.Suffix.long.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {x y : IEEEFloat.Grammar.Suffix} (h : @Eq.{1} IEEEFloat.Grammar.Suffix x y),   @Eq.{u_1} (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} P x y) (@IEEEFloat.Grammar.Suffix.noConfusion.{u_1} P x y h)     (@IEEEFloat.Grammar.Suffix.noConfusion.{u_1} P x y h) := (by intros; rfl); (conv at h => ext P x y h; rhs; delta IEEEFloat.Grammar.Suffix.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (x y : IEEEFloat.Grammar.Suffix),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} P x y)     (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} P x y) := (by intros; rfl); (conv at h => ext P x y; rhs; delta IEEEFloat.Grammar.Suffix.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.none.elim.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (t : IEEEFloat.Grammar.Suffix)   (h : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx t) (nat_lit 0)) (none : motive IEEEFloat.Grammar.Suffix.none),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.none.elim.{u_1} motive t h none)     (@IEEEFloat.Grammar.Suffix.none.elim.{u_1} motive t h none) := (by intros; rfl); (conv at h => ext motive t h none; rhs; delta IEEEFloat.Grammar.Suffix.none.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.Suffix.ofNat.eq_def : type_of% (by have h : ∀ (n : Nat), @Eq.{1} IEEEFloat.Grammar.Suffix (IEEEFloat.Grammar.Suffix.ofNat n) (IEEEFloat.Grammar.Suffix.ofNat n) := (by intros; rfl); (conv at h => ext n; rhs; delta IEEEFloat.Grammar.Suffix.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.Suffix.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Grammar.Suffix → Sort u_1} (t : IEEEFloat.Grammar.Suffix)   (none : motive IEEEFloat.Grammar.Suffix.none) (float : motive IEEEFloat.Grammar.Suffix.float)   (long : motive IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (motive t) (@IEEEFloat.Grammar.Suffix.recOn.{u_1} motive t none float long)     (@IEEEFloat.Grammar.Suffix.recOn.{u_1} motive t none float long) := (by intros; rfl); (conv at h => ext motive t none float long; rhs; delta IEEEFloat.Grammar.Suffix.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.digitValue.eq_def : type_of% (by have h : ∀ (c : Char), @Eq.{1} Nat (IEEEFloat.Grammar.digitValue c) (IEEEFloat.Grammar.digitValue c) := (by intros; rfl); (conv at h => ext c; rhs; delta IEEEFloat.Grammar.digitValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instDecidableEqKind.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Grammar.Kind),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Grammar.Kind b_0 b_1)) (IEEEFloat.Grammar.instDecidableEqKind b_0 b_1)     (IEEEFloat.Grammar.instDecidableEqKind b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.instDecidableEqKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instDecidableEqSuffix.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Grammar.Suffix),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Grammar.Suffix b_0 b_1)) (IEEEFloat.Grammar.instDecidableEqSuffix b_0 b_1)     (IEEEFloat.Grammar.instDecidableEqSuffix b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.instDecidableEqSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instInhabitedKind.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Grammar.Kind) IEEEFloat.Grammar.instInhabitedKind IEEEFloat.Grammar.instInhabitedKind := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.instInhabitedKind.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Grammar.Kind IEEEFloat.Grammar.instInhabitedKind.default IEEEFloat.Grammar.instInhabitedKind.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedKind.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instInhabitedSuffix.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Grammar.Suffix) IEEEFloat.Grammar.instInhabitedSuffix   IEEEFloat.Grammar.instInhabitedSuffix := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.instInhabitedSuffix.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Grammar.Suffix IEEEFloat.Grammar.instInhabitedSuffix.default   IEEEFloat.Grammar.instInhabitedSuffix.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedSuffix.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instReprKind.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Grammar.Kind) IEEEFloat.Grammar.instReprKind IEEEFloat.Grammar.instReprKind := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instReprKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Grammar.instReprSuffix.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Grammar.Suffix) IEEEFloat.Grammar.instReprSuffix IEEEFloat.Grammar.instReprSuffix := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instReprSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.isDecDigit.eq_def : type_of% (by have h : ∀ (c : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isDecDigit c) (IEEEFloat.Grammar.isDecDigit c) := (by intros; rfl); (conv at h => ext c; rhs; delta IEEEFloat.Grammar.isDecDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.isDigit.eq_def : type_of% (by have h : ∀ (b : Nat) (c : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isDigit b c) (IEEEFloat.Grammar.isDigit b c) := (by intros; rfl); (conv at h => ext b c; rhs; delta IEEEFloat.Grammar.isDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.isHexDigit.eq_def : type_of% (by have h : ∀ (c : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isHexDigit c) (IEEEFloat.Grammar.isHexDigit c) := (by intros; rfl); (conv at h => ext c; rhs; delta IEEEFloat.Grammar.isHexDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Grammar.numeral.eq_def : type_of% (by have h : ∀ (b : Nat) (ds : List.{0} Char), @Eq.{1} Nat (IEEEFloat.Grammar.numeral b ds) (IEEEFloat.Grammar.numeral b ds) := (by intros; rfl); (conv at h => ext b ds; rhs; delta IEEEFloat.Grammar.numeral); exact @h) := by intros; rfl
-- END GENERATED ALIASES

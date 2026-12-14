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
set_option backward.proofsInPublic true in theorem X86Float.Grammar.DigitSeq.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : List.{0} Char),   @Eq.{1} Prop (IEEEFloat.Grammar.DigitSeq b_0 b_1) (IEEEFloat.Grammar.DigitSeq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.DigitSeq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.DigitSeqOpt.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : List.{0} Char),   @Eq.{1} Prop (IEEEFloat.Grammar.DigitSeqOpt b_0 b_1) (IEEEFloat.Grammar.DigitSeqOpt b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.DigitSeqOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.ExpPart.eq_def : type_of% (by have h : ∀ (b_0 b_1 : List.{0} Char) (b_2 : Int),   @Eq.{1} Prop (IEEEFloat.Grammar.ExpPart b_0 b_1 b_2) (IEEEFloat.Grammar.ExpPart b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Grammar.ExpPart); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.ExpPartOpt.eq_def : type_of% (by have h : ∀ (b_0 b_1 : List.{0} Char) (b_2 : Int),   @Eq.{1} Prop (IEEEFloat.Grammar.ExpPartOpt b_0 b_1 b_2) (IEEEFloat.Grammar.ExpPartOpt b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Grammar.ExpPartOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.FracConst.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 b_2 b_3 : List.{0} Char),   @Eq.{1} Prop (IEEEFloat.Grammar.FracConst b_0 b_1 b_2 b_3) (IEEEFloat.Grammar.FracConst b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.FracConst); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : IEEEFloat.Grammar.Kind) (b_2 : b_0 IEEEFloat.Grammar.Kind.decimal)   (b_3 : b_0 IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Kind.casesOn.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Kind.casesOn.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Kind.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.Grammar.Kind)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.Grammar.Kind.ctorIdx b_2))   (b_4 : @IEEEFloat.Grammar.Kind.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.Grammar.Kind.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Grammar.Kind.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Grammar.Kind.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Grammar.Kind.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.Grammar.Kind.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.Kind.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Grammar.Kind), @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx b_0) (IEEEFloat.Grammar.Kind.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.Kind.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.decimal.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : IEEEFloat.Grammar.Kind)   (b_2 : @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx b_1) (nat_lit 0)) (b_3 : b_0 IEEEFloat.Grammar.Kind.decimal),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Kind.decimal.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Kind.decimal.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Kind.decimal.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.hex.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : IEEEFloat.Grammar.Kind)   (b_2 : @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Kind.hex.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Kind.hex.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Kind.hex.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Grammar.Kind} (b_3 : @Eq.{1} IEEEFloat.Grammar.Kind b_1 b_2),   @Eq.{u_1} (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Grammar.Kind.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Kind.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Kind.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Grammar.Kind),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Grammar.Kind.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Grammar.Kind.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.ofNat.eq_def : type_of% (by have h : ∀ (b_0 : Nat), @Eq.{1} IEEEFloat.Grammar.Kind (IEEEFloat.Grammar.Kind.ofNat b_0) (IEEEFloat.Grammar.Kind.ofNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.Kind.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Kind.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u_1} (b_1 : IEEEFloat.Grammar.Kind) (b_2 : b_0 IEEEFloat.Grammar.Kind.decimal)   (b_3 : b_0 IEEEFloat.Grammar.Kind.hex),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Kind.recOn.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Kind.recOn.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Kind.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.SignOpt.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char) (b_1 : Bool),   @Eq.{1} Prop (IEEEFloat.Grammar.SignOpt b_0 b_1) (IEEEFloat.Grammar.SignOpt b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.SignOpt); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : IEEEFloat.Grammar.Suffix) (b_2 : b_0 IEEEFloat.Grammar.Suffix.none)   (b_3 : b_0 IEEEFloat.Grammar.Suffix.float) (b_4 : b_0 IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Suffix.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Grammar.Suffix.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Grammar.Suffix.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.Grammar.Suffix)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.Grammar.Suffix.ctorIdx b_2))   (b_4 : @IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.Grammar.Suffix.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Grammar.Suffix.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Grammar.Suffix.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.Grammar.Suffix.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.Suffix.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Grammar.Suffix),   @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx b_0) (IEEEFloat.Grammar.Suffix.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.Suffix.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.float.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : IEEEFloat.Grammar.Suffix)   (b_2 : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.Grammar.Suffix.float),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Suffix.float.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Suffix.float.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Suffix.float.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.long.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : IEEEFloat.Grammar.Suffix)   (b_2 : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx b_1) (nat_lit 2)) (b_3 : b_0 IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Suffix.long.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Suffix.long.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Suffix.long.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Grammar.Suffix} (b_3 : @Eq.{1} IEEEFloat.Grammar.Suffix b_1 b_2),   @Eq.{u_1} (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Grammar.Suffix.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Suffix.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Suffix.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Grammar.Suffix),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Grammar.Suffix.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Grammar.Suffix.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.none.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : IEEEFloat.Grammar.Suffix)   (b_2 : @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx b_1) (nat_lit 0)) (b_3 : b_0 IEEEFloat.Grammar.Suffix.none),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Suffix.none.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Grammar.Suffix.none.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Grammar.Suffix.none.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.ofNat.eq_def : type_of% (by have h : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.Grammar.Suffix (IEEEFloat.Grammar.Suffix.ofNat b_0) (IEEEFloat.Grammar.Suffix.ofNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.Suffix.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.Suffix.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u_1} (b_1 : IEEEFloat.Grammar.Suffix) (b_2 : b_0 IEEEFloat.Grammar.Suffix.none)   (b_3 : b_0 IEEEFloat.Grammar.Suffix.float) (b_4 : b_0 IEEEFloat.Grammar.Suffix.long),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Grammar.Suffix.recOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.Grammar.Suffix.recOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Grammar.Suffix.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.digitValue.eq_def : type_of% (by have h : ∀ (b_0 : Char), @Eq.{1} Nat (IEEEFloat.Grammar.digitValue b_0) (IEEEFloat.Grammar.digitValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.digitValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instDecidableEqKind.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Grammar.Kind),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Grammar.Kind b_0 b_1)) (IEEEFloat.Grammar.instDecidableEqKind b_0 b_1)     (IEEEFloat.Grammar.instDecidableEqKind b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.instDecidableEqKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instDecidableEqSuffix.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Grammar.Suffix),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Grammar.Suffix b_0 b_1)) (IEEEFloat.Grammar.instDecidableEqSuffix b_0 b_1)     (IEEEFloat.Grammar.instDecidableEqSuffix b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.instDecidableEqSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instInhabitedKind.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Grammar.Kind) IEEEFloat.Grammar.instInhabitedKind IEEEFloat.Grammar.instInhabitedKind := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instInhabitedKind.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Grammar.Kind IEEEFloat.Grammar.instInhabitedKind.default IEEEFloat.Grammar.instInhabitedKind.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedKind.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instInhabitedSuffix.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Grammar.Suffix) IEEEFloat.Grammar.instInhabitedSuffix   IEEEFloat.Grammar.instInhabitedSuffix := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instInhabitedSuffix.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Grammar.Suffix IEEEFloat.Grammar.instInhabitedSuffix.default   IEEEFloat.Grammar.instInhabitedSuffix.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instInhabitedSuffix.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instReprKind.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Grammar.Kind) IEEEFloat.Grammar.instReprKind IEEEFloat.Grammar.instReprKind := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instReprKind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.instReprSuffix.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Grammar.Suffix) IEEEFloat.Grammar.instReprSuffix IEEEFloat.Grammar.instReprSuffix := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Grammar.instReprSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.isDecDigit.eq_def : type_of% (by have h : ∀ (b_0 : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isDecDigit b_0) (IEEEFloat.Grammar.isDecDigit b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.isDecDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.isDigit.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isDigit b_0 b_1) (IEEEFloat.Grammar.isDigit b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.isDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.isHexDigit.eq_def : type_of% (by have h : ∀ (b_0 : Char), @Eq.{1} Bool (IEEEFloat.Grammar.isHexDigit b_0) (IEEEFloat.Grammar.isHexDigit b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Grammar.isHexDigit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Grammar.numeral.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : List.{0} Char), @Eq.{1} Nat (IEEEFloat.Grammar.numeral b_0 b_1) (IEEEFloat.Grammar.numeral b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Grammar.numeral); exact @h) := by intros; rfl
-- END GENERATED ALIASES

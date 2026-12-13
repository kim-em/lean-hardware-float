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
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Grammar.DigitSeq.eq_def : type_of% @IEEEFloat.Grammar.DigitSeq.eq_1 := @IEEEFloat.Grammar.DigitSeq.eq_1
theorem X86Float.Grammar.DigitSeqOpt.eq_def : type_of% @IEEEFloat.Grammar.DigitSeqOpt.eq_1 := @IEEEFloat.Grammar.DigitSeqOpt.eq_1
theorem X86Float.Grammar.ExpPart.eq_def : type_of% @IEEEFloat.Grammar.ExpPart.eq_1 := @IEEEFloat.Grammar.ExpPart.eq_1
theorem X86Float.Grammar.ExpPartOpt.eq_def : type_of% @IEEEFloat.Grammar.ExpPartOpt.eq_1 := @IEEEFloat.Grammar.ExpPartOpt.eq_1
theorem X86Float.Grammar.FracConst.eq_def : type_of% @IEEEFloat.Grammar.FracConst.eq_1 := @IEEEFloat.Grammar.FracConst.eq_1
theorem X86Float.Grammar.Kind.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.casesOn.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.casesOn.eq_1.{u_1}
theorem X86Float.Grammar.Kind.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.ctorElim.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.ctorElim.eq_1.{u_1}
theorem X86Float.Grammar.Kind.decimal.elim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.decimal.elim.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.decimal.elim.eq_1.{u_1}
theorem X86Float.Grammar.Kind.hex.elim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.hex.elim.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.hex.elim.eq_1.{u_1}
theorem X86Float.Grammar.Kind.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.noConfusion.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.noConfusion.eq_1.{u_1}
theorem X86Float.Grammar.Kind.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.noConfusionType.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.noConfusionType.eq_1.{u_1}
theorem X86Float.Grammar.Kind.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Kind.recOn.eq_1.{u_1} := @IEEEFloat.Grammar.Kind.recOn.eq_1.{u_1}
theorem X86Float.Grammar.SignOpt.eq_def : type_of% @IEEEFloat.Grammar.SignOpt.eq_1 := @IEEEFloat.Grammar.SignOpt.eq_1
theorem X86Float.Grammar.Suffix.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.casesOn.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.casesOn.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.ctorElim.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.ctorElim.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.float.elim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.float.elim.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.float.elim.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.long.elim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.long.elim.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.long.elim.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.noConfusion.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.noConfusion.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.noConfusionType.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.noConfusionType.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.none.elim.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.none.elim.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.none.elim.eq_1.{u_1}
theorem X86Float.Grammar.Suffix.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Grammar.Suffix.recOn.eq_1.{u_1} := @IEEEFloat.Grammar.Suffix.recOn.eq_1.{u_1}
theorem X86Float.Grammar.digitValue.eq_def : type_of% @IEEEFloat.Grammar.digitValue.eq_1 := @IEEEFloat.Grammar.digitValue.eq_1
theorem X86Float.Grammar.instDecidableEqKind.eq_def : type_of% @IEEEFloat.Grammar.instDecidableEqKind.eq_1 := @IEEEFloat.Grammar.instDecidableEqKind.eq_1
theorem X86Float.Grammar.instDecidableEqSuffix.eq_def : type_of% @IEEEFloat.Grammar.instDecidableEqSuffix.eq_1 := @IEEEFloat.Grammar.instDecidableEqSuffix.eq_1
theorem X86Float.Grammar.instInhabitedKind.eq_def : type_of% @IEEEFloat.Grammar.instInhabitedKind.eq_1 := @IEEEFloat.Grammar.instInhabitedKind.eq_1
theorem X86Float.Grammar.instInhabitedKind.default.eq_def : type_of% @IEEEFloat.Grammar.instInhabitedKind.default.eq_1 := @IEEEFloat.Grammar.instInhabitedKind.default.eq_1
theorem X86Float.Grammar.instInhabitedSuffix.eq_def : type_of% @IEEEFloat.Grammar.instInhabitedSuffix.eq_1 := @IEEEFloat.Grammar.instInhabitedSuffix.eq_1
theorem X86Float.Grammar.instInhabitedSuffix.default.eq_def : type_of% @IEEEFloat.Grammar.instInhabitedSuffix.default.eq_1 := @IEEEFloat.Grammar.instInhabitedSuffix.default.eq_1
theorem X86Float.Grammar.instReprKind.eq_def : type_of% @IEEEFloat.Grammar.instReprKind.eq_1 := @IEEEFloat.Grammar.instReprKind.eq_1
theorem X86Float.Grammar.instReprSuffix.eq_def : type_of% @IEEEFloat.Grammar.instReprSuffix.eq_1 := @IEEEFloat.Grammar.instReprSuffix.eq_1
theorem X86Float.Grammar.isDecDigit.eq_def : type_of% @IEEEFloat.Grammar.isDecDigit.eq_1 := @IEEEFloat.Grammar.isDecDigit.eq_1
theorem X86Float.Grammar.isDigit.eq_def : type_of% @IEEEFloat.Grammar.isDigit.eq_1 := @IEEEFloat.Grammar.isDigit.eq_1
theorem X86Float.Grammar.isHexDigit.eq_def : type_of% @IEEEFloat.Grammar.isHexDigit.eq_1 := @IEEEFloat.Grammar.isHexDigit.eq_1
theorem X86Float.Grammar.numeral.eq_def : type_of% @IEEEFloat.Grammar.numeral.eq_1 := @IEEEFloat.Grammar.numeral.eq_1
set_option linter.unusedVariables false in theorem X86Float.Grammar.Kind.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.Grammar.Kind → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.Grammar.Kind.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0))       (PULift.{u, u} (b_0 IEEEFloat.Grammar.Kind.decimal)) (PULift.{u, u} (b_0 IEEEFloat.Grammar.Kind.hex))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Kind.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Grammar.Kind),   @Eq.{1} Nat (IEEEFloat.Grammar.Kind.ctorIdx b_0)     (@IEEEFloat.Grammar.Kind.casesOn.{1} (fun (b_1 : IEEEFloat.Grammar.Kind) => Nat) b_0 (nat_lit 0) (nat_lit 1)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Kind.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.Grammar.Kind (IEEEFloat.Grammar.Kind.ofNat b_0)     (@cond.{1} IEEEFloat.Grammar.Kind (Nat.ble b_0 (nat_lit 0)) IEEEFloat.Grammar.Kind.decimal       IEEEFloat.Grammar.Kind.hex) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Suffix.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.Grammar.Suffix → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.Grammar.Suffix.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0))       (PULift.{u, u} (b_0 IEEEFloat.Grammar.Suffix.none))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1))         (PULift.{u, u} (b_0 IEEEFloat.Grammar.Suffix.float)) (PULift.{u, u} (b_0 IEEEFloat.Grammar.Suffix.long)))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Suffix.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Grammar.Suffix),   @Eq.{1} Nat (IEEEFloat.Grammar.Suffix.ctorIdx b_0)     (@IEEEFloat.Grammar.Suffix.casesOn.{1} (fun (b_1 : IEEEFloat.Grammar.Suffix) => Nat) b_0 (nat_lit 0) (nat_lit 1)       (nat_lit 2)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Grammar.Suffix.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.Grammar.Suffix (IEEEFloat.Grammar.Suffix.ofNat b_0)     (@cond.{1} IEEEFloat.Grammar.Suffix (Nat.ble b_0 (nat_lit 0)) IEEEFloat.Grammar.Suffix.none       (@cond.{1} IEEEFloat.Grammar.Suffix (Nat.ble b_0 (nat_lit 1)) IEEEFloat.Grammar.Suffix.float         IEEEFloat.Grammar.Suffix.long)) := by intros; rfl
-- END GENERATED ALIASES

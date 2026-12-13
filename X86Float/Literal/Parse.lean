/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Parse
public import X86Float.Literal.Grammar

@[expose] public section

/-! The pre-split module `X86Float.Literal.Parse`: its architecture-neutral content is in `IEEEFloat.Literal.Parse`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.CType.toSuffix.eq_1
  have := @IEEEFloat.CType.toSuffix.eq_2
  have := @IEEEFloat.Parse.core.eq_1
  have := @IEEEFloat.Parse.decimal.eq_1
  have := @IEEEFloat.Parse.hex.eq_1
  have := @IEEEFloat.Parse.isHexPrefix.eq_1
  have := @IEEEFloat.Parse.isHexPrefix.eq_2
  have := @IEEEFloat.Parse.isHexPrefix.eq_def
  have := @IEEEFloat.Parse.numeralChunks.eq_def
  have := @IEEEFloat.Parse.numeralFast.eq_1
  have := @IEEEFloat.Parse.numeralFast.eq_def
  have := @IEEEFloat.Parse.scanDigits.eq_1
  have := @IEEEFloat.Parse.scanDigits.eq_2
  have := @IEEEFloat.Parse.scanDigits.eq_def
  have := @IEEEFloat.Parse.scanDigitsFast.eq_1
  have := @IEEEFloat.Parse.scanExp.eq_1
  have := @IEEEFloat.Parse.scanExp.eq_2
  have := @IEEEFloat.Parse.scanSign.eq_1
  have := @IEEEFloat.Parse.scanSign.eq_2
  have := @IEEEFloat.Parse.scanSuffix.eq_1
  have := @IEEEFloat.Parse.scanSuffix.eq_2
  have := @IEEEFloat.Parse.scanSuffix.eq_3
  have := @IEEEFloat.Parse.step.eq_1
  have := @IEEEFloat.CType.casesOn.eq_1.{0}
  have := @IEEEFloat.CType.ctorElim.eq_1.{0}
  have := @IEEEFloat.CType.ctorElimType.eq_1.{0}
  have := @IEEEFloat.CType.ctorIdx.eq_1
  have := @IEEEFloat.CType.double.elim.eq_1.{0}
  have := @IEEEFloat.CType.float.elim.eq_1.{0}
  have := @IEEEFloat.CType.noConfusion.eq_1.{0}
  have := @IEEEFloat.CType.noConfusionType.eq_1.{0}
  have := @IEEEFloat.CType.ofNat.eq_1
  have := @IEEEFloat.CType.recOn.eq_1.{0}
  have := @IEEEFloat.Literal.casesOn.eq_1.{0}
  have := @IEEEFloat.Literal.ctorIdx.eq_1
  have := @IEEEFloat.Literal.exp.eq_1
  have := @IEEEFloat.Literal.kind.eq_1
  have := @IEEEFloat.Literal.mant.eq_1
  have := @IEEEFloat.Literal.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Literal.recOn.eq_1.{0}
  have := @IEEEFloat.Literal.type.eq_1
  have := @IEEEFloat.Literal.value.eq_1
  have := @IEEEFloat.Parse.chars.eq_1
  have := @IEEEFloat.Parse.numeralChunks.eq_1
  have := @IEEEFloat.Parse.numeralChunks.eq_2
  have := @IEEEFloat.Parse.scanBody.eq_1
  have := @IEEEFloat.ParseError.casesOn.eq_1.{0}
  have := @IEEEFloat.ParseError.ctorElim.eq_1.{0}
  have := @IEEEFloat.ParseError.ctorElimType.eq_1.{0}
  have := @IEEEFloat.ParseError.ctorIdx.eq_1
  have := @IEEEFloat.ParseError.longDouble.elim.eq_1.{0}
  have := @IEEEFloat.ParseError.noConfusion.eq_1.{0}
  have := @IEEEFloat.ParseError.noConfusionType.eq_1.{0}
  have := @IEEEFloat.ParseError.recOn.eq_1.{0}
  have := @IEEEFloat.ParseError.«syntax».elim.eq_1.{0}
  have := @IEEEFloat.ParseError.«syntax».noConfusion.eq_1.{0}
  have := @IEEEFloat.ParseError.wrongType.elim.eq_1.{0}
  have := @IEEEFloat.ParseError.wrongType.noConfusion.eq_1.{0}
  have := @IEEEFloat.instDecidableEqCType.eq_1
  have := @IEEEFloat.instDecidableEqLiteral.eq_1
  have := @IEEEFloat.instDecidableEqLiteral.decEq.eq_1
  have := @IEEEFloat.instDecidableEqParseError.eq_1
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_1
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_2
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_3
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_4
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_5
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_6
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_7
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_8
  have := @IEEEFloat.instDecidableEqParseError.decEq.eq_9
  have := @IEEEFloat.instInhabitedCType.eq_1
  have := @IEEEFloat.instInhabitedCType.default.eq_1
  have := @IEEEFloat.instInhabitedLiteral.eq_1
  have := @IEEEFloat.instInhabitedLiteral.default.eq_1
  have := @IEEEFloat.instInhabitedParseError.eq_1
  have := @IEEEFloat.instInhabitedParseError.default.eq_1
  have := @IEEEFloat.instReprCType.eq_1
  have := @IEEEFloat.instReprLiteral.eq_1
  have := @IEEEFloat.instReprParseError.eq_1
  have := @IEEEFloat.parseCFloat.eq_1
  have := @IEEEFloat.parseSigned.eq_1
  trivial
namespace X86Float
export IEEEFloat (CType Literal ParseError instDecidableEqCType instDecidableEqLiteral instDecidableEqParseError instInhabitedCType instInhabitedLiteral)
export IEEEFloat (instInhabitedParseError instReprCType instReprLiteral instReprParseError parseCFloat parseSigned instDecidableEqCType.eq_1 instDecidableEqLiteral.eq_1)
export IEEEFloat (instDecidableEqParseError.eq_1 instInhabitedCType.eq_1 instInhabitedLiteral.eq_1 instInhabitedParseError.eq_1 instReprCType.eq_1 instReprLiteral.eq_1 instReprParseError.eq_1 parseCFloat.eq_1)
export IEEEFloat (parseSigned.eq_1)
end X86Float
namespace X86Float.CType
export IEEEFloat.CType (casesOn ctorElim ctorElimType ctorIdx double float noConfusion noConfusionType)
export IEEEFloat.CType (ofNat ofNat_ctorIdx rec recOn toSuffix toSuffix.eq_1 toSuffix.eq_2 casesOn.eq_1)
export IEEEFloat.CType (ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.CType
namespace X86Float.CType.double
export IEEEFloat.CType.double (elim sizeOf_spec elim.eq_1)
end X86Float.CType.double
namespace X86Float.CType.float
export IEEEFloat.CType.float (elim sizeOf_spec elim.eq_1)
end X86Float.CType.float
namespace X86Float.Literal
export IEEEFloat.Literal (casesOn ctorIdx exp kind mant mk noConfusion noConfusionType)
export IEEEFloat.Literal (rec recOn type value casesOn.eq_1 ctorIdx.eq_1 exp.eq_1 kind.eq_1)
export IEEEFloat.Literal (mant.eq_1 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1 type.eq_1 value.eq_1)
end X86Float.Literal
namespace X86Float.Literal.mk
export IEEEFloat.Literal.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Literal.mk
namespace X86Float.Parse
export IEEEFloat.Parse (chars core decimal hex isHexPrefix numeralChunks numeralChunks_eq numeralFast)
export IEEEFloat.Parse (numeralFast_eq scanBody scanDigits scanDigitsFast scanDigits_eq_fast scanDigits_eq_scanDigitsFast scanExp scanSign)
export IEEEFloat.Parse (scanSuffix step core.eq_1 decimal.eq_1 hex.eq_1 isHexPrefix.eq_1 isHexPrefix.eq_2 isHexPrefix.eq_def)
export IEEEFloat.Parse (numeralChunks.eq_def numeralFast.eq_1 numeralFast.eq_def scanDigits.eq_1 scanDigits.eq_2 scanDigits.eq_def scanDigitsFast.eq_1 scanExp.eq_1)
export IEEEFloat.Parse (scanExp.eq_2 scanSign.eq_1 scanSign.eq_2 scanSuffix.eq_1 scanSuffix.eq_2 scanSuffix.eq_3 step.eq_1 chars.eq_1)
export IEEEFloat.Parse (numeralChunks.eq_1 numeralChunks.eq_2 scanBody.eq_1)
end X86Float.Parse
namespace X86Float.Parse.numeralChunks
export IEEEFloat.Parse.numeralChunks (induct_unfolding)
end X86Float.Parse.numeralChunks
namespace X86Float.Parse.numeralFast
export IEEEFloat.Parse.numeralFast (induct)
end X86Float.Parse.numeralFast
namespace X86Float.ParseError
export IEEEFloat.ParseError (casesOn ctorElim ctorElimType ctorIdx longDouble noConfusion noConfusionType rec)
export IEEEFloat.ParseError (recOn «syntax» wrongType casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1)
export IEEEFloat.ParseError (noConfusionType.eq_1 recOn.eq_1)
end X86Float.ParseError
namespace X86Float.ParseError.longDouble
export IEEEFloat.ParseError.longDouble (elim sizeOf_spec elim.eq_1)
end X86Float.ParseError.longDouble
namespace X86Float.ParseError.«syntax»
export IEEEFloat.ParseError.«syntax» (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.ParseError.«syntax»
namespace X86Float.ParseError.wrongType
export IEEEFloat.ParseError.wrongType (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.ParseError.wrongType
namespace X86Float.instDecidableEqLiteral
export IEEEFloat.instDecidableEqLiteral (decEq decEq.eq_1)
end X86Float.instDecidableEqLiteral
namespace X86Float.instDecidableEqParseError
export IEEEFloat.instDecidableEqParseError (decEq decEq.eq_1 decEq.eq_2 decEq.eq_3 decEq.eq_4 decEq.eq_5 decEq.eq_6 decEq.eq_7)
export IEEEFloat.instDecidableEqParseError (decEq.eq_8 decEq.eq_9)
end X86Float.instDecidableEqParseError
namespace X86Float.instInhabitedCType
export IEEEFloat.instInhabitedCType (default default.eq_1)
end X86Float.instInhabitedCType
namespace X86Float.instInhabitedLiteral
export IEEEFloat.instInhabitedLiteral (default default.eq_1)
end X86Float.instInhabitedLiteral
namespace X86Float.instInhabitedParseError
export IEEEFloat.instInhabitedParseError (default default.eq_1)
end X86Float.instInhabitedParseError
namespace X86Float.instReprCType
export IEEEFloat.instReprCType (repr)
end X86Float.instReprCType
namespace X86Float.instReprLiteral
export IEEEFloat.instReprLiteral (repr)
end X86Float.instReprLiteral
namespace X86Float.instReprParseError
export IEEEFloat.instReprParseError (repr)
end X86Float.instReprParseError
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.CType.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.CType.casesOn.eq_1.{u_1} := @IEEEFloat.CType.casesOn.eq_1.{u_1}
theorem X86Float.CType.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.CType.ctorElim.eq_1.{u_1} := @IEEEFloat.CType.ctorElim.eq_1.{u_1}
theorem X86Float.CType.double.elim.eq_def.{u_1} : type_of% @IEEEFloat.CType.double.elim.eq_1.{u_1} := @IEEEFloat.CType.double.elim.eq_1.{u_1}
theorem X86Float.CType.float.elim.eq_def.{u_1} : type_of% @IEEEFloat.CType.float.elim.eq_1.{u_1} := @IEEEFloat.CType.float.elim.eq_1.{u_1}
theorem X86Float.CType.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.CType.noConfusion.eq_1.{u_1} := @IEEEFloat.CType.noConfusion.eq_1.{u_1}
theorem X86Float.CType.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.CType.noConfusionType.eq_1.{u_1} := @IEEEFloat.CType.noConfusionType.eq_1.{u_1}
theorem X86Float.CType.recOn.eq_def.{u_1} : type_of% @IEEEFloat.CType.recOn.eq_1.{u_1} := @IEEEFloat.CType.recOn.eq_1.{u_1}
theorem X86Float.Literal.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.casesOn.eq_1.{u_1} := @IEEEFloat.Literal.casesOn.eq_1.{u_1}
theorem X86Float.Literal.exp.eq_def : type_of% @IEEEFloat.Literal.exp.eq_1 := @IEEEFloat.Literal.exp.eq_1
theorem X86Float.Literal.kind.eq_def : type_of% @IEEEFloat.Literal.kind.eq_1 := @IEEEFloat.Literal.kind.eq_1
theorem X86Float.Literal.mant.eq_def : type_of% @IEEEFloat.Literal.mant.eq_1 := @IEEEFloat.Literal.mant.eq_1
theorem X86Float.Literal.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Literal.noConfusionType.eq_1.{u_1} := @IEEEFloat.Literal.noConfusionType.eq_1.{u_1}
theorem X86Float.Literal.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.recOn.eq_1.{u_1} := @IEEEFloat.Literal.recOn.eq_1.{u_1}
theorem X86Float.Literal.type.eq_def : type_of% @IEEEFloat.Literal.type.eq_1 := @IEEEFloat.Literal.type.eq_1
theorem X86Float.Literal.value.eq_def : type_of% @IEEEFloat.Literal.value.eq_1 := @IEEEFloat.Literal.value.eq_1
theorem X86Float.Parse.chars.eq_def : type_of% @IEEEFloat.Parse.chars.eq_1 := @IEEEFloat.Parse.chars.eq_1
theorem X86Float.Parse.core.eq_def : type_of% @IEEEFloat.Parse.core.eq_1 := @IEEEFloat.Parse.core.eq_1
theorem X86Float.Parse.decimal.eq_def : type_of% @IEEEFloat.Parse.decimal.eq_1 := @IEEEFloat.Parse.decimal.eq_1
theorem X86Float.Parse.hex.eq_def : type_of% @IEEEFloat.Parse.hex.eq_1 := @IEEEFloat.Parse.hex.eq_1
theorem X86Float.Parse.scanBody.eq_def : type_of% @IEEEFloat.Parse.scanBody.eq_1 := @IEEEFloat.Parse.scanBody.eq_1
theorem X86Float.Parse.scanDigitsFast.eq_def : type_of% @IEEEFloat.Parse.scanDigitsFast.eq_1 := @IEEEFloat.Parse.scanDigitsFast.eq_1
theorem X86Float.Parse.step.eq_def : type_of% @IEEEFloat.Parse.step.eq_1 := @IEEEFloat.Parse.step.eq_1
theorem X86Float.ParseError.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.casesOn.eq_1.{u_1} := @IEEEFloat.ParseError.casesOn.eq_1.{u_1}
theorem X86Float.ParseError.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.ctorElim.eq_1.{u_1} := @IEEEFloat.ParseError.ctorElim.eq_1.{u_1}
theorem X86Float.ParseError.longDouble.elim.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.longDouble.elim.eq_1.{u_1} := @IEEEFloat.ParseError.longDouble.elim.eq_1.{u_1}
theorem X86Float.ParseError.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.noConfusion.eq_1.{u_1} := @IEEEFloat.ParseError.noConfusion.eq_1.{u_1}
theorem X86Float.ParseError.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.noConfusionType.eq_1.{u_1} := @IEEEFloat.ParseError.noConfusionType.eq_1.{u_1}
theorem X86Float.ParseError.recOn.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.recOn.eq_1.{u_1} := @IEEEFloat.ParseError.recOn.eq_1.{u_1}
theorem X86Float.ParseError.«syntax».elim.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.«syntax».elim.eq_1.{u_1} := @IEEEFloat.ParseError.«syntax».elim.eq_1.{u_1}
theorem X86Float.ParseError.«syntax».noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.«syntax».noConfusion.eq_1.{u_1} := @IEEEFloat.ParseError.«syntax».noConfusion.eq_1.{u_1}
theorem X86Float.ParseError.wrongType.elim.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.wrongType.elim.eq_1.{u_1} := @IEEEFloat.ParseError.wrongType.elim.eq_1.{u_1}
theorem X86Float.ParseError.wrongType.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.ParseError.wrongType.noConfusion.eq_1.{u_1} := @IEEEFloat.ParseError.wrongType.noConfusion.eq_1.{u_1}
theorem X86Float.instDecidableEqCType.eq_def : type_of% @IEEEFloat.instDecidableEqCType.eq_1 := @IEEEFloat.instDecidableEqCType.eq_1
theorem X86Float.instDecidableEqLiteral.eq_def : type_of% @IEEEFloat.instDecidableEqLiteral.eq_1 := @IEEEFloat.instDecidableEqLiteral.eq_1
theorem X86Float.instDecidableEqParseError.eq_def : type_of% @IEEEFloat.instDecidableEqParseError.eq_1 := @IEEEFloat.instDecidableEqParseError.eq_1
theorem X86Float.instInhabitedCType.eq_def : type_of% @IEEEFloat.instInhabitedCType.eq_1 := @IEEEFloat.instInhabitedCType.eq_1
theorem X86Float.instInhabitedCType.default.eq_def : type_of% @IEEEFloat.instInhabitedCType.default.eq_1 := @IEEEFloat.instInhabitedCType.default.eq_1
theorem X86Float.instInhabitedLiteral.eq_def : type_of% @IEEEFloat.instInhabitedLiteral.eq_1 := @IEEEFloat.instInhabitedLiteral.eq_1
theorem X86Float.instInhabitedLiteral.default.eq_def : type_of% @IEEEFloat.instInhabitedLiteral.default.eq_1 := @IEEEFloat.instInhabitedLiteral.default.eq_1
theorem X86Float.instInhabitedParseError.eq_def : type_of% @IEEEFloat.instInhabitedParseError.eq_1 := @IEEEFloat.instInhabitedParseError.eq_1
theorem X86Float.instInhabitedParseError.default.eq_def : type_of% @IEEEFloat.instInhabitedParseError.default.eq_1 := @IEEEFloat.instInhabitedParseError.default.eq_1
theorem X86Float.instReprCType.eq_def : type_of% @IEEEFloat.instReprCType.eq_1 := @IEEEFloat.instReprCType.eq_1
theorem X86Float.instReprLiteral.eq_def : type_of% @IEEEFloat.instReprLiteral.eq_1 := @IEEEFloat.instReprLiteral.eq_1
theorem X86Float.instReprParseError.eq_def : type_of% @IEEEFloat.instReprParseError.eq_1 := @IEEEFloat.instReprParseError.eq_1
theorem X86Float.parseCFloat.eq_def : type_of% @IEEEFloat.parseCFloat.eq_1 := @IEEEFloat.parseCFloat.eq_1
theorem X86Float.parseSigned.eq_def : type_of% @IEEEFloat.parseSigned.eq_1 := @IEEEFloat.parseSigned.eq_1
set_option linter.unusedVariables false in theorem X86Float.CType.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.CType → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.CType.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0)) (PULift.{u, u} (b_0 IEEEFloat.CType.double))       (PULift.{u, u} (b_0 IEEEFloat.CType.float))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.CType.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.CType),   @Eq.{1} Nat (IEEEFloat.CType.ctorIdx b_0)     (@IEEEFloat.CType.casesOn.{1} (fun (b_1 : IEEEFloat.CType) => Nat) b_0 (nat_lit 0) (nat_lit 1)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.CType.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.CType (IEEEFloat.CType.ofNat b_0)     (@cond.{1} IEEEFloat.CType (Nat.ble b_0 (nat_lit 0)) IEEEFloat.CType.double IEEEFloat.CType.float) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.CType.toSuffix.eq_def : ∀ (b_0 : IEEEFloat.CType),   @Eq.{1} IEEEFloat.Grammar.Suffix (IEEEFloat.CType.toSuffix b_0)     (IEEEFloat.CType.toSuffix.match_1.{1} (fun (b_1 : IEEEFloat.CType) => IEEEFloat.Grammar.Suffix) b_0       (fun (b_1 : Unit) => IEEEFloat.Grammar.Suffix.none) fun (b_1 : Unit) => IEEEFloat.Grammar.Suffix.float) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} Nat (IEEEFloat.Literal.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Parse.scanExp.eq_def : ∀ (b_0 b_1 : List.{0} Char),   @Eq.{1} (Option.{0} (Prod.{0, 0} Int (List.{0} Char))) (IEEEFloat.Parse.scanExp b_0 b_1)     (IEEEFloat.Parse.scanSign.match_1.{1} (fun (b_2 : List.{0} Char) => Option.{0} (Prod.{0, 0} Int (List.{0} Char)))       b_1       (fun (b_2 : Char) (b_3 : List.{0} Char) =>         @ite.{1} (Option.{0} (Prod.{0, 0} Int (List.{0} Char)))           (@Membership.mem.{0, 0} Char (List.{0} Char) (@List.instMembership.{0} Char) b_0 b_2)           (@List.instDecidableMemOfLawfulBEq.{0} Char             (@Std.PreorderPackage.toBEq.{0} Char               (@Std.LinearPreorderPackage.toPreorderPackage.{0} Char                 (@Std.LinearOrderPackage.toLinearPreorderPackage.{0} Char Char.instLinearOrderPackage)))             IEEEFloat.Parse.scanExp._proof_1 b_2 b_0)           (IEEEFloat.Parse.scanExp.match_1.{1}             (fun (b_4 : Prod.{0, 0} Bool (List.{0} Char)) => Option.{0} (Prod.{0, 0} Int (List.{0} Char)))             (IEEEFloat.Parse.scanSign b_3) fun (b_4 : Bool) (b_5 : List.{0} Char) =>             IEEEFloat.Parse.scanBody.match_1.{1}               (fun (b_6 : Prod.{0, 0} Nat (Prod.{0, 0} Nat (List.{0} Char))) =>                 Option.{0} (Prod.{0, 0} Int (List.{0} Char)))               (IEEEFloat.Parse.scanDigits (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) b_5                 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))                 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))               fun (b_6 b_7 : Nat) (b_8 : List.{0} Char) =>               @ite.{1} (Option.{0} (Prod.{0, 0} Int (List.{0} Char)))                 (@Eq.{1} Nat b_7 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))                 (instDecidableEqNat b_7 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))                 (@Option.none.{0} (Prod.{0, 0} Int (List.{0} Char)))                 (@Option.some.{0} (Prod.{0, 0} Int (List.{0} Char))                   (@Prod.mk.{0, 0} Int (List.{0} Char)                     (@ite.{1} Int (@Eq.{1} Bool b_4 Bool.true) (instDecidableEqBool b_4 Bool.true)                       (@Neg.neg.{0} Int Int.instNegInt (@Nat.cast.{0} Int instNatCastInt b_6))                       (@Nat.cast.{0} Int instNatCastInt b_6))                     b_8)))           (@Option.none.{0} (Prod.{0, 0} Int (List.{0} Char))))       fun (b_2 : Unit) => @Option.none.{0} (Prod.{0, 0} Int (List.{0} Char))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Parse.scanSign.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Bool (List.{0} Char)) (IEEEFloat.Parse.scanSign b_0)     (IEEEFloat.Parse.scanSign.match_1.{1} (fun (b_1 : List.{0} Char) => Prod.{0, 0} Bool (List.{0} Char)) b_0       (fun (b_1 : Char) (b_2 : List.{0} Char) =>         @ite.{1} (Prod.{0, 0} Bool (List.{0} Char)) (@Eq.{1} Char b_1 '+') (instDecidableEqChar b_1 '+')           (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false b_2)           (@ite.{1} (Prod.{0, 0} Bool (List.{0} Char)) (@Eq.{1} Char b_1 '-') (instDecidableEqChar b_1 '-')             (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.true b_2)             (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.cons.{0} Char b_1 b_2))))       fun (b_1 : Unit) => @Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.nil.{0} Char)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Parse.scanSuffix.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.CType) (IEEEFloat.Parse.scanSuffix b_0)     (IEEEFloat.Parse.scanSuffix.match_1.{1}       (fun (b_1 : List.{0} Char) => Except.{0, 0} IEEEFloat.ParseError IEEEFloat.CType) b_0       (fun (b_1 : Unit) => @Except.ok.{0, 0} IEEEFloat.ParseError IEEEFloat.CType IEEEFloat.CType.double)       (fun (b_1 : Char) =>         @ite.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.CType) (Or (@Eq.{1} Char b_1 'f') (@Eq.{1} Char b_1 'F'))           (@instDecidableOr (@Eq.{1} Char b_1 'f') (@Eq.{1} Char b_1 'F') (instDecidableEqChar b_1 'f')             (instDecidableEqChar b_1 'F'))           (@Except.ok.{0, 0} IEEEFloat.ParseError IEEEFloat.CType IEEEFloat.CType.float)           (@ite.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.CType)             (Or (@Eq.{1} Char b_1 'l') (@Eq.{1} Char b_1 'L'))             (@instDecidableOr (@Eq.{1} Char b_1 'l') (@Eq.{1} Char b_1 'L') (instDecidableEqChar b_1 'l')               (instDecidableEqChar b_1 'L'))             (@Except.error.{0, 0} IEEEFloat.ParseError IEEEFloat.CType IEEEFloat.ParseError.longDouble)             (@Except.error.{0, 0} IEEEFloat.ParseError IEEEFloat.CType               (IEEEFloat.ParseError.syntax "unexpected characters after the constant"))))       fun (b_1 b_2 : Char) (b_3 : List.{0} Char) =>       @Except.error.{0, 0} IEEEFloat.ParseError IEEEFloat.CType         (IEEEFloat.ParseError.syntax "unexpected characters after the constant")) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.ParseError.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.ParseError → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.ParseError.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0))       (PULift.{u, u} ((b_2 : String) → b_0 (IEEEFloat.ParseError.syntax b_2)))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1))         (PULift.{u, u} (b_0 IEEEFloat.ParseError.longDouble))         (PULift.{u, u} ((b_2 b_3 : IEEEFloat.CType) → b_0 (IEEEFloat.ParseError.wrongType b_2 b_3))))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.ParseError.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.ParseError),   @Eq.{1} Nat (IEEEFloat.ParseError.ctorIdx b_0)     (@IEEEFloat.ParseError.casesOn.{1} (fun (b_1 : IEEEFloat.ParseError) => Nat) b_0 (fun (b_1 : String) => nat_lit 0)       (nat_lit 1) fun (b_1 b_2 : IEEEFloat.CType) => nat_lit 2) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqLiteral.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.Literal),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal b_0 b_1)) (IEEEFloat.instDecidableEqLiteral.decEq b_0 b_1)     (IEEEFloat.instDecidableEqLiteral.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.Literal) => Decidable (@Eq.{1} IEEEFloat.Literal b_2 b_3)) b_0 b_1       fun (b_2 : IEEEFloat.Grammar.Kind) (b_3 : Nat) (b_4 : Int) (b_5 : IEEEFloat.CType) (b_6 : IEEEFloat.Grammar.Kind)         (b_7 : Nat) (b_8 : Int) (b_9 : IEEEFloat.CType) =>       @dite.{1}         (Decidable           (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5) (IEEEFloat.Literal.mk b_6 b_7 b_8 b_9)))         (@Eq.{1} IEEEFloat.Grammar.Kind b_2 b_6) (IEEEFloat.Grammar.instDecidableEqKind b_2 b_6)         (fun (b_10 : @Eq.{1} IEEEFloat.Grammar.Kind b_2 b_6) =>           @Eq.ndrec.{1, 1} IEEEFloat.Grammar.Kind b_2             (fun (b_11 : IEEEFloat.Grammar.Kind) =>               Decidable                 (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.mk b_11 b_7 b_8 b_9)))             (@dite.{1}               (Decidable                 (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.mk b_2 b_7 b_8 b_9)))               (@Eq.{1} Nat b_3 b_7) (instDecidableEqNat b_3 b_7)               (fun (b_11 : @Eq.{1} Nat b_3 b_7) =>                 @Eq.ndrec.{1, 1} Nat b_3                   (fun (b_12 : Nat) =>                     Decidable                       (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.mk b_2 b_12 b_8 b_9)))                   (@dite.{1}                     (Decidable                       (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.mk b_2 b_3 b_8 b_9)))                     (@Eq.{1} Int b_4 b_8) (Int.instDecidableEq b_4 b_8)                     (fun (b_12 : @Eq.{1} Int b_4 b_8) =>                       @Eq.ndrec.{1, 1} Int b_4                         (fun (b_13 : Int) =>                           Decidable                             (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.mk b_2 b_3 b_13 b_9)))                         (@dite.{1}                           (Decidable                             (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.mk b_2 b_3 b_4 b_9)))                           (@Eq.{1} IEEEFloat.CType b_5 b_9) (IEEEFloat.instDecidableEqCType b_5 b_9)                           (fun (b_13 : @Eq.{1} IEEEFloat.CType b_5 b_9) =>                             @Eq.ndrec.{1, 1} IEEEFloat.CType b_5                               (fun (b_14 : IEEEFloat.CType) =>                                 Decidable                                   (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                                     (IEEEFloat.Literal.mk b_2 b_3 b_4 b_14)))                               (@Decidable.isTrue                                 (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                                   (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5))                                 (IEEEFloat.instDecidableEqLiteral.decEq._proof_1 b_2 b_3 b_4 b_5))                               b_9 b_13)                           fun (b_13 : Not (@Eq.{1} IEEEFloat.CType b_5 b_9)) =>                           @Decidable.isFalse                             (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.mk b_2 b_3 b_4 b_9))                             (IEEEFloat.instDecidableEqLiteral.decEq._proof_3 b_2 b_3 b_4 b_5 b_9 b_13))                         b_8 b_12)                     fun (b_12 : Not (@Eq.{1} Int b_4 b_8)) =>                     @Decidable.isFalse                       (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.mk b_2 b_3 b_8 b_9))                       (IEEEFloat.instDecidableEqLiteral.decEq._proof_4 b_2 b_3 b_4 b_5 b_8 b_9 b_12))                   b_7 b_11)               fun (b_11 : Not (@Eq.{1} Nat b_3 b_7)) =>               @Decidable.isFalse                 (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.mk b_2 b_7 b_8 b_9))                 (IEEEFloat.instDecidableEqLiteral.decEq._proof_5 b_2 b_3 b_4 b_5 b_7 b_8 b_9 b_11))             b_6 b_10)         fun (b_10 : Not (@Eq.{1} IEEEFloat.Grammar.Kind b_2 b_6)) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5) (IEEEFloat.Literal.mk b_6 b_7 b_8 b_9))           (IEEEFloat.instDecidableEqLiteral.decEq._proof_6 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqParseError.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.ParseError),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.ParseError b_0 b_1)) (IEEEFloat.instDecidableEqParseError.decEq b_0 b_1)     (IEEEFloat.instDecidableEqParseError.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.ParseError) => Decidable (@Eq.{1} IEEEFloat.ParseError b_2 b_3)) b_0 b_1       (fun (b_2 b_3 : String) =>         @dite.{1}           (Decidable (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) (IEEEFloat.ParseError.syntax b_3)))           (@Eq.{1} String b_2 b_3) (instDecidableEqString b_2 b_3)           (fun (b_4 : @Eq.{1} String b_2 b_3) =>             @Eq.ndrec.{1, 1} String b_2               (fun (b_5 : String) =>                 Decidable                   (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) (IEEEFloat.ParseError.syntax b_5)))               (@Decidable.isTrue                 (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) (IEEEFloat.ParseError.syntax b_2))                 (IEEEFloat.instDecidableEqParseError.decEq._proof_1 b_2))               b_3 b_4)           fun (b_4 : Not (@Eq.{1} String b_2 b_3)) =>           @Decidable.isFalse             (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) (IEEEFloat.ParseError.syntax b_3))             (IEEEFloat.instDecidableEqParseError.decEq._proof_3 b_2 b_3 b_4))       (fun (b_2 : String) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) IEEEFloat.ParseError.longDouble)           (IEEEFloat.instDecidableEqParseError.decEq._proof_4 b_2))       (fun (b_2 : String) (b_3 b_4 : IEEEFloat.CType) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_2) (IEEEFloat.ParseError.wrongType b_3 b_4))           (IEEEFloat.instDecidableEqParseError.decEq._proof_5 b_2 b_3 b_4))       (fun (b_2 : String) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError IEEEFloat.ParseError.longDouble (IEEEFloat.ParseError.syntax b_2))           (IEEEFloat.instDecidableEqParseError.decEq._proof_6 b_2))       (fun (b_2 : Unit) =>         @Decidable.isTrue (@Eq.{1} IEEEFloat.ParseError IEEEFloat.ParseError.longDouble IEEEFloat.ParseError.longDouble)           (@rfl.{1} IEEEFloat.ParseError IEEEFloat.ParseError.longDouble))       (fun (b_2 b_3 : IEEEFloat.CType) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError IEEEFloat.ParseError.longDouble (IEEEFloat.ParseError.wrongType b_2 b_3))           (IEEEFloat.instDecidableEqParseError.decEq._proof_7 b_2 b_3))       (fun (b_2 b_3 : IEEEFloat.CType) (b_4 : String) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3) (IEEEFloat.ParseError.syntax b_4))           (IEEEFloat.instDecidableEqParseError.decEq._proof_8 b_2 b_3 b_4))       (fun (b_2 b_3 : IEEEFloat.CType) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3) IEEEFloat.ParseError.longDouble)           (IEEEFloat.instDecidableEqParseError.decEq._proof_9 b_2 b_3))       fun (b_2 b_3 b_4 b_5 : IEEEFloat.CType) =>       @dite.{1}         (Decidable           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)             (IEEEFloat.ParseError.wrongType b_4 b_5)))         (@Eq.{1} IEEEFloat.CType b_2 b_4) (IEEEFloat.instDecidableEqCType b_2 b_4)         (fun (b_6 : @Eq.{1} IEEEFloat.CType b_2 b_4) =>           @Eq.ndrec.{1, 1} IEEEFloat.CType b_2             (fun (b_7 : IEEEFloat.CType) =>               Decidable                 (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)                   (IEEEFloat.ParseError.wrongType b_7 b_5)))             (@dite.{1}               (Decidable                 (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)                   (IEEEFloat.ParseError.wrongType b_2 b_5)))               (@Eq.{1} IEEEFloat.CType b_3 b_5) (IEEEFloat.instDecidableEqCType b_3 b_5)               (fun (b_7 : @Eq.{1} IEEEFloat.CType b_3 b_5) =>                 @Eq.ndrec.{1, 1} IEEEFloat.CType b_3                   (fun (b_8 : IEEEFloat.CType) =>                     Decidable                       (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)                         (IEEEFloat.ParseError.wrongType b_2 b_8)))                   (@Decidable.isTrue                     (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)                       (IEEEFloat.ParseError.wrongType b_2 b_3))                     (IEEEFloat.instDecidableEqParseError.decEq._proof_2 b_2 b_3))                   b_5 b_7)               fun (b_7 : Not (@Eq.{1} IEEEFloat.CType b_3 b_5)) =>               @Decidable.isFalse                 (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)                   (IEEEFloat.ParseError.wrongType b_2 b_5))                 (IEEEFloat.instDecidableEqParseError.decEq._proof_10 b_2 b_3 b_5 b_7))             b_4 b_6)         fun (b_6 : Not (@Eq.{1} IEEEFloat.CType b_2 b_4)) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_2 b_3)             (IEEEFloat.ParseError.wrongType b_4 b_5))           (IEEEFloat.instDecidableEqParseError.decEq._proof_11 b_2 b_3 b_4 b_5 b_6)) := by intros; rfl
-- END GENERATED ALIASES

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
  have := @IEEEFloat.Parse.numeralChunks.eq_def
  have := @IEEEFloat.Parse.numeralFast.eq_1
  have := @IEEEFloat.Parse.numeralFast.eq_def
  have := @IEEEFloat.Parse.scanDigits.eq_1
  have := @IEEEFloat.Parse.scanDigits.eq_2
  have := @IEEEFloat.Parse.scanDigits.eq_def
  have := @IEEEFloat.Parse.scanDigitsFast.eq_1
  have := @IEEEFloat.Parse.step.eq_1
  trivial
namespace X86Float
export IEEEFloat (CType Literal ParseError instDecidableEqCType instDecidableEqLiteral instDecidableEqParseError instInhabitedCType instInhabitedLiteral)
export IEEEFloat (instInhabitedParseError instReprCType instReprLiteral instReprParseError parseCFloat parseSigned)
end X86Float
namespace X86Float.CType
export IEEEFloat.CType (casesOn ctorElim ctorElimType ctorIdx double float noConfusion noConfusionType)
export IEEEFloat.CType (ofNat ofNat_ctorIdx rec recOn toSuffix)
end X86Float.CType
namespace X86Float.CType.double
export IEEEFloat.CType.double (elim sizeOf_spec)
end X86Float.CType.double
namespace X86Float.CType.float
export IEEEFloat.CType.float (elim sizeOf_spec)
end X86Float.CType.float
namespace X86Float.Literal
export IEEEFloat.Literal (casesOn ctorIdx exp kind mant mk noConfusion noConfusionType)
export IEEEFloat.Literal (rec recOn type value)
end X86Float.Literal
namespace X86Float.Literal.mk
export IEEEFloat.Literal.mk (inj injEq noConfusion sizeOf_spec)
end X86Float.Literal.mk
namespace X86Float.Parse
export IEEEFloat.Parse (chars core decimal hex isHexPrefix numeralChunks numeralChunks.eq_def numeralChunks_eq)
export IEEEFloat.Parse (numeralFast numeralFast.eq_1 numeralFast.eq_def numeralFast_eq scanBody scanDigits scanDigits.eq_1 scanDigits.eq_2)
export IEEEFloat.Parse (scanDigits.eq_def scanDigitsFast scanDigitsFast.eq_1 scanDigits_eq_fast scanDigits_eq_scanDigitsFast scanExp scanSign scanSuffix)
export IEEEFloat.Parse (step step.eq_1)
end X86Float.Parse
namespace X86Float.Parse.numeralChunks
export IEEEFloat.Parse.numeralChunks (induct_unfolding)
end X86Float.Parse.numeralChunks
namespace X86Float.Parse.numeralFast
export IEEEFloat.Parse.numeralFast (induct)
end X86Float.Parse.numeralFast
namespace X86Float.ParseError
export IEEEFloat.ParseError (casesOn ctorElim ctorElimType ctorIdx longDouble noConfusion noConfusionType rec)
export IEEEFloat.ParseError (recOn «syntax» wrongType)
end X86Float.ParseError
namespace X86Float.ParseError.longDouble
export IEEEFloat.ParseError.longDouble (elim sizeOf_spec)
end X86Float.ParseError.longDouble
namespace X86Float.ParseError.«syntax»
export IEEEFloat.ParseError.«syntax» (elim inj injEq noConfusion sizeOf_spec)
end X86Float.ParseError.«syntax»
namespace X86Float.ParseError.wrongType
export IEEEFloat.ParseError.wrongType (elim inj injEq noConfusion sizeOf_spec)
end X86Float.ParseError.wrongType
namespace X86Float.instDecidableEqLiteral
export IEEEFloat.instDecidableEqLiteral (decEq)
end X86Float.instDecidableEqLiteral
namespace X86Float.instDecidableEqParseError
export IEEEFloat.instDecidableEqParseError (decEq)
end X86Float.instDecidableEqParseError
namespace X86Float.instInhabitedCType
export IEEEFloat.instInhabitedCType (default)
end X86Float.instInhabitedCType
namespace X86Float.instInhabitedLiteral
export IEEEFloat.instInhabitedLiteral (default)
end X86Float.instInhabitedLiteral
namespace X86Float.instInhabitedParseError
export IEEEFloat.instInhabitedParseError (default)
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
-- END GENERATED ALIASES

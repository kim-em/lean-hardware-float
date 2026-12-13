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
  have := @IEEEFloat.Grammar.numeral.eq_1
  trivial
namespace X86Float.Grammar
export IEEEFloat.Grammar (DigitSeq DigitSeqOpt ExpPart ExpPartOpt FloatingConstant FracConst Kind SignOpt)
export IEEEFloat.Grammar (Suffix SuffixOpt digitValue foldl_numeral instDecidableEqKind instDecidableEqSuffix instInhabitedKind instInhabitedSuffix)
export IEEEFloat.Grammar (instReprKind instReprSuffix isDecDigit isDigit isHexDigit numeral numeral.eq_1 numeral_append)
end X86Float.Grammar
namespace X86Float.Grammar.FloatingConstant
export IEEEFloat.Grammar.FloatingConstant (casesOn decFrac decInt hexFrac hexInt rec recOn)
end X86Float.Grammar.FloatingConstant
namespace X86Float.Grammar.Kind
export IEEEFloat.Grammar.Kind (casesOn ctorElim ctorElimType ctorIdx decimal hex noConfusion noConfusionType)
export IEEEFloat.Grammar.Kind (ofNat ofNat_ctorIdx rec recOn)
end X86Float.Grammar.Kind
namespace X86Float.Grammar.Kind.decimal
export IEEEFloat.Grammar.Kind.decimal (elim sizeOf_spec)
end X86Float.Grammar.Kind.decimal
namespace X86Float.Grammar.Kind.hex
export IEEEFloat.Grammar.Kind.hex (elim sizeOf_spec)
end X86Float.Grammar.Kind.hex
namespace X86Float.Grammar.Suffix
export IEEEFloat.Grammar.Suffix (casesOn ctorElim ctorElimType ctorIdx float long noConfusion noConfusionType)
export IEEEFloat.Grammar.Suffix (none ofNat ofNat_ctorIdx rec recOn)
end X86Float.Grammar.Suffix
namespace X86Float.Grammar.Suffix.float
export IEEEFloat.Grammar.Suffix.float (elim sizeOf_spec)
end X86Float.Grammar.Suffix.float
namespace X86Float.Grammar.Suffix.long
export IEEEFloat.Grammar.Suffix.long (elim sizeOf_spec)
end X86Float.Grammar.Suffix.long
namespace X86Float.Grammar.Suffix.none
export IEEEFloat.Grammar.Suffix.none (elim sizeOf_spec)
end X86Float.Grammar.Suffix.none
namespace X86Float.Grammar.instInhabitedKind
export IEEEFloat.Grammar.instInhabitedKind (default)
end X86Float.Grammar.instInhabitedKind
namespace X86Float.Grammar.instInhabitedSuffix
export IEEEFloat.Grammar.instInhabitedSuffix (default)
end X86Float.Grammar.instInhabitedSuffix
namespace X86Float.Grammar.instReprKind
export IEEEFloat.Grammar.instReprKind (repr)
end X86Float.Grammar.instReprKind
namespace X86Float.Grammar.instReprSuffix
export IEEEFloat.Grammar.instReprSuffix (repr)
end X86Float.Grammar.instReprSuffix
-- END GENERATED ALIASES

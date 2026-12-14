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
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.CType.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : IEEEFloat.CType) (b_2 : b_0 IEEEFloat.CType.double)   (b_3 : b_0 IEEEFloat.CType.float),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.CType.casesOn.{u_1} b_0 b_1 b_2 b_3) (@IEEEFloat.CType.casesOn.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.CType.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.CType)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.CType.ctorIdx b_2)) (b_4 : @IEEEFloat.CType.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.CType.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.CType.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.CType.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.CType.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.CType.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.CType.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.CType), @Eq.{1} Nat (IEEEFloat.CType.ctorIdx b_0) (IEEEFloat.CType.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.CType.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.double.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : IEEEFloat.CType)   (b_2 : @Eq.{1} Nat (IEEEFloat.CType.ctorIdx b_1) (nat_lit 0)) (b_3 : b_0 IEEEFloat.CType.double),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.CType.double.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.CType.double.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.CType.double.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.float.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : IEEEFloat.CType)   (b_2 : @Eq.{1} Nat (IEEEFloat.CType.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.CType.float),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.CType.float.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.CType.float.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.CType.float.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.CType} (b_3 : @Eq.{1} IEEEFloat.CType b_1 b_2),   @Eq.{u_1} (IEEEFloat.CType.noConfusionType.{u_1} b_0 b_1 b_2) (@IEEEFloat.CType.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.CType.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.CType.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.CType),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.CType.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.CType.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.CType.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.ofNat.eq_def : type_of% (by have h : ∀ (b_0 : Nat), @Eq.{1} IEEEFloat.CType (IEEEFloat.CType.ofNat b_0) (IEEEFloat.CType.ofNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.CType.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.CType → Sort u_1} (b_1 : IEEEFloat.CType) (b_2 : b_0 IEEEFloat.CType.double)   (b_3 : b_0 IEEEFloat.CType.float),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.CType.recOn.{u_1} b_0 b_1 b_2 b_3) (@IEEEFloat.CType.recOn.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.CType.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.CType.toSuffix.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.CType),   @Eq.{1} IEEEFloat.Grammar.Suffix (IEEEFloat.CType.toSuffix b_0) (IEEEFloat.CType.toSuffix b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.CType.toSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Literal → Sort u_1} (b_1 : IEEEFloat.Literal)   (b_2 :     (b_2 : IEEEFloat.Grammar.Kind) →       (b_3 : Nat) → (b_4 : Int) → (b_5 : IEEEFloat.CType) → b_0 (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Literal.casesOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Literal.casesOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} Nat (IEEEFloat.Literal.ctorIdx b_0) (IEEEFloat.Literal.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.exp.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} Int (IEEEFloat.Literal.exp b_0) (IEEEFloat.Literal.exp b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.exp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.kind.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} IEEEFloat.Grammar.Kind (IEEEFloat.Literal.kind b_0) (IEEEFloat.Literal.kind b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.kind); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.mant.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} Nat (IEEEFloat.Literal.mant b_0) (IEEEFloat.Literal.mant b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.mant); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 : IEEEFloat.Grammar.Kind} {b_2 : Nat} {b_3 : Int} {b_4 : IEEEFloat.CType}   {b_5 : IEEEFloat.Grammar.Kind} {b_6 : Nat} {b_7 : Int} {b_8 : IEEEFloat.CType}   (b_9 : @Eq.{1} IEEEFloat.Literal (IEEEFloat.Literal.mk b_1 b_2 b_3 b_4) (IEEEFloat.Literal.mk b_5 b_6 b_7 b_8))   (b_10 :     @Eq.{1} IEEEFloat.Grammar.Kind b_1 b_5 →       @Eq.{1} Nat b_2 b_6 → @Eq.{1} Int b_3 b_7 → @Eq.{1} IEEEFloat.CType b_4 b_8 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.Literal.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10)     (@IEEEFloat.Literal.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10; rhs; delta IEEEFloat.Literal.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Literal} (b_3 : @Eq.{1} IEEEFloat.Literal b_1 b_2),   @Eq.{u_1} (IEEEFloat.Literal.noConfusionType.{u_1} b_0 b_1 b_2) (@IEEEFloat.Literal.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Literal.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Literal.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Literal),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Literal.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Literal.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Literal → Sort u_1} (b_1 : IEEEFloat.Literal)   (b_2 :     (b_2 : IEEEFloat.Grammar.Kind) →       (b_3 : Nat) → (b_4 : Int) → (b_5 : IEEEFloat.CType) → b_0 (IEEEFloat.Literal.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Literal.recOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Literal.recOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.type.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} IEEEFloat.CType (IEEEFloat.Literal.type b_0) (IEEEFloat.Literal.type b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.type); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.value.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal), @Eq.{1} Rat (IEEEFloat.Literal.value b_0) (IEEEFloat.Literal.value b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.value); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.chars.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.Literal) (IEEEFloat.Parse.chars b_0) (IEEEFloat.Parse.chars b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.chars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.core.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} Nat (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.core b_0) (IEEEFloat.Parse.core b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.core); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.decimal.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} Nat (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.decimal b_0) (IEEEFloat.Parse.decimal b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.decimal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.hex.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1}     (Except.{0, 0} String (Prod.{0, 0} IEEEFloat.Grammar.Kind (Prod.{0, 0} Nat (Prod.{0, 0} Int (List.{0} Char)))))     (IEEEFloat.Parse.hex b_0) (IEEEFloat.Parse.hex b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.hex); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.scanBody.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Nat (Prod.{0, 0} Nat (Prod.{0, 0} Nat (Prod.{0, 0} Bool (List.{0} Char)))))     (IEEEFloat.Parse.scanBody b_0 b_1) (IEEEFloat.Parse.scanBody b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Parse.scanBody); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.scanDigitsFast.eq_def : type_of% (by have h : ∀ (b_0 : Nat) (b_1 : List.{0} Char) (b_2 b_3 : Nat),   @Eq.{1} (Prod.{0, 0} Nat (Prod.{0, 0} Nat (List.{0} Char))) (IEEEFloat.Parse.scanDigitsFast b_0 b_1 b_2 b_3)     (IEEEFloat.Parse.scanDigitsFast b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Parse.scanDigitsFast); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.scanExp.eq_def : type_of% (by have h : ∀ (b_0 b_1 : List.{0} Char),   @Eq.{1} (Option.{0} (Prod.{0, 0} Int (List.{0} Char))) (IEEEFloat.Parse.scanExp b_0 b_1)     (IEEEFloat.Parse.scanExp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Parse.scanExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.scanSign.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Bool (List.{0} Char)) (IEEEFloat.Parse.scanSign b_0) (IEEEFloat.Parse.scanSign b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.scanSign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.scanSuffix.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.CType) (IEEEFloat.Parse.scanSuffix b_0)     (IEEEFloat.Parse.scanSuffix b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Parse.scanSuffix); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Parse.step.eq_def : type_of% (by have h : ∀ (b_0 b_1 : Nat) (b_2 : Char), @Eq.{1} Nat (IEEEFloat.Parse.step b_0 b_1 b_2) (IEEEFloat.Parse.step b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Parse.step); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : IEEEFloat.ParseError)   (b_2 : (b_2 : String) → b_0 (IEEEFloat.ParseError.syntax b_2)) (b_3 : b_0 IEEEFloat.ParseError.longDouble)   (b_4 : (b_4 b_5 : IEEEFloat.CType) → b_0 (IEEEFloat.ParseError.wrongType b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.ParseError.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.ParseError.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.ParseError.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.ParseError)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.ParseError.ctorIdx b_2)) (b_4 : @IEEEFloat.ParseError.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.ParseError.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.ParseError.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.ParseError.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.ParseError.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.ParseError.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.ParseError.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.ParseError), @Eq.{1} Nat (IEEEFloat.ParseError.ctorIdx b_0) (IEEEFloat.ParseError.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.ParseError.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.longDouble.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : IEEEFloat.ParseError)   (b_2 : @Eq.{1} Nat (IEEEFloat.ParseError.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.ParseError.longDouble),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.ParseError.longDouble.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.ParseError.longDouble.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ParseError.longDouble.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.ParseError} (b_3 : @Eq.{1} IEEEFloat.ParseError b_1 b_2),   @Eq.{u_1} (IEEEFloat.ParseError.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.ParseError.noConfusion.{u_1} b_0 b_1 b_2 b_3) (@IEEEFloat.ParseError.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ParseError.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.ParseError),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.ParseError.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.ParseError.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.ParseError.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : IEEEFloat.ParseError)   (b_2 : (b_2 : String) → b_0 (IEEEFloat.ParseError.syntax b_2)) (b_3 : b_0 IEEEFloat.ParseError.longDouble)   (b_4 : (b_4 b_5 : IEEEFloat.CType) → b_0 (IEEEFloat.ParseError.wrongType b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.ParseError.recOn.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.ParseError.recOn.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.ParseError.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.«syntax».elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : IEEEFloat.ParseError)   (b_2 : @Eq.{1} Nat (IEEEFloat.ParseError.ctorIdx b_1) (nat_lit 0))   (b_3 : (b_3 : String) → b_0 (IEEEFloat.ParseError.syntax b_3)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.ParseError.syntax.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.ParseError.syntax.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ParseError.«syntax».elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.«syntax».noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : String}   (b_3 : @Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.syntax b_1) (IEEEFloat.ParseError.syntax b_2))   (b_4 : @Eq.{1} String b_1 b_2 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.ParseError.syntax.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.ParseError.syntax.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.ParseError.«syntax».noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.wrongType.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.ParseError → Sort u_1} (b_1 : IEEEFloat.ParseError)   (b_2 : @Eq.{1} Nat (IEEEFloat.ParseError.ctorIdx b_1) (nat_lit 2))   (b_3 : (b_3 b_4 : IEEEFloat.CType) → b_0 (IEEEFloat.ParseError.wrongType b_3 b_4)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.ParseError.wrongType.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.ParseError.wrongType.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.ParseError.wrongType.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.ParseError.wrongType.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 b_3 b_4 : IEEEFloat.CType}   (b_5 : @Eq.{1} IEEEFloat.ParseError (IEEEFloat.ParseError.wrongType b_1 b_2) (IEEEFloat.ParseError.wrongType b_3 b_4))   (b_6 : @Eq.{1} IEEEFloat.CType b_1 b_3 → @Eq.{1} IEEEFloat.CType b_2 b_4 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.ParseError.wrongType.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6)     (@IEEEFloat.ParseError.wrongType.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6; rhs; delta IEEEFloat.ParseError.wrongType.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqCType.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.CType),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.CType b_0 b_1)) (IEEEFloat.instDecidableEqCType b_0 b_1)     (IEEEFloat.instDecidableEqCType b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqCType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqLiteral.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.Literal) IEEEFloat.instDecidableEqLiteral IEEEFloat.instDecidableEqLiteral := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instDecidableEqLiteral); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqLiteral.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Literal),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal b_0 b_1)) (IEEEFloat.instDecidableEqLiteral.decEq b_0 b_1)     (IEEEFloat.instDecidableEqLiteral.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqLiteral.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqParseError.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.ParseError) IEEEFloat.instDecidableEqParseError IEEEFloat.instDecidableEqParseError := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instDecidableEqParseError); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqParseError.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.ParseError),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.ParseError b_0 b_1)) (IEEEFloat.instDecidableEqParseError.decEq b_0 b_1)     (IEEEFloat.instDecidableEqParseError.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqParseError.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedCType.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.CType) IEEEFloat.instInhabitedCType IEEEFloat.instInhabitedCType := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedCType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedCType.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.CType IEEEFloat.instInhabitedCType.default IEEEFloat.instInhabitedCType.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedCType.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedLiteral.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Literal) IEEEFloat.instInhabitedLiteral IEEEFloat.instInhabitedLiteral := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedLiteral); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedLiteral.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Literal IEEEFloat.instInhabitedLiteral.default IEEEFloat.instInhabitedLiteral.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedLiteral.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedParseError.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.ParseError) IEEEFloat.instInhabitedParseError IEEEFloat.instInhabitedParseError := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedParseError); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedParseError.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.ParseError IEEEFloat.instInhabitedParseError.default IEEEFloat.instInhabitedParseError.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedParseError.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprCType.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.CType) IEEEFloat.instReprCType IEEEFloat.instReprCType := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprCType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprLiteral.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Literal) IEEEFloat.instReprLiteral IEEEFloat.instReprLiteral := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprLiteral); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprParseError.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.ParseError) IEEEFloat.instReprParseError IEEEFloat.instReprParseError := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprParseError); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.parseCFloat.eq_def : type_of% (by have h : ∀ (b_0 : String),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError IEEEFloat.Literal) (IEEEFloat.parseCFloat b_0) (IEEEFloat.parseCFloat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.parseCFloat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.parseSigned.eq_def : type_of% (by have h : ∀ (b_0 : String),   @Eq.{1} (Except.{0, 0} IEEEFloat.ParseError (Prod.{0, 0} Bool IEEEFloat.Literal)) (IEEEFloat.parseSigned b_0)     (IEEEFloat.parseSigned b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.parseSigned); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.HexPrint
public import X86Float.Literal.Digits
public import X86Float.Literal.Value
public import X86Float.Theory.RoundInterval

@[expose] public section

/-! The pre-split module `X86Float.Literal.HexPrint`: its architecture-neutral content is in `IEEEFloat.Literal.HexPrint`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.HexNum.magnitude.eq_1
  have := @IEEEFloat.Literal.expChars.eq_1
  have := @IEEEFloat.Literal.hexSuffixChars.eq_1
  have := @IEEEFloat.Literal.infChars.eq_1
  have := @IEEEFloat.Literal.parseAfterFrac.eq_1
  have := @IEEEFloat.Literal.parseAfterFrac.eq_2
  have := @IEEEFloat.Literal.parseAfterLead.eq_1
  have := @IEEEFloat.Literal.parseAfterLead.eq_2
  have := @IEEEFloat.Literal.parseExp.eq_1
  have := @IEEEFloat.Literal.parseExp.eq_2
  have := @IEEEFloat.Literal.parseHexBody.eq_1
  have := @IEEEFloat.Literal.parseHexBody.eq_2
  have := @IEEEFloat.Literal.parseHexBody.eq_def
  have := @IEEEFloat.Literal.parseHexNum.eq_1
  have := @IEEEFloat.Literal.parseHexNum.eq_2
  have := @IEEEFloat.Literal.parseSpecial.eq_1
  have := @IEEEFloat.Literal.qnanChars.eq_1
  have := @IEEEFloat.Literal.snanChars.eq_1
  have := @IEEEFloat.Literal.splitSign.eq_1
  have := @IEEEFloat.Literal.splitSign.eq_2
  have := @IEEEFloat.Literal.strip16.eq_1
  have := @IEEEFloat.Literal.strip16.eq_2
  have := @IEEEFloat.Literal.strip16.eq_def
  have := @IEEEFloat.Literal.toHexNum.eq_1
  have := @IEEEFloat.Literal.HexNum.casesOn.eq_1.{0}
  have := @IEEEFloat.Literal.HexNum.ctorIdx.eq_1
  have := @IEEEFloat.Literal.HexNum.exp.eq_1
  have := @IEEEFloat.Literal.HexNum.frac.eq_1
  have := @IEEEFloat.Literal.HexNum.lead.eq_1
  have := @IEEEFloat.Literal.HexNum.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.HexNum.neg.eq_1
  have := @IEEEFloat.Literal.HexNum.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.HexNum.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Literal.HexNum.recOn.eq_1.{0}
  have := @IEEEFloat.Literal.HexNum.render.eq_1
  have := @IEEEFloat.Literal.HexNum.value.eq_1
  have := @IEEEFloat.Literal.hexNumToBits.eq_1
  have := @IEEEFloat.Literal.hexShift.eq_1
  have := @IEEEFloat.Literal.hexStringValue.eq_1
  have := @IEEEFloat.Literal.hexWidth.eq_1
  have := @IEEEFloat.Literal.instDecidableEqHexNum.eq_1
  have := @IEEEFloat.Literal.instDecidableEqHexNum.decEq.eq_1
  have := @IEEEFloat.Literal.instReprHexNum.eq_1
  have := @IEEEFloat.Literal.parseHexChars.eq_1
  have := @IEEEFloat.Literal.parseHexOutput.eq_1
  have := @IEEEFloat.Literal.parseNaN.eq_1
  have := @IEEEFloat.Literal.parseNatDigits.eq_1
  have := @IEEEFloat.Literal.toHexChars.eq_1
  have := @IEEEFloat.Literal.toHexString.eq_1
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (HexNum decode_of_finite expChars hexNumToBits hexNumToBits_toHexNum hexShift hexStringValue hexStringValue_toHexString)
export IEEEFloat.Literal (hexSuffixChars hexSuffixChars_false hexWidth infChars instDecidableEqHexNum instReprHexNum natCast_div_eq_iff noDigitStart_p)
export IEEEFloat.Literal (parseAfterFrac parseAfterLead parseExp parseExp_expChars parseHexBody parseHexChars parseHexChars_render parseHexChars_toHexChars)
export IEEEFloat.Literal (parseHexNum parseHexNum_render parseHexOutput parseHexOutput_toHexString parseNaN parseNaN_natChars parseNatDigits parseNatDigits_natChars)
export IEEEFloat.Literal (parseSpecial parseSpecial_hex parseSpecial_inf parseSpecial_qnan parseSpecial_snan qnanChars readSigned_exact readSigned_toHexNum)
export IEEEFloat.Literal (roundBits_toHexNum_value snanChars splitSign splitSign_signed strip16 strip16_spec toHexChars toHexNum)
export IEEEFloat.Literal (toHexNum_frac_lt toHexNum_frac_value toHexNum_lead_lt toHexNum_magnitude toHexNum_render_eq toHexString toRat?_eq_hexNum_value expChars.eq_1)
export IEEEFloat.Literal (hexSuffixChars.eq_1 infChars.eq_1 parseAfterFrac.eq_1 parseAfterFrac.eq_2 parseAfterLead.eq_1 parseAfterLead.eq_2 parseExp.eq_1 parseExp.eq_2)
export IEEEFloat.Literal (parseHexBody.eq_1 parseHexBody.eq_2 parseHexBody.eq_def parseHexNum.eq_1 parseHexNum.eq_2 parseSpecial.eq_1 qnanChars.eq_1 snanChars.eq_1)
export IEEEFloat.Literal (splitSign.eq_1 splitSign.eq_2 strip16.eq_1 strip16.eq_2 strip16.eq_def toHexNum.eq_1 hexNumToBits.eq_1 hexShift.eq_1)
export IEEEFloat.Literal (hexStringValue.eq_1 hexWidth.eq_1 instDecidableEqHexNum.eq_1 instReprHexNum.eq_1 parseHexChars.eq_1 parseHexOutput.eq_1 parseNaN.eq_1 parseNatDigits.eq_1)
export IEEEFloat.Literal (toHexChars.eq_1 toHexString.eq_1)
end X86Float.Literal
namespace X86Float.Literal.HexNum
export IEEEFloat.Literal.HexNum (casesOn ctorIdx exp frac lead magnitude mk neg)
export IEEEFloat.Literal.HexNum (noConfusion noConfusionType rec recOn render value magnitude.eq_1 casesOn.eq_1)
export IEEEFloat.Literal.HexNum (ctorIdx.eq_1 exp.eq_1 frac.eq_1 lead.eq_1 neg.eq_1 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1)
export IEEEFloat.Literal.HexNum (render.eq_1 value.eq_1)
end X86Float.Literal.HexNum
namespace X86Float.Literal.HexNum.mk
export IEEEFloat.Literal.HexNum.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Literal.HexNum.mk
namespace X86Float.Literal.instDecidableEqHexNum
export IEEEFloat.Literal.instDecidableEqHexNum (decEq decEq.eq_1)
end X86Float.Literal.instDecidableEqHexNum
namespace X86Float.Literal.instReprHexNum
export IEEEFloat.Literal.instReprHexNum (repr)
end X86Float.Literal.instReprHexNum
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Literal.HexNum → Sort u_1} (b_1 : IEEEFloat.Literal.HexNum)   (b_2 :     (b_2 : Bool) →       (b_3 : Nat) → (b_4 : List.{0} Nat) → (b_5 : Int) → b_0 (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Literal.HexNum.casesOn.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Literal.HexNum.casesOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.HexNum.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum),   @Eq.{1} Nat (IEEEFloat.Literal.HexNum.ctorIdx b_0) (IEEEFloat.Literal.HexNum.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.exp.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum), @Eq.{1} Int (IEEEFloat.Literal.HexNum.exp b_0) (IEEEFloat.Literal.HexNum.exp b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.exp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.frac.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum),   @Eq.{1} (List.{0} Nat) (IEEEFloat.Literal.HexNum.frac b_0) (IEEEFloat.Literal.HexNum.frac b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.frac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.lead.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum), @Eq.{1} Nat (IEEEFloat.Literal.HexNum.lead b_0) (IEEEFloat.Literal.HexNum.lead b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.lead); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.magnitude.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum),   @Eq.{1} Rat (IEEEFloat.Literal.HexNum.magnitude b_0) (IEEEFloat.Literal.HexNum.magnitude b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.magnitude); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 : Bool} {b_2 : Nat} {b_3 : List.{0} Nat} {b_4 : Int} {b_5 : Bool} {b_6 : Nat}   {b_7 : List.{0} Nat} {b_8 : Int}   (b_9 :     @Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_1 b_2 b_3 b_4)       (IEEEFloat.Literal.HexNum.mk b_5 b_6 b_7 b_8))   (b_10 : @Eq.{1} Bool b_1 b_5 → @Eq.{1} Nat b_2 b_6 → @Eq.{1} (List.{0} Nat) b_3 b_7 → @Eq.{1} Int b_4 b_8 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.Literal.HexNum.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10)     (@IEEEFloat.Literal.HexNum.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10; rhs; delta IEEEFloat.Literal.HexNum.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.neg.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum), @Eq.{1} Bool (IEEEFloat.Literal.HexNum.neg b_0) (IEEEFloat.Literal.HexNum.neg b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.neg); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Literal.HexNum} (b_3 : @Eq.{1} IEEEFloat.Literal.HexNum b_1 b_2),   @Eq.{u_1} (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Literal.HexNum.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Literal.HexNum.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Literal.HexNum.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Literal.HexNum),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.HexNum.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Literal.HexNum → Sort u_1} (b_1 : IEEEFloat.Literal.HexNum)   (b_2 :     (b_2 : Bool) →       (b_3 : Nat) → (b_4 : List.{0} Nat) → (b_5 : Int) → b_0 (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Literal.HexNum.recOn.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Literal.HexNum.recOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.HexNum.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.render.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum),   @Eq.{1} (List.{0} Char) (IEEEFloat.Literal.HexNum.render b_0) (IEEEFloat.Literal.HexNum.render b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.render); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.HexNum.value.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Literal.HexNum),   @Eq.{1} Rat (IEEEFloat.Literal.HexNum.value b_0) (IEEEFloat.Literal.HexNum.value b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.HexNum.value); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.expChars.eq_def : type_of% (by have h : ∀ (b_0 : Int), @Eq.{1} (List.{0} Char) (IEEEFloat.Literal.expChars b_0) (IEEEFloat.Literal.expChars b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.expChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.hexNumToBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.Literal.HexNum),   @Eq.{1} (Option.{0} (IEEEFloat.Bits b_0)) (IEEEFloat.Literal.hexNumToBits b_0 b_1)     (IEEEFloat.Literal.hexNumToBits b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.hexNumToBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.hexShift.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Literal.hexShift b_0) (IEEEFloat.Literal.hexShift b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.hexShift); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.hexStringValue.eq_def : type_of% (by have h : ∀ (b_0 : String), @Eq.{1} (Option.{0} Rat) (IEEEFloat.Literal.hexStringValue b_0) (IEEEFloat.Literal.hexStringValue b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.hexStringValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.hexSuffixChars.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0) (b_2 : Bool),   @Eq.{1} (List.{0} Char) (@IEEEFloat.Literal.hexSuffixChars b_0 b_1 b_2)     (@IEEEFloat.Literal.hexSuffixChars b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.hexSuffixChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.hexWidth.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Literal.hexWidth b_0) (IEEEFloat.Literal.hexWidth b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.hexWidth); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.infChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.infChars IEEEFloat.Literal.infChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.infChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.instDecidableEqHexNum.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.Literal.HexNum) IEEEFloat.Literal.instDecidableEqHexNum   IEEEFloat.Literal.instDecidableEqHexNum := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.instDecidableEqHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.instDecidableEqHexNum.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Literal.HexNum),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal.HexNum b_0 b_1)) (IEEEFloat.Literal.instDecidableEqHexNum.decEq b_0 b_1)     (IEEEFloat.Literal.instDecidableEqHexNum.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.instDecidableEqHexNum.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.instReprHexNum.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Literal.HexNum) IEEEFloat.Literal.instReprHexNum IEEEFloat.Literal.instReprHexNum := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.instReprHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseAfterFrac.eq_def : type_of% (by have h : ∀ (b_0 : Bool) (b_1 : Nat) (b_2 : List.{0} Nat) (b_3 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterFrac b_0 b_1 b_2 b_3)     (IEEEFloat.Literal.parseAfterFrac b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Literal.parseAfterFrac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseAfterLead.eq_def : type_of% (by have h : ∀ (b_0 : Bool) (b_1 : Nat) (b_2 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterLead b_0 b_1 b_2)     (IEEEFloat.Literal.parseAfterLead b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.parseAfterLead); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseExp.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char), @Eq.{1} (Option.{0} Int) (IEEEFloat.Literal.parseExp b_0) (IEEEFloat.Literal.parseExp b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.parseExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseHexChars.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits b_0)) (IEEEFloat.Literal.parseHexChars b_0 b_1)     (IEEEFloat.Literal.parseHexChars b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.parseHexChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseHexNum.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseHexNum b_0) (IEEEFloat.Literal.parseHexNum b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.parseHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseHexOutput.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : String),   @Eq.{1} (Option.{0} (IEEEFloat.Bits b_0)) (IEEEFloat.Literal.parseHexOutput b_0 b_1)     (IEEEFloat.Literal.parseHexOutput b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.parseHexOutput); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseNaN.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 b_2 : Bool) (b_3 : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits b_0)) (IEEEFloat.Literal.parseNaN b_0 b_1 b_2 b_3)     (IEEEFloat.Literal.parseNaN b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Literal.parseNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseNatDigits.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} Nat) (IEEEFloat.Literal.parseNatDigits b_0) (IEEEFloat.Literal.parseNatDigits b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.parseNatDigits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.parseSpecial.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : Bool) (b_2 : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits b_0)) (IEEEFloat.Literal.parseSpecial b_0 b_1 b_2)     (IEEEFloat.Literal.parseSpecial b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.parseSpecial); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.qnanChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.qnanChars IEEEFloat.Literal.qnanChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.qnanChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.snanChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.snanChars IEEEFloat.Literal.snanChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.snanChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.splitSign.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Bool (List.{0} Char)) (IEEEFloat.Literal.splitSign b_0) (IEEEFloat.Literal.splitSign b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.splitSign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.toHexChars.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} (List.{0} Char) (@IEEEFloat.Literal.toHexChars b_0 b_1) (@IEEEFloat.Literal.toHexChars b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.toHexChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.toHexNum.eq_def : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Bits b_0),   @Eq.{1} IEEEFloat.Literal.HexNum (@IEEEFloat.Literal.toHexNum b_0 b_1) (@IEEEFloat.Literal.toHexNum b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.toHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Literal.toHexString.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.Bits b_0) (b_2 : Bool),   @Eq.{1} String (IEEEFloat.Literal.toHexString b_0 b_1 b_2) (IEEEFloat.Literal.toHexString b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Literal.toHexString); exact @h) := by intros; rfl
-- END GENERATED ALIASES

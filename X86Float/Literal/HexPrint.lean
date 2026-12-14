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
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Literal.HexNum → Sort u_1} (t : IEEEFloat.Literal.HexNum)   (mk :     (b_2 : Bool) →       (b_3 : Nat) → (b_4 : List.{0} Nat) → (b_5 : Int) → motive (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (motive t) (@IEEEFloat.Literal.HexNum.casesOn.{u_1} motive t mk)     (@IEEEFloat.Literal.HexNum.casesOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Literal.HexNum.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.HexNum.ctorIdx.eq_def : type_of% (by have h : ∀ (x : IEEEFloat.Literal.HexNum), @Eq.{1} Nat (IEEEFloat.Literal.HexNum.ctorIdx x) (IEEEFloat.Literal.HexNum.ctorIdx x) := (by intros; rfl); (conv at h => ext x; rhs; delta IEEEFloat.Literal.HexNum.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.exp.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Literal.HexNum), @Eq.{1} Int (IEEEFloat.Literal.HexNum.exp self) (IEEEFloat.Literal.HexNum.exp self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Literal.HexNum.exp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.frac.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Literal.HexNum),   @Eq.{1} (List.{0} Nat) (IEEEFloat.Literal.HexNum.frac self) (IEEEFloat.Literal.HexNum.frac self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Literal.HexNum.frac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.lead.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Literal.HexNum),   @Eq.{1} Nat (IEEEFloat.Literal.HexNum.lead self) (IEEEFloat.Literal.HexNum.lead self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Literal.HexNum.lead); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.HexNum.magnitude.eq_def : type_of% (by have h : ∀ (h : IEEEFloat.Literal.HexNum),   @Eq.{1} Rat (IEEEFloat.Literal.HexNum.magnitude h) (IEEEFloat.Literal.HexNum.magnitude h) := (by intros; rfl); (conv at h => ext h; rhs; delta IEEEFloat.Literal.HexNum.magnitude); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {neg : Bool} {lead : Nat} {frac : List.{0} Nat} {exp : Int} {neg' : Bool} {lead' : Nat}   {frac' : List.{0} Nat} {exp' : Int}   (eq :     @Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk neg lead frac exp)       (IEEEFloat.Literal.HexNum.mk neg' lead' frac' exp'))   (k : @Eq.{1} Bool neg neg' → @Eq.{1} Nat lead lead' → @Eq.{1} (List.{0} Nat) frac frac' → @Eq.{1} Int exp exp' → P),   @Eq.{u_1} P (@IEEEFloat.Literal.HexNum.mk.noConfusion.{u_1} P neg lead frac exp neg' lead' frac' exp' eq k)     (@IEEEFloat.Literal.HexNum.mk.noConfusion.{u_1} P neg lead frac exp neg' lead' frac' exp' eq k) := (by intros; rfl); (conv at h => ext P neg lead frac exp neg' lead' frac' exp' eq k; rhs; delta IEEEFloat.Literal.HexNum.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.neg.eq_def : type_of% (by have h : ∀ (self : IEEEFloat.Literal.HexNum),   @Eq.{1} Bool (IEEEFloat.Literal.HexNum.neg self) (IEEEFloat.Literal.HexNum.neg self) := (by intros; rfl); (conv at h => ext self; rhs; delta IEEEFloat.Literal.HexNum.neg); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {P : Sort u_1} {t t' : IEEEFloat.Literal.HexNum} (eq : @Eq.{1} IEEEFloat.Literal.HexNum t t'),   @Eq.{u_1} (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} P t t')     (@IEEEFloat.Literal.HexNum.noConfusion.{u_1} P t t' eq) (@IEEEFloat.Literal.HexNum.noConfusion.{u_1} P t t' eq) := (by intros; rfl); (conv at h => ext P t t' eq; rhs; delta IEEEFloat.Literal.HexNum.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (P : Sort u_1) (t t' : IEEEFloat.Literal.HexNum),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} P t t')     (IEEEFloat.Literal.HexNum.noConfusionType.{u_1} P t t') := (by intros; rfl); (conv at h => ext P t t'; rhs; delta IEEEFloat.Literal.HexNum.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.HexNum.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {motive : IEEEFloat.Literal.HexNum → Sort u_1} (t : IEEEFloat.Literal.HexNum)   (mk :     (b_2 : Bool) →       (b_3 : Nat) → (b_4 : List.{0} Nat) → (b_5 : Int) → motive (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)),   @Eq.{u_1} (motive t) (@IEEEFloat.Literal.HexNum.recOn.{u_1} motive t mk)     (@IEEEFloat.Literal.HexNum.recOn.{u_1} motive t mk) := (by intros; rfl); (conv at h => ext motive t mk; rhs; delta IEEEFloat.Literal.HexNum.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.HexNum.render.eq_def : type_of% (by have h : ∀ (h : IEEEFloat.Literal.HexNum),   @Eq.{1} (List.{0} Char) (IEEEFloat.Literal.HexNum.render h) (IEEEFloat.Literal.HexNum.render h) := (by intros; rfl); (conv at h => ext h; rhs; delta IEEEFloat.Literal.HexNum.render); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.HexNum.value.eq_def : type_of% (by have h : ∀ (h : IEEEFloat.Literal.HexNum), @Eq.{1} Rat (IEEEFloat.Literal.HexNum.value h) (IEEEFloat.Literal.HexNum.value h) := (by intros; rfl); (conv at h => ext h; rhs; delta IEEEFloat.Literal.HexNum.value); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.expChars.eq_def : type_of% (by have h : ∀ (e : Int), @Eq.{1} (List.{0} Char) (IEEEFloat.Literal.expChars e) (IEEEFloat.Literal.expChars e) := (by intros; rfl); (conv at h => ext e; rhs; delta IEEEFloat.Literal.expChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexNumToBits.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (h : IEEEFloat.Literal.HexNum),   @Eq.{1} (Option.{0} (IEEEFloat.Bits f)) (IEEEFloat.Literal.hexNumToBits f h) (IEEEFloat.Literal.hexNumToBits f h) := (by intros; rfl); (conv at h => ext f h; rhs; delta IEEEFloat.Literal.hexNumToBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexShift.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Literal.hexShift f) (IEEEFloat.Literal.hexShift f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Literal.hexShift); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexStringValue.eq_def : type_of% (by have h : ∀ (s : String), @Eq.{1} (Option.{0} Rat) (IEEEFloat.Literal.hexStringValue s) (IEEEFloat.Literal.hexStringValue s) := (by intros; rfl); (conv at h => ext s; rhs; delta IEEEFloat.Literal.hexStringValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexSuffixChars.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f) (suffix : Bool),   @Eq.{1} (List.{0} Char) (@IEEEFloat.Literal.hexSuffixChars f b suffix) (@IEEEFloat.Literal.hexSuffixChars f b suffix) := (by intros; rfl); (conv at h => ext f b suffix; rhs; delta IEEEFloat.Literal.hexSuffixChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.hexWidth.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format), @Eq.{1} Nat (IEEEFloat.Literal.hexWidth f) (IEEEFloat.Literal.hexWidth f) := (by intros; rfl); (conv at h => ext f; rhs; delta IEEEFloat.Literal.hexWidth); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.infChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.infChars IEEEFloat.Literal.infChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.infChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.instDecidableEqHexNum.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.Literal.HexNum) IEEEFloat.Literal.instDecidableEqHexNum   IEEEFloat.Literal.instDecidableEqHexNum := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.instDecidableEqHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.instDecidableEqHexNum.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Literal.HexNum),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal.HexNum b_0 b_1)) (IEEEFloat.Literal.instDecidableEqHexNum.decEq b_0 b_1)     (IEEEFloat.Literal.instDecidableEqHexNum.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Literal.instDecidableEqHexNum.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[defeq] theorem X86Float.Literal.instReprHexNum.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Literal.HexNum) IEEEFloat.Literal.instReprHexNum IEEEFloat.Literal.instReprHexNum := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.instReprHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseAfterFrac.eq_def : type_of% (by have h : ∀ (neg : Bool) (lead : Nat) (ds : List.{0} Nat) (b_3 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterFrac neg lead ds b_3)     (IEEEFloat.Literal.parseAfterFrac neg lead ds b_3) := (by intros; rfl); (conv at h => ext neg lead ds b_3; rhs; delta IEEEFloat.Literal.parseAfterFrac); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseAfterLead.eq_def : type_of% (by have h : ∀ (neg : Bool) (lead : Nat) (b_2 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterLead neg lead b_2)     (IEEEFloat.Literal.parseAfterLead neg lead b_2) := (by intros; rfl); (conv at h => ext neg lead b_2; rhs; delta IEEEFloat.Literal.parseAfterLead); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseExp.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char), @Eq.{1} (Option.{0} Int) (IEEEFloat.Literal.parseExp b_0) (IEEEFloat.Literal.parseExp b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.parseExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseHexChars.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (cs : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits f)) (IEEEFloat.Literal.parseHexChars f cs) (IEEEFloat.Literal.parseHexChars f cs) := (by intros; rfl); (conv at h => ext f cs; rhs; delta IEEEFloat.Literal.parseHexChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseHexNum.eq_def : type_of% (by have h : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseHexNum b_0) (IEEEFloat.Literal.parseHexNum b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Literal.parseHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseHexOutput.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (s : String),   @Eq.{1} (Option.{0} (IEEEFloat.Bits f)) (IEEEFloat.Literal.parseHexOutput f s) (IEEEFloat.Literal.parseHexOutput f s) := (by intros; rfl); (conv at h => ext f s; rhs; delta IEEEFloat.Literal.parseHexOutput); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseNaN.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (neg quiet : Bool) (cs : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits f)) (IEEEFloat.Literal.parseNaN f neg quiet cs)     (IEEEFloat.Literal.parseNaN f neg quiet cs) := (by intros; rfl); (conv at h => ext f neg quiet cs; rhs; delta IEEEFloat.Literal.parseNaN); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseNatDigits.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1} (Option.{0} Nat) (IEEEFloat.Literal.parseNatDigits cs) (IEEEFloat.Literal.parseNatDigits cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Literal.parseNatDigits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.parseSpecial.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (neg : Bool) (body : List.{0} Char),   @Eq.{1} (Option.{0} (IEEEFloat.Bits f)) (IEEEFloat.Literal.parseSpecial f neg body)     (IEEEFloat.Literal.parseSpecial f neg body) := (by intros; rfl); (conv at h => ext f neg body; rhs; delta IEEEFloat.Literal.parseSpecial); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.qnanChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.qnanChars IEEEFloat.Literal.qnanChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.qnanChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.snanChars.eq_def : type_of% (by have h : @Eq.{1} (List.{0} Char) IEEEFloat.Literal.snanChars IEEEFloat.Literal.snanChars := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Literal.snanChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.splitSign.eq_def : type_of% (by have h : ∀ (cs : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Bool (List.{0} Char)) (IEEEFloat.Literal.splitSign cs) (IEEEFloat.Literal.splitSign cs) := (by intros; rfl); (conv at h => ext cs; rhs; delta IEEEFloat.Literal.splitSign); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.toHexChars.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} (List.{0} Char) (@IEEEFloat.Literal.toHexChars f b) (@IEEEFloat.Literal.toHexChars f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Literal.toHexChars); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.toHexNum.eq_def : type_of% (by have h : ∀ {f : IEEEFloat.Format} (b : IEEEFloat.Bits f),   @Eq.{1} IEEEFloat.Literal.HexNum (@IEEEFloat.Literal.toHexNum f b) (@IEEEFloat.Literal.toHexNum f b) := (by intros; rfl); (conv at h => ext f b; rhs; delta IEEEFloat.Literal.toHexNum); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Literal.toHexString.eq_def : type_of% (by have h : ∀ (f : IEEEFloat.Format) (b : IEEEFloat.Bits f) (suffix : Bool),   @Eq.{1} String (IEEEFloat.Literal.toHexString f b suffix) (IEEEFloat.Literal.toHexString f b suffix) := (by intros; rfl); (conv at h => ext f b suffix; rhs; delta IEEEFloat.Literal.toHexString); exact @h) := by intros; rfl
-- END GENERATED ALIASES

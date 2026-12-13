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
  have := @IEEEFloat.decode.eq_1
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
export IEEEFloat.Literal.HexNum (noConfusion noConfusionType rec recOn render value casesOn.eq_1 ctorIdx.eq_1)
export IEEEFloat.Literal.HexNum (exp.eq_1 frac.eq_1 lead.eq_1 neg.eq_1 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1 render.eq_1)
export IEEEFloat.Literal.HexNum (value.eq_1)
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
namespace X86Float
export IEEEFloat (decode.eq_1)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Literal.HexNum.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.HexNum.casesOn.eq_1.{u_1} := @IEEEFloat.Literal.HexNum.casesOn.eq_1.{u_1}
theorem X86Float.Literal.HexNum.exp.eq_def : type_of% @IEEEFloat.Literal.HexNum.exp.eq_1 := @IEEEFloat.Literal.HexNum.exp.eq_1
theorem X86Float.Literal.HexNum.frac.eq_def : type_of% @IEEEFloat.Literal.HexNum.frac.eq_1 := @IEEEFloat.Literal.HexNum.frac.eq_1
theorem X86Float.Literal.HexNum.lead.eq_def : type_of% @IEEEFloat.Literal.HexNum.lead.eq_1 := @IEEEFloat.Literal.HexNum.lead.eq_1
theorem X86Float.Literal.HexNum.magnitude.eq_def : type_of% @IEEEFloat.Literal.HexNum.magnitude.eq_1 := @IEEEFloat.Literal.HexNum.magnitude.eq_1
theorem X86Float.Literal.HexNum.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.HexNum.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.HexNum.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.HexNum.neg.eq_def : type_of% @IEEEFloat.Literal.HexNum.neg.eq_1 := @IEEEFloat.Literal.HexNum.neg.eq_1
theorem X86Float.Literal.HexNum.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.HexNum.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.HexNum.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.HexNum.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Literal.HexNum.noConfusionType.eq_1.{u_1} := @IEEEFloat.Literal.HexNum.noConfusionType.eq_1.{u_1}
theorem X86Float.Literal.HexNum.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.HexNum.recOn.eq_1.{u_1} := @IEEEFloat.Literal.HexNum.recOn.eq_1.{u_1}
theorem X86Float.Literal.HexNum.render.eq_def : type_of% @IEEEFloat.Literal.HexNum.render.eq_1 := @IEEEFloat.Literal.HexNum.render.eq_1
theorem X86Float.Literal.HexNum.value.eq_def : type_of% @IEEEFloat.Literal.HexNum.value.eq_1 := @IEEEFloat.Literal.HexNum.value.eq_1
theorem X86Float.Literal.expChars.eq_def : type_of% @IEEEFloat.Literal.expChars.eq_1 := @IEEEFloat.Literal.expChars.eq_1
theorem X86Float.Literal.hexNumToBits.eq_def : type_of% @IEEEFloat.Literal.hexNumToBits.eq_1 := @IEEEFloat.Literal.hexNumToBits.eq_1
theorem X86Float.Literal.hexShift.eq_def : type_of% @IEEEFloat.Literal.hexShift.eq_1 := @IEEEFloat.Literal.hexShift.eq_1
theorem X86Float.Literal.hexStringValue.eq_def : type_of% @IEEEFloat.Literal.hexStringValue.eq_1 := @IEEEFloat.Literal.hexStringValue.eq_1
theorem X86Float.Literal.hexSuffixChars.eq_def : type_of% @IEEEFloat.Literal.hexSuffixChars.eq_1 := @IEEEFloat.Literal.hexSuffixChars.eq_1
theorem X86Float.Literal.hexWidth.eq_def : type_of% @IEEEFloat.Literal.hexWidth.eq_1 := @IEEEFloat.Literal.hexWidth.eq_1
theorem X86Float.Literal.infChars.eq_def : type_of% @IEEEFloat.Literal.infChars.eq_1 := @IEEEFloat.Literal.infChars.eq_1
theorem X86Float.Literal.instDecidableEqHexNum.eq_def : type_of% @IEEEFloat.Literal.instDecidableEqHexNum.eq_1 := @IEEEFloat.Literal.instDecidableEqHexNum.eq_1
theorem X86Float.Literal.instReprHexNum.eq_def : type_of% @IEEEFloat.Literal.instReprHexNum.eq_1 := @IEEEFloat.Literal.instReprHexNum.eq_1
theorem X86Float.Literal.parseHexChars.eq_def : type_of% @IEEEFloat.Literal.parseHexChars.eq_1 := @IEEEFloat.Literal.parseHexChars.eq_1
theorem X86Float.Literal.parseHexOutput.eq_def : type_of% @IEEEFloat.Literal.parseHexOutput.eq_1 := @IEEEFloat.Literal.parseHexOutput.eq_1
theorem X86Float.Literal.parseNaN.eq_def : type_of% @IEEEFloat.Literal.parseNaN.eq_1 := @IEEEFloat.Literal.parseNaN.eq_1
theorem X86Float.Literal.parseNatDigits.eq_def : type_of% @IEEEFloat.Literal.parseNatDigits.eq_1 := @IEEEFloat.Literal.parseNatDigits.eq_1
theorem X86Float.Literal.parseSpecial.eq_def : type_of% @IEEEFloat.Literal.parseSpecial.eq_1 := @IEEEFloat.Literal.parseSpecial.eq_1
theorem X86Float.Literal.qnanChars.eq_def : type_of% @IEEEFloat.Literal.qnanChars.eq_1 := @IEEEFloat.Literal.qnanChars.eq_1
theorem X86Float.Literal.snanChars.eq_def : type_of% @IEEEFloat.Literal.snanChars.eq_1 := @IEEEFloat.Literal.snanChars.eq_1
theorem X86Float.Literal.toHexChars.eq_def : type_of% @IEEEFloat.Literal.toHexChars.eq_1 := @IEEEFloat.Literal.toHexChars.eq_1
theorem X86Float.Literal.toHexNum.eq_def : type_of% @IEEEFloat.Literal.toHexNum.eq_1 := @IEEEFloat.Literal.toHexNum.eq_1
theorem X86Float.Literal.toHexString.eq_def : type_of% @IEEEFloat.Literal.toHexString.eq_1 := @IEEEFloat.Literal.toHexString.eq_1
set_option linter.unusedVariables false in theorem X86Float.Literal.HexNum.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Literal.HexNum), @Eq.{1} Nat (IEEEFloat.Literal.HexNum.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.instDecidableEqHexNum.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.Literal.HexNum),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal.HexNum b_0 b_1)) (IEEEFloat.Literal.instDecidableEqHexNum.decEq b_0 b_1)     (IEEEFloat.Literal.instDecidableEqHexNum.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.Literal.HexNum) => Decidable (@Eq.{1} IEEEFloat.Literal.HexNum b_2 b_3)) b_0 b_1       fun (b_2 : Bool) (b_3 : Nat) (b_4 : List.{0} Nat) (b_5 : Int) (b_6 : Bool) (b_7 : Nat) (b_8 : List.{0} Nat)         (b_9 : Int) =>       @dite.{1}         (Decidable           (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)             (IEEEFloat.Literal.HexNum.mk b_6 b_7 b_8 b_9)))         (@Eq.{1} Bool b_2 b_6) (instDecidableEqBool b_2 b_6)         (fun (b_10 : @Eq.{1} Bool b_2 b_6) =>           @Eq.ndrec.{1, 1} Bool b_2             (fun (b_11 : Bool) =>               Decidable                 (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.HexNum.mk b_11 b_7 b_8 b_9)))             (@dite.{1}               (Decidable                 (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.HexNum.mk b_2 b_7 b_8 b_9)))               (@Eq.{1} Nat b_3 b_7) (instDecidableEqNat b_3 b_7)               (fun (b_11 : @Eq.{1} Nat b_3 b_7) =>                 @Eq.ndrec.{1, 1} Nat b_3                   (fun (b_12 : Nat) =>                     Decidable                       (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.HexNum.mk b_2 b_12 b_8 b_9)))                   (@dite.{1}                     (Decidable                       (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_8 b_9)))                     (@Eq.{1} (List.{0} Nat) b_4 b_8) (@instDecidableEqList.{0} Nat instDecidableEqNat b_4 b_8)                     (fun (b_12 : @Eq.{1} (List.{0} Nat) b_4 b_8) =>                       @Eq.ndrec.{1, 1} (List.{0} Nat) b_4                         (fun (b_13 : List.{0} Nat) =>                           Decidable                             (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_13 b_9)))                         (@dite.{1}                           (Decidable                             (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_9)))                           (@Eq.{1} Int b_5 b_9) (Int.instDecidableEq b_5 b_9)                           (fun (b_13 : @Eq.{1} Int b_5 b_9) =>                             @Eq.ndrec.{1, 1} Int b_5                               (fun (b_14 : Int) =>                                 Decidable                                   (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                                     (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_14)))                               (@Decidable.isTrue                                 (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                                   (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5))                                 (IEEEFloat.Literal.instDecidableEqHexNum.decEq._proof_1 b_2 b_3 b_4 b_5))                               b_9 b_13)                           fun (b_13 : Not (@Eq.{1} Int b_5 b_9)) =>                           @Decidable.isFalse                             (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                               (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_9))                             (IEEEFloat.Literal.instDecidableEqHexNum.decEq._proof_3 b_2 b_3 b_4 b_5 b_9 b_13))                         b_8 b_12)                     fun (b_12 : Not (@Eq.{1} (List.{0} Nat) b_4 b_8)) =>                     @Decidable.isFalse                       (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                         (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_8 b_9))                       (IEEEFloat.Literal.instDecidableEqHexNum.decEq._proof_4 b_2 b_3 b_4 b_5 b_8 b_9 b_12))                   b_7 b_11)               fun (b_11 : Not (@Eq.{1} Nat b_3 b_7)) =>               @Decidable.isFalse                 (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)                   (IEEEFloat.Literal.HexNum.mk b_2 b_7 b_8 b_9))                 (IEEEFloat.Literal.instDecidableEqHexNum.decEq._proof_5 b_2 b_3 b_4 b_5 b_7 b_8 b_9 b_11))             b_6 b_10)         fun (b_10 : Not (@Eq.{1} Bool b_2 b_6)) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.Literal.HexNum (IEEEFloat.Literal.HexNum.mk b_2 b_3 b_4 b_5)             (IEEEFloat.Literal.HexNum.mk b_6 b_7 b_8 b_9))           (IEEEFloat.Literal.instDecidableEqHexNum.decEq._proof_6 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseAfterFrac.eq_def : ∀ (b_0 : Bool) (b_1 : Nat) (b_2 : List.{0} Nat) (b_3 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterFrac b_0 b_1 b_2 b_3)     (IEEEFloat.Literal.parseExp.match_1.{1} (fun (b_4 : List.{0} Char) => Option.{0} IEEEFloat.Literal.HexNum) b_3       (fun (b_4 : Char) (b_5 : List.{0} Char) =>         @ite.{1} (Option.{0} IEEEFloat.Literal.HexNum) (@Eq.{1} Char b_4 'p') (instDecidableEqChar b_4 'p')           (@Option.map.{0, 0} Int IEEEFloat.Literal.HexNum             (fun (b_6 : Int) => IEEEFloat.Literal.HexNum.mk b_0 b_1 b_2 b_6) (IEEEFloat.Literal.parseExp b_5))           (@Option.none.{0} IEEEFloat.Literal.HexNum))       fun (b_4 : Unit) => @Option.none.{0} IEEEFloat.Literal.HexNum) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseAfterLead.eq_def : ∀ (b_0 : Bool) (b_1 : Nat) (b_2 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseAfterLead b_0 b_1 b_2)     (IEEEFloat.Literal.parseExp.match_1.{1} (fun (b_3 : List.{0} Char) => Option.{0} IEEEFloat.Literal.HexNum) b_2       (fun (b_3 : Char) (b_4 : List.{0} Char) =>         @ite.{1} (Option.{0} IEEEFloat.Literal.HexNum) (@Eq.{1} Char b_3 '.') (instDecidableEqChar b_3 '.')           (have b_5 := IEEEFloat.Literal.spanDigits (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) b_4;           @ite.{1} (Option.{0} IEEEFloat.Literal.HexNum)             (@Eq.{1} (List.{0} Nat) (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_5) (@List.nil.{0} Nat))             (@List.instDecidableEqNil.{0} Nat (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_5))             (@Option.none.{0} IEEEFloat.Literal.HexNum)             (IEEEFloat.Literal.parseAfterFrac b_0 b_1 (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_5)               (@Prod.snd.{0, 0} (List.{0} Nat) (List.{0} Char) b_5)))           (@ite.{1} (Option.{0} IEEEFloat.Literal.HexNum) (@Eq.{1} Char b_3 'p') (instDecidableEqChar b_3 'p')             (@Option.map.{0, 0} Int IEEEFloat.Literal.HexNum               (fun (b_5 : Int) => IEEEFloat.Literal.HexNum.mk b_0 b_1 (@List.nil.{0} Nat) b_5)               (IEEEFloat.Literal.parseExp b_4))             (@Option.none.{0} IEEEFloat.Literal.HexNum)))       fun (b_3 : Unit) => @Option.none.{0} IEEEFloat.Literal.HexNum) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseExp.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} Int) (IEEEFloat.Literal.parseExp b_0)     (IEEEFloat.Literal.parseExp.match_1.{1} (fun (b_1 : List.{0} Char) => Option.{0} Int) b_0       (fun (b_1 : Char) (b_2 : List.{0} Char) =>         @ite.{1} (Option.{0} Int) (@Eq.{1} Char b_1 '+') (instDecidableEqChar b_1 '+')           (@Option.map.{0, 0} Int Int (fun (b_3 : Int) => b_3)             (@Bind.bind.{0, 0} Option.{0} (@Monad.toBind.{0, 0} Option.{0} instMonadOption.{0}) Nat Int               (IEEEFloat.Literal.parseNatDigits b_2) fun (b_3 : Nat) =>               @Pure.pure.{0, 0} Option.{0}                 (@Applicative.toPure.{0, 0} Option.{0} (@Monad.toApplicative.{0, 0} Option.{0} instMonadOption.{0})) Int                 (@Nat.cast.{0} Int instNatCastInt b_3)))           (@ite.{1} (Option.{0} Int) (@Eq.{1} Char b_1 '-') (instDecidableEqChar b_1 '-')             (@Option.map.{0, 0} Int Int (fun (b_3 : Int) => @Neg.neg.{0} Int Int.instNegInt b_3)               (@Bind.bind.{0, 0} Option.{0} (@Monad.toBind.{0, 0} Option.{0} instMonadOption.{0}) Nat Int                 (IEEEFloat.Literal.parseNatDigits b_2) fun (b_3 : Nat) =>                 @Pure.pure.{0, 0} Option.{0}                   (@Applicative.toPure.{0, 0} Option.{0} (@Monad.toApplicative.{0, 0} Option.{0} instMonadOption.{0}))                   Int (@Nat.cast.{0} Int instNatCastInt b_3)))             (@Option.none.{0} Int)))       fun (b_1 : Unit) => @Option.none.{0} Int) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseHexNum.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} IEEEFloat.Literal.HexNum) (IEEEFloat.Literal.parseHexNum b_0)     (IEEEFloat.Literal.parseExp.match_1.{1} (fun (b_1 : List.{0} Char) => Option.{0} IEEEFloat.Literal.HexNum) b_0       (fun (b_1 : Char) (b_2 : List.{0} Char) =>         @ite.{1} (Option.{0} IEEEFloat.Literal.HexNum) (@Eq.{1} Char b_1 '-') (instDecidableEqChar b_1 '-')           (IEEEFloat.Literal.parseHexBody Bool.true b_2)           (IEEEFloat.Literal.parseHexBody Bool.false (@List.cons.{0} Char b_1 b_2)))       fun (b_1 : Unit) => @Option.none.{0} IEEEFloat.Literal.HexNum) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.splitSign.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Prod.{0, 0} Bool (List.{0} Char)) (IEEEFloat.Literal.splitSign b_0)     (IEEEFloat.Literal.parseExp.match_1.{1} (fun (b_1 : List.{0} Char) => Prod.{0, 0} Bool (List.{0} Char)) b_0       (fun (b_1 : Char) (b_2 : List.{0} Char) =>         @ite.{1} (Prod.{0, 0} Bool (List.{0} Char)) (@Eq.{1} Char b_1 '-') (instDecidableEqChar b_1 '-')           (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.true b_2)           (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.cons.{0} Char b_1 b_2)))       fun (b_1 : Unit) => @Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.nil.{0} Char)) := by intros; rfl
-- END GENERATED ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Shortest
public import X86Float.Literal.HexPrint

@[expose] public section

/-! The pre-split module `X86Float.Literal.Shortest`: its architecture-neutral content is in `IEEEFloat.Literal.Shortest`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Literal.absValue.eq_1
  have := @IEEEFloat.Literal.decimalValue.eq_1
  have := @IEEEFloat.Literal.magnitude.eq_1
  have := @IEEEFloat.Literal.parseAfterMantissa.eq_1
  have := @IEEEFloat.Literal.parseAfterMantissa.eq_2
  have := @IEEEFloat.Literal.parseExpTail.eq_1
  have := @IEEEFloat.Literal.parseExpTail.eq_2
  have := @IEEEFloat.Literal.searchK.eq_1
  have := @IEEEFloat.Literal.searchK.eq_2
  have := @IEEEFloat.Literal.searchK.eq_def
  have := @IEEEFloat.Literal.strip10.eq_1
  have := @IEEEFloat.Literal.strip10.eq_2
  have := @IEEEFloat.Literal.strip10.eq_def
  have := @IEEEFloat.Literal.toShortestDec.eq_1
  have := @IEEEFloat.Literal.CandSpec.casesOn.eq_1.{0}
  have := @IEEEFloat.Literal.CandSpec.recOn.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.casesOn.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.ctorIdx.eq_1
  have := @IEEEFloat.Literal.Decimal.e.eq_1
  have := @IEEEFloat.Literal.Decimal.m.eq_1
  have := @IEEEFloat.Literal.Decimal.magnitude.eq_1
  have := @IEEEFloat.Literal.Decimal.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.neg.eq_1
  have := @IEEEFloat.Literal.Decimal.noConfusion.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.recOn.eq_1.{0}
  have := @IEEEFloat.Literal.Decimal.render.eq_1
  have := @IEEEFloat.Literal.Decimal.value.eq_1
  have := @IEEEFloat.Literal.absDiff.eq_1
  have := @IEEEFloat.Literal.candAt.eq_1
  have := @IEEEFloat.Literal.decExp.eq_1
  have := @IEEEFloat.Literal.instDecidableEqDecimal.eq_1
  have := @IEEEFloat.Literal.instDecidableEqDecimal.decEq.eq_1
  have := @IEEEFloat.Literal.instReprDecimal.eq_1
  have := @IEEEFloat.Literal.parseDecimalChars.eq_1
  have := @IEEEFloat.Literal.parseDecimalOutput.eq_1
  have := @IEEEFloat.Literal.readDecimalString.eq_1
  have := @IEEEFloat.Literal.shortestCore.eq_1
  have := @IEEEFloat.Literal.toShortestDecimal.eq_1
  trivial
namespace X86Float.Literal
export IEEEFloat.Literal (CandSpec Decimal absDiff absValue absValue_nz candAt candAt_closest candAt_ne_none)
export IEEEFloat.Literal (candAt_none candAt_some core_facts decExp decExpChars decExp_spec decimalValue_nonneg decimalValue_zero)
export IEEEFloat.Literal (digitsW_ne_nil dyadic_grid encode_absValue_sign floor_grid grid_above grid_below grid_multiple inInterval_convex)
export IEEEFloat.Literal (instDecidableEqDecimal instReprDecimal magnitude magnitude_in magnitude_pos natCast_lt_of_mul_lt noDigitStart_dot noDigitStart_e)
export IEEEFloat.Literal (noDigitStart_sfx not_inInterval_of_le numDigits_lower out_facts parseAfterMantissa parseDecimalChars parseDecimalChars_render parseDecimalOutput)
export IEEEFloat.Literal (parseDecimalOutput_toShortestDecimal parseExpTail parseExpTail_render readDecimalString readDecimalString_toShortestDecimal readSigned_iff readSigned_toShortestDec roundBits_toShortestDec)
export IEEEFloat.Literal (roundLo_pos searchK searchK_ne_none searchK_spec shortestCore shortestCore_spec shortestCore_zero small_lt_pow)
export IEEEFloat.Literal (strip10 strip10_spec ten_zpow_add_nat ten_zpow_le_iff ten_zpow_le_two_zpow ten_zpow_lt_iff ten_zpow_pos ten_zpow_sub_nat)
export IEEEFloat.Literal (toRat?_eq_magnitude toShortestDec toShortestDec_closest toShortestDec_m toShortestDec_minimal toShortestDecimal absValue.eq_1 decimalValue.eq_1)
export IEEEFloat.Literal (magnitude.eq_1 parseAfterMantissa.eq_1 parseAfterMantissa.eq_2 parseExpTail.eq_1 parseExpTail.eq_2 searchK.eq_1 searchK.eq_2 searchK.eq_def)
export IEEEFloat.Literal (strip10.eq_1 strip10.eq_2 strip10.eq_def toShortestDec.eq_1 absDiff.eq_1 candAt.eq_1 decExp.eq_1 instDecidableEqDecimal.eq_1)
export IEEEFloat.Literal (instReprDecimal.eq_1 parseDecimalChars.eq_1 parseDecimalOutput.eq_1 readDecimalString.eq_1 shortestCore.eq_1 toShortestDecimal.eq_1)
end X86Float.Literal
namespace X86Float.Literal.CandSpec
export IEEEFloat.Literal.CandSpec (casesOn in_c mk near1 near2 rec recOn tie)
export IEEEFloat.Literal.CandSpec (which casesOn.eq_1 recOn.eq_1)
end X86Float.Literal.CandSpec
namespace X86Float.Literal.Decimal
export IEEEFloat.Literal.Decimal (casesOn ctorIdx e m magnitude mk neg noConfusion)
export IEEEFloat.Literal.Decimal (noConfusionType rec recOn render value casesOn.eq_1 ctorIdx.eq_1 e.eq_1)
export IEEEFloat.Literal.Decimal (m.eq_1 magnitude.eq_1 neg.eq_1 noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1 render.eq_1 value.eq_1)
end X86Float.Literal.Decimal
namespace X86Float.Literal.Decimal.mk
export IEEEFloat.Literal.Decimal.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Literal.Decimal.mk
namespace X86Float.Literal.instDecidableEqDecimal
export IEEEFloat.Literal.instDecidableEqDecimal (decEq decEq.eq_1)
end X86Float.Literal.instDecidableEqDecimal
namespace X86Float.Literal.instReprDecimal
export IEEEFloat.Literal.instReprDecimal (repr)
end X86Float.Literal.instReprDecimal
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Literal.CandSpec.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.CandSpec.casesOn.eq_1.{u_1} := @IEEEFloat.Literal.CandSpec.casesOn.eq_1.{u_1}
theorem X86Float.Literal.CandSpec.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.CandSpec.recOn.eq_1.{u_1} := @IEEEFloat.Literal.CandSpec.recOn.eq_1.{u_1}
theorem X86Float.Literal.Decimal.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.Decimal.casesOn.eq_1.{u_1} := @IEEEFloat.Literal.Decimal.casesOn.eq_1.{u_1}
theorem X86Float.Literal.Decimal.e.eq_def : type_of% @IEEEFloat.Literal.Decimal.e.eq_1 := @IEEEFloat.Literal.Decimal.e.eq_1
theorem X86Float.Literal.Decimal.m.eq_def : type_of% @IEEEFloat.Literal.Decimal.m.eq_1 := @IEEEFloat.Literal.Decimal.m.eq_1
theorem X86Float.Literal.Decimal.magnitude.eq_def : type_of% @IEEEFloat.Literal.Decimal.magnitude.eq_1 := @IEEEFloat.Literal.Decimal.magnitude.eq_1
theorem X86Float.Literal.Decimal.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.Decimal.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.Decimal.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.Decimal.neg.eq_def : type_of% @IEEEFloat.Literal.Decimal.neg.eq_1 := @IEEEFloat.Literal.Decimal.neg.eq_1
theorem X86Float.Literal.Decimal.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Literal.Decimal.noConfusion.eq_1.{u_1} := @IEEEFloat.Literal.Decimal.noConfusion.eq_1.{u_1}
theorem X86Float.Literal.Decimal.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Literal.Decimal.noConfusionType.eq_1.{u_1} := @IEEEFloat.Literal.Decimal.noConfusionType.eq_1.{u_1}
theorem X86Float.Literal.Decimal.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Literal.Decimal.recOn.eq_1.{u_1} := @IEEEFloat.Literal.Decimal.recOn.eq_1.{u_1}
theorem X86Float.Literal.Decimal.render.eq_def : type_of% @IEEEFloat.Literal.Decimal.render.eq_1 := @IEEEFloat.Literal.Decimal.render.eq_1
theorem X86Float.Literal.Decimal.value.eq_def : type_of% @IEEEFloat.Literal.Decimal.value.eq_1 := @IEEEFloat.Literal.Decimal.value.eq_1
theorem X86Float.Literal.absDiff.eq_def : type_of% @IEEEFloat.Literal.absDiff.eq_1 := @IEEEFloat.Literal.absDiff.eq_1
theorem X86Float.Literal.absValue.eq_def : type_of% @IEEEFloat.Literal.absValue.eq_1 := @IEEEFloat.Literal.absValue.eq_1
theorem X86Float.Literal.candAt.eq_def : type_of% @IEEEFloat.Literal.candAt.eq_1 := @IEEEFloat.Literal.candAt.eq_1
theorem X86Float.Literal.decExp.eq_def : type_of% @IEEEFloat.Literal.decExp.eq_1 := @IEEEFloat.Literal.decExp.eq_1
theorem X86Float.Literal.decExpChars.eq_def : type_of% @IEEEFloat.Literal.decExpChars.eq_1 := @IEEEFloat.Literal.decExpChars.eq_1
theorem X86Float.Literal.instDecidableEqDecimal.eq_def : type_of% @IEEEFloat.Literal.instDecidableEqDecimal.eq_1 := @IEEEFloat.Literal.instDecidableEqDecimal.eq_1
theorem X86Float.Literal.instReprDecimal.eq_def : type_of% @IEEEFloat.Literal.instReprDecimal.eq_1 := @IEEEFloat.Literal.instReprDecimal.eq_1
theorem X86Float.Literal.magnitude.eq_def : type_of% @IEEEFloat.Literal.magnitude.eq_1 := @IEEEFloat.Literal.magnitude.eq_1
theorem X86Float.Literal.parseDecimalChars.eq_def : type_of% @IEEEFloat.Literal.parseDecimalChars.eq_1 := @IEEEFloat.Literal.parseDecimalChars.eq_1
theorem X86Float.Literal.parseDecimalOutput.eq_def : type_of% @IEEEFloat.Literal.parseDecimalOutput.eq_1 := @IEEEFloat.Literal.parseDecimalOutput.eq_1
theorem X86Float.Literal.readDecimalString.eq_def : type_of% @IEEEFloat.Literal.readDecimalString.eq_1 := @IEEEFloat.Literal.readDecimalString.eq_1
theorem X86Float.Literal.shortestCore.eq_def : type_of% @IEEEFloat.Literal.shortestCore.eq_1 := @IEEEFloat.Literal.shortestCore.eq_1
theorem X86Float.Literal.toShortestDec.eq_def : type_of% @IEEEFloat.Literal.toShortestDec.eq_1 := @IEEEFloat.Literal.toShortestDec.eq_1
theorem X86Float.Literal.toShortestDecimal.eq_def : type_of% @IEEEFloat.Literal.toShortestDecimal.eq_1 := @IEEEFloat.Literal.toShortestDecimal.eq_1
set_option linter.unusedVariables false in theorem X86Float.Literal.Decimal.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Literal.Decimal), @Eq.{1} Nat (IEEEFloat.Literal.Decimal.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.instDecidableEqDecimal.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.Literal.Decimal),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Literal.Decimal b_0 b_1))     (IEEEFloat.Literal.instDecidableEqDecimal.decEq b_0 b_1)     (IEEEFloat.Literal.instDecidableEqDecimal.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.Literal.Decimal) => Decidable (@Eq.{1} IEEEFloat.Literal.Decimal b_2 b_3)) b_0 b_1       fun (b_2 : Bool) (b_3 : Nat) (b_4 : Int) (b_5 : Bool) (b_6 : Nat) (b_7 : Int) =>       @dite.{1}         (Decidable           (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)             (IEEEFloat.Literal.Decimal.mk b_5 b_6 b_7)))         (@Eq.{1} Bool b_2 b_5) (instDecidableEqBool b_2 b_5)         (fun (b_8 : @Eq.{1} Bool b_2 b_5) =>           @Eq.ndrec.{1, 1} Bool b_2             (fun (b_9 : Bool) =>               Decidable                 (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                   (IEEEFloat.Literal.Decimal.mk b_9 b_6 b_7)))             (@dite.{1}               (Decidable                 (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                   (IEEEFloat.Literal.Decimal.mk b_2 b_6 b_7)))               (@Eq.{1} Nat b_3 b_6) (instDecidableEqNat b_3 b_6)               (fun (b_9 : @Eq.{1} Nat b_3 b_6) =>                 @Eq.ndrec.{1, 1} Nat b_3                   (fun (b_10 : Nat) =>                     Decidable                       (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                         (IEEEFloat.Literal.Decimal.mk b_2 b_10 b_7)))                   (@dite.{1}                     (Decidable                       (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                         (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_7)))                     (@Eq.{1} Int b_4 b_7) (Int.instDecidableEq b_4 b_7)                     (fun (b_10 : @Eq.{1} Int b_4 b_7) =>                       @Eq.ndrec.{1, 1} Int b_4                         (fun (b_11 : Int) =>                           Decidable                             (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                               (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_11)))                         (@Decidable.isTrue                           (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                             (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4))                           (IEEEFloat.Literal.instDecidableEqDecimal.decEq._proof_1 b_2 b_3 b_4))                         b_7 b_10)                     fun (b_10 : Not (@Eq.{1} Int b_4 b_7)) =>                     @Decidable.isFalse                       (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                         (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_7))                       (IEEEFloat.Literal.instDecidableEqDecimal.decEq._proof_3 b_2 b_3 b_4 b_7 b_10))                   b_6 b_9)               fun (b_9 : Not (@Eq.{1} Nat b_3 b_6)) =>               @Decidable.isFalse                 (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)                   (IEEEFloat.Literal.Decimal.mk b_2 b_6 b_7))                 (IEEEFloat.Literal.instDecidableEqDecimal.decEq._proof_4 b_2 b_3 b_4 b_6 b_7 b_9))             b_5 b_8)         fun (b_8 : Not (@Eq.{1} Bool b_2 b_5)) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.Literal.Decimal (IEEEFloat.Literal.Decimal.mk b_2 b_3 b_4)             (IEEEFloat.Literal.Decimal.mk b_5 b_6 b_7))           (IEEEFloat.Literal.instDecidableEqDecimal.decEq._proof_5 b_2 b_3 b_4 b_5 b_6 b_7 b_8)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseAfterMantissa.eq_def : ∀ (b_0 : Bool) (b_1 b_2 : List.{0} Nat) (b_3 : List.{0} Char),   @Eq.{1} (Option.{0} (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool))     (IEEEFloat.Literal.parseAfterMantissa b_0 b_1 b_2 b_3)     (IEEEFloat.Literal.parseExpTail.match_1.{1}       (fun (b_4 : List.{0} Char) => Option.{0} (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool)) b_3       (fun (b_4 : Char) (b_5 : List.{0} Char) =>         @ite.{1} (Option.{0} (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool)) (@Eq.{1} Char b_4 'e')           (instDecidableEqChar b_4 'e')           (@Option.map.{0, 0} (Prod.{0, 0} Int Bool) (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool)             (fun (b_6 : Prod.{0, 0} Int Bool) =>               IEEEFloat.Literal.parseAfterMantissa.match_1.{1}                 (fun (b_7 : Prod.{0, 0} Int Bool) => Prod.{0, 0} IEEEFloat.Literal.Decimal Bool) b_6                 fun (b_7 : Int) (b_8 : Bool) =>                 @Prod.mk.{0, 0} IEEEFloat.Literal.Decimal Bool                   (IEEEFloat.Literal.Decimal.mk b_0                     (IEEEFloat.Literal.ofDigits (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))                       (@HAppend.hAppend.{0, 0, 0} (List.{0} Nat) (List.{0} Nat) (List.{0} Nat)                         (@instHAppendOfAppend.{0} (List.{0} Nat) (@List.instAppend.{0} Nat)) b_1 b_2))                     (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) b_7                       (@Nat.cast.{0} Int instNatCastInt (@List.length.{0} Nat b_2))))                   b_8)             (IEEEFloat.Literal.parseExpTail b_5))           (@Option.none.{0} (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool)))       fun (b_4 : Unit) => @Option.none.{0} (Prod.{0, 0} IEEEFloat.Literal.Decimal Bool)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Literal.parseExpTail.eq_def : ∀ (b_0 : List.{0} Char),   @Eq.{1} (Option.{0} (Prod.{0, 0} Int Bool)) (IEEEFloat.Literal.parseExpTail b_0)     (IEEEFloat.Literal.parseExpTail.match_3.{1}       (fun (b_1 : Prod.{0, 0} Bool (List.{0} Char)) => Option.{0} (Prod.{0, 0} Int Bool))       (IEEEFloat.Literal.parseExpTail.match_1.{1} (fun (b_1 : List.{0} Char) => Prod.{0, 0} Bool (List.{0} Char)) b_0         (fun (b_1 : Char) (b_2 : List.{0} Char) =>           @ite.{1} (Prod.{0, 0} Bool (List.{0} Char)) (@Eq.{1} Char b_1 '-') (instDecidableEqChar b_1 '-')             (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.true b_2)             (@Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.cons.{0} Char b_1 b_2)))         fun (b_1 : Unit) => @Prod.mk.{0, 0} Bool (List.{0} Char) Bool.false (@List.nil.{0} Char))       fun (b_1 : Bool) (b_2 : List.{0} Char) =>       have b_3 := IEEEFloat.Literal.spanDigits (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) b_2;       @ite.{1} (Option.{0} (Prod.{0, 0} Int Bool))         (@Eq.{1} (List.{0} Nat) (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_3) (@List.nil.{0} Nat))         (@List.instDecidableEqNil.{0} Nat (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_3))         (@Option.none.{0} (Prod.{0, 0} Int Bool))         (have b_4 :=           @ite.{1} Int (@Eq.{1} Bool b_1 Bool.true) (instDecidableEqBool b_1 Bool.true)             (@Neg.neg.{0} Int Int.instNegInt               (@Nat.cast.{0} Int instNatCastInt                 (IEEEFloat.Literal.ofDigits (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))                   (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_3))))             (@Nat.cast.{0} Int instNatCastInt               (IEEEFloat.Literal.ofDigits (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))                 (@Prod.fst.{0, 0} (List.{0} Nat) (List.{0} Char) b_3)));         @ite.{1} (Option.{0} (Prod.{0, 0} Int Bool))           (@Eq.{1} (List.{0} Char) (@Prod.snd.{0, 0} (List.{0} Nat) (List.{0} Char) b_3) (@List.nil.{0} Char))           (@List.instDecidableEqNil.{0} Char (@Prod.snd.{0, 0} (List.{0} Nat) (List.{0} Char) b_3))           (@Option.some.{0} (Prod.{0, 0} Int Bool) (@Prod.mk.{0, 0} Int Bool b_4 Bool.false))           (@ite.{1} (Option.{0} (Prod.{0, 0} Int Bool))             (@Eq.{1} (List.{0} Char) (@Prod.snd.{0, 0} (List.{0} Nat) (List.{0} Char) b_3)               (@List.cons.{0} Char 'f' (@List.nil.{0} Char)))             (@instDecidableEqList.{0} Char instDecidableEqChar (@Prod.snd.{0, 0} (List.{0} Nat) (List.{0} Char) b_3)               (@List.cons.{0} Char 'f' (@List.nil.{0} Char)))             (@Option.some.{0} (Prod.{0, 0} Int Bool) (@Prod.mk.{0, 0} Int Bool b_4 Bool.true))             (@Option.none.{0} (Prod.{0, 0} Int Bool))))) := by intros; rfl
-- END GENERATED ALIASES

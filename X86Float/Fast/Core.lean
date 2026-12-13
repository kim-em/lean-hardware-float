/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Core
public import X86Float.Fast.Round
public import X86Float.Fast.Log2

@[expose] public section

/-! The pre-split module `X86Float.Fast.Core`: its architecture-neutral content is in `IEEEFloat.Fast.Core`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.normRound.eq_1
  have := @IEEEFloat.Format.bias.eq_1
  have := @IEEEFloat.Format.emax.eq_1
  have := @IEEEFloat.Format.emin.eq_1
  have := @IEEEFloat.Format.maxBExp.eq_1
  have := @IEEEFloat.Format.maxQuantumExp.eq_1
  have := @IEEEFloat.Value.maxFinite.eq_1
  have := @IEEEFloat.encode.eq_1
  have := @IEEEFloat.encode.eq_2
  have := @IEEEFloat.encode.eq_3
  have := @IEEEFloat.Fast.Consts.biasFb.eq_1
  have := @IEEEFloat.Fast.Consts.casesOn.eq_1.{0}
  have := @IEEEFloat.Fast.Consts.ctorIdx.eq_1
  have := @IEEEFloat.Fast.Consts.emin.eq_1
  have := @IEEEFloat.Fast.Consts.fb.eq_1
  have := @IEEEFloat.Fast.Consts.fbU.eq_1
  have := @IEEEFloat.Fast.Consts.fracMask.eq_1
  have := @IEEEFloat.Fast.Consts.hidden.eq_1
  have := @IEEEFloat.Fast.Consts.infBits.eq_1
  have := @IEEEFloat.Fast.Consts.maxBE.eq_1
  have := @IEEEFloat.Fast.Consts.maxFin.eq_1
  have := @IEEEFloat.Fast.Consts.maxQ.eq_1
  have := @IEEEFloat.Fast.Consts.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Fast.Consts.noConfusion.eq_1.{0}
  have := @IEEEFloat.Fast.Consts.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Fast.Consts.of.eq_1
  have := @IEEEFloat.Fast.Consts.recOn.eq_1.{0}
  have := @IEEEFloat.Fast.Consts.sgnSh.eq_1
  have := @IEEEFloat.Fast.Consts.signBit.eq_1
  have := @IEEEFloat.Fast.Consts.twoP.eq_1
  have := @IEEEFloat.Fast.Good.casesOn.eq_1.{0}
  have := @IEEEFloat.Fast.Good.recOn.eq_1.{0}
  have := @IEEEFloat.Fast.overflowBits.eq_1
  have := @IEEEFloat.Fast.overflowBits.eq_2
  have := @IEEEFloat.Fast.overflowBits.eq_3
  have := @IEEEFloat.Fast.overflowBits.eq_4
  have := @IEEEFloat.Fast.overflowBits.eq_5
  have := @IEEEFloat.Fast.overflowBits.eq_6
  have := @IEEEFloat.Fast.pick.eq_1
  have := @IEEEFloat.Fast.pick.eq_2
  have := @IEEEFloat.Fast.pick.eq_3
  have := @IEEEFloat.Fast.pick.eq_4
  have := @IEEEFloat.Fast.pick.eq_5
  have := @IEEEFloat.Fast.pick.eq_6
  have := @IEEEFloat.Fast.roundCore.eq_1
  have := @IEEEFloat.Fast.shiftRound.eq_1
  have := @IEEEFloat.Fast.shiftRoundInt.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (Consts Good add_toNat_of_lt beq_toNat beq_zero bne_zero fbU_toNat good_binary32)
export IEEEFloat.Fast (good_binary64 hidden_toNat infBits_lt infBits_toNat lor_one lt64_of_le63 maxFin_toNat normRound)
export IEEEFloat.Fast (ofFields_eq overflowBits overflowBits_eq packSub_toNat pack_toNat pick pick_spec pow_lt_pow64)
export IEEEFloat.Fast (quot_ge quot_lt roundCore roundCore_eq roundDiv_le_succ roundDiv_one sgn_le sgn_toNat)
export IEEEFloat.Fast (shiftRound shiftRoundInt shiftRoundInt_spec shiftRound_spec shl_toNat signBit_toNat sub_toNat_of_le toNat_log2)
export IEEEFloat.Fast (toNat_toUInt64_of_lt twoP_toNat two_pow_toUInt64 normRound.eq_1 overflowBits.eq_1 overflowBits.eq_2 overflowBits.eq_3 overflowBits.eq_4)
export IEEEFloat.Fast (overflowBits.eq_5 overflowBits.eq_6 pick.eq_1 pick.eq_2 pick.eq_3 pick.eq_4 pick.eq_5 pick.eq_6)
export IEEEFloat.Fast (roundCore.eq_1 shiftRound.eq_1 shiftRoundInt.eq_1)
end X86Float.Fast
namespace X86Float.Fast.Consts
export IEEEFloat.Fast.Consts (biasFb casesOn ctorIdx emin fb fbU fracMask hidden)
export IEEEFloat.Fast.Consts (infBits maxBE maxFin maxQ mk noConfusion noConfusionType of)
export IEEEFloat.Fast.Consts (of_biasFb of_emin of_fb of_maxQ rec recOn sgnSh signBit)
export IEEEFloat.Fast.Consts (twoP biasFb.eq_1 casesOn.eq_1 ctorIdx.eq_1 emin.eq_1 fb.eq_1 fbU.eq_1 fracMask.eq_1)
export IEEEFloat.Fast.Consts (hidden.eq_1 infBits.eq_1 maxBE.eq_1 maxFin.eq_1 maxQ.eq_1 noConfusion.eq_1 noConfusionType.eq_1 of.eq_1)
export IEEEFloat.Fast.Consts (recOn.eq_1 sgnSh.eq_1 signBit.eq_1 twoP.eq_1)
end X86Float.Fast.Consts
namespace X86Float.Fast.Consts.mk
export IEEEFloat.Fast.Consts.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Fast.Consts.mk
namespace X86Float.Fast.Good
export IEEEFloat.Fast.Good (casesOn e11 e2 e_fb fb_le mk p3 p53)
export IEEEFloat.Fast.Good (p_eq rec recOn two_pow_e_fb casesOn.eq_1 recOn.eq_1)
end X86Float.Fast.Good
namespace X86Float.Format
export IEEEFloat.Format (bias.eq_1 emax.eq_1 emin.eq_1 maxBExp.eq_1 maxQuantumExp.eq_1)
end X86Float.Format
namespace X86Float.Value
export IEEEFloat.Value (maxFinite.eq_1)
end X86Float.Value
namespace X86Float
export IEEEFloat (encode.eq_1 encode.eq_2 encode.eq_3)
end X86Float
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Fast.Consts.biasFb.eq_def : type_of% @IEEEFloat.Fast.Consts.biasFb.eq_1 := @IEEEFloat.Fast.Consts.biasFb.eq_1
theorem X86Float.Fast.Consts.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Consts.casesOn.eq_1.{u_1} := @IEEEFloat.Fast.Consts.casesOn.eq_1.{u_1}
theorem X86Float.Fast.Consts.emin.eq_def : type_of% @IEEEFloat.Fast.Consts.emin.eq_1 := @IEEEFloat.Fast.Consts.emin.eq_1
theorem X86Float.Fast.Consts.fb.eq_def : type_of% @IEEEFloat.Fast.Consts.fb.eq_1 := @IEEEFloat.Fast.Consts.fb.eq_1
theorem X86Float.Fast.Consts.fbU.eq_def : type_of% @IEEEFloat.Fast.Consts.fbU.eq_1 := @IEEEFloat.Fast.Consts.fbU.eq_1
theorem X86Float.Fast.Consts.fracMask.eq_def : type_of% @IEEEFloat.Fast.Consts.fracMask.eq_1 := @IEEEFloat.Fast.Consts.fracMask.eq_1
theorem X86Float.Fast.Consts.hidden.eq_def : type_of% @IEEEFloat.Fast.Consts.hidden.eq_1 := @IEEEFloat.Fast.Consts.hidden.eq_1
theorem X86Float.Fast.Consts.infBits.eq_def : type_of% @IEEEFloat.Fast.Consts.infBits.eq_1 := @IEEEFloat.Fast.Consts.infBits.eq_1
theorem X86Float.Fast.Consts.maxBE.eq_def : type_of% @IEEEFloat.Fast.Consts.maxBE.eq_1 := @IEEEFloat.Fast.Consts.maxBE.eq_1
theorem X86Float.Fast.Consts.maxFin.eq_def : type_of% @IEEEFloat.Fast.Consts.maxFin.eq_1 := @IEEEFloat.Fast.Consts.maxFin.eq_1
theorem X86Float.Fast.Consts.maxQ.eq_def : type_of% @IEEEFloat.Fast.Consts.maxQ.eq_1 := @IEEEFloat.Fast.Consts.maxQ.eq_1
theorem X86Float.Fast.Consts.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Consts.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Fast.Consts.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Fast.Consts.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Consts.noConfusion.eq_1.{u_1} := @IEEEFloat.Fast.Consts.noConfusion.eq_1.{u_1}
theorem X86Float.Fast.Consts.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Consts.noConfusionType.eq_1.{u_1} := @IEEEFloat.Fast.Consts.noConfusionType.eq_1.{u_1}
theorem X86Float.Fast.Consts.of.eq_def : type_of% @IEEEFloat.Fast.Consts.of.eq_1 := @IEEEFloat.Fast.Consts.of.eq_1
theorem X86Float.Fast.Consts.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Consts.recOn.eq_1.{u_1} := @IEEEFloat.Fast.Consts.recOn.eq_1.{u_1}
theorem X86Float.Fast.Consts.sgnSh.eq_def : type_of% @IEEEFloat.Fast.Consts.sgnSh.eq_1 := @IEEEFloat.Fast.Consts.sgnSh.eq_1
theorem X86Float.Fast.Consts.signBit.eq_def : type_of% @IEEEFloat.Fast.Consts.signBit.eq_1 := @IEEEFloat.Fast.Consts.signBit.eq_1
theorem X86Float.Fast.Consts.twoP.eq_def : type_of% @IEEEFloat.Fast.Consts.twoP.eq_1 := @IEEEFloat.Fast.Consts.twoP.eq_1
theorem X86Float.Fast.Good.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Good.casesOn.eq_1.{u_1} := @IEEEFloat.Fast.Good.casesOn.eq_1.{u_1}
theorem X86Float.Fast.Good.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Fast.Good.recOn.eq_1.{u_1} := @IEEEFloat.Fast.Good.recOn.eq_1.{u_1}
theorem X86Float.Fast.normRound.eq_def : type_of% @IEEEFloat.Fast.normRound.eq_1 := @IEEEFloat.Fast.normRound.eq_1
theorem X86Float.Fast.roundCore.eq_def : type_of% @IEEEFloat.Fast.roundCore.eq_1 := @IEEEFloat.Fast.roundCore.eq_1
theorem X86Float.Fast.shiftRound.eq_def : type_of% @IEEEFloat.Fast.shiftRound.eq_1 := @IEEEFloat.Fast.shiftRound.eq_1
theorem X86Float.Fast.shiftRoundInt.eq_def : type_of% @IEEEFloat.Fast.shiftRoundInt.eq_1 := @IEEEFloat.Fast.shiftRoundInt.eq_1
set_option linter.unusedVariables false in theorem X86Float.Fast.Consts.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Nat (IEEEFloat.Fast.Consts.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Fast.overflowBits.eq_def : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool),   @Eq.{1} UInt64 (IEEEFloat.Fast.overflowBits b_0 b_1 b_2)     (IEEEFloat.Fast.overflowBits.match_1.{1} (fun (b_3 : IEEEFloat.RoundingMode) => UInt64) b_1       (fun (b_3 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)             (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.infBits b_0))           (IEEEFloat.Fast.Consts.infBits b_0))       (fun (b_3 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)             (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.infBits b_0))           (IEEEFloat.Fast.Consts.infBits b_0))       (fun (b_3 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)             (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.maxFin b_0))           (IEEEFloat.Fast.Consts.maxFin b_0))       (fun (b_3 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)             (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.maxFin b_0))           (IEEEFloat.Fast.Consts.maxFin b_0))       (fun (b_3 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)             (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.maxFin b_0))           (IEEEFloat.Fast.Consts.infBits b_0))       fun (b_3 : Unit) =>       @ite.{1} UInt64 (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)         (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64)           (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.infBits b_0))         (IEEEFloat.Fast.Consts.maxFin b_0)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Fast.pick.eq_def : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : UInt64) (b_3 b_4 b_5 : Bool),   @Eq.{1} UInt64 (IEEEFloat.Fast.pick b_0 b_1 b_2 b_3 b_4 b_5)     (IEEEFloat.Fast.pick.match_1.{1} (fun (b_6 : IEEEFloat.RoundingMode) => UInt64) b_0       (fun (b_6 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_3 Bool.true) (instDecidableEqBool b_3 Bool.true) b_2           (@ite.{1} UInt64 (@Eq.{1} Bool b_4 Bool.true) (instDecidableEqBool b_4 Bool.true)             (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2               (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))             (@ite.{1} UInt64               (@Eq.{1} UInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 0) (@UInt64.instOfNat (nat_lit 0))))               (instDecidableEqUInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 0) (@UInt64.instOfNat (nat_lit 0))))               b_2               (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2                 (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))))       (fun (b_6 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool b_3 Bool.true) (instDecidableEqBool b_3 Bool.true) b_2           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))       (fun (b_6 : Unit) => b_2)       (fun (b_6 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool (Bool.or b_5 b_1) Bool.true) (instDecidableEqBool (Bool.or b_5 b_1) Bool.true) b_2           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))       (fun (b_6 : Unit) =>         @ite.{1} UInt64 (@Eq.{1} Bool (Bool.or b_5 (Bool.not b_1)) Bool.true)           (instDecidableEqBool (Bool.or b_5 (Bool.not b_1)) Bool.true) b_2           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))       fun (b_6 : Unit) =>       @ite.{1} UInt64         (@Eq.{1} Bool           (Bool.or b_5             (@Decidable.decide               (@Eq.{1} UInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))               (instDecidableEqUInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))))           Bool.true)         (instDecidableEqBool           (Bool.or b_5             (@Decidable.decide               (@Eq.{1} UInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))               (instDecidableEqUInt64                 (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_2                   (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))                 (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))))           Bool.true)         b_2         (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_2           (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))) := by intros; rfl
-- END GENERATED ALIASES

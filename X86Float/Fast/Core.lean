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
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.biasFb.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Int (IEEEFloat.Fast.Consts.biasFb b_0) (IEEEFloat.Fast.Consts.biasFb b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.biasFb); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Fast.Consts → Sort u_1} (b_1 : IEEEFloat.Fast.Consts)   (b_2 :     (b_2 : Nat) →       (b_3 : UInt64) →         (b_4 b_5 b_6 : Int) →           (b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14 : UInt64) →             b_0 (IEEEFloat.Fast.Consts.mk b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Fast.Consts.casesOn.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Fast.Consts.casesOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.Consts.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Nat (IEEEFloat.Fast.Consts.ctorIdx b_0) (IEEEFloat.Fast.Consts.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.emin.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Int (IEEEFloat.Fast.Consts.emin b_0) (IEEEFloat.Fast.Consts.emin b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.emin); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.fb.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Nat (IEEEFloat.Fast.Consts.fb b_0) (IEEEFloat.Fast.Consts.fb b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.fb); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.fbU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.fbU b_0) (IEEEFloat.Fast.Consts.fbU b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.fbU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.fracMask.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts),   @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.fracMask b_0) (IEEEFloat.Fast.Consts.fracMask b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.fracMask); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.hidden.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.hidden b_0) (IEEEFloat.Fast.Consts.hidden b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.hidden); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.infBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.infBits b_0) (IEEEFloat.Fast.Consts.infBits b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.infBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.maxBE.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.maxBE b_0) (IEEEFloat.Fast.Consts.maxBE b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.maxBE); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.maxFin.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.maxFin b_0) (IEEEFloat.Fast.Consts.maxFin b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.maxFin); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.maxQ.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} Int (IEEEFloat.Fast.Consts.maxQ b_0) (IEEEFloat.Fast.Consts.maxQ b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.maxQ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 : Nat} {b_2 : UInt64} {b_3 b_4 b_5 : Int} {b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 : UInt64}   {b_14 : Nat} {b_15 : UInt64} {b_16 b_17 b_18 : Int} {b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26 : UInt64}   (b_27 :     @Eq.{1} IEEEFloat.Fast.Consts (IEEEFloat.Fast.Consts.mk b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13)       (IEEEFloat.Fast.Consts.mk b_14 b_15 b_16 b_17 b_18 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26))   (b_28 :     @Eq.{1} Nat b_1 b_14 →       @Eq.{1} UInt64 b_2 b_15 →         @Eq.{1} Int b_3 b_16 →           @Eq.{1} Int b_4 b_17 →             @Eq.{1} Int b_5 b_18 →               @Eq.{1} UInt64 b_6 b_19 →                 @Eq.{1} UInt64 b_7 b_20 →                   @Eq.{1} UInt64 b_8 b_21 →                     @Eq.{1} UInt64 b_9 b_22 →                       @Eq.{1} UInt64 b_10 b_23 →                         @Eq.{1} UInt64 b_11 b_24 → @Eq.{1} UInt64 b_12 b_25 → @Eq.{1} UInt64 b_13 b_26 → b_0),   @Eq.{u_1} b_0     (@IEEEFloat.Fast.Consts.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14 b_15       b_16 b_17 b_18 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26 b_27 b_28)     (@IEEEFloat.Fast.Consts.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14 b_15       b_16 b_17 b_18 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26 b_27 b_28) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14 b_15 b_16 b_17 b_18 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_26 b_27 b_28; rhs; delta IEEEFloat.Fast.Consts.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Fast.Consts} (b_3 : @Eq.{1} IEEEFloat.Fast.Consts b_1 b_2),   @Eq.{u_1} (IEEEFloat.Fast.Consts.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.Fast.Consts.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Fast.Consts.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Fast.Consts.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Fast.Consts),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Fast.Consts.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Fast.Consts.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.Consts.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.of.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} IEEEFloat.Fast.Consts (IEEEFloat.Fast.Consts.of b_0) (IEEEFloat.Fast.Consts.of b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.of); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Fast.Consts → Sort u_1} (b_1 : IEEEFloat.Fast.Consts)   (b_2 :     (b_2 : Nat) →       (b_3 : UInt64) →         (b_4 b_5 b_6 : Int) →           (b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14 : UInt64) →             b_0 (IEEEFloat.Fast.Consts.mk b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Fast.Consts.recOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Fast.Consts.recOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.Consts.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.sgnSh.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.sgnSh b_0) (IEEEFloat.Fast.Consts.sgnSh b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.sgnSh); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.signBit.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.signBit b_0) (IEEEFloat.Fast.Consts.signBit b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.signBit); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Consts.twoP.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts), @Eq.{1} UInt64 (IEEEFloat.Fast.Consts.twoP b_0) (IEEEFloat.Fast.Consts.twoP b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Fast.Consts.twoP); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Good.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Format} {b_1 : IEEEFloat.Fast.Good b_0 → Sort u_1} (b_2 : IEEEFloat.Fast.Good b_0)   (b_3 :     (b_3 : @LE.le.{0} Nat _ (@OfNat.ofNat.{0} Nat (nat_lit 2) _) (IEEEFloat.Format.e b_0)) →       (b_4 : @LE.le.{0} Nat _ (@OfNat.ofNat.{0} Nat (nat_lit 3) _) (IEEEFloat.Format.p b_0)) →         (b_5 : @LE.le.{0} Nat _ (IEEEFloat.Format.e b_0) (@OfNat.ofNat.{0} Nat (nat_lit 11) _)) →           (b_6 : @LE.le.{0} Nat _ (IEEEFloat.Format.p b_0) (@OfNat.ofNat.{0} Nat (nat_lit 53) _)) →             b_1 (@IEEEFloat.Fast.Good.mk b_0 b_3 b_4 b_5 b_6)),   @Eq.{u_1} (b_1 b_2) (@IEEEFloat.Fast.Good.casesOn.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Fast.Good.casesOn.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Fast.Good.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.Good.recOn.eq_def.{u_1} : type_of% (by have h : @Eq.{imax (u_1 + 1) u_1}   ({b_0 : IEEEFloat.Format} →     {b_1 : IEEEFloat.Fast.Good b_0 → Sort u_1} →       (b_2 : IEEEFloat.Fast.Good b_0) →         ((b_3 : @LE.le.{0} Nat _ (@OfNat.ofNat.{0} Nat (nat_lit 2) _) (IEEEFloat.Format.e b_0)) →             (b_4 : @LE.le.{0} Nat _ (@OfNat.ofNat.{0} Nat (nat_lit 3) _) (IEEEFloat.Format.p b_0)) →               (b_5 : @LE.le.{0} Nat _ (IEEEFloat.Format.e b_0) (@OfNat.ofNat.{0} Nat (nat_lit 11) _)) →                 (b_6 : @LE.le.{0} Nat _ (IEEEFloat.Format.p b_0) (@OfNat.ofNat.{0} Nat (nat_lit 53) _)) →                   b_1 (@IEEEFloat.Fast.Good.mk b_0 b_3 b_4 b_5 b_6)) →           b_1 b_2)   @IEEEFloat.Fast.Good.recOn.{u_1} @IEEEFloat.Fast.Good.recOn.{u_1} := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Fast.Good.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.normRound.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 : UInt64) (b_4 : Nat),   @Eq.{1} (Prod.{0, 0} UInt64 Bool) (IEEEFloat.Fast.normRound b_0 b_1 b_2 b_3 b_4)     (IEEEFloat.Fast.normRound b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Fast.normRound); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.overflowBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool),   @Eq.{1} UInt64 (IEEEFloat.Fast.overflowBits b_0 b_1 b_2) (IEEEFloat.Fast.overflowBits b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.overflowBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.pick.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : UInt64) (b_3 b_4 b_5 : Bool),   @Eq.{1} UInt64 (IEEEFloat.Fast.pick b_0 b_1 b_2 b_3 b_4 b_5) (IEEEFloat.Fast.pick b_0 b_1 b_2 b_3 b_4 b_5) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5; rhs; delta IEEEFloat.Fast.pick); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.roundCore.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool) (b_3 : UInt64) (b_4 : Int),   @Eq.{1} (Prod.{0, 0} UInt64 IEEEFloat.Flags) (IEEEFloat.Fast.roundCore b_0 b_1 b_2 b_3 b_4)     (IEEEFloat.Fast.roundCore b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.Fast.roundCore); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.shiftRound.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : UInt64) (b_3 : Nat),   @Eq.{1} (Prod.{0, 0} UInt64 Bool) (IEEEFloat.Fast.shiftRound b_0 b_1 b_2 b_3)     (IEEEFloat.Fast.shiftRound b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Fast.shiftRound); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.shiftRoundInt.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : UInt64) (b_3 : Int),   @Eq.{1} (Prod.{0, 0} UInt64 Bool) (IEEEFloat.Fast.shiftRoundInt b_0 b_1 b_2 b_3)     (IEEEFloat.Fast.shiftRoundInt b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Fast.shiftRoundInt); exact @h) := by intros; rfl
-- END GENERATED ALIASES

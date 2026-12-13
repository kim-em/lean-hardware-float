/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.Monotone
public import X86Float.Theory.Characterisation

@[expose] public section

/-! The pre-split module `X86Float.Theory.Monotone`: its architecture-neutral content is in `IEEEFloat.Theory.Monotone`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Value.toExt.eq_1
  have := @IEEEFloat.Value.toExt.eq_2
  have := @IEEEFloat.Value.toExt.eq_3
  have := @IEEEFloat.Value.toExt.eq_4
  have := @IEEEFloat.ExtRat.casesOn.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorElim.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorElimType.eq_1.{0}
  have := @IEEEFloat.ExtRat.ctorIdx.eq_1
  have := @IEEEFloat.ExtRat.fin.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.fin.noConfusion.eq_1.{0}
  have := @IEEEFloat.ExtRat.instLE.eq_1
  have := @IEEEFloat.ExtRat.le.eq_1
  have := @IEEEFloat.ExtRat.le.eq_2
  have := @IEEEFloat.ExtRat.le.eq_3
  have := @IEEEFloat.ExtRat.le.eq_4
  have := @IEEEFloat.ExtRat.le.eq_def
  have := @IEEEFloat.ExtRat.negInf.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.noConfusion.eq_1.{0}
  have := @IEEEFloat.ExtRat.noConfusionType.eq_1.{0}
  have := @IEEEFloat.ExtRat.posInf.elim.eq_1.{0}
  have := @IEEEFloat.ExtRat.recOn.eq_1.{0}
  have := @IEEEFloat.Grid.clampExt.eq_1
  have := @IEEEFloat.Grid.rnd.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_1
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_2
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_3
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_4
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_5
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_6
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_7
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_8
  have := @IEEEFloat.instDecidableEqExtRat.decEq.eq_9
  have := @IEEEFloat.instReprExtRat.eq_1
  trivial
namespace X86Float
export IEEEFloat (ExtRat instDecidableEqExtRat instReprExtRat round_mono round_toRat?_mono instDecidableEqExtRat.eq_1 instReprExtRat.eq_1)
end X86Float
namespace X86Float.ExtRat
export IEEEFloat.ExtRat (casesOn ctorElim ctorElimType ctorIdx fin fin_le_fin instLE le)
export IEEEFloat.ExtRat (le_refl le_trans negInf noConfusion noConfusionType posInf rec recOn)
export IEEEFloat.ExtRat (casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 instLE.eq_1 le.eq_1 le.eq_2 le.eq_3)
export IEEEFloat.ExtRat (le.eq_4 le.eq_def noConfusion.eq_1 noConfusionType.eq_1 recOn.eq_1)
end X86Float.ExtRat
namespace X86Float.ExtRat.fin
export IEEEFloat.ExtRat.fin (elim inj injEq noConfusion sizeOf_spec elim.eq_1 noConfusion.eq_1)
end X86Float.ExtRat.fin
namespace X86Float.ExtRat.negInf
export IEEEFloat.ExtRat.negInf (elim sizeOf_spec elim.eq_1)
end X86Float.ExtRat.negInf
namespace X86Float.ExtRat.posInf
export IEEEFloat.ExtRat.posInf (elim sizeOf_spec elim.eq_1)
end X86Float.ExtRat.posInf
namespace X86Float.Grid
export IEEEFloat.Grid (clampExt clampExt_mono lo_le_rmag rmag_le_hi rmag_mono rnd rnd_mono round_toExt)
export IEEEFloat.Grid (same_cell clampExt.eq_1 rnd.eq_1)
end X86Float.Grid
namespace X86Float.Value
export IEEEFloat.Value (toExt toExt_of_toRat? toExt.eq_1 toExt.eq_2 toExt.eq_3 toExt.eq_4)
end X86Float.Value
namespace X86Float.instDecidableEqExtRat
export IEEEFloat.instDecidableEqExtRat (decEq decEq.eq_1 decEq.eq_2 decEq.eq_3 decEq.eq_4 decEq.eq_5 decEq.eq_6 decEq.eq_7)
export IEEEFloat.instDecidableEqExtRat (decEq.eq_8 decEq.eq_9)
end X86Float.instDecidableEqExtRat
namespace X86Float.instReprExtRat
export IEEEFloat.instReprExtRat (repr)
end X86Float.instReprExtRat
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.ExtRat.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.casesOn.eq_1.{u_1} := @IEEEFloat.ExtRat.casesOn.eq_1.{u_1}
theorem X86Float.ExtRat.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.ctorElim.eq_1.{u_1} := @IEEEFloat.ExtRat.ctorElim.eq_1.{u_1}
theorem X86Float.ExtRat.fin.elim.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.fin.elim.eq_1.{u_1} := @IEEEFloat.ExtRat.fin.elim.eq_1.{u_1}
theorem X86Float.ExtRat.fin.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.fin.noConfusion.eq_1.{u_1} := @IEEEFloat.ExtRat.fin.noConfusion.eq_1.{u_1}
theorem X86Float.ExtRat.instLE.eq_def : type_of% @IEEEFloat.ExtRat.instLE.eq_1 := @IEEEFloat.ExtRat.instLE.eq_1
theorem X86Float.ExtRat.negInf.elim.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.negInf.elim.eq_1.{u_1} := @IEEEFloat.ExtRat.negInf.elim.eq_1.{u_1}
theorem X86Float.ExtRat.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.noConfusion.eq_1.{u_1} := @IEEEFloat.ExtRat.noConfusion.eq_1.{u_1}
theorem X86Float.ExtRat.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.noConfusionType.eq_1.{u_1} := @IEEEFloat.ExtRat.noConfusionType.eq_1.{u_1}
theorem X86Float.ExtRat.posInf.elim.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.posInf.elim.eq_1.{u_1} := @IEEEFloat.ExtRat.posInf.elim.eq_1.{u_1}
theorem X86Float.ExtRat.recOn.eq_def.{u_1} : type_of% @IEEEFloat.ExtRat.recOn.eq_1.{u_1} := @IEEEFloat.ExtRat.recOn.eq_1.{u_1}
theorem X86Float.Grid.clampExt.eq_def : type_of% @IEEEFloat.Grid.clampExt.eq_1 := @IEEEFloat.Grid.clampExt.eq_1
theorem X86Float.Grid.rnd.eq_def : type_of% @IEEEFloat.Grid.rnd.eq_1 := @IEEEFloat.Grid.rnd.eq_1
theorem X86Float.instDecidableEqExtRat.eq_def : type_of% @IEEEFloat.instDecidableEqExtRat.eq_1 := @IEEEFloat.instDecidableEqExtRat.eq_1
theorem X86Float.instReprExtRat.eq_def : type_of% @IEEEFloat.instReprExtRat.eq_1 := @IEEEFloat.instReprExtRat.eq_1
set_option linter.unusedVariables false in theorem X86Float.ExtRat.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.ExtRat → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.ExtRat.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0)) (PULift.{u, u} (b_0 IEEEFloat.ExtRat.negInf))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1))         (PULift.{u, u} ((b_2 : Rat) → b_0 (IEEEFloat.ExtRat.fin b_2))) (PULift.{u, u} (b_0 IEEEFloat.ExtRat.posInf)))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.ExtRat.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.ExtRat),   @Eq.{1} Nat (IEEEFloat.ExtRat.ctorIdx b_0)     (@IEEEFloat.ExtRat.casesOn.{1} (fun (b_1 : IEEEFloat.ExtRat) => Nat) b_0 (nat_lit 0) (fun (b_1 : Rat) => nat_lit 1)       (nat_lit 2)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.Value.toExt.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} IEEEFloat.ExtRat (@IEEEFloat.Value.toExt b_0 b_1)     (@IEEEFloat.Value.toExt.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => IEEEFloat.ExtRat) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) =>         IEEEFloat.ExtRat.fin (@IEEEFloat.Value.rat b_0 (@IEEEFloat.Value.finite b_0 b_2 b_3 b_4)))       (fun (b_2 : Unit) => IEEEFloat.ExtRat.negInf) (fun (b_2 : Unit) => IEEEFloat.ExtRat.posInf)       fun (b_2 : Bool) (b_3 : Nat) =>       IEEEFloat.ExtRat.fin (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqExtRat.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.ExtRat),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.ExtRat b_0 b_1)) (IEEEFloat.instDecidableEqExtRat.decEq b_0 b_1)     (IEEEFloat.instDecidableEqExtRat.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.ExtRat) => Decidable (@Eq.{1} IEEEFloat.ExtRat b_2 b_3)) b_0 b_1       (fun (b_2 : Unit) =>         @Decidable.isTrue (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.negInf IEEEFloat.ExtRat.negInf)           (@rfl.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.negInf))       (fun (b_2 : Rat) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.negInf (IEEEFloat.ExtRat.fin b_2))           (IEEEFloat.instDecidableEqExtRat.decEq._proof_3 b_2))       (fun (b_2 : Unit) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.negInf IEEEFloat.ExtRat.posInf)           IEEEFloat.instDecidableEqExtRat.decEq._proof_4)       (fun (b_2 : Rat) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) IEEEFloat.ExtRat.negInf)           (IEEEFloat.instDecidableEqExtRat.decEq._proof_5 b_2))       (fun (b_2 b_3 : Rat) =>         @dite.{1} (Decidable (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) (IEEEFloat.ExtRat.fin b_3)))           (@Eq.{1} Rat b_2 b_3) (instDecidableEqRat b_2 b_3)           (fun (b_4 : @Eq.{1} Rat b_2 b_3) =>             @Eq.ndrec.{1, 1} Rat b_2               (fun (b_5 : Rat) =>                 Decidable (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) (IEEEFloat.ExtRat.fin b_5)))               (@Decidable.isTrue (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) (IEEEFloat.ExtRat.fin b_2))                 (IEEEFloat.instDecidableEqExtRat.decEq._proof_1 b_2))               b_3 b_4)           fun (b_4 : Not (@Eq.{1} Rat b_2 b_3)) =>           @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) (IEEEFloat.ExtRat.fin b_3))             (IEEEFloat.instDecidableEqExtRat.decEq._proof_6 b_2 b_3 b_4))       (fun (b_2 : Rat) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat (IEEEFloat.ExtRat.fin b_2) IEEEFloat.ExtRat.posInf)           (IEEEFloat.instDecidableEqExtRat.decEq._proof_7 b_2))       (fun (b_2 : Unit) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.posInf IEEEFloat.ExtRat.negInf)           IEEEFloat.instDecidableEqExtRat.decEq._proof_8)       (fun (b_2 : Rat) =>         @Decidable.isFalse (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.posInf (IEEEFloat.ExtRat.fin b_2))           (IEEEFloat.instDecidableEqExtRat.decEq._proof_9 b_2))       fun (b_2 : Unit) =>       @Decidable.isTrue (@Eq.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.posInf IEEEFloat.ExtRat.posInf)         (@rfl.{1} IEEEFloat.ExtRat IEEEFloat.ExtRat.posInf)) := by intros; rfl
-- END GENERATED ALIASES

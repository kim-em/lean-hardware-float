/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round
public import X86Float.Spec.Value

@[expose] public section

/-! The pre-split module `X86Float.Spec.Round`: its architecture-neutral content is in `IEEEFloat.Spec.Round`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones.  The MXCSR encoding of the flags, `Flags.toNat`/`ofNat`, is x86-specific and stays here. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Format.maxQuantumExp.eq_1
  have := @IEEEFloat.overflowValue.eq_1
  have := @IEEEFloat.overflowValue.eq_2
  have := @IEEEFloat.overflowValue.eq_3
  have := @IEEEFloat.overflowValue.eq_4
  have := @IEEEFloat.overflowValue.eq_5
  have := @IEEEFloat.overflowValue.eq_6
  have := @IEEEFloat.round.eq_1
  have := @IEEEFloat.roundBits.eq_1
  have := @IEEEFloat.roundToInt.eq_1
  have := @IEEEFloat.roundToInt.eq_2
  have := @IEEEFloat.roundToInt.eq_3
  have := @IEEEFloat.roundToInt.eq_4
  have := @IEEEFloat.roundToInt.eq_5
  have := @IEEEFloat.roundToInt.eq_6
  have := @IEEEFloat.Flags.casesOn.eq_1.{0}
  have := @IEEEFloat.Flags.ctorIdx.eq_1
  have := @IEEEFloat.Flags.denormal.eq_1
  have := @IEEEFloat.Flags.divByZero.eq_1
  have := @IEEEFloat.Flags.instOrOp.eq_1
  have := @IEEEFloat.Flags.invalid.eq_1
  have := @IEEEFloat.Flags.mk.noConfusion.eq_1.{0}
  have := @IEEEFloat.Flags.noConfusion.eq_1.{0}
  have := @IEEEFloat.Flags.noConfusionType.eq_1.{0}
  have := @IEEEFloat.Flags.none.eq_1
  have := @IEEEFloat.Flags.overflow.eq_1
  have := @IEEEFloat.Flags.precision.eq_1
  have := @IEEEFloat.Flags.recOn.eq_1.{0}
  have := @IEEEFloat.Flags.underflow.eq_1
  have := @IEEEFloat.Format.quantumExp.eq_1
  have := @IEEEFloat.Rat'.log2.eq_1
  have := @IEEEFloat.RoundingMode.casesOn.eq_1.{0}
  have := @IEEEFloat.RoundingMode.ctorElim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.ctorElimType.eq_1.{0}
  have := @IEEEFloat.RoundingMode.ctorIdx.eq_1
  have := @IEEEFloat.RoundingMode.down.elim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.nearestAway.elim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.nearestEven.elim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.noConfusion.eq_1.{0}
  have := @IEEEFloat.RoundingMode.noConfusionType.eq_1.{0}
  have := @IEEEFloat.RoundingMode.odd.elim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.ofNat.eq_1
  have := @IEEEFloat.RoundingMode.recOn.eq_1.{0}
  have := @IEEEFloat.RoundingMode.towardZero.elim.eq_1.{0}
  have := @IEEEFloat.RoundingMode.up.elim.eq_1.{0}
  have := @IEEEFloat.instDecidableEqFlags.eq_1
  have := @IEEEFloat.instDecidableEqFlags.decEq.eq_1
  have := @IEEEFloat.instDecidableEqRoundingMode.eq_1
  have := @IEEEFloat.instInhabitedFlags.eq_1
  have := @IEEEFloat.instInhabitedFlags.default.eq_1
  have := @IEEEFloat.instInhabitedRoundingMode.eq_1
  have := @IEEEFloat.instInhabitedRoundingMode.default.eq_1
  have := @IEEEFloat.instReprFlags.eq_1
  have := @IEEEFloat.instReprRoundingMode.eq_1
  have := @IEEEFloat.isTiny.eq_1
  trivial
namespace X86Float
export IEEEFloat (Flags RoundingMode instDecidableEqFlags instDecidableEqRoundingMode instInhabitedFlags instInhabitedRoundingMode instReprFlags instReprRoundingMode)
export IEEEFloat (isTiny overflowValue round roundBits roundToInt overflowValue.eq_1 overflowValue.eq_2 overflowValue.eq_3)
export IEEEFloat (overflowValue.eq_4 overflowValue.eq_5 overflowValue.eq_6 round.eq_1 roundBits.eq_1 roundToInt.eq_1 roundToInt.eq_2 roundToInt.eq_3)
export IEEEFloat (roundToInt.eq_4 roundToInt.eq_5 roundToInt.eq_6 instDecidableEqFlags.eq_1 instDecidableEqRoundingMode.eq_1 instInhabitedFlags.eq_1 instInhabitedRoundingMode.eq_1 instReprFlags.eq_1)
export IEEEFloat (instReprRoundingMode.eq_1 isTiny.eq_1)
end X86Float
namespace X86Float.Flags
export IEEEFloat.Flags (casesOn ctorIdx denormal divByZero instOrOp invalid mk noConfusion)
export IEEEFloat.Flags (noConfusionType none overflow precision rec recOn underflow casesOn.eq_1)
export IEEEFloat.Flags (ctorIdx.eq_1 denormal.eq_1 divByZero.eq_1 instOrOp.eq_1 invalid.eq_1 noConfusion.eq_1 noConfusionType.eq_1 none.eq_1)
export IEEEFloat.Flags (overflow.eq_1 precision.eq_1 recOn.eq_1 underflow.eq_1)
end X86Float.Flags
namespace X86Float.Flags.mk
export IEEEFloat.Flags.mk (inj injEq noConfusion sizeOf_spec noConfusion.eq_1)
end X86Float.Flags.mk
namespace X86Float.Format
export IEEEFloat.Format (maxQuantumExp quantumExp maxQuantumExp.eq_1 quantumExp.eq_1)
end X86Float.Format
namespace X86Float.Rat'
export IEEEFloat.Rat' (log2 log2.eq_1)
end X86Float.Rat'
namespace X86Float.RoundingMode
export IEEEFloat.RoundingMode (casesOn ctorElim ctorElimType ctorIdx down nearestAway nearestEven noConfusion)
export IEEEFloat.RoundingMode (noConfusionType odd ofNat ofNat_ctorIdx rec recOn towardZero up)
export IEEEFloat.RoundingMode (casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1 recOn.eq_1)
end X86Float.RoundingMode
namespace X86Float.RoundingMode.down
export IEEEFloat.RoundingMode.down (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.down
namespace X86Float.RoundingMode.nearestAway
export IEEEFloat.RoundingMode.nearestAway (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.nearestAway
namespace X86Float.RoundingMode.nearestEven
export IEEEFloat.RoundingMode.nearestEven (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.nearestEven
namespace X86Float.RoundingMode.odd
export IEEEFloat.RoundingMode.odd (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.odd
namespace X86Float.RoundingMode.towardZero
export IEEEFloat.RoundingMode.towardZero (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.towardZero
namespace X86Float.RoundingMode.up
export IEEEFloat.RoundingMode.up (elim sizeOf_spec elim.eq_1)
end X86Float.RoundingMode.up
namespace X86Float.instDecidableEqFlags
export IEEEFloat.instDecidableEqFlags (decEq decEq.eq_1)
end X86Float.instDecidableEqFlags
namespace X86Float.instInhabitedFlags
export IEEEFloat.instInhabitedFlags (default default.eq_1)
end X86Float.instInhabitedFlags
namespace X86Float.instInhabitedRoundingMode
export IEEEFloat.instInhabitedRoundingMode (default default.eq_1)
end X86Float.instInhabitedRoundingMode
namespace X86Float.instReprFlags
export IEEEFloat.instReprFlags (repr)
end X86Float.instReprFlags
namespace X86Float.instReprRoundingMode
export IEEEFloat.instReprRoundingMode (repr)
end X86Float.instReprRoundingMode
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Flags.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.Flags.casesOn.eq_1.{u_1} := @IEEEFloat.Flags.casesOn.eq_1.{u_1}
theorem X86Float.Flags.denormal.eq_def : type_of% @IEEEFloat.Flags.denormal.eq_1 := @IEEEFloat.Flags.denormal.eq_1
theorem X86Float.Flags.divByZero.eq_def : type_of% @IEEEFloat.Flags.divByZero.eq_1 := @IEEEFloat.Flags.divByZero.eq_1
theorem X86Float.Flags.instOrOp.eq_def : type_of% @IEEEFloat.Flags.instOrOp.eq_1 := @IEEEFloat.Flags.instOrOp.eq_1
theorem X86Float.Flags.invalid.eq_def : type_of% @IEEEFloat.Flags.invalid.eq_1 := @IEEEFloat.Flags.invalid.eq_1
theorem X86Float.Flags.mk.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Flags.mk.noConfusion.eq_1.{u_1} := @IEEEFloat.Flags.mk.noConfusion.eq_1.{u_1}
theorem X86Float.Flags.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.Flags.noConfusion.eq_1.{u_1} := @IEEEFloat.Flags.noConfusion.eq_1.{u_1}
theorem X86Float.Flags.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.Flags.noConfusionType.eq_1.{u_1} := @IEEEFloat.Flags.noConfusionType.eq_1.{u_1}
theorem X86Float.Flags.none.eq_def : type_of% @IEEEFloat.Flags.none.eq_1 := @IEEEFloat.Flags.none.eq_1
theorem X86Float.Flags.overflow.eq_def : type_of% @IEEEFloat.Flags.overflow.eq_1 := @IEEEFloat.Flags.overflow.eq_1
theorem X86Float.Flags.precision.eq_def : type_of% @IEEEFloat.Flags.precision.eq_1 := @IEEEFloat.Flags.precision.eq_1
theorem X86Float.Flags.recOn.eq_def.{u_1} : type_of% @IEEEFloat.Flags.recOn.eq_1.{u_1} := @IEEEFloat.Flags.recOn.eq_1.{u_1}
theorem X86Float.Flags.underflow.eq_def : type_of% @IEEEFloat.Flags.underflow.eq_1 := @IEEEFloat.Flags.underflow.eq_1
theorem X86Float.Format.maxQuantumExp.eq_def : type_of% @IEEEFloat.Format.maxQuantumExp.eq_1 := @IEEEFloat.Format.maxQuantumExp.eq_1
theorem X86Float.Format.quantumExp.eq_def : type_of% @IEEEFloat.Format.quantumExp.eq_1 := @IEEEFloat.Format.quantumExp.eq_1
theorem X86Float.Rat'.log2.eq_def : type_of% @IEEEFloat.Rat'.log2.eq_1 := @IEEEFloat.Rat'.log2.eq_1
theorem X86Float.RoundingMode.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.casesOn.eq_1.{u_1} := @IEEEFloat.RoundingMode.casesOn.eq_1.{u_1}
theorem X86Float.RoundingMode.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.ctorElim.eq_1.{u_1} := @IEEEFloat.RoundingMode.ctorElim.eq_1.{u_1}
theorem X86Float.RoundingMode.down.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.down.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.down.elim.eq_1.{u_1}
theorem X86Float.RoundingMode.nearestAway.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.nearestAway.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.nearestAway.elim.eq_1.{u_1}
theorem X86Float.RoundingMode.nearestEven.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.nearestEven.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.nearestEven.elim.eq_1.{u_1}
theorem X86Float.RoundingMode.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.noConfusion.eq_1.{u_1} := @IEEEFloat.RoundingMode.noConfusion.eq_1.{u_1}
theorem X86Float.RoundingMode.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.noConfusionType.eq_1.{u_1} := @IEEEFloat.RoundingMode.noConfusionType.eq_1.{u_1}
theorem X86Float.RoundingMode.odd.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.odd.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.odd.elim.eq_1.{u_1}
theorem X86Float.RoundingMode.recOn.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.recOn.eq_1.{u_1} := @IEEEFloat.RoundingMode.recOn.eq_1.{u_1}
theorem X86Float.RoundingMode.towardZero.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.towardZero.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.towardZero.elim.eq_1.{u_1}
theorem X86Float.RoundingMode.up.elim.eq_def.{u_1} : type_of% @IEEEFloat.RoundingMode.up.elim.eq_1.{u_1} := @IEEEFloat.RoundingMode.up.elim.eq_1.{u_1}
theorem X86Float.instDecidableEqFlags.eq_def : type_of% @IEEEFloat.instDecidableEqFlags.eq_1 := @IEEEFloat.instDecidableEqFlags.eq_1
theorem X86Float.instDecidableEqRoundingMode.eq_def : type_of% @IEEEFloat.instDecidableEqRoundingMode.eq_1 := @IEEEFloat.instDecidableEqRoundingMode.eq_1
theorem X86Float.instInhabitedFlags.eq_def : type_of% @IEEEFloat.instInhabitedFlags.eq_1 := @IEEEFloat.instInhabitedFlags.eq_1
theorem X86Float.instInhabitedFlags.default.eq_def : type_of% @IEEEFloat.instInhabitedFlags.default.eq_1 := @IEEEFloat.instInhabitedFlags.default.eq_1
theorem X86Float.instInhabitedRoundingMode.eq_def : type_of% @IEEEFloat.instInhabitedRoundingMode.eq_1 := @IEEEFloat.instInhabitedRoundingMode.eq_1
theorem X86Float.instInhabitedRoundingMode.default.eq_def : type_of% @IEEEFloat.instInhabitedRoundingMode.default.eq_1 := @IEEEFloat.instInhabitedRoundingMode.default.eq_1
theorem X86Float.instReprFlags.eq_def : type_of% @IEEEFloat.instReprFlags.eq_1 := @IEEEFloat.instReprFlags.eq_1
theorem X86Float.instReprRoundingMode.eq_def : type_of% @IEEEFloat.instReprRoundingMode.eq_1 := @IEEEFloat.instReprRoundingMode.eq_1
theorem X86Float.isTiny.eq_def : type_of% @IEEEFloat.isTiny.eq_1 := @IEEEFloat.isTiny.eq_1
theorem X86Float.round.eq_def : type_of% @IEEEFloat.round.eq_1 := @IEEEFloat.round.eq_1
theorem X86Float.roundBits.eq_def : type_of% @IEEEFloat.roundBits.eq_1 := @IEEEFloat.roundBits.eq_1
set_option linter.unusedVariables false in theorem X86Float.Flags.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Nat (IEEEFloat.Flags.ctorIdx b_0) (nat_lit 0) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.RoundingMode.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.RoundingMode.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 2))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0))         (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.nearestEven))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1))           (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.nearestAway)) (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.up))))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 3))         (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.down))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 4))           (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.towardZero)) (PULift.{u, u} (b_0 IEEEFloat.RoundingMode.odd))))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.RoundingMode.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.RoundingMode),   @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_0)     (@IEEEFloat.RoundingMode.casesOn.{1} (fun (b_1 : IEEEFloat.RoundingMode) => Nat) b_0 (nat_lit 0) (nat_lit 1)       (nat_lit 2) (nat_lit 3) (nat_lit 4) (nat_lit 5)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.RoundingMode.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.RoundingMode (IEEEFloat.RoundingMode.ofNat b_0)     (@cond.{1} IEEEFloat.RoundingMode (Nat.ble b_0 (nat_lit 2))       (@cond.{1} IEEEFloat.RoundingMode (Nat.ble b_0 (nat_lit 0)) IEEEFloat.RoundingMode.nearestEven         (@cond.{1} IEEEFloat.RoundingMode (Nat.ble b_0 (nat_lit 1)) IEEEFloat.RoundingMode.nearestAway           IEEEFloat.RoundingMode.up))       (@cond.{1} IEEEFloat.RoundingMode (Nat.ble b_0 (nat_lit 3)) IEEEFloat.RoundingMode.down         (@cond.{1} IEEEFloat.RoundingMode (Nat.ble b_0 (nat_lit 4)) IEEEFloat.RoundingMode.towardZero           IEEEFloat.RoundingMode.odd))) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.instDecidableEqFlags.decEq.eq_def : ∀ (b_0 b_1 : IEEEFloat.Flags),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Flags b_0 b_1)) (IEEEFloat.instDecidableEqFlags.decEq b_0 b_1)     (IEEEFloat.instDecidableEqFlags.decEq.match_1.{1}       (fun (b_2 b_3 : IEEEFloat.Flags) => Decidable (@Eq.{1} IEEEFloat.Flags b_2 b_3)) b_0 b_1       fun (b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 : Bool) =>       @dite.{1}         (Decidable           (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)             (IEEEFloat.Flags.mk b_8 b_9 b_10 b_11 b_12 b_13)))         (@Eq.{1} Bool b_2 b_8) (instDecidableEqBool b_2 b_8)         (fun (b_14 : @Eq.{1} Bool b_2 b_8) =>           @Eq.ndrec.{1, 1} Bool b_2             (fun (b_15 : Bool) =>               Decidable                 (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                   (IEEEFloat.Flags.mk b_15 b_9 b_10 b_11 b_12 b_13)))             (@dite.{1}               (Decidable                 (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                   (IEEEFloat.Flags.mk b_2 b_9 b_10 b_11 b_12 b_13)))               (@Eq.{1} Bool b_3 b_9) (instDecidableEqBool b_3 b_9)               (fun (b_15 : @Eq.{1} Bool b_3 b_9) =>                 @Eq.ndrec.{1, 1} Bool b_3                   (fun (b_16 : Bool) =>                     Decidable                       (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                         (IEEEFloat.Flags.mk b_2 b_16 b_10 b_11 b_12 b_13)))                   (@dite.{1}                     (Decidable                       (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                         (IEEEFloat.Flags.mk b_2 b_3 b_10 b_11 b_12 b_13)))                     (@Eq.{1} Bool b_4 b_10) (instDecidableEqBool b_4 b_10)                     (fun (b_16 : @Eq.{1} Bool b_4 b_10) =>                       @Eq.ndrec.{1, 1} Bool b_4                         (fun (b_17 : Bool) =>                           Decidable                             (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                               (IEEEFloat.Flags.mk b_2 b_3 b_17 b_11 b_12 b_13)))                         (@dite.{1}                           (Decidable                             (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                               (IEEEFloat.Flags.mk b_2 b_3 b_4 b_11 b_12 b_13)))                           (@Eq.{1} Bool b_5 b_11) (instDecidableEqBool b_5 b_11)                           (fun (b_17 : @Eq.{1} Bool b_5 b_11) =>                             @Eq.ndrec.{1, 1} Bool b_5                               (fun (b_18 : Bool) =>                                 Decidable                                   (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                     (IEEEFloat.Flags.mk b_2 b_3 b_4 b_18 b_12 b_13)))                               (@dite.{1}                                 (Decidable                                   (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                     (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_12 b_13)))                                 (@Eq.{1} Bool b_6 b_12) (instDecidableEqBool b_6 b_12)                                 (fun (b_18 : @Eq.{1} Bool b_6 b_12) =>                                   @Eq.ndrec.{1, 1} Bool b_6                                     (fun (b_19 : Bool) =>                                       Decidable                                         (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                           (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_19 b_13)))                                     (@dite.{1}                                       (Decidable                                         (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                           (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_13)))                                       (@Eq.{1} Bool b_7 b_13) (instDecidableEqBool b_7 b_13)                                       (fun (b_19 : @Eq.{1} Bool b_7 b_13) =>                                         @Eq.ndrec.{1, 1} Bool b_7                                           (fun (b_20 : Bool) =>                                             Decidable                                               (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                                 (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_20)))                                           (@Decidable.isTrue                                             (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                               (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7))                                             (IEEEFloat.instDecidableEqFlags.decEq._proof_1 b_2 b_3 b_4 b_5 b_6 b_7))                                           b_13 b_19)                                       fun (b_19 : Not (@Eq.{1} Bool b_7 b_13)) =>                                       @Decidable.isFalse                                         (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                           (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_13))                                         (IEEEFloat.instDecidableEqFlags.decEq._proof_3 b_2 b_3 b_4 b_5 b_6 b_7 b_13                                           b_19))                                     b_12 b_18)                                 fun (b_18 : Not (@Eq.{1} Bool b_6 b_12)) =>                                 @Decidable.isFalse                                   (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                                     (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_12 b_13))                                   (IEEEFloat.instDecidableEqFlags.decEq._proof_4 b_2 b_3 b_4 b_5 b_6 b_7 b_12 b_13                                     b_18))                               b_11 b_17)                           fun (b_17 : Not (@Eq.{1} Bool b_5 b_11)) =>                           @Decidable.isFalse                             (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                               (IEEEFloat.Flags.mk b_2 b_3 b_4 b_11 b_12 b_13))                             (IEEEFloat.instDecidableEqFlags.decEq._proof_5 b_2 b_3 b_4 b_5 b_6 b_7 b_11 b_12 b_13 b_17))                         b_10 b_16)                     fun (b_16 : Not (@Eq.{1} Bool b_4 b_10)) =>                     @Decidable.isFalse                       (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                         (IEEEFloat.Flags.mk b_2 b_3 b_10 b_11 b_12 b_13))                       (IEEEFloat.instDecidableEqFlags.decEq._proof_6 b_2 b_3 b_4 b_5 b_6 b_7 b_10 b_11 b_12 b_13 b_16))                   b_9 b_15)               fun (b_15 : Not (@Eq.{1} Bool b_3 b_9)) =>               @Decidable.isFalse                 (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)                   (IEEEFloat.Flags.mk b_2 b_9 b_10 b_11 b_12 b_13))                 (IEEEFloat.instDecidableEqFlags.decEq._proof_7 b_2 b_3 b_4 b_5 b_6 b_7 b_9 b_10 b_11 b_12 b_13 b_15))             b_8 b_14)         fun (b_14 : Not (@Eq.{1} Bool b_2 b_8)) =>         @Decidable.isFalse           (@Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)             (IEEEFloat.Flags.mk b_8 b_9 b_10 b_11 b_12 b_13))           (IEEEFloat.instDecidableEqFlags.decEq._proof_8 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.overflowValue.eq_def : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool),   @Eq.{1} (IEEEFloat.Value b_0) (IEEEFloat.overflowValue b_0 b_1 b_2)     (IEEEFloat.overflowValue.match_1.{1} (fun (b_3 : IEEEFloat.RoundingMode) => IEEEFloat.Value b_0) b_1       (fun (b_3 : Unit) => @IEEEFloat.Value.inf b_0 b_2) (fun (b_3 : Unit) => @IEEEFloat.Value.inf b_0 b_2)       (fun (b_3 : Unit) => IEEEFloat.Value.maxFinite b_0 b_2) (fun (b_3 : Unit) => IEEEFloat.Value.maxFinite b_0 b_2)       (fun (b_3 : Unit) =>         @ite.{1} (IEEEFloat.Value b_0) (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)           (IEEEFloat.Value.maxFinite b_0 Bool.true) (@IEEEFloat.Value.inf b_0 Bool.false))       fun (b_3 : Unit) =>       @ite.{1} (IEEEFloat.Value b_0) (@Eq.{1} Bool b_2 Bool.true) (instDecidableEqBool b_2 Bool.true)         (@IEEEFloat.Value.inf b_0 Bool.true) (IEEEFloat.Value.maxFinite b_0 Bool.false)) := by intros; rfl
set_option linter.unusedVariables false in theorem X86Float.roundToInt.eq_def : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : Rat),   @Eq.{1} Nat (IEEEFloat.roundToInt b_0 b_1 b_2)     (have b_3 := Int.toNat (Rat.floor b_2);     have b_4 :=       @HSub.hSub.{0, 0, 0} Rat Rat Rat (@instHSub.{0} Rat Rat.instSub) b_2 (@Nat.cast.{0} Rat Rat.instNatCast b_3);     IEEEFloat.roundToInt.match_1.{1} (fun (b_5 : IEEEFloat.RoundingMode) => Nat) b_0       (fun (b_5 : Unit) =>         @ite.{1} Nat           (@LT.lt.{0} Rat Rat.instLT b_4             (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)               (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))               (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2)))))           (Rat.instDecidableLt b_4             (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)               (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))               (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2)))))           b_3           (@ite.{1} Nat             (@LT.lt.{0} Rat Rat.instLT               (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)                 (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))                 (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2))))               b_4)             (Rat.instDecidableLt               (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)                 (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))                 (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2))))               b_4)             (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3               (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))             (@ite.{1} Nat               (@Eq.{1} Nat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))               (instDecidableEqNat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))               b_3               (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3                 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))       (fun (b_5 : Unit) =>         @ite.{1} Nat           (@LT.lt.{0} Rat Rat.instLT b_4             (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)               (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))               (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2)))))           (Rat.instDecidableLt b_4             (@HDiv.hDiv.{0, 0, 0} Rat Rat Rat (@instHDiv.{0} Rat Rat.instDiv)               (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))               (@OfNat.ofNat.{0} Rat (nat_lit 2) (@Rat.instOfNat (nat_lit 2)))))           b_3           (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3             (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))       (fun (b_5 : Unit) => b_3)       (fun (b_5 : Unit) =>         @ite.{1} Nat           (@Eq.{1} Bool             (Bool.or               (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))                 (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))               b_1)             Bool.true)           (instDecidableEqBool             (Bool.or               (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))                 (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))               b_1)             Bool.true)           b_3           (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3             (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))       (fun (b_5 : Unit) =>         @ite.{1} Nat           (@Eq.{1} Bool             (Bool.or               (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))                 (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))               (Bool.not b_1))             Bool.true)           (instDecidableEqBool             (Bool.or               (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))                 (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))               (Bool.not b_1))             Bool.true)           b_3           (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3             (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))       fun (b_5 : Unit) =>       @ite.{1} Nat         (@Eq.{1} Bool           (Bool.or             (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))               (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))             (@Decidable.decide               (@Eq.{1} Nat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))               (instDecidableEqNat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))           Bool.true)         (instDecidableEqBool           (Bool.or             (@Decidable.decide (@Eq.{1} Rat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))))               (instDecidableEqRat b_4 (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0)))))             (@Decidable.decide               (@Eq.{1} Nat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))               (instDecidableEqNat                 (@HMod.hMod.{0, 0, 0} Nat Nat Nat (@instHMod.{0} Nat Nat.instMod) b_3                   (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))                 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))           Bool.true)         b_3         (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b_3           (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) := by intros; rfl
-- END GENERATED ALIASES

/-! ## The MXCSR encoding of the flags (x86-specific) -/

namespace X86Float.Flags

/-- The flags as MXCSR bits 0–5. -/
def toNat (fl : Flags) : Nat :=
  (if fl.invalid then 1 else 0) + (if fl.denormal then 2 else 0) +
  (if fl.divByZero then 4 else 0) + (if fl.overflow then 8 else 0) +
  (if fl.underflow then 16 else 0) + (if fl.precision then 32 else 0)

def ofNat (n : Nat) : Flags :=
  ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4 % 2 = 1, n / 8 % 2 = 1, n / 16 % 2 = 1, n / 32 % 2 = 1⟩

end X86Float.Flags

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Flags
export X86Float.Flags (ofNat toNat)
end IEEEFloat.Flags
-- END GENERATED METHOD ALIASES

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
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Flags.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Flags → Sort u_1} (b_1 : IEEEFloat.Flags)   (b_2 : (b_2 b_3 b_4 b_5 b_6 b_7 : Bool) → b_0 (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Flags.casesOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Flags.casesOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Flags.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Nat (IEEEFloat.Flags.ctorIdx b_0) (IEEEFloat.Flags.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.denormal.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.denormal b_0) (IEEEFloat.Flags.denormal b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.denormal); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.divByZero.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.divByZero b_0) (IEEEFloat.Flags.divByZero b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.divByZero); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.instOrOp.eq_def : type_of% (by have h : @Eq.{1} (OrOp.{0} IEEEFloat.Flags) IEEEFloat.Flags.instOrOp IEEEFloat.Flags.instOrOp := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Flags.instOrOp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.invalid.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.invalid b_0) (IEEEFloat.Flags.invalid b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.invalid); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.mk.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 : Bool}   (b_13 :     @Eq.{1} IEEEFloat.Flags (IEEEFloat.Flags.mk b_1 b_2 b_3 b_4 b_5 b_6)       (IEEEFloat.Flags.mk b_7 b_8 b_9 b_10 b_11 b_12))   (b_14 :     @Eq.{1} Bool b_1 b_7 →       @Eq.{1} Bool b_2 b_8 →         @Eq.{1} Bool b_3 b_9 → @Eq.{1} Bool b_4 b_10 → @Eq.{1} Bool b_5 b_11 → @Eq.{1} Bool b_6 b_12 → b_0),   @Eq.{u_1} b_0 (@IEEEFloat.Flags.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14)     (@IEEEFloat.Flags.mk.noConfusion.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7 b_8 b_9 b_10 b_11 b_12 b_13 b_14; rhs; delta IEEEFloat.Flags.mk.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.Flags} (b_3 : @Eq.{1} IEEEFloat.Flags b_1 b_2),   @Eq.{u_1} (IEEEFloat.Flags.noConfusionType.{u_1} b_0 b_1 b_2) (@IEEEFloat.Flags.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.Flags.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.Flags.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.Flags),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.Flags.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.Flags.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Flags.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.none.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Flags IEEEFloat.Flags.none IEEEFloat.Flags.none := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.Flags.none); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.overflow.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.overflow b_0) (IEEEFloat.Flags.overflow b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.overflow); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.precision.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.precision b_0) (IEEEFloat.Flags.precision b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.precision); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.Flags → Sort u_1} (b_1 : IEEEFloat.Flags)   (b_2 : (b_2 b_3 b_4 b_5 b_6 b_7 : Bool) → b_0 (IEEEFloat.Flags.mk b_2 b_3 b_4 b_5 b_6 b_7)),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.Flags.recOn.{u_1} b_0 b_1 b_2) (@IEEEFloat.Flags.recOn.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Flags.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Flags.underflow.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Flags), @Eq.{1} Bool (IEEEFloat.Flags.underflow b_0) (IEEEFloat.Flags.underflow b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Flags.underflow); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Format.maxQuantumExp.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format), @Eq.{1} Int (IEEEFloat.Format.maxQuantumExp b_0) (IEEEFloat.Format.maxQuantumExp b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Format.maxQuantumExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Format.quantumExp.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : Int),   @Eq.{1} Int (IEEEFloat.Format.quantumExp b_0 b_1) (IEEEFloat.Format.quantumExp b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Format.quantumExp); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Rat'.log2.eq_def : type_of% (by have h : ∀ (b_0 : Rat), @Eq.{1} Int (IEEEFloat.Rat'.log2 b_0) (IEEEFloat.Rat'.log2 b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.Rat'.log2); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.casesOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : b_0 IEEEFloat.RoundingMode.nearestEven) (b_3 : b_0 IEEEFloat.RoundingMode.nearestAway)   (b_4 : b_0 IEEEFloat.RoundingMode.up) (b_5 : b_0 IEEEFloat.RoundingMode.down)   (b_6 : b_0 IEEEFloat.RoundingMode.towardZero) (b_7 : b_0 IEEEFloat.RoundingMode.odd),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7)     (@IEEEFloat.RoundingMode.casesOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7; rhs; delta IEEEFloat.RoundingMode.casesOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.ctorElim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : Nat) (b_2 : IEEEFloat.RoundingMode)   (b_3 : @Eq.{1} Nat b_1 (IEEEFloat.RoundingMode.ctorIdx b_2))   (b_4 : @IEEEFloat.RoundingMode.ctorElimType.{u_1} b_0 b_1),   @Eq.{u_1} (b_0 b_2) (@IEEEFloat.RoundingMode.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4)     (@IEEEFloat.RoundingMode.ctorElim.{u_1} b_0 b_1 b_2 b_3 b_4) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4; rhs; delta IEEEFloat.RoundingMode.ctorElim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.ctorElimType.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : Nat),   @Eq.{(max 1 u_1) + 1} (Sort (max 1 u_1)) (@IEEEFloat.RoundingMode.ctorElimType.{u_1} b_0 b_1)     (@IEEEFloat.RoundingMode.ctorElimType.{u_1} b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.RoundingMode.ctorElimType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.ctorIdx.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode), @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_0) (IEEEFloat.RoundingMode.ctorIdx b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.RoundingMode.ctorIdx); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.down.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 3)) (b_3 : b_0 IEEEFloat.RoundingMode.down),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.down.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.down.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.down.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.nearestAway.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 1)) (b_3 : b_0 IEEEFloat.RoundingMode.nearestAway),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.nearestAway.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.nearestAway.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.nearestAway.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.nearestEven.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 0)) (b_3 : b_0 IEEEFloat.RoundingMode.nearestEven),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.nearestEven.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.nearestEven.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.nearestEven.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.noConfusion.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : Sort u_1} {b_1 b_2 : IEEEFloat.RoundingMode} (b_3 : @Eq.{1} IEEEFloat.RoundingMode b_1 b_2),   @Eq.{u_1} (IEEEFloat.RoundingMode.noConfusionType.{u_1} b_0 b_1 b_2)     (@IEEEFloat.RoundingMode.noConfusion.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.noConfusion.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.noConfusion); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.noConfusionType.eq_def.{u_1} : type_of% (by have h : ∀ (b_0 : Sort u_1) (b_1 b_2 : IEEEFloat.RoundingMode),   @Eq.{u_1 + 1} (Sort u_1) (IEEEFloat.RoundingMode.noConfusionType.{u_1} b_0 b_1 b_2)     (IEEEFloat.RoundingMode.noConfusionType.{u_1} b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.RoundingMode.noConfusionType); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.odd.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 5)) (b_3 : b_0 IEEEFloat.RoundingMode.odd),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.odd.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.odd.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.odd.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.ofNat.eq_def : type_of% (by have h : ∀ (b_0 : Nat), @Eq.{1} IEEEFloat.RoundingMode (IEEEFloat.RoundingMode.ofNat b_0) (IEEEFloat.RoundingMode.ofNat b_0) := (by intros; rfl); (conv at h => ext b_0; rhs; delta IEEEFloat.RoundingMode.ofNat); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.recOn.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : b_0 IEEEFloat.RoundingMode.nearestEven) (b_3 : b_0 IEEEFloat.RoundingMode.nearestAway)   (b_4 : b_0 IEEEFloat.RoundingMode.up) (b_5 : b_0 IEEEFloat.RoundingMode.down)   (b_6 : b_0 IEEEFloat.RoundingMode.towardZero) (b_7 : b_0 IEEEFloat.RoundingMode.odd),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7)     (@IEEEFloat.RoundingMode.recOn.{u_1} b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_7; rhs; delta IEEEFloat.RoundingMode.recOn); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.towardZero.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 4)) (b_3 : b_0 IEEEFloat.RoundingMode.towardZero),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.towardZero.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.towardZero.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.towardZero.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.RoundingMode.up.elim.eq_def.{u_1} : type_of% (by have h : ∀ {b_0 : IEEEFloat.RoundingMode → Sort u_1} (b_1 : IEEEFloat.RoundingMode)   (b_2 : @Eq.{1} Nat (IEEEFloat.RoundingMode.ctorIdx b_1) (nat_lit 2)) (b_3 : b_0 IEEEFloat.RoundingMode.up),   @Eq.{u_1} (b_0 b_1) (@IEEEFloat.RoundingMode.up.elim.{u_1} b_0 b_1 b_2 b_3)     (@IEEEFloat.RoundingMode.up.elim.{u_1} b_0 b_1 b_2 b_3) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2 b_3; rhs; delta IEEEFloat.RoundingMode.up.elim); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqFlags.eq_def : type_of% (by have h : @Eq.{1} (DecidableEq.{1} IEEEFloat.Flags) IEEEFloat.instDecidableEqFlags IEEEFloat.instDecidableEqFlags := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instDecidableEqFlags); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqFlags.decEq.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.Flags),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.Flags b_0 b_1)) (IEEEFloat.instDecidableEqFlags.decEq b_0 b_1)     (IEEEFloat.instDecidableEqFlags.decEq b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqFlags.decEq); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instDecidableEqRoundingMode.eq_def : type_of% (by have h : ∀ (b_0 b_1 : IEEEFloat.RoundingMode),   @Eq.{1} (Decidable (@Eq.{1} IEEEFloat.RoundingMode b_0 b_1)) (IEEEFloat.instDecidableEqRoundingMode b_0 b_1)     (IEEEFloat.instDecidableEqRoundingMode b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.instDecidableEqRoundingMode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedFlags.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.Flags) IEEEFloat.instInhabitedFlags IEEEFloat.instInhabitedFlags := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFlags); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedFlags.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.Flags IEEEFloat.instInhabitedFlags.default IEEEFloat.instInhabitedFlags.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedFlags.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedRoundingMode.eq_def : type_of% (by have h : @Eq.{1} (Inhabited.{1} IEEEFloat.RoundingMode) IEEEFloat.instInhabitedRoundingMode IEEEFloat.instInhabitedRoundingMode := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedRoundingMode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instInhabitedRoundingMode.default.eq_def : type_of% (by have h : @Eq.{1} IEEEFloat.RoundingMode IEEEFloat.instInhabitedRoundingMode.default IEEEFloat.instInhabitedRoundingMode.default := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instInhabitedRoundingMode.default); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprFlags.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.Flags) IEEEFloat.instReprFlags IEEEFloat.instReprFlags := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprFlags); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.instReprRoundingMode.eq_def : type_of% (by have h : @Eq.{1} (Repr.{0} IEEEFloat.RoundingMode) IEEEFloat.instReprRoundingMode IEEEFloat.instReprRoundingMode := (by intros; rfl); (conv at h => rhs; delta IEEEFloat.instReprRoundingMode); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.isTiny.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Rat),   @Eq.{1} Bool (IEEEFloat.isTiny b_0 b_1 b_2) (IEEEFloat.isTiny b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.isTiny); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.overflowValue.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Bool),   @Eq.{1} (IEEEFloat.Value b_0) (IEEEFloat.overflowValue b_0 b_1 b_2) (IEEEFloat.overflowValue b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.overflowValue); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.round.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Rat),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Value b_0) IEEEFloat.Flags) (IEEEFloat.round b_0 b_1 b_2)     (IEEEFloat.round b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.round); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.roundBits.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Format) (b_1 : IEEEFloat.RoundingMode) (b_2 : Rat),   @Eq.{1} (Prod.{0, 0} (IEEEFloat.Bits b_0) IEEEFloat.Flags) (IEEEFloat.roundBits b_0 b_1 b_2)     (IEEEFloat.roundBits b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.roundBits); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.roundToInt.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 : Bool) (b_2 : Rat),   @Eq.{1} Nat (IEEEFloat.roundToInt b_0 b_1 b_2) (IEEEFloat.roundToInt b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.roundToInt); exact @h) := by intros; rfl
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

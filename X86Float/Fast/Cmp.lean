/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Special
public import IEEEFloat.Fast.Cmp

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.cmpK.eq_1
  have := @IEEEFloat.Fast.cmpU.eq_1
  have := @IEEEFloat.Fast.isSubU.eq_1
  have := @IEEEFloat.Fast.keyU.eq_1
  have := @IEEEFloat.Fast.magU.eq_1
  have := @IEEEFloat.Fast.okeyU.eq_1
  have := @IEEEFloat.Fast.scaledSig.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (cmpK cmpU cmpU_cmpK cmpU_eq isSubU isSubU_eq keyU keyU_eq)
export IEEEFloat.Fast (magU magU_toNat mag_lt_inf okeyU okeyU_toNat scaledSig scaledSig_ge scaledSig_lt)
export IEEEFloat.Fast (scaledSig_mono scaledSig_zero signed_cmp sint_scale cmpK.eq_1 cmpU.eq_1 isSubU.eq_1 keyU.eq_1)
export IEEEFloat.Fast (magU.eq_1 okeyU.eq_1 scaledSig.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.cmpK.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (ua ub : UInt64),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Fast.cmpK C ua ub) (IEEEFloat.Fast.cmpK C ua ub) := (by intros; rfl); (conv at h => ext C ua ub; rhs; delta IEEEFloat.Fast.cmpK); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.cmpU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (ua ub : UInt64),   @Eq.{1} IEEEFloat.Spec.Cmp (IEEEFloat.Fast.cmpU C ua ub) (IEEEFloat.Fast.cmpU C ua ub) := (by intros; rfl); (conv at h => ext C ua ub; rhs; delta IEEEFloat.Fast.cmpU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.isSubU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} Bool (IEEEFloat.Fast.isSubU C u) (IEEEFloat.Fast.isSubU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.isSubU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.keyU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} Int (IEEEFloat.Fast.keyU C u) (IEEEFloat.Fast.keyU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.keyU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.magU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} UInt64 (IEEEFloat.Fast.magU C u) (IEEEFloat.Fast.magU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.magU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.okeyU.eq_def : type_of% (by have h : ∀ (C : IEEEFloat.Fast.Consts) (u : UInt64), @Eq.{1} UInt64 (IEEEFloat.Fast.okeyU C u) (IEEEFloat.Fast.okeyU C u) := (by intros; rfl); (conv at h => ext C u; rhs; delta IEEEFloat.Fast.okeyU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.scaledSig.eq_def : type_of% (by have h : ∀ (fb be fr : Nat), @Eq.{1} Nat (IEEEFloat.Fast.scaledSig fb be fr) (IEEEFloat.Fast.scaledSig fb be fr) := (by intros; rfl); (conv at h => ext fb be fr; rhs; delta IEEEFloat.Fast.scaledSig); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Fast comparison: the x86 flags and min/max

The comparison `cmpU` and `cmpU_eq` are the core's (`IEEEFloat.Fast.Cmp`).
`cmpDenU` is `Spec.cmpDenormal`, `cmpFlags` the flags of an x86 comparison.
-/

namespace X86Float
namespace Fast

@[inline] def cmpDenU (C : Consts) (ua ub : UInt64) : Bool :=
  !(isNaNU C ua || isNaNU C ub) && (isSubU C ua || isSubU C ub)

/-- The flags of a comparison. -/
@[inline] def cmpFlags (C : Consts) (inv : Bool) (ua ub : UInt64) : Flags :=
  { invalid := inv, denormal := cmpDenU C ua ub }

section
variable {f : Format}

theorem cmpDenU_eq (hf : Good f) (a b : Bits f) :
    cmpDenU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = Spec.cmpDenormal f a b := by
  unfold cmpDenU Spec.cmpDenormal
  rw [isNaNU_eq hf, isNaNU_eq hf, isSubU_eq hf, isSubU_eq hf]

theorem ucomiU_eq (hf : Good f) (a b : Bits f) :
    (cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64,
      cmpFlags (Consts.of f) (isSNaNU (Consts.of f) a.toNat.toUInt64 || isSNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.ucomi f a b := by
  unfold Ref.ucomi cmpFlags; rw [cmpU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf, cmpDenU_eq hf]

theorem comiU_eq (hf : Good f) (a b : Bits f) :
    (cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.comi f a b := by
  unfold Ref.comi cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

theorem minU_eq (hf : Good f) (a b : Bits f) :
    (if cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 == .lt then a else b,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.min f a b := by
  unfold Ref.min cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

theorem maxU_eq (hf : Good f) (a b : Bits f) :
    (if cmpU (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 == .gt then a else b,
      cmpFlags (Consts.of f) (isNaNU (Consts.of f) a.toNat.toUInt64 || isNaNU (Consts.of f) b.toNat.toUInt64)
        a.toNat.toUInt64 b.toNat.toUInt64) = Ref.max f a b := by
  unfold Ref.max cmpFlags; rw [cmpU_eq hf, isNaNU_eq hf, isNaNU_eq hf, cmpDenU_eq hf]

end

end Fast
end X86Float

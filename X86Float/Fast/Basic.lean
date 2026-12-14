/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Basic
public import X86Float.Fast.Core
public import X86Float.Spec.Bijection
public import X86Float.Spec.NaN

@[expose] public section

/-! The pre-split module `X86Float.Fast.Basic`: its architecture-neutral content is in `IEEEFloat.Fast.Basic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.bexpU.eq_1
  have := @IEEEFloat.Fast.finNZ.eq_1
  have := @IEEEFloat.Fast.fracU.eq_1
  have := @IEEEFloat.Fast.qexpU.eq_1
  have := @IEEEFloat.Fast.sigU.eq_1
  have := @IEEEFloat.Fast.signU.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (bexpU bexpU_toNat decode_finite finNZ finNZ_spec fracMask_toNat fracU fracU_toNat)
export IEEEFloat.Fast (isNaN_of_finite isSubnormal_of_finite isZero_of_finite maxBE_eq maxBE_toNat ofNat_toNat_bits qexpU qexpU_eq)
export IEEEFloat.Fast (sgnSh_toNat sigU sigU_lt sigU_toNat signU signU_eq subn_eq toNat_lt64)
export IEEEFloat.Fast (toU_toNat width_le bexpU.eq_1 finNZ.eq_1 fracU.eq_1 qexpU.eq_1 sigU.eq_1 signU.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in theorem X86Float.Fast.bexpU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : UInt64),   @Eq.{1} UInt64 (IEEEFloat.Fast.bexpU b_0 b_1) (IEEEFloat.Fast.bexpU b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.bexpU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.finNZ.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 b_2 : UInt64),   @Eq.{1} Bool (IEEEFloat.Fast.finNZ b_0 b_1 b_2) (IEEEFloat.Fast.finNZ b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.finNZ); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.fracU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : UInt64),   @Eq.{1} UInt64 (IEEEFloat.Fast.fracU b_0 b_1) (IEEEFloat.Fast.fracU b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.fracU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.qexpU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : UInt64),   @Eq.{1} Int (IEEEFloat.Fast.qexpU b_0 b_1) (IEEEFloat.Fast.qexpU b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.qexpU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.sigU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 b_2 : UInt64),   @Eq.{1} UInt64 (IEEEFloat.Fast.sigU b_0 b_1 b_2) (IEEEFloat.Fast.sigU b_0 b_1 b_2) := (by intros; rfl); (conv at h => ext b_0 b_1 b_2; rhs; delta IEEEFloat.Fast.sigU); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in theorem X86Float.Fast.signU.eq_def : type_of% (by have h : ∀ (b_0 : IEEEFloat.Fast.Consts) (b_1 : UInt64),   @Eq.{1} Bool (IEEEFloat.Fast.signU b_0 b_1) (IEEEFloat.Fast.signU b_0 b_1) := (by intros; rfl); (conv at h => ext b_0 b_1; rhs; delta IEEEFloat.Fast.signU); exact @h) := by intros; rfl
-- END GENERATED ALIASES

namespace X86Float
namespace Fast

variable {f : Format}

theorem propagate2_none {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    NaN.propagate [a, b] = none := by
  simp [NaN.propagate, List.find?, ha, hb]

theorem propagate1_none {a : Bits f} (ha : a.isNaN = false) :
    NaN.propagate [a] = none := by
  simp [NaN.propagate, List.find?, ha]

theorem propagate3_none {a b c : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : c.isNaN = false) : NaN.propagate [a, b, c] = none := by
  simp [NaN.propagate, List.find?, ha, hb, hc]

end Fast
end X86Float

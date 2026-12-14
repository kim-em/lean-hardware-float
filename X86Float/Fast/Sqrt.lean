/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Basic
public import X86Float.Policy
public import IEEEFloat.Fast.Sqrt

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.SqrtInv.eq_1
  have := @IEEEFloat.Fast.sqrtLoop.eq_1
  have := @IEEEFloat.Fast.sqrtLoop.eq_2
  have := @IEEEFloat.Fast.sqrtLoop.eq_def
  have := @IEEEFloat.Fast.sqrtPick.eq_1
  have := @IEEEFloat.Fast.sqrtPick.eq_2
  have := @IEEEFloat.Fast.sqrtPick.eq_3
  have := @IEEEFloat.Fast.sqrtPick.eq_4
  have := @IEEEFloat.Fast.sqrtPick.eq_5
  have := @IEEEFloat.Fast.sqrtPick.eq_6
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (SqrtInv div_four_succ mul_add_toNat mul_toNat' pair_eq pow4 sqrtInv_bound sqrtLoop)
export IEEEFloat.Fast (sqrtLoop_spec sqrtPick sqrtPick_eq sqrtPick_le sqrt_of_inv sqrt_step SqrtInv.eq_1 sqrtLoop.eq_1)
export IEEEFloat.Fast (sqrtLoop.eq_2 sqrtLoop.eq_def sqrtPick.eq_1 sqrtPick.eq_2 sqrtPick.eq_3 sqrtPick.eq_4 sqrtPick.eq_5 sqrtPick.eq_6)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.SqrtInv.eq_def : type_of% (by have h : ∀ (M m r : Nat), @Eq.{1} Prop (IEEEFloat.Fast.SqrtInv M m r) (IEEEFloat.Fast.SqrtInv M m r) := (by intros; rfl); (conv at h => ext M m r; rhs; delta IEEEFloat.Fast.SqrtInv); exact @h) := by intros; rfl
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.sqrtPick.eq_def : type_of% (by have h : ∀ (rm : IEEEFloat.RoundingMode) (m rem : UInt64),   @Eq.{1} UInt64 (IEEEFloat.Fast.sqrtPick rm m rem) (IEEEFloat.Fast.sqrtPick rm m rem) := (by intros; rfl); (conv at h => ext rm m rem; rhs; delta IEEEFloat.Fast.sqrtPick); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Fast square root

The digit-by-digit square root (`sqrtLoop`, `sqrtPick`) and its kernel
`IEEEFloat.Fast.sqrtFinW` are in the core (`IEEEFloat/Fast/Sqrt.lean`).
The x86 `sqrtU` is the kernel with the denormal flag on the core's guard
without input flushing, the x86 reference otherwise; `sqrtU_eq` is the core
`sqrtFinW_spec` at `x86Policy`, whose
reference `Ref.sqrt x86Policy` is `Ref.sqrt` by definition.
-/

namespace X86Float
namespace Fast

open Ref

/-- Fast square root on the `UInt64` image of an encoding. -/
def sqrtU (f : Format) (C : Consts) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && !signU C ua && IEEEFloat.Fast.sqrtExpOk C ua then
    IEEEFloat.Fast.sqrtFinW C true rm ua
  else
    let r := Ref.sqrt f rm (BitVec.ofNat _ ua.toNat); (r.1.toNat.toUInt64, r.2)

theorem sqrt_fallback_eq {f : Format} {rm : RoundingMode} (hf : Good f) (a : Bits f) (r : Bits f × Flags)
    (h : r = Ref.sqrt f rm (BitVec.ofNat _ a.toNat.toUInt64.toNat)) :
    (BitVec.ofNat f.width r.1.toNat.toUInt64.toNat, r.2) = Ref.sqrt f rm a := by
  rw [toU_toNat hf, ofNat_toNat_bits] at h
  subst h
  rw [toNat_toUInt64_of_lt (toNat_lt64 hf _), ofNat_toNat_bits]

/-- **Fast square root equals the reference.** -/
theorem sqrtU_eq {f : Format} (hf : Good f) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtU f (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtU f (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt f rm a := by
  unfold sqrtU
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact IEEEFloat.Fast.sqrtFinW_spec x86Policy (fun _ h => propagate1_none h) hf rm a h.1.1 h.1.2
      h.2 rfl
  · exact sqrt_fallback_eq hf a _ rfl

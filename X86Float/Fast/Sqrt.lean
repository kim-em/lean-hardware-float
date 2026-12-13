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
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.Fast.SqrtInv.eq_def : type_of% @IEEEFloat.Fast.SqrtInv.eq_1 := @IEEEFloat.Fast.SqrtInv.eq_1
set_option linter.unusedVariables false in theorem X86Float.Fast.sqrtPick.eq_def : ∀ (b_0 : IEEEFloat.RoundingMode) (b_1 b_2 : UInt64),   @Eq.{1} UInt64 (IEEEFloat.Fast.sqrtPick b_0 b_1 b_2)     (@ite.{1} UInt64       (@Eq.{1} Bool         (@BEq.beq.{0} UInt64           (@Std.PreorderPackage.toBEq.{0} UInt64             (@Std.LinearPreorderPackage.toPreorderPackage.{0} UInt64               (@Std.LinearOrderPackage.toLinearPreorderPackage.{0} UInt64 instLinearOrderPackageUInt64)))           b_2 (@OfNat.ofNat.{0} UInt64 (nat_lit 0) (@UInt64.instOfNat (nat_lit 0))))         Bool.true)       (instDecidableEqBool         (@BEq.beq.{0} UInt64           (@Std.PreorderPackage.toBEq.{0} UInt64             (@Std.LinearPreorderPackage.toPreorderPackage.{0} UInt64               (@Std.LinearOrderPackage.toLinearPreorderPackage.{0} UInt64 instLinearOrderPackageUInt64)))           b_2 (@OfNat.ofNat.{0} UInt64 (nat_lit 0) (@UInt64.instOfNat (nat_lit 0))))         Bool.true)       b_1       (IEEEFloat.Fast.sqrtPick.match_1.{1} (fun (b_3 : IEEEFloat.RoundingMode) => UInt64) b_0         (fun (b_3 : Unit) =>           @ite.{1} UInt64 (@LE.le.{0} UInt64 instLEUInt64 b_2 b_1) (UInt64.decLe b_2 b_1) b_1             (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_1               (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))         (fun (b_3 : Unit) =>           @ite.{1} UInt64 (@LE.le.{0} UInt64 instLEUInt64 b_2 b_1) (UInt64.decLe b_2 b_1) b_1             (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_1               (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))         (fun (b_3 : Unit) => b_1) (fun (b_3 : Unit) => b_1)         (fun (b_3 : Unit) =>           @HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_1             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))         fun (b_3 : Unit) =>         @ite.{1} UInt64           (@Eq.{1} UInt64             (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_1               (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))           (instDecidableEqUInt64             (@HMod.hMod.{0, 0, 0} UInt64 UInt64 UInt64 (@instHMod.{0} UInt64 instModUInt64) b_1               (@OfNat.ofNat.{0} UInt64 (nat_lit 2) (@UInt64.instOfNat (nat_lit 2))))             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1))))           b_1           (@HAdd.hAdd.{0, 0, 0} UInt64 UInt64 UInt64 (@instHAdd.{0} UInt64 instAddUInt64) b_1             (@OfNat.ofNat.{0} UInt64 (nat_lit 1) (@UInt64.instOfNat (nat_lit 1)))))) := by intros; rfl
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

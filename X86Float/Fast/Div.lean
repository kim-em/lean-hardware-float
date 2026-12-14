/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Basic
public import X86Float.Policy
public import IEEEFloat.Fast.Div

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Fast.divLoop.eq_1
  have := @IEEEFloat.Fast.divLoop.eq_2
  have := @IEEEFloat.Fast.divLoop.eq_def
  have := @IEEEFloat.Fast.divSig.eq_1
  trivial
namespace X86Float.Fast
export IEEEFloat.Fast (divLoop divLoop_spec divSig div_quot div_step isZero_finite_false shl10 shl_norm)
export IEEEFloat.Fast (divLoop.eq_1 divLoop.eq_2 divLoop.eq_def divSig.eq_1)
end X86Float.Fast
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement computed by `delta`, so that this text does not depend on the
toolchain.  (Realizing the core `eq_def` would change what `unfold` does in
importing modules.) -/
set_option backward.proofsInPublic true in @[backward_defeq] theorem X86Float.Fast.divSig.eq_def : type_of% (by have h : ∀ (sa sb : UInt64), @Eq.{1} UInt64 (IEEEFloat.Fast.divSig sa sb) (IEEEFloat.Fast.divSig sa sb) := (by intros; rfl); (conv at h => ext sa sb; rhs; delta IEEEFloat.Fast.divSig); exact @h) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Fast division

The kernel is the core's policy-generic `IEEEFloat.Fast.divFinW`
(`IEEEFloat/Fast/Div.lean`, which explains the long division and its
sticky bit) at the x86 rounding choices: tininess after rounding, no
exact-tiny underflow, no output flushing, and the denormal flag.  The x86
specification `divFin_spec` is the core one at `x86Policy`, whose reference
rounding `Ref.roundBitsP x86Policy` is `Ref.roundBits` by definition.
Everything else falls back to `Ref.div`.
-/

namespace X86Float
namespace Fast

open Ref

/-- Division on `UInt64` encodings: the core kernel at the x86 rounding
choices, with the denormal flag. -/
@[inline] def divFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.divFinW C .afterRounding false none true rm ua ub

def divU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    divFin C rm ua ub
  else
    let r := Ref.div f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

theorem sig_pos {f : Format} {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  unfold Value.sig; split <;> lia

/-- The fast quotient, for finite nonzero operands, as `Ref` computes it. -/
theorem divFin_spec {f : Format} (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (divFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) =
    ((Ref.roundBits f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).1,
     (Ref.roundBits f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).2 |||
      { denormal := (a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0) }) := by
  exact IEEEFloat.Fast.divFinW_spec x86Policy true hf rm a b hza hzb

theorem divU_eq (f : Format) (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div f rm a b := by
  unfold divU
  by_cases h : (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) && finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
      (fracU (Consts.of f) b.toNat.toUInt64)) = true
  · simp only [h, ite_true]
    rw [Bool.and_eq_true] at h
    obtain ⟨hda, -, hnza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hnzb⟩ := finNZ_spec hf b h.2
    have hxs := sig_pos (f := f) (s := a.sign) hnza
    rw [divFin_spec hf rm a b hnza hnzb]
    unfold Ref.div
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, isZero_finite_false hnzb, Nat.ne_of_gt hxs, ite_false, Bool.false_eq_true,
      Spec.denormalFlag, List.any, isSubnormal_of_finite hda, isSubnormal_of_finite hdb, Bool.or_false]
  · simp only [h, Bool.false_eq_true, ite_false, toU_toNat hf, ofNat_toNat_bits]

end Fast
end X86Float

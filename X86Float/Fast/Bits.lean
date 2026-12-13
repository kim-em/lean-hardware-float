/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Classes

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Value.isFinite.eq_1
  have := @IEEEFloat.Value.isFinite.eq_2
  have := @IEEEFloat.Value.isFinite.eq_def
  trivial
namespace X86Float.Value
export IEEEFloat.Value (isFinite.eq_1 isFinite.eq_2 isFinite.eq_def)
end X86Float.Value
-- END GENERATED ALIASES

/-!
# Classification and float-to-integer in `UInt64`

`clsU` and `isFiniteU` classify a `UInt64` encoding (with `isNaNU`,
`isSNaNU`, `isInfU`, `isZeroU`, `isSubU` of the other `Fast` modules), and
`toIntU` is the ordinary-C conversion `Ref.toInt?` (truncation, `none` out
of range) computed with shifts on small naturals, and `toRatU` the rational
value, built directly instead of by `Rat` arithmetic.  Each is proved equal to
its `Bits` / `Ref` counterpart.
-/

namespace X86Float
namespace Fast

open Ref

@[inline] def isFiniteU (C : Consts) (u : UInt64) : Bool := bexpU C u != C.maxBE

/-- The class of an encoding. -/
@[inline] def clsU (C : Consts) (u : UInt64) : FpClass :=
  if isNaNU C u then (if isSNaNU C u then .snan else .qnan)
  else if isInfU C u then .infinite
  else if isZeroU C u then .zero
  else if isSubU C u then .subnormal
  else .normal

/-- Truncation of a finite encoding to an integer in `[lo, hi]`, or `none`
(NaN, infinity, out of range).  Exact for `-2^64 < lo` and `hi < 2^64`
(`toIntU_eq`): a value with `qexp ≥ 64` is out of that range. -/
def toIntU (C : Consts) (lo hi : Int) (ua : UInt64) : Option Int :=
  let be := bexpU C ua
  if be == C.maxBE then none else
  let s := (sigU C be (fracU C ua)).toNat
  let q := qexpU C be
  let t : Nat := if 0 ≤ q then s <<< q.toNat else s >>> (-q).toNat
  if 0 ≤ q && 64 ≤ q.toNat then none else
  let i : Int := if signU C ua then -(t : Int) else t
  if lo ≤ i ∧ i ≤ hi then some i else none

/-- The rational value of a finite encoding (`none` for infinities and NaNs):
an integer, or `mkRat` of the signed significand and a power of two. -/
def toRatU (C : Consts) (ua : UInt64) : Option Rat :=
  let be := bexpU C ua
  if be == C.maxBE then none else
  let s := (sigU C be (fracU C ua)).toNat
  let q := qexpU C be
  let n : Int := if signU C ua then -(s : Int) else s
  some (if 0 ≤ q then ((n * 2 ^ q.toNat : Int) : Rat) else mkRat n (2 ^ (-q).toNat))

section
variable {f : Format}

theorem isFiniteU_eq (hf : Good f) (a : Bits f) :
    isFiniteU (Consts.of f) a.toNat.toUInt64 = a.isFinite := by
  unfold isFiniteU
  rw [maxBE_eq hf]
  unfold Bits.isFinite decode
  by_cases hm : a.bexp = f.maxBExp
  · simp only [hm, bne_self_eq_false, ite_true]; split <;> rfl
  · simp [hm, Value.isFinite]

theorem clsU_eq (hf : Good f) (a : Bits f) : clsU (Consts.of f) a.toNat.toUInt64 = a.cls := by
  unfold clsU
  rw [isNaNU_eq hf, isSNaNU_eq hf, isInfU_eq hf, isZeroU_eq hf, isSubU_eq hf]
  unfold Bits.cls Bits.isNaN Bits.isSNaN Bits.isSubnormal
  generalize decode a = v
  cases v with
  | nan s m =>
    simp only [Value.isNaN, Value.isSNaN, ite_true]
    simp only [Value.cls]
    split <;> rfl
  | inf s => rfl
  | finite s be m =>
    simp only [Value.isNaN, Value.isInf, Value.isZero, Value.isSubnormal, Value.cls]
    by_cases hb : be = 0 <;> by_cases hm : m = 0 <;> simp [hb, hm]

theorem toIntU_eq (hf : Good f) (lo hi : Int) (hlo : -(2 ^ 64 : Int) < lo) (hhi : hi < 2 ^ 64)
    (a : Bits f) : toIntU (Consts.of f) lo hi a.toNat.toUInt64 = Ref.toInt? f lo hi a := by
  unfold toIntU Ref.toInt?
  dsimp only
  rw [beq_toNat, bexpU_toNat hf, maxBE_toNat hf]
  by_cases hm : a.bexp = f.maxBExp
  · have : (a.bexp == 2 ^ f.e - 1) = true := by unfold Format.maxBExp at hm; simp [hm]
    simp only [this, ite_true]
    unfold decode; simp only [hm, ite_true]
    by_cases h0 : a.frac = 0 <;> simp [h0]
  have : (a.bexp == 2 ^ f.e - 1) = false := by unfold Format.maxBExp at hm; simp [hm]
  simp only [this, Bool.false_eq_true, ite_false]
  have hd := decode_finite hm
  simp only [hd]
  rw [sigU_toNat hf a a.sign, qexpU_eq hf a a.sign, signU_eq hf]
  unfold Ref.truncate
  simp only [Value.sign]
  -- the significand is positive when `qexp ≥ 0`
  have hS : 0 ≤ (Value.finite a.sign a.bexp a.frac : Value f).qexp →
      1 ≤ (Value.finite a.sign a.bexp a.frac : Value f).sig := by
    intro h
    simp only [Value.qexp] at h
    have hb : a.bexp ≠ 0 := by
      intro h0; rw [h0] at h; have := hf.e2; have := hf.p3
      unfold Format.bias Format.fracBits at h; simp at h
      have : 2 ^ 1 ≤ 2 ^ (f.e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp only [Value.sig, hb, ite_false]
    have := Nat.two_pow_pos f.fracBits
    omega
  generalize (Value.finite a.sign a.bexp a.frac : Value f).sig = S at *
  generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = Q at *
  generalize a.sign = neg
  by_cases hq : 0 ≤ Q
  · have hS1 := hS hq
    simp only [hq, decide_true, Bool.true_and, ite_true, Nat.shiftLeft_eq]
    by_cases h64 : 64 ≤ Q.toNat
    · simp only [h64, decide_true, ite_true]
      have : 2 ^ 64 ≤ S * 2 ^ Q.toNat := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) h64
        have := Nat.mul_le_mul_right (2 ^ Q.toNat) hS1
        omega
      have : ((2 ^ 64 : Nat) : Int) ≤ ((S * 2 ^ Q.toNat : Nat) : Int) := by exact_mod_cast this
      have hc : ((2 ^ 64 : Nat) : Int) = 2 ^ 64 := by simp
      cases neg <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> first | rfl | omega
    · simp only [h64, decide_false, Bool.false_eq_true, ite_false]
  · simp only [hq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.shiftRight_eq_div_pow]

theorem toRatU_eq (hf : Good f) (a : Bits f) : toRatU (Consts.of f) a.toNat.toUInt64 = a.toRat? := by
  unfold toRatU Bits.toRat?
  dsimp only
  rw [beq_toNat, bexpU_toNat hf, maxBE_toNat hf]
  by_cases hm : a.bexp = f.maxBExp
  · have : (a.bexp == 2 ^ f.e - 1) = true := by unfold Format.maxBExp at hm; simp [hm]
    simp only [this, ite_true]
    unfold decode; simp only [hm, ite_true]
    by_cases h0 : a.frac = 0 <;> simp [h0, Value.toRat?]
  have : (a.bexp == 2 ^ f.e - 1) = false := by unfold Format.maxBExp at hm; simp [hm]
  simp only [this, Bool.false_eq_true, ite_false]
  rw [decode_finite hm, sigU_toNat hf a a.sign, qexpU_eq hf a a.sign, signU_eq hf]
  simp only [Value.toRat?]
  generalize (Value.finite a.sign a.bexp a.frac : Value f).sig = S
  generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = Q
  generalize a.sign = neg
  congr 1
  have hn : ((if neg then -(S : Int) else S : Int) : Rat) = Value.signRat neg * S := by
    cases neg <;> simp [Value.signRat, Rat.intCast_natCast, Rat.neg_mul, Rat.one_mul]
  by_cases hq : 0 ≤ Q
  · simp only [hq, ite_true]
    rw [Rat.intCast_mul, hn, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl,
      ← Rat.zpow_natCast, Int.toNat_of_nonneg hq]
  · simp only [hq, ite_false]
    rw [Rat.mkRat_eq_div, hn, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl,
      ← Rat.zpow_natCast, Int.toNat_of_nonneg (by omega), Rat.div_def, ← Rat.zpow_neg, Int.neg_neg]

end

end Fast
end X86Float

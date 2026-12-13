/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.Identities

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.RoundingMode.swapDir.eq_1
  have := @IEEEFloat.RoundingMode.swapDir.eq_2
  have := @IEEEFloat.RoundingMode.swapDir.eq_3
  have := @IEEEFloat.RoundingMode.swapDir.eq_def
  have := @IEEEFloat.Value.flipSign.eq_1
  have := @IEEEFloat.Value.flipSign.eq_2
  have := @IEEEFloat.Value.flipSign.eq_3
  trivial
namespace X86Float.RoundingMode
export IEEEFloat.RoundingMode (swapDir swapDir_swapDir swapDir.eq_1 swapDir.eq_2 swapDir.eq_3 swapDir.eq_def)
end X86Float.RoundingMode
namespace X86Float.Value
export IEEEFloat.Value (flipSign flipSign.eq_1 flipSign.eq_2 flipSign.eq_3)
end X86Float.Value
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
set_option linter.unusedVariables false in theorem X86Float.Value.flipSign.eq_def : ∀ {b_0 : IEEEFloat.Format} (b_1 : IEEEFloat.Value b_0),   @Eq.{1} (IEEEFloat.Value b_0) (@IEEEFloat.Value.flipSign b_0 b_1)     (@IEEEFloat.Value.flipSign.match_1.{1} b_0 (fun (b_2 : IEEEFloat.Value b_0) => IEEEFloat.Value b_0) b_1       (fun (b_2 : Bool) (b_3 b_4 : Nat) => @IEEEFloat.Value.finite b_0 (Bool.not b_2) b_3 b_4)       (fun (b_2 : Bool) => @IEEEFloat.Value.inf b_0 (Bool.not b_2)) fun (b_2 : Bool) (b_3 : Nat) =>       @IEEEFloat.Value.nan b_0 (Bool.not b_2) b_3) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Sign laws

Rounding commutes with negation once the directed modes are exchanged:
`round f rm (-q)` is `round f rm.swapDir q` with the sign flipped, where
`swapDir` exchanges `up` and `down` and fixes the other modes
(`nearestEven`, `nearestAway`, `towardZero`, `odd` are symmetric).  The
flags are the same.

Consequences for `mul` and `div`: `(-a) * b = -(a * b)` and
`(-a) / b = -(a / b)` (the right side in mode `rm.swapDir`), bits and
flags, for non-NaN operands when the operation is not invalid (the default
NaN has a fixed sign); up to `NaNRel` always.  Addition has no such law:
`x + (-x)` is `+0` in round-to-nearest, so `(-x) + x ≠ -(x + (-x))`.
-/

namespace X86Float

open Ref


variable {f : Format}

theorem roundToInt_not (rm : RoundingMode) (n : Bool) (x : Rat) :
    roundToInt rm (!n) x = roundToInt rm.swapDir n x := by
  cases rm <;> cases n <;> simp [roundToInt, RoundingMode.swapDir]

theorem overflowValue_not (rm : RoundingMode) (n : Bool) :
    overflowValue f rm (!n) = (overflowValue f rm.swapDir n).flipSign := by
  cases rm <;> cases n <;> rfl

private theorem decide_neg_lt {q : Rat} (hq : q ≠ 0) : decide (-q < 0) = !decide (q < 0) := by
  by_cases h : q < 0
  · have : ¬ (-q < 0) := by grind
    simp [h, this]
  · have : -q < 0 := by grind
    simp [h, this]

private theorem abs_neg' (q : Rat) (hq : q ≠ 0) :
    (if decide (-q < 0) = true then - -q else -q) = (if decide (q < 0) = true then -q else q) := by
  rw [decide_neg_lt hq, Rat.neg_neg]
  cases decide (q < 0) <;> rfl

theorem isTiny_neg (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    isTiny f rm (-q) = isTiny f rm.swapDir q := by
  unfold isTiny
  simp only
  rw [abs_neg' q hq, decide_neg_lt hq, roundToInt_not]

/-- Rounding commutes with negation, exchanging the directed modes. -/
theorem round_neg (rm : RoundingMode) {q : Rat} (hq : q ≠ 0) :
    round f rm (-q) = ((round f rm.swapDir q).1.flipSign, (round f rm.swapDir q).2) := by
  have hq' : -q ≠ 0 := by grind
  unfold round
  rw [isTiny_neg rm hq]
  simp only [hq, hq', ite_false]
  rw [abs_neg' q hq, decide_neg_lt hq, roundToInt_not, overflowValue_not]
  generalize decide (q < 0) = n
  generalize (if n = true then -q else q) = a
  generalize roundToInt rm.swapDir n (a / 2 ^ f.quantumExp (Rat'.log2 a)) = m
  split <;> (split <;> (try split) <;> rfl)

/-! ## Negation of encodings -/

private theorem ofNat_two_pow_add {w k : Nat} (hk : k + 1 = w) (T : Nat) :
    BitVec.ofNat w (2 ^ k + T) = BitVec.ofNat w T ^^^ BitVec.ofNat w (2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i = k
  · subst h; rw [Nat.testBit_two_pow_add_eq]; simp
  · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [Ne.symm h]

theorem Spec.neg_ofFields (s : Bool) (be m : Nat) :
    Spec.neg f (Bits.ofFields s be m) = Bits.ofFields (!s) be m := by
  have hk : f.e + f.fracBits + 1 = f.width := by unfold Format.width; omega
  unfold Spec.neg Bits.ofFields Bits.signMask
  cases s
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, Bool.not_false, ite_true]
    rw [Nat.add_assoc, ofNat_two_pow_add hk]
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [Nat.add_assoc, ofNat_two_pow_add hk, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem Spec.neg_encode (v : Value f) : Spec.neg f (encode v) = encode v.flipSign := by
  cases v <;> exact Spec.neg_ofFields _ _ _

namespace Spec

/-- `finite` commutes with negation, exchanging the directed modes. -/
theorem finite_neg (rm : RoundingMode) (q : Rat) (zs : Bool) :
    finite f rm (-q) (!zs) = (neg f (finite f rm.swapDir q zs).1, (finite f rm.swapDir q zs).2) := by
  unfold finite
  by_cases hq : q = 0
  · have : -q = 0 := by rw [hq]; rfl
    simp only [hq, ite_true]
    rw [neg_encode]; rfl
  · have : -q ≠ 0 := by grind
    simp only [this, hq, ite_false, roundBits]
    rw [round_neg rm hq, neg_encode]

variable {rm : RoundingMode}

/-- `(-a) * b = -(a * b)`, bits and flags, with the directed modes exchanged
on the right, when neither operand is a NaN and the product is not the
invalid `0 × ∞`. -/
theorem mul_neg_left {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h1 : (a.isInf && b.isZero) = false) (h2 : (a.isZero && b.isInf) = false) :
    mul f rm (neg f a) b = (neg f (mul f rm.swapDir a b).1, (mul f rm.swapDir a b).2) := by
  rw [mul_table, mul_table]
  simp only [ha, hb, isNaN_neg, isInf_neg, isZero_neg, sign_neg, rat_neg, Bool.false_eq_true,
    ite_false]
  have hs : ((!a.sign) != b.sign) = !(a.sign != b.sign) := by cases a.sign <;> cases b.sign <;> rfl
  rw [hs, Rat.neg_mul, finite_neg, denormalFlag]
  have e : ∀ s, inf f (!s) = neg f (inf f s) := fun s => by
    unfold inf; rw [neg_encode]; rfl
  simp only [e]
  clear e
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp_all [denormalFlag, isSubnormal_neg]

/-- `(-a) / b = -(a / b)`, bits and flags, with the directed modes exchanged
on the right, when neither operand is a NaN and the division is not invalid
(`∞ / ∞`, `0 / 0`). -/
theorem div_neg_left {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h1 : (a.isInf && b.isInf) = false) (h2 : (a.isZero && b.isZero) = false) :
    div f rm (neg f a) b = (neg f (div f rm.swapDir a b).1, (div f rm.swapDir a b).2) := by
  rw [div_table, div_table]
  simp only [ha, hb, isNaN_neg, isInf_neg, isZero_neg, sign_neg, rat_neg, Bool.false_eq_true,
    ite_false]
  have hs : ((!a.sign) != b.sign) = !(a.sign != b.sign) := by cases a.sign <;> cases b.sign <;> rfl
  have hd : -(decode a).rat / (decode b).rat = -((decode a).rat / (decode b).rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
  rw [hs, hd, finite_neg]
  have e : ∀ s, inf f (!s) = neg f (inf f s) := fun s => by
    unfold inf; rw [neg_encode]; rfl
  have e' : ∀ s, zero f (!s) = neg f (zero f s) := fun s => by
    unfold zero; rw [neg_encode]; rfl
  simp only [e, e']
  clear e e'
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp_all [denormalFlag, isSubnormal_neg]
  cases hbz : b.isZero <;> simp_all

/-- `(-a) * b` and `-(a * b)` (directed modes exchanged) are always
`NaNRel`-related. -/
theorem mul_neg_left_nanRel (hf : f.WF) (a b : Bits f) :
    C.NaNRel (mul f rm (neg f a) b).1 (neg f (mul f rm.swapDir a b).1) := by
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · by_cases h : (a.isInf && b.isZero) = false ∧ (a.isZero && b.isInf) = false
      · rw [mul_neg_left ha hb h.1 h.2]; exact .refl _
      · have hi : ∀ r, mul f r a b = NaN.invalid f ∧ mul f r (neg f a) b = NaN.invalid f := by
          intro r
          rw [mul_table, mul_table]
          simp only [ha, hb, isNaN_neg, isInf_neg, isZero_neg, Bool.false_eq_true, ite_false]
          cases hai : a.isInf <;> cases hbi : b.isInf <;> cases haz : a.isZero <;>
            cases hbz : b.isZero <;> simp_all [isZero_of_isInf]
        rw [(hi rm).2, (hi rm.swapDir).1]
        refine .of_isNaN (Bits.defaultNaN_isNaN hf) ?_
        rw [isNaN_neg]; exact Bits.defaultNaN_isNaN hf
    · refine .of_isNaN (C.mul_isNaN_right hf rm _ b hb) ?_
      rw [isNaN_neg]; exact C.mul_isNaN_right hf _ a b hb
  · refine .of_isNaN (C.mul_isNaN_left hf rm _ b (by rw [isNaN_neg]; exact ha)) ?_
    rw [isNaN_neg]; exact C.mul_isNaN_left hf _ a b ha

end Spec

end X86Float

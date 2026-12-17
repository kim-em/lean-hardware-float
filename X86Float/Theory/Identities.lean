/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.ClassTables
public import X86Float.Theory.NaNRel

open IEEEFloat

@[expose] public section

/-!
# Algebraic identities

Short corollaries of the class tables (`X86Float.Theory.ClassTables`):

* commutativity of `add` and `mul`: bit- and flag-exact when at most one
  operand is a NaN (`add_comm`, `mul_comm`), and up to `C.NaNRel` always
  (with two NaN operands the *first* one is propagated, so the payloads may
  differ);
* division by an exact reciprocal is multiplication: if
  `value(b) · value(c) = 1`, `a / b` and `a * c` have the same bits for
  every `a` (`div_eq_mul_of_mul_eq_one`);
* `sub a b = add a (neg b)` exactly (bits and flags) for a non-NaN `b`, in
  every rounding mode — including the round-toward-negative zero sign
  `x - x = -0`, since `sub` takes the zero sign of `a + (-b)`;
* sign laws for the bit operations (`neg_neg`, `abs_neg`, `abs_abs` are in
  `ClassTables`).

The comparison-predicate relationships are in `X86Float.Theory.Compare`.
-/

namespace X86Float

open Ref

namespace SSE
open IEEEFloat.Spec

variable {f : Format} {rm : RoundingMode}

/-! ## Facts about `neg` -/

theorem denormalFlag_neg_right (a b : Bits f) :
    denormalFlag f [a, neg f b] = denormalFlag f [a, b] := by
  simp [denormalFlag, isSubnormal_neg]

/-! ## Commutativity -/

theorem denormalFlag_comm (a b : Bits f) : denormalFlag f [a, b] = denormalFlag f [b, a] := by
  simp [denormalFlag, Bool.or_comm]

/-- `add` is commutative, bits and flags, when neither operand is a NaN. -/
theorem add_comm_of_not_isNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.add x86Policy f rm a b = Spec.add x86Policy f rm b a := by
  rw [add_table, add_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false, Bool.and_comm b.isInf]
  rw [Rat.add_comm, sumZeroSign_comm, denormalFlag_comm]
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp
  by_cases h : a.sign = b.sign
  · simp [h]
  · simp [h, Ne.symm h]

/-- `mul` is commutative, bits and flags, when neither operand is a NaN. -/
theorem mul_comm_of_not_isNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.mul x86Policy f rm a b = Spec.mul x86Policy f rm b a := by
  rw [mul_table, mul_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  have hs : (b.sign != a.sign) = (a.sign != b.sign) := by cases a.sign <;> cases b.sign <;> rfl
  rw [Rat.mul_comm, denormalFlag_comm, hs]
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp
  simp [isZero_of_isInf hai, isZero_of_isInf hbi, denormalFlag, isSubnormal_of_isInf hai,
    isSubnormal_of_isInf hbi]

/-- **`add` commutes when at most one operand is a NaN**, bits and flags: a
single NaN operand is propagated, quieted, in either order.  Only two NaN
operands make the order matter (x86 propagates the first). -/
theorem add_comm {a b : Bits f} (h : a.isNaN = false ∨ b.isNaN = false) :
    Spec.add x86Policy f rm a b = Spec.add x86Policy f rm b a := by
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · exact add_comm_of_not_isNaN ha hb
  · rw [add_nan_right ha hb, add_nan_left a hb, Bits.isSNaN_of_not_isNaN ha, Bool.or_false]
  · rw [add_nan_left b ha, add_nan_right hb ha, Bits.isSNaN_of_not_isNaN hb, Bool.or_false]
  · simp_all

/-- **`mul` commutes when at most one operand is a NaN**, bits and flags: a
single NaN operand is propagated, quieted, in either order.  Only two NaN
operands make the order matter (x86 propagates the first). -/
theorem mul_comm {a b : Bits f} (h : a.isNaN = false ∨ b.isNaN = false) :
    Spec.mul x86Policy f rm a b = Spec.mul x86Policy f rm b a := by
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · exact mul_comm_of_not_isNaN ha hb
  · rw [mul_nan_right ha hb, mul_nan_left a hb, Bits.isSNaN_of_not_isNaN ha, Bool.or_false]
  · rw [mul_nan_left b ha, mul_nan_right hb ha, Bits.isSNaN_of_not_isNaN hb, Bool.or_false]
  · simp_all

section
variable (hf : f.WF)
include hf

/-- `add a b` and `add b a` are always `NaNRel`-related. -/
theorem add_comm_nanRel (a b : Bits f) : C.NaNRel (Spec.add x86Policy f rm a b).1 (Spec.add x86Policy f rm b a).1 := by
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · rw [add_comm_of_not_isNaN ha hb]; exact .refl _
    · exact .of_isNaN (C.add_isNaN_right hf rm a b hb) (C.add_isNaN_left hf rm b a hb)
  · exact .of_isNaN (C.add_isNaN_left hf rm a b ha) (C.add_isNaN_right hf rm b a ha)

/-- `mul a b` and `mul b a` are always `NaNRel`-related. -/
theorem mul_comm_nanRel (a b : Bits f) : C.NaNRel (Spec.mul x86Policy f rm a b).1 (Spec.mul x86Policy f rm b a).1 := by
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · rw [mul_comm_of_not_isNaN ha hb]; exact .refl _
    · exact .of_isNaN (C.mul_isNaN_right hf rm a b hb) (C.mul_isNaN_left hf rm b a hb)
  · exact .of_isNaN (C.mul_isNaN_left hf rm a b ha) (C.mul_isNaN_right hf rm b a ha)

end

/-! ## Division by an exact reciprocal -/

/-- **Division by an exact reciprocal is multiplication**: if
`value(b) · value(c) = 1` (so `b` and `c` are finite, nonzero and of the same
sign), then `a / b` and `a * c` have the same result bits, for every `a`,
NaN operands included (a NaN `a` is propagated, quieted, by both).  The flags
may differ in the denormal flag: `b` may be subnormal while `c` is not.
Compilers use this to turn `x / 2^k` into `x * 2^-k`. -/
theorem div_eq_mul_of_mul_eq_one {a b c : Bits f} (h : (decode b).rat * (decode c).rat = 1) :
    (Spec.div x86Policy f rm a b).1 = (Spec.mul x86Policy f rm a c).1 := by
  have hb0 : (decode b).rat ≠ 0 := fun h0 => by
    rw [h0, Rat.zero_mul] at h; exact absurd h (by decide)
  have hc0 : (decode c).rat ≠ 0 := fun h0 => by
    rw [h0, Rat.mul_zero] at h; exact absurd h (by decide)
  have hbf := isFinite_of_rat_ne_zero hb0
  have hcf := isFinite_of_rat_ne_zero hc0
  have hs : b.sign = c.sign := by
    rw [sign_eq_of_rat_ne_zero hb0, sign_eq_of_rat_ne_zero hc0]
    generalize (decode b).rat = x at h
    generalize (decode c).rat = y at h
    by_cases h1 : x < 0 <;> by_cases h2 : y < 0 <;> simp only [h1, h2]
    · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ y by grind)
      rw [Rat.neg_mul] at this; grind
    · have := Rat.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ -y by grind)
      rw [Rat.mul_neg] at this; grind
  have hq : ∀ x : Rat, x / (decode b).rat = x * (decode c).rat := fun x => by
    rw [Rat.div_def]; congr 1
    rw [← Rat.mul_one (decode b).rat⁻¹, ← h, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hb0, Rat.one_mul]
  rw [div_table, mul_table]
  simp only [Bits.isNaN_eq_false_of_isFinite hbf, Bits.isNaN_eq_false_of_isFinite hcf,
    Bits.isInf_eq_false_of_isFinite hbf, Bits.isInf_eq_false_of_isFinite hcf,
    isZero_of_rat_ne_zero hb0, isZero_of_rat_ne_zero hc0, hq, hs,
    Bool.false_eq_true, ite_false, Bool.and_false]
  split <;> (try split) <;> rfl

/-! ## Subtraction is addition of the negation -/

/-- `a - b = a + (-b)`, bits and flags, in every rounding mode, when `b` is
not a NaN.  (For a NaN `b` the propagated NaN has the other sign; the
results are still `NaNRel`-related, see `sub_nanRel_add_neg`.) -/
theorem sub_eq_add_neg (a : Bits f) {b : Bits f} (hb : b.isNaN = false) :
    Spec.sub x86Policy f rm a b = Spec.add x86Policy f rm a (neg f b) := by
  rw [sub_table, add_table]
  simp only [hb, isNaN_neg, isSNaN_neg, isInf_neg, sign_neg, rat_neg, denormalFlag_neg_right,
    Rat.sub_eq_add_neg, Bool.false_eq_true, ite_false]
  cases a.isNaN <;> cases a.isInf <;> cases b.isInf <;> simp [denormalFlag, isSubnormal_neg]
  cases a.sign <;> cases b.sign <;> simp

theorem sub_nanRel_add_neg (hf : f.WF) (a b : Bits f) :
    C.NaNRel (Spec.sub x86Policy f rm a b).1 (Spec.add x86Policy f rm a (neg f b)).1 := by
  cases hb : b.isNaN
  · rw [sub_eq_add_neg a hb]; exact .refl _
  · exact .of_isNaN (C.sub_isNaN_right hf rm a b hb)
      (C.add_isNaN_right hf rm a _ (by rw [isNaN_neg]; exact hb))

end SSE

end X86Float

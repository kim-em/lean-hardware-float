/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.ClassTables
public import X86Float.Theory.NaNRel

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Spec
export IEEEFloat.Spec (cls_neg isSNaN_neg isSubnormal_neg isSubnormal_of_isInf isZero_neg isZero_of_isInf rat_neg sumZeroSign_comm)
end X86Float.Spec
-- END GENERATED ALIASES

/-!
# Algebraic identities

Short corollaries of the class tables (`X86Float.Theory.ClassTables`):

* commutativity of `add` and `mul`: bit- and flag-exact when neither operand
  is a NaN, and up to `C.NaNRel` always (with two NaN operands the *first*
  one is propagated, so the payloads may differ);
* `sub a b = add a (neg b)` exactly (bits and flags) for a non-NaN `b`, in
  every rounding mode — including the round-toward-negative zero sign
  `x - x = -0`, since `sub` takes the zero sign of `a + (-b)`;
* sign laws for the bit operations (`neg_neg`, `abs_neg`, `abs_abs` are in
  `ClassTables`).

The comparison-predicate relationships are in `X86Float.Theory.Compare`.
-/

namespace X86Float

open Ref

namespace Spec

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
    add f rm a b = add f rm b a := by
  rw [add_table, add_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false, Bool.and_comm b.isInf]
  rw [Rat.add_comm, sumZeroSign_comm, denormalFlag_comm]
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp
  by_cases h : a.sign = b.sign
  · simp [h]
  · simp [h, Ne.symm h]

/-- `mul` is commutative, bits and flags, when neither operand is a NaN. -/
theorem mul_comm_of_not_isNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    mul f rm a b = mul f rm b a := by
  rw [mul_table, mul_table]
  simp only [ha, hb, Bool.false_eq_true, ite_false]
  have hs : (b.sign != a.sign) = (a.sign != b.sign) := by cases a.sign <;> cases b.sign <;> rfl
  rw [Rat.mul_comm, denormalFlag_comm, hs]
  cases hai : a.isInf <;> cases hbi : b.isInf <;> simp
  simp [isZero_of_isInf hai, isZero_of_isInf hbi, denormalFlag, isSubnormal_of_isInf hai,
    isSubnormal_of_isInf hbi]

section
variable (hf : f.WF)
include hf

/-- `add a b` and `add b a` are always `NaNRel`-related. -/
theorem add_comm_nanRel (a b : Bits f) : C.NaNRel (add f rm a b).1 (add f rm b a).1 := by
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · rw [add_comm_of_not_isNaN ha hb]; exact .refl _
    · exact .of_isNaN (C.add_isNaN_right hf rm a b hb) (C.add_isNaN_left hf rm b a hb)
  · exact .of_isNaN (C.add_isNaN_left hf rm a b ha) (C.add_isNaN_right hf rm b a ha)

/-- `mul a b` and `mul b a` are always `NaNRel`-related. -/
theorem mul_comm_nanRel (a b : Bits f) : C.NaNRel (mul f rm a b).1 (mul f rm b a).1 := by
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · rw [mul_comm_of_not_isNaN ha hb]; exact .refl _
    · exact .of_isNaN (C.mul_isNaN_right hf rm a b hb) (C.mul_isNaN_left hf rm b a hb)
  · exact .of_isNaN (C.mul_isNaN_left hf rm a b ha) (C.mul_isNaN_right hf rm b a ha)

end

/-! ## Subtraction is addition of the negation -/

/-- `a - b = a + (-b)`, bits and flags, in every rounding mode, when `b` is
not a NaN.  (For a NaN `b` the propagated NaN has the other sign; the
results are still `NaNRel`-related, see `sub_nanRel_add_neg`.) -/
theorem sub_eq_add_neg (a : Bits f) {b : Bits f} (hb : b.isNaN = false) :
    sub f rm a b = add f rm a (neg f b) := by
  rw [sub_table, add_table]
  simp only [hb, isNaN_neg, isSNaN_neg, isInf_neg, sign_neg, rat_neg, denormalFlag_neg_right,
    Rat.sub_eq_add_neg, Bool.false_eq_true, ite_false]
  cases a.isNaN <;> cases a.isInf <;> cases b.isInf <;> simp [denormalFlag, isSubnormal_neg]
  cases a.sign <;> cases b.sign <;> simp

theorem sub_nanRel_add_neg (hf : f.WF) (a b : Bits f) :
    C.NaNRel (sub f rm a b).1 (add f rm a (neg f b)).1 := by
  cases hb : b.isNaN
  · rw [sub_eq_add_neg a hb]; exact .refl _
  · exact .of_isNaN (C.sub_isNaN_right hf rm a b hb)
      (C.add_isNaN_right hf rm a _ (by rw [isNaN_neg]; exact hb))

end Spec

end X86Float

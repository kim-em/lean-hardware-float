/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Ref.BasicCorrect
public import IEEEFloat.Spec.Bijection

@[expose] public section

/-!
# Bit fields, classes and the sign-bit operations

Architecture-independent facts used by every architecture's class tables:

* the fields of an encoding bit by bit (`testBit_frac`, `testBit_bexp`,
  `sign_eq_getLsbD`), the quiet bit and the sign mask;
* `Bits.quiet` sets the quiet bit and changes nothing else: a quieted NaN
  is a quiet NaN with the same sign and payload (`decode_quiet`,
  `isQNaN_quiet`, `sign_quiet`, `payload_quiet`), and quieting a quiet NaN
  is the identity (`quiet_of_isQNaN`);
* `Spec.neg` flips the sign bit only and `Spec.abs` clears it (`sign_neg`,
  `frac_neg`, `decode_neg`, `neg_neg`, `abs_neg`, …), so both keep the
  class (`cls_neg`, `isNaN_neg`, `isSNaN_neg`, …) and `neg` negates the
  value (`rat_neg`);
* class exclusivity (`trichotomy`, `isNaN_eq_false_of_isInf`, …) and the
  results `Spec.inf`, `Spec.zero`;
* the zero sign of a sum is symmetric (`sumZeroSign_comm`).
-/

namespace IEEEFloat

open Ref

variable {f : Format}

/-! ## Fields by bits -/

namespace Bits

theorem testBit_frac (b : Bits f) (i : Nat) :
    b.frac.testBit i = (decide (i < f.fracBits) && b.getLsbD i) := by
  unfold frac; rw [Nat.testBit_mod_two_pow, BitVec.testBit_toNat]

theorem testBit_bexp (b : Bits f) (i : Nat) :
    b.bexp.testBit i = (decide (i < f.e) && b.getLsbD (i + f.fracBits)) := by
  unfold bexp; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]

theorem sign_eq_getLsbD (b : Bits f) : b.sign = b.getLsbD (f.e + f.fracBits) := by
  unfold sign
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  cases h : b.toNat / 2 ^ (f.e + f.fracBits) % 2 == 1 <;> simp_all

theorem sign_lt_width (f : Format) : f.e + f.fracBits < f.width := by
  unfold Format.width; omega

end Bits

/-! ## The quiet bit, the sign mask, and the bit operations -/

namespace Bits

theorem quietBit_lt (hf : f.WF) : Value.quietBit f < 2 ^ f.fracBits := by
  unfold Value.quietBit
  exact Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; omega)

theorem quietBit_pos (f : Format) : 0 < Value.quietBit f := Nat.two_pow_pos _

theorem getLsbD_quietMask (hf : f.WF) (i : Nat) :
    (quietMask f).getLsbD i = decide (i = f.fracBits - 1) := by
  unfold quietMask Value.quietBit
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  unfold Format.width Format.fracBits at *
  have := hf.2
  by_cases h : i = f.p - 1 - 1
  · subst h; simp; omega
  · simp [h]; omega

theorem getLsbD_signMask (i : Nat) :
    (signMask f).getLsbD i = decide (i = f.e + f.fracBits) := by
  unfold signMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  have := sign_lt_width f
  by_cases h : i = f.e + f.fracBits
  · subst h; simp [this]
  · simp [h]; omega

/-- Quieting sets the quiet bit of the fraction and changes nothing else. -/
theorem frac_quiet (hf : f.WF) (b : Bits f) : (quiet b).frac = b.frac ||| Value.quietBit f := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_frac, Nat.testBit_or, testBit_frac, quiet, BitVec.getLsbD_or, getLsbD_quietMask hf,
    Value.quietBit, Nat.testBit_two_pow]
  have := hf.2
  unfold Format.fracBits at *
  by_cases h : i = f.p - 1 - 1
  · subst h; simp; omega
  · simp [h]; grind

theorem bexp_quiet (hf : f.WF) (b : Bits f) : (quiet b).bexp = b.bexp := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_bexp, testBit_bexp, quiet, BitVec.getLsbD_or, getLsbD_quietMask hf]
  have : ¬ (i + f.fracBits = f.fracBits - 1) := by have := hf.2; unfold Format.fracBits; omega
  simp [this]

theorem sign_quiet (hf : f.WF) (b : Bits f) : (quiet b).sign = b.sign := by
  rw [sign_eq_getLsbD, sign_eq_getLsbD, quiet, BitVec.getLsbD_or, getLsbD_quietMask hf]
  have : ¬ (f.e + f.fracBits = f.fracBits - 1) := by have := hf.2; unfold Format.fracBits; omega
  simp [this]

end Bits

namespace Spec

theorem frac_neg (a : Bits f) : (neg f a).frac = a.frac := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bits.testBit_frac, Bits.testBit_frac, neg, BitVec.getLsbD_xor, Bits.getLsbD_signMask]
  by_cases h : i < f.fracBits
  · have : ¬ (i = f.e + f.fracBits) := by omega
    simp [this]
  · simp [h]

theorem bexp_neg (a : Bits f) : (neg f a).bexp = a.bexp := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bits.testBit_bexp, Bits.testBit_bexp, neg, BitVec.getLsbD_xor, Bits.getLsbD_signMask]
  by_cases h : i < f.e
  · have : ¬ (i = f.e) := by omega
    simp [this]
  · simp [h]

theorem sign_neg (a : Bits f) : (neg f a).sign = !a.sign := by
  rw [Bits.sign_eq_getLsbD, Bits.sign_eq_getLsbD, neg, BitVec.getLsbD_xor, Bits.getLsbD_signMask]
  simp

theorem frac_abs (a : Bits f) : (abs f a).frac = a.frac := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bits.testBit_frac, Bits.testBit_frac, abs, BitVec.getLsbD_and, BitVec.getLsbD_not,
    Bits.getLsbD_signMask]
  by_cases h : i < f.fracBits
  · have : ¬ (i = f.e + f.fracBits) := by omega
    have : i < f.width := by unfold Format.width; omega
    simp [*]
  · simp [h]

theorem bexp_abs (a : Bits f) : (abs f a).bexp = a.bexp := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bits.testBit_bexp, Bits.testBit_bexp, abs, BitVec.getLsbD_and, BitVec.getLsbD_not,
    Bits.getLsbD_signMask]
  by_cases h : i < f.e
  · have : ¬ (i = f.e) := by omega
    have : i + f.fracBits < f.width := by unfold Format.width; omega
    simp [*]
  · simp [h]

theorem sign_abs (a : Bits f) : (abs f a).sign = false := by
  rw [Bits.sign_eq_getLsbD, abs, BitVec.getLsbD_and, BitVec.getLsbD_not, Bits.getLsbD_signMask]
  simp

/-- `neg` is an involution. -/
theorem neg_neg (a : Bits f) : neg f (neg f a) = a := by
  unfold neg; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `abs` ignores a preceding `neg`. -/
theorem abs_neg (a : Bits f) : abs f (neg f a) = abs f a :=
  Bits.ext_fields (by rw [sign_abs, sign_abs]) (by rw [bexp_abs, bexp_abs, bexp_neg])
    (by rw [frac_abs, frac_abs, frac_neg])

theorem abs_abs (a : Bits f) : abs f (abs f a) = abs f a :=
  Bits.ext_fields (by rw [sign_abs, sign_abs]) (by rw [bexp_abs, bexp_abs])
    (by rw [frac_abs, frac_abs])

end Spec

/-! ## Quiet NaNs and the default NaN -/

namespace Bits

theorem bexp_of_isNaN {a : Bits f} (ha : a.isNaN = true) : a.bexp = f.maxBExp :=
  ((isNaN_iff a).1 ha).1

theorem testBit_quietBit_self (f : Format) (m : Nat) :
    (m ||| Value.quietBit f) / Value.quietBit f % 2 = 1 := by
  have := (Nat.testBit_eq_decide_div_mod_eq (i := f.fracBits - 1)
    (x := m ||| Value.quietBit f)).symm
  rw [Nat.testBit_or, Value.quietBit, Nat.testBit_two_pow] at this
  unfold Value.quietBit
  simpa using this

/-- Quieting a NaN (or an infinity) decodes to the NaN with the same sign and
the fraction with the quiet bit set. -/
theorem decode_quiet (hf : f.WF) {a : Bits f} (ha : a.bexp = f.maxBExp) :
    decode (quiet a) = .nan a.sign (a.frac ||| Value.quietBit f) := by
  have hne : a.frac ||| Value.quietBit f ≠ 0 := by
    intro h
    have := testBit_quietBit_self f a.frac
    rw [h, Nat.zero_div] at this
    exact absurd this (by decide)
  unfold decode
  rw [bexp_quiet hf, frac_quiet hf, sign_quiet hf]
  simp only [ha, hne, ite_true, ite_false]

/-- The quieted version of a NaN is a quiet NaN. -/
theorem isQNaN_quiet (hf : f.WF) {a : Bits f} (ha : a.isNaN = true) : (quiet a).isQNaN = true := by
  unfold isQNaN
  rw [decode_quiet hf (bexp_of_isNaN ha)]
  simp [Value.isQNaN, Value.cls, testBit_quietBit_self]

theorem isNaN_quiet (hf : f.WF) {a : Bits f} (ha : a.isNaN = true) : (quiet a).isNaN = true := by
  unfold isNaN; rw [decode_quiet hf (bexp_of_isNaN ha)]; rfl

theorem isSNaN_quiet (hf : f.WF) {a : Bits f} (ha : a.isNaN = true) :
    (quiet a).isSNaN = false := by
  unfold isSNaN
  rw [decode_quiet hf (bexp_of_isNaN ha)]
  simp [Value.isSNaN, Value.cls, testBit_quietBit_self]

/-- The payload (the fraction bits below the quiet bit) is kept by quieting. -/
theorem payload_quiet (hf : f.WF) (a : Bits f) :
    (quiet a).frac % Value.quietBit f = a.frac % Value.quietBit f := by
  rw [frac_quiet hf, Value.quietBit]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : i < f.fracBits - 1
  · have : ¬ (f.fracBits - 1 = i) := by omega
    simp [h, this]
  · simp [h]

/-- Quieting a quiet NaN changes nothing. -/
theorem quiet_of_isQNaN (hf : f.WF) {a : Bits f} (ha : a.isQNaN = true) : quiet a = a := by
  have h := (isQNaN_iff a).1 ha
  apply ext_fields (sign_quiet hf a) (bexp_quiet hf a)
  rw [frac_quiet hf]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Value.quietBit, Nat.testBit_two_pow]
  have := (Nat.testBit_eq_decide_div_mod_eq (i := f.fracBits - 1) (x := a.frac))
  unfold Value.quietBit at h
  by_cases hi : f.fracBits - 1 = i
  · subst hi; simp [this, h.2.2]
  · simp [hi]


end Bits

/-! ## Signalling and quiet NaNs -/

namespace Bits

theorem isSNaN_of_not_isNaN {a : Bits f} (ha : a.isNaN = false) : a.isSNaN = false := by
  unfold isNaN at ha; unfold isSNaN
  generalize decode a = x at *
  cases x <;> simp_all [Value.isNaN, Value.isSNaN, Value.cls]
  split <;> (try split) <;> simp

theorem isNaN_of_isSNaN {a : Bits f} (ha : a.isSNaN = true) : a.isNaN = true := by
  cases h : a.isNaN
  · rw [isSNaN_of_not_isNaN h] at ha; cases ha
  · rfl

end Bits

/-! ## Class exclusivity, and the results `inf`, `zero` -/

namespace Bits

theorem isNaN_eq_false_of_isInf {a : Bits f} (h : a.isInf = true) : a.isNaN = false := by
  unfold isInf at h; unfold isNaN; cases hx : decode a <;> simp_all [Value.isInf, Value.isNaN]

theorem isNaN_eq_false_of_isFinite {a : Bits f} (h : a.isFinite = true) : a.isNaN = false := by
  unfold isFinite at h; unfold isNaN
  cases hx : decode a <;> simp_all [Value.isFinite, Value.isNaN]

theorem isInf_eq_false_of_isFinite {a : Bits f} (h : a.isFinite = true) : a.isInf = false := by
  unfold isFinite at h; unfold isInf
  cases hx : decode a <;> simp_all [Value.isFinite, Value.isInf]

theorem isFinite_of_isZero {a : Bits f} (h : a.isZero = true) : a.isFinite = true := by
  unfold isZero at h; unfold isFinite
  cases hx : decode a <;> simp_all [Value.isFinite, Value.isZero, Value.cls]
  split at h <;> simp_all

/-- Every encoding is exactly one of: a NaN, an infinity, a finite value. -/
theorem trichotomy (a : Bits f) :
    (a.isNaN = true ∧ a.isInf = false ∧ a.isFinite = false) ∨
    (a.isNaN = false ∧ a.isInf = true ∧ a.isFinite = false) ∨
    (a.isNaN = false ∧ a.isInf = false ∧ a.isFinite = true) := by
  unfold isNaN isInf isFinite
  cases decode a <;> simp [Value.isNaN, Value.isInf, Value.isFinite]

/-- A non-NaN, non-infinite encoding is finite. -/
theorem isFinite_of_not {a : Bits f} (h1 : a.isNaN = false) (h2 : a.isInf = false) :
    a.isFinite = true := by
  rcases trichotomy a with h | h | h <;> simp_all

end Bits

namespace Spec

theorem decode_inf (s : Bool) : decode (inf f s) = .inf s := decode_encode True.intro

theorem inf_sign (s : Bool) : (inf f s).sign = s := by rw [← decode_sign, decode_inf]; rfl

theorem inf_isInf (s : Bool) : (inf f s).isInf = true := by
  unfold Bits.isInf; rw [decode_inf]; rfl

theorem decode_zero (hf : f.WF) (s : Bool) : decode (zero f s) = .finite s 0 0 := by
  apply decode_encode
  refine ⟨?_, Nat.two_pow_pos _⟩
  have := Bits.zero_ne_maxBExp (f := f) (by have := hf.1; omega)
  omega

theorem zero_isZero (hf : f.WF) (s : Bool) : (zero f s).isZero = true := by
  unfold Bits.isZero; rw [decode_zero hf]; rfl

theorem zero_sign (s : Bool) : (zero f s).sign = s := by
  unfold zero encode Value.zero
  exact Bits.sign_ofFields (Nat.two_pow_pos _) (Nat.two_pow_pos _)

/-- `neg` on decoded values: the sign flips, all other fields are kept. -/
theorem decode_neg (a : Bits f) :
    decode (neg f a) =
      match decode a with
      | .finite s be m => .finite (!s) be m
      | .inf s => .inf (!s)
      | .nan s m => .nan (!s) m := by
  unfold decode
  rw [bexp_neg, frac_neg, sign_neg]
  split
  · split <;> rfl
  · rfl

theorem isNaN_neg (a : Bits f) : (neg f a).isNaN = a.isNaN := by
  unfold Bits.isNaN; rw [decode_neg]; cases decode a <;> rfl

theorem isInf_neg (a : Bits f) : (neg f a).isInf = a.isInf := by
  unfold Bits.isInf; rw [decode_neg]; cases decode a <;> rfl

theorem isNaN_abs (a : Bits f) : (abs f a).isNaN = a.isNaN := by
  unfold Bits.isNaN decode; rw [bexp_abs, frac_abs]
  split
  · split <;> rfl
  · rfl

/-! ## Classes and values of `neg` -/

section
variable {rm : RoundingMode}

theorem rat_neg (a : Bits f) : (decode (neg f a)).rat = -(decode a).rat := by
  rw [decode_neg]
  cases decode a with
  | finite s be m => exact rat_finite_not s be m
  | inf s => simp [Value.rat, Value.toRat?]
  | nan s m => simp [Value.rat, Value.toRat?]

theorem cls_neg (a : Bits f) : (neg f a).cls = a.cls := by
  unfold Bits.cls; rw [decode_neg]
  cases decode a <;> rfl

theorem isSNaN_neg (a : Bits f) : (neg f a).isSNaN = a.isSNaN := by
  unfold Bits.isSNaN Value.isSNaN; exact congrArg (· == FpClass.snan) (cls_neg a)

theorem isSubnormal_neg (a : Bits f) : (neg f a).isSubnormal = a.isSubnormal := by
  unfold Bits.isSubnormal Value.isSubnormal; exact congrArg (· == FpClass.subnormal) (cls_neg a)

theorem isZero_neg (a : Bits f) : (neg f a).isZero = a.isZero := by
  unfold Bits.isZero Value.isZero; exact congrArg (· == FpClass.zero) (cls_neg a)

theorem isZero_of_isInf {a : Bits f} (h : a.isInf = true) : a.isZero = false := by
  unfold Bits.isInf at h; unfold Bits.isZero
  cases hx : decode a <;> simp_all [Value.isInf, Value.isZero, Value.cls]

theorem isSubnormal_of_isInf {a : Bits f} (h : a.isInf = true) : a.isSubnormal = false := by
  unfold Bits.isInf at h; unfold Bits.isSubnormal
  cases hx : decode a <;> simp_all [Value.isInf, Value.isSubnormal, Value.cls]

theorem sumZeroSign_comm (x y : Value f) : sumZeroSign f rm x y = sumZeroSign f rm y x := by
  unfold sumZeroSign
  cases hx : x.isZero <;> cases hy : y.isZero <;> simp
  cases hxs : x.sign <;> cases hys : y.sign <;> simp
end

end Spec

end IEEEFloat

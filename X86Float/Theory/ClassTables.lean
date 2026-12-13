/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Ref.Correct
public import X86Float.Spec.Bijection

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.quiet.eq_1
  have := @IEEEFloat.Spec.abs.eq_1
  have := @IEEEFloat.Spec.inf.eq_1
  have := @IEEEFloat.Spec.neg.eq_1
  have := @IEEEFloat.Value.quietBit.eq_1
  trivial
namespace X86Float.Bits
export IEEEFloat.Bits (quiet.eq_1)
end X86Float.Bits
namespace X86Float.Spec
export IEEEFloat.Spec (abs.eq_1 inf.eq_1 neg.eq_1)
end X86Float.Spec
namespace X86Float.Value
export IEEEFloat.Value (quietBit.eq_1)
end X86Float.Value
-- END GENERATED ALIASES

/-!
# Special-value class tables

For each operation, the result class and the source of the result payload as
a function of the operand classes (finite, ±∞, ±0, quiet NaN, signalling
NaN), and the finite-arithmetic lemma: finite operands give `Spec.finite` of
the exact result, with the zero-sign rule, and the denormal flag.

* Field lemmas for the bit operations `Bits.quiet`, `Spec.neg`, `Spec.abs`.
* `NaN.quiet` of a NaN is a quiet NaN with the same sign and payload (the
  quiet bit set); the default NaN is a quiet NaN with sign 1 and payload 0.
* For each of `add sub mul div sqrt fma convert`: a decision table
  (`add_table`, ...) as an `if` cascade on the operand classes, and one
  lemma per row.
-/

namespace X86Float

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

theorem decode_defaultNaN (hf : f.WF) : decode (defaultNaN f) = .nan true (Value.quietBit f) :=
  decode_encode ⟨quietBit_pos f, quietBit_lt hf⟩

/-- The default NaN (QNaN floating-point indefinite) is a quiet NaN with sign
1, the quiet bit set and payload 0. -/
theorem defaultNaN_spec (hf : f.WF) :
    (defaultNaN f).isQNaN = true ∧ (defaultNaN f).sign = true ∧
      (defaultNaN f).frac = Value.quietBit f ∧ (defaultNaN f).frac % Value.quietBit f = 0 := by
  have hd := decode_defaultNaN hf
  have hs : (defaultNaN f).sign = true := by rw [← decode_sign, hd]; rfl
  have hfr : (defaultNaN f).frac = Value.quietBit f :=
    frac_ofFields (Bijection.maxBExp_lt f) (quietBit_lt hf)
  refine ⟨?_, hs, hfr, by rw [hfr, Nat.mod_self]⟩
  unfold isQNaN; rw [hd]
  simp [Value.isQNaN, Value.cls, Nat.div_self (quietBit_pos f)]

theorem defaultNaN_isNaN (hf : f.WF) : (defaultNaN f).isNaN = true := by
  unfold isNaN; rw [decode_defaultNaN hf]; rfl

end Bits

/-! ## NaN propagation -/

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

namespace NaN

theorem propagate_one (a : Bits f) :
    propagate [a] = if a.isNaN then some (quiet a, { invalid := a.isSNaN }) else none := by
  unfold propagate
  cases ha : a.isNaN <;> simp [List.find?, ha]

/-- Two-operand NaN propagation: the first NaN operand, quieted; invalid iff
some operand is a signalling NaN. -/
theorem propagate_two (a b : Bits f) :
    propagate [a, b] =
      if a.isNaN then some (quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then some (quiet b, { invalid := b.isSNaN })
      else none := by
  unfold propagate
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp [List.find?, ha, hb, Bits.isSNaN_of_not_isNaN]

theorem propagate_three (a b c : Bits f) :
    propagate [a, b, c] =
      if a.isNaN then some (quiet a, { invalid := a.isSNaN || b.isSNaN || c.isSNaN })
      else if b.isNaN then some (quiet b, { invalid := b.isSNaN || c.isSNaN })
      else if c.isNaN then some (quiet c, { invalid := c.isSNaN })
      else none := by
  unfold propagate
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> cases hc : c.isNaN <;>
    simp [List.find?, ha, hb, hc, Bits.isSNaN_of_not_isNaN, Bool.or_assoc]

end NaN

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

end Spec

/-! ## Addition -/

namespace Spec

variable {rm : RoundingMode}

/-- The class table of `add`.  Rows, in priority order:
* `a` a NaN: `a` quieted; invalid iff `a` or `b` is a signalling NaN;
* `b` a NaN: `b` quieted; invalid iff `b` is a signalling NaN;
* `∞ + ∞` of equal signs: that infinity; of opposite signs: the default NaN
  with invalid;
* `±∞ + y` and `x + ±∞` with the other operand finite: that infinity, with
  the denormal flag of the finite operand;
* both finite: the finite arithmetic lemma — `finite` of the exact sum, with
  the zero sign `sumZeroSign`, and the denormal flag. -/
theorem add_table (a b : Bits f) :
    add f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then
        (if a.sign = b.sign then (inf f a.sign, {}) else NaN.invalid f)
      else if a.isInf then (inf f a.sign, denormalFlag f [b])
      else if b.isInf then (inf f b.sign, denormalFlag f [a])
      else
        let (r, fl) := finite f rm ((decode a).rat + (decode b).rat)
          (sumZeroSign f rm (decode a) (decode b))
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [Spec.add_eq_legacy]; unfold Legacy.add
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf
      rw [← decode_sign a, ← decode_sign b]
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
      split <;> simp_all
    · simp
  · simp

theorem add_nan_left {a : Bits f} (b : Bits f) (ha : a.isNaN = true) :
    add f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [add_table]; simp [ha]

theorem add_nan_right {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = true) :
    add f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [add_table]; simp [ha, hb]

theorem add_inf_inf_same {a b : Bits f} (ha : a.isInf = true) (hb : b.isInf = true)
    (h : a.sign = b.sign) : add f rm a b = (inf f a.sign, {}) := by
  rw [add_table]
  simp [ha, hb, h, Bits.isNaN_eq_false_of_isInf ha, Bits.isNaN_eq_false_of_isInf hb]

theorem add_inf_inf_opp {a b : Bits f} (ha : a.isInf = true) (hb : b.isInf = true)
    (h : a.sign ≠ b.sign) : add f rm a b = NaN.invalid f := by
  rw [add_table]
  simp [ha, hb, h, Bits.isNaN_eq_false_of_isInf ha, Bits.isNaN_eq_false_of_isInf hb]

theorem add_inf_finite {a b : Bits f} (ha : a.isInf = true) (hb : b.isFinite = true) :
    add f rm a b = (inf f a.sign, denormalFlag f [b]) := by
  rw [add_table]
  simp [ha, Bits.isInf_eq_false_of_isFinite hb, Bits.isNaN_eq_false_of_isInf ha,
    Bits.isNaN_eq_false_of_isFinite hb]

theorem add_finite_inf {a b : Bits f} (ha : a.isFinite = true) (hb : b.isInf = true) :
    add f rm a b = (inf f b.sign, denormalFlag f [a]) := by
  rw [add_table]
  simp [hb, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isInf hb,
    Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `add`: the rounding of the exact sum, with the IEEE
zero-sign rule, plus the denormal-operand flag. -/
theorem add_finite {a b : Bits f} (ha : a.isFinite = true) (hb : b.isFinite = true) :
    add f rm a b =
      ((finite f rm ((decode a).rat + (decode b).rat) (sumZeroSign f rm (decode a) (decode b))).1,
       (finite f rm ((decode a).rat + (decode b).rat)
          (sumZeroSign f rm (decode a) (decode b))).2 ||| denormalFlag f [a, b]) := by
  rw [add_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

/-! ## Subtraction -/

/-- The class table of `sub` (`a - b`): as `add` with the sign of `b`
flipped; in the finite case the zero sign is that of `a + (-b)`. -/
theorem sub_table (a b : Bits f) :
    sub f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then
        (if a.sign ≠ b.sign then (inf f a.sign, {}) else NaN.invalid f)
      else if a.isInf then (inf f a.sign, denormalFlag f [b])
      else if b.isInf then (inf f (!b.sign), denormalFlag f [a])
      else
        let (r, fl) := finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [Spec.sub_eq_legacy]; unfold Legacy.sub
  rw [NaN.propagate_two, decode_neg]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf
      rw [← decode_sign a, ← decode_sign b]
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
      split <;> simp_all
    · simp
  · simp

/-! ## Multiplication -/

/-- The class table of `mul`.  With `s` the xor of the operand signs:
NaN operands as for `add`; `∞ × 0` and `0 × ∞` are invalid (default NaN);
`∞ × y` and `x × ∞` otherwise give the infinity of sign `s`; finite
operands give `finite` of the exact product with zero sign `s`. -/
theorem mul_table (a b : Bits f) :
    mul f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf then
        (if b.isZero then NaN.invalid f else (inf f (a.sign != b.sign), denormalFlag f [b]))
      else if b.isInf then
        (if a.isZero then NaN.invalid f else (inf f (a.sign != b.sign), denormalFlag f [a]))
      else
        let (r, fl) := finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [Spec.mul_eq_legacy]; unfold Legacy.mul
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf Bits.isZero
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf, Value.isZero, Value.cls]
    · simp
  · simp

/-! ## Division -/

/-- The class table of `div` (`a / b`).  With `s` the xor of the signs: NaN
operands as for `add`; `∞ / ∞` invalid; `∞ / y` the infinity of sign `s`;
`x / ∞` the zero of sign `s`; `0 / 0` invalid; `x / 0` (x ≠ 0) the infinity
of sign `s` with divide-by-zero; otherwise `finite` of the exact quotient
with zero sign `s`. -/
theorem div_table (a b : Bits f) :
    div f rm a b =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN })
      else if b.isNaN then (NaN.quiet b, { invalid := b.isSNaN })
      else if a.isInf && b.isInf then NaN.invalid f
      else if a.isInf then (inf f (a.sign != b.sign), denormalFlag f [b])
      else if b.isInf then (zero f (a.sign != b.sign), denormalFlag f [a])
      else if b.isZero then
        (if a.isZero then NaN.invalid f else (inf f (a.sign != b.sign), { divByZero := true }))
      else
        let (r, fl) := finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)
        (r, fl ||| denormalFlag f [a, b]) := by
  simp only [Spec.div_eq_legacy]; unfold Legacy.div
  rw [NaN.propagate_two]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · simp only [Bool.false_eq_true, ite_false]
      unfold Bits.isNaN at ha hb
      unfold Bits.isInf Bits.isZero
      generalize decode a = x at *
      generalize decode b = y at *
      cases x <;> cases y <;> simp_all [Value.isNaN, Value.isInf]
    · simp
  · simp

/-! ## Square root -/

/-- The class table of `sqrt`: a NaN is quieted (invalid iff signalling);
`√+∞ = +∞`; `√−∞` is invalid; `√±0 = ±0` (the operand itself, no flags); a
negative nonzero finite operand is invalid; a positive finite operand gives
`sqrtPos` of its value, with the denormal flag. -/
theorem sqrt_table (a : Bits f) :
    sqrt f rm a =
      if a.isNaN then (NaN.quiet a, { invalid := a.isSNaN })
      else if a.isInf then (if a.sign then NaN.invalid f else (inf f false, {}))
      else if a.isZero then (a, {})
      else if a.sign then NaN.invalid f
      else let (r, fl) := sqrtPos f rm (decode a).rat; (r, fl ||| denormalFlag f [a]) := by
  simp only [Spec.sqrt_eq_legacy]; unfold Legacy.sqrt
  rw [NaN.propagate_one]
  cases ha : a.isNaN
  · simp only [Bool.false_eq_true, ite_false]
    unfold Bits.isNaN at ha
    unfold Bits.isInf Bits.isZero
    rw [← decode_sign a]
    generalize decode a = x at *
    rcases x with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> simp_all [Value.isNaN, Value.isInf, Value.sign]
  · simp

/-! ## Fused multiply-add -/

/-- The class table of `fma x y z` (`x * y + z`).  With `zeroInf` the
`0 × ∞` condition and `ps` the sign of the product:
* some NaN operand: the first NaN in the order `x, y, z`, quieted; invalid iff
  some operand is a signalling NaN (so `0 × ∞ + qNaN` raises none; Intel
  SDM Vol. 1 §14.5.2, Table 14-17);
* `zeroInf`: invalid (default NaN);
* an infinite product: `∞ + (−∞)` is invalid, otherwise the infinity of sign
  `ps`;
* `z` infinite (finite product): `z`'s infinity;
* all finite: `finite` of the exact `x * y + z`, with the zero-sign rule. -/
theorem fma_table (x y z : Bits f) :
    fma f rm x y z =
      let zeroInf := (x.isZero && y.isInf) || (x.isInf && y.isZero)
      if x.isNaN || y.isNaN || z.isNaN then
        (NaN.quiet (if x.isNaN then x else if y.isNaN then y else z),
          { invalid := x.isSNaN || y.isSNaN || z.isSNaN })
      else if zeroInf then NaN.invalid f
      else if x.isInf || y.isInf then
        (if z.isInf && z.sign != (x.sign != y.sign) then NaN.invalid f
         else (inf f (x.sign != y.sign), denormalFlag f [x, y, z]))
      else if z.isInf then (inf f z.sign, denormalFlag f [x, y, z])
      else
        let p := (decode x).rat * (decode y).rat
        let zs := if p = 0 && z.isZero && (x.sign != y.sign) == z.sign then x.sign != y.sign
          else rm == .down
        let (r, fl) := finite f rm (p + (decode z).rat) zs
        (r, fl ||| denormalFlag f [x, y, z]) := by
  simp only [Spec.fma_eq_legacy]; unfold Legacy.fma
  rw [NaN.propagate_three, ← decode_sign x, ← decode_sign y, ← decode_sign z]
  have e1 : ∀ c : Bits f, (decode c).isZero = c.isZero := fun _ => rfl
  have e2 : ∀ c : Bits f, (decode c).isInf = c.isInf := fun _ => rfl
  simp only [e1, e2]
  cases hx : x.isNaN
  · cases hy : y.isNaN
    · cases hz : z.isNaN
      · simp
      · simp [hx, hy, Bits.isSNaN_of_not_isNaN]
    · simp [hx, Bits.isSNaN_of_not_isNaN]
  · simp

/-! ## Conversion between formats -/

/-- The class table of `convert`: a NaN by `NaN.convert`; an infinity or
zero keeps its sign; a finite value is rounded to the destination, with
the denormal flag for a subnormal source. -/
theorem convert_table (src dst : Format) (rm : RoundingMode) (a : Bits src) :
    convert src dst rm a =
      if a.isNaN then NaN.convert src dst a
      else if a.isInf then (inf dst a.sign, {})
      else
        let (r, fl) := finite dst rm (decode a).rat a.sign
        (r, fl ||| { denormal := a.isSubnormal }) := by
  simp only [Spec.convert_eq_legacy]; unfold Legacy.convert Bits.isNaN Bits.isInf Bits.isSubnormal
  rw [← decode_sign a]
  cases decode a <;> simp [Value.isNaN, Value.isInf, Value.sign, inf]

/-! ## Rows of the tables for `sub mul div sqrt convert` -/

section Rows

variable {a b : Bits f}

theorem sub_nan_left (b : Bits f) (ha : a.isNaN = true) :
    sub f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [sub_table]; simp [ha]

theorem sub_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    sub f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [sub_table]; simp [ha, hb]

/-- Finite arithmetic for `sub`: the rounding of the exact difference; the
zero sign is that of `a + (-b)`. -/
theorem sub_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    sub f rm a b =
      ((finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))).1,
       (finite f rm ((decode a).rat - (decode b).rat)
          (sumZeroSign f rm (decode a) (decode (neg f b)))).2 ||| denormalFlag f [a, b]) := by
  rw [sub_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem mul_nan_left (b : Bits f) (ha : a.isNaN = true) :
    mul f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [mul_table]; simp [ha]

theorem mul_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    mul f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [mul_table]; simp [ha, hb]

theorem mul_inf_zero (ha : a.isInf = true) (hb : b.isZero = true) : mul f rm a b = NaN.invalid f := by
  rw [mul_table]
  simp [ha, hb, Bits.isNaN_eq_false_of_isInf ha,
    Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)]

theorem mul_zero_inf (ha : a.isZero = true) (hb : b.isInf = true) : mul f rm a b = NaN.invalid f := by
  rw [mul_table]
  simp [ha, hb, Bits.isNaN_eq_false_of_isInf hb,
    Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha),
    Bits.isInf_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)]

/-- Finite arithmetic for `mul`: the rounding of the exact product; an
exact zero has the xor of the operand signs. -/
theorem mul_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    mul f rm a b =
      ((finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)).1,
       (finite f rm ((decode a).rat * (decode b).rat) (a.sign != b.sign)).2 |||
         denormalFlag f [a, b]) := by
  rw [mul_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem div_nan_left (b : Bits f) (ha : a.isNaN = true) :
    div f rm a b = (NaN.quiet a, { invalid := a.isSNaN || b.isSNaN }) := by
  rw [div_table]; simp [ha]

theorem div_nan_right (ha : a.isNaN = false) (hb : b.isNaN = true) :
    div f rm a b = (NaN.quiet b, { invalid := b.isSNaN }) := by
  rw [div_table]; simp [ha, hb]

/-- `x / ±0` for finite nonzero `x`: the infinity of the xor sign, with
divide-by-zero. -/
theorem div_by_zero (ha : a.isFinite = true) (ha0 : a.isZero = false) (hb : b.isZero = true) :
    div f rm a b = (inf f (a.sign != b.sign), { divByZero := true }) := by
  have hbf := Bits.isFinite_of_isZero hb
  rw [div_table]
  simp [ha0, hb, Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hbf,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hbf]

theorem div_zero_zero (ha : a.isZero = true) (hb : b.isZero = true) : div f rm a b = NaN.invalid f := by
  have haf := Bits.isFinite_of_isZero ha
  have hbf := Bits.isFinite_of_isZero hb
  rw [div_table]
  simp [ha, hb, Bits.isInf_eq_false_of_isFinite haf, Bits.isInf_eq_false_of_isFinite hbf,
    Bits.isNaN_eq_false_of_isFinite haf, Bits.isNaN_eq_false_of_isFinite hbf]

/-- Finite arithmetic for `div`: the rounding of the exact quotient, for a
nonzero finite divisor. -/
theorem div_finite (ha : a.isFinite = true) (hb : b.isFinite = true) (hb0 : b.isZero = false) :
    div f rm a b =
      ((finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)).1,
       (finite f rm ((decode a).rat / (decode b).rat) (a.sign != b.sign)).2 |||
         denormalFlag f [a, b]) := by
  rw [div_table]
  simp [hb0, Bits.isInf_eq_false_of_isFinite ha, Bits.isInf_eq_false_of_isFinite hb,
    Bits.isNaN_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite hb]

theorem sqrt_nan (ha : a.isNaN = true) : sqrt f rm a = (NaN.quiet a, { invalid := a.isSNaN }) := by
  rw [sqrt_table]; simp [ha]

theorem sqrt_zero (ha : a.isZero = true) : sqrt f rm a = (a, {}) := by
  have haf := Bits.isFinite_of_isZero ha
  rw [sqrt_table]
  simp [ha, Bits.isInf_eq_false_of_isFinite haf, Bits.isNaN_eq_false_of_isFinite haf]

theorem sqrt_neg_finite (ha : a.isFinite = true) (ha0 : a.isZero = false) (hs : a.sign = true) :
    sqrt f rm a = NaN.invalid f := by
  rw [sqrt_table]
  simp [ha0, hs, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `sqrt`: a positive finite operand gives `sqrtPos`
of its value. -/
theorem sqrt_pos_finite (ha : a.isFinite = true) (ha0 : a.isZero = false) (hs : a.sign = false) :
    sqrt f rm a = ((sqrtPos f rm (decode a).rat).1,
      (sqrtPos f rm (decode a).rat).2 ||| denormalFlag f [a]) := by
  rw [sqrt_table]
  simp [ha0, hs, Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

/-- Finite arithmetic for `fma`: three finite operands (so no NaN and no
`0 × ∞` case) give the single rounding of the exact `x * y + z`.  An exact
zero result has the sign of the product `x.sign != y.sign` when the product
is zero, `z` is a zero, and the two signs agree; otherwise the sum is an
exact zero of opposite-signed or nonzero terms and is `-0` exactly in round
down.  The denormal flag is that of the three operands. -/
theorem fma_finite {x y z : Bits f} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) :
    fma f rm x y z =
      ((finite f rm ((decode x).rat * (decode y).rat + (decode z).rat)
          (if (decode x).rat * (decode y).rat = 0 && z.isZero && (x.sign != y.sign) == z.sign
           then x.sign != y.sign else rm == .down)).1,
       (finite f rm ((decode x).rat * (decode y).rat + (decode z).rat)
          (if (decode x).rat * (decode y).rat = 0 && z.isZero && (x.sign != y.sign) == z.sign
           then x.sign != y.sign else rm == .down)).2 ||| denormalFlag f [x, y, z]) := by
  rw [fma_table]
  simp [Bits.isInf_eq_false_of_isFinite hx, Bits.isInf_eq_false_of_isFinite hy,
    Bits.isInf_eq_false_of_isFinite hz, Bits.isNaN_eq_false_of_isFinite hx,
    Bits.isNaN_eq_false_of_isFinite hy, Bits.isNaN_eq_false_of_isFinite hz]

theorem convert_nan (src dst : Format) (rm : RoundingMode) {a : Bits src} (ha : a.isNaN = true) :
    convert src dst rm a = NaN.convert src dst a := by
  rw [convert_table]; simp [ha]

/-- Finite arithmetic for `convert`: the rounding of the source value; an
exact zero keeps its sign. -/
theorem convert_finite (src dst : Format) (rm : RoundingMode) {a : Bits src}
    (ha : a.isFinite = true) :
    convert src dst rm a = ((finite dst rm (decode a).rat a.sign).1,
      (finite dst rm (decode a).rat a.sign).2 ||| { denormal := a.isSubnormal }) := by
  rw [convert_table]
  simp [Bits.isInf_eq_false_of_isFinite ha, Bits.isNaN_eq_false_of_isFinite ha]

end Rows

end Spec

namespace NaN

theorem convert_frac_lt (src dst : Format) (a : Bits src) :
    (if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
      else a.frac / 2 ^ (src.fracBits - dst.fracBits)) < 2 ^ dst.fracBits := by
  have h := a.frac_lt
  split
  · rename_i hle
    have : 2 ^ dst.fracBits = 2 ^ src.fracBits * 2 ^ (dst.fracBits - src.fracBits) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  · rename_i hle
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- A converted NaN: the sign is kept, the fraction is shifted to the
destination width with the quiet bit set; it is a quiet NaN; invalid iff the
source is signalling. -/
theorem decode_convert (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    decode (convert src dst a).1 =
      .nan a.sign ((if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
        else a.frac / 2 ^ (src.fracBits - dst.fracBits)) ||| Value.quietBit dst) := by
  unfold convert
  apply decode_encode
  refine ⟨?_, Nat.or_lt_two_pow (convert_frac_lt src dst a) (Bits.quietBit_lt hdst)⟩
  apply Nat.pos_of_ne_zero
  intro h
  have := Bits.testBit_quietBit_self dst
    (if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
        else a.frac / 2 ^ (src.fracBits - dst.fracBits))
  rw [h, Nat.zero_div] at this
  exact absurd this (by decide)

theorem convert_isQNaN (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    (convert src dst a).1.isQNaN = true ∧ (convert src dst a).1.sign = a.sign ∧
      (convert src dst a).2 = { invalid := a.isSNaN } := by
  refine ⟨?_, ?_, rfl⟩
  · unfold Bits.isQNaN; rw [decode_convert src dst hdst]
    simp [Value.isQNaN, Value.cls, Bits.testBit_quietBit_self]
  · rw [← decode_sign, decode_convert src dst hdst]; rfl

theorem convert_isNaN (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    (convert src dst a).1.isNaN = true := by
  unfold Bits.isNaN; rw [decode_convert src dst hdst]; rfl

end NaN

end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.Bits
export X86Float.Bits (bexp_of_isNaN bexp_quiet decode_defaultNaN decode_quiet defaultNaN_isNaN defaultNaN_spec frac_quiet getLsbD_quietMask)
export X86Float.Bits (getLsbD_signMask isFinite_of_isZero isFinite_of_not isInf_eq_false_of_isFinite isNaN_eq_false_of_isFinite isNaN_eq_false_of_isInf isNaN_of_isSNaN isNaN_quiet)
export X86Float.Bits (isQNaN_quiet isSNaN_of_not_isNaN isSNaN_quiet payload_quiet quietBit_lt quietBit_pos quiet_of_isQNaN sign_eq_getLsbD)
export X86Float.Bits (sign_lt_width sign_quiet testBit_bexp testBit_frac testBit_quietBit_self trichotomy)
end IEEEFloat.Bits
-- END GENERATED METHOD ALIASES

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloat
public import IEEEFloat.Core.LeanFloatCompare
public import IEEEFloat.Core.LeanFloatInt
public import X86Float.API
public import X86Float.Theory.Policy
public import X86Float.Theory.ClassTables

@[expose] public section

/-!
# Lean core's `Float` and `Float32` against the x86 model

In round to nearest even with the default MXCSR, core's model-defined
arithmetic on `Float` and `Float32` is the x86 scalar SSE/FMA arithmetic of
this library up to NaN canonicalisation (`IEEEFloat.Core.canon`, which maps
every NaN to `0x7FF8000000000000`, resp. `0x7FC00000`):

`(a + b).toBits.toBitVec = canon (X86Float.F64.add a.toBits.toBitVec b.toBits.toBitVec)`

and the same for `-`, `*`, `/`, `Float.sqrt` and `Float.fma`.  On raw
encodings, `isNaN_add` and `add_eq_float` give the bit-level form: the x86
result is a NaN exactly when core's is, and otherwise has core's bits.
-/

namespace X86Float

open IEEEFloat

/-- The x86 policy (default MXCSR) is one core's model can match on every
well-formed format: no flushing, and NaN propagation returns a NaN for a NaN operand. -/
theorem x86Policy_coreCompatible (f : Format) [hf : f.IsWF] : x86Policy.CoreCompatible f where
  flushInput := rfl
  flushOutput := rfl
  lawful := x86Policy_nan_lawful
  nan1 a h := by
    show (NaN.propagate [a]).map _ = _
    rw [NaN.propagate_one, ite_eq_left h]
    simp only [Option.map_some]
    rw [show NaN.quiet a = Bits.quiet a from rfl, Bits.isNaN_quiet hf.wf h]
  nan2 a b h := by
    show (NaN.propagate [a, b]).map _ = _
    rw [NaN.propagate_two]
    cases ha : a.isNaN
    · have hb : b.isNaN = true := by simpa [ha] using h
      simp only [Bool.false_eq_true, ite_false, hb, ite_true, Option.map_some]
      rw [show NaN.quiet b = Bits.quiet b from rfl, Bits.isNaN_quiet hf.wf hb]
    · simp only [ite_true, Option.map_some]
      rw [show NaN.quiet a = Bits.quiet a from rfl, Bits.isNaN_quiet hf.wf ha]
  nan3 x y z h := by
    show (NaN.propagate [x, y, z]).map _ = _
    rw [NaN.propagate_three]
    cases hx : x.isNaN
    · cases hy : y.isNaN
      · have hz : z.isNaN = true := by simpa [hx, hy] using h
        simp only [Bool.false_eq_true, ite_false, hz, ite_true, Option.map_some]
        rw [show NaN.quiet z = Bits.quiet z from rfl, Bits.isNaN_quiet hf.wf hz]
      · simp only [Bool.false_eq_true, ite_false, ite_true, Option.map_some]
        rw [show NaN.quiet y = Bits.quiet y from rfl, Bits.isNaN_quiet hf.wf hy]
    · simp only [ite_true, Option.map_some]
      rw [show NaN.quiet x = Bits.quiet x from rfl, Bits.isNaN_quiet hf.wf hx]

namespace F64

theorem float_add (a b : Float) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_add (x86Policy_coreCompatible _) a b

theorem isNaN_add (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (add a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_add (x86Policy_coreCompatible _) a b

theorem add_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    add a b = ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_add (x86Policy_coreCompatible _) a b h

theorem float_sub (a b : Float) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_sub (x86Policy_coreCompatible _) a b

theorem isNaN_sub (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (sub a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_sub (x86Policy_coreCompatible _) a b

theorem sub_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    sub a b = ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_sub (x86Policy_coreCompatible _) a b h

theorem float_mul (a b : Float) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_mul (x86Policy_coreCompatible _) a b

theorem isNaN_mul (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (mul a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_mul (x86Policy_coreCompatible _) a b

theorem mul_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    mul a b = ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_mul (x86Policy_coreCompatible _) a b h

theorem float_div (a b : Float) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_div (x86Policy_coreCompatible _) a b

theorem isNaN_div (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (div a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_div (x86Policy_coreCompatible _) a b

theorem div_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    div a b = ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_div (x86Policy_coreCompatible _) a b h

theorem float_sqrt (a : Float) :
    (Float.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt a.toBits.toBitVec) :=
  Core.float64_sqrt (x86Policy_coreCompatible _) a

theorem isNaN_sqrt (a : BitVec 64) :
    Bits.isNaN (f := fmt) (sqrt a) = Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.isNaN64_sqrt (x86Policy_coreCompatible _) a

theorem sqrt_eq_float (a : BitVec 64) (h : Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    sqrt a = (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.eq64_sqrt (x86Policy_coreCompatible _) a h

theorem float_fma (a b c : Float) :
    (Float.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (fma a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec) :=
  Core.float64_fma (x86Policy_coreCompatible _) a b c

theorem isNaN_fma (a b c : BitVec 64) :
    Bits.isNaN (f := fmt) (fma a b c) = Bits.isNaN (f := fmt) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.isNaN64_fma (x86Policy_coreCompatible _) a b c

theorem fma_eq_float (a b c : BitVec 64) (h : Bits.isNaN (f := fmt) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    fma a b c = (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.eq64_fma (x86Policy_coreCompatible _) a b c h

end F64

namespace F32

theorem float_add (a b : Float32) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_add (x86Policy_coreCompatible _) a b

theorem isNaN_add (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (add a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_add (x86Policy_coreCompatible _) a b

theorem add_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    add a b = ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_add (x86Policy_coreCompatible _) a b h

theorem float_sub (a b : Float32) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_sub (x86Policy_coreCompatible _) a b

theorem isNaN_sub (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (sub a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_sub (x86Policy_coreCompatible _) a b

theorem sub_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    sub a b = ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_sub (x86Policy_coreCompatible _) a b h

theorem float_mul (a b : Float32) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_mul (x86Policy_coreCompatible _) a b

theorem isNaN_mul (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (mul a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_mul (x86Policy_coreCompatible _) a b

theorem mul_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    mul a b = ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_mul (x86Policy_coreCompatible _) a b h

theorem float_div (a b : Float32) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_div (x86Policy_coreCompatible _) a b

theorem isNaN_div (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (div a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_div (x86Policy_coreCompatible _) a b

theorem div_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    div a b = ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_div (x86Policy_coreCompatible _) a b h

theorem float_sqrt (a : Float32) :
    (Float32.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt a.toBits.toBitVec) :=
  Core.float32_sqrt (x86Policy_coreCompatible _) a

theorem isNaN_sqrt (a : BitVec 32) :
    Bits.isNaN (f := fmt) (sqrt a) = Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.isNaN32_sqrt (x86Policy_coreCompatible _) a

theorem sqrt_eq_float (a : BitVec 32) (h : Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    sqrt a = (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.eq32_sqrt (x86Policy_coreCompatible _) a h

theorem float_fma (a b c : Float32) :
    (Float32.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (fma a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec) :=
  Core.float32_fma (x86Policy_coreCompatible _) a b c

theorem isNaN_fma (a b c : BitVec 32) :
    Bits.isNaN (f := fmt) (fma a b c) = Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.isNaN32_fma (x86Policy_coreCompatible _) a b c

theorem fma_eq_float (a b c : BitVec 32) (h : Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    fma a b c = (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.eq32_fma (x86Policy_coreCompatible _) a b c h

end F32

-- generated: comparisons and conversions

namespace F64

/-! ### Comparisons, classification, sign operations -/

theorem float_lt (a b : Float) : a.lt b = lt a.toBits.toBitVec b.toBits.toBitVec :=
  Core.lt_eq (f := fmt) _ _

theorem lt_eq_float_lt (a b : BitVec 64) : lt a b = (Float.ofBits (.ofBitVec a)).lt (Float.ofBits (.ofBitVec b)) :=
  (Core.spec_lt (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits64_lt rfl a b)

theorem float_le (a b : Float) : a.le b = le a.toBits.toBitVec b.toBits.toBitVec :=
  Core.le_eq (f := fmt) _ _

theorem le_eq_float_le (a b : BitVec 64) : le a b = (Float.ofBits (.ofBitVec a)).le (Float.ofBits (.ofBitVec b)) :=
  (Core.spec_le (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits64_le rfl a b)

theorem float_beq (a b : Float) : a.beq b = eq a.toBits.toBitVec b.toBits.toBitVec :=
  Core.beq_eq (f := fmt) _ _

theorem eq_eq_float_beq (a b : BitVec 64) : eq a b = (Float.ofBits (.ofBitVec a)).beq (Float.ofBits (.ofBitVec b)) :=
  (Core.spec_eq (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits64_beq rfl a b)

theorem float_isNaN (a : Float) : a.isNaN = isNaN a.toBits.toBitVec := Core.float64_isNaN a

theorem isNaN_eq_float (a : BitVec 64) : isNaN a = (Float.ofBits (.ofBitVec a)).isNaN := Core.ofBits64_isNaN a

theorem float_isInf (a : Float) : a.isInf = isInf a.toBits.toBitVec := Core.float64_isInf a

theorem isInf_eq_float (a : BitVec 64) : isInf a = (Float.ofBits (.ofBitVec a)).isInf := Core.ofBits64_isInf a

theorem float_isFinite (a : Float) : a.isFinite = isFinite a.toBits.toBitVec := Core.float64_isFinite a

theorem isFinite_eq_float (a : BitVec 64) : isFinite a = (Float.ofBits (.ofBitVec a)).isFinite := Core.ofBits64_isFinite a

theorem float_neg (a : Float) : (-a).toBits.toBitVec = Core.canon (f := fmt) (neg a.toBits.toBitVec) :=
  Core.float64_neg a

theorem isNaN_neg (a : BitVec 64) :
    Bits.isNaN (f := fmt) (neg a) = Bits.isNaN (f := fmt) (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec := Core.isNaN64_neg a

theorem neg_eq_float (a : BitVec 64) (h : Bits.isNaN (f := fmt) (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    neg a = (-(Float.ofBits (.ofBitVec a))).toBits.toBitVec := Core.eq64_neg a h

theorem float_abs (a : Float) : (Float.abs a).toBits.toBitVec = Core.canon (f := fmt) (abs a.toBits.toBitVec) :=
  Core.float64_abs a

theorem isNaN_abs (a : BitVec 64) :
    Bits.isNaN (f := fmt) (abs a) = Bits.isNaN (f := fmt) (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec := Core.isNaN64_abs a

theorem abs_eq_float (a : BitVec 64) (h : Bits.isNaN (f := fmt) (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    abs a = (Float.abs (Float.ofBits (.ofBitVec a))).toBits.toBitVec := Core.eq64_abs a h

/-! ### `minimum`/`maximum` against `minsd`/`maxsd` where they agree: numbers, not both zeros -/

theorem float_minimum_of_num {a b : Float} (ha : isNaN a.toBits.toBitVec = false)
    (hb : isNaN b.toBits.toBitVec = false)
    (hz : ¬(isZero a.toBits.toBitVec = true ∧ isZero b.toBits.toBitVec = true)) :
    (Float.minimum a b).toBits.toBitVec = min a.toBits.toBitVec b.toBits.toBitVec := by
  rw [Core.float64_minimum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt false _ _).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN false ha hb),
    Core.minMaxSel_false_of_num ha hb hz]
  rfl

theorem min_eq_float_minimum {a b : BitVec 64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hz : ¬(isZero a = true ∧ isZero b = true)) :
    min a b = (Float.minimum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  have hs : (IEEEFloat.Spec.minimum x86Policy fmt a b).1 = min a b := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a b).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.minMaxSel_false_of_num ha hb hz]; rfl
  have hn : (IEEEFloat.Spec.minimum x86Policy fmt a b).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a b).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb]; exact Core.minMaxSel_isNaN false ha hb
  rw [← hs]
  exact Core.eq64_minimum (x86Policy_coreCompatible _) a b (by rw [← Core.isNaN64_minimum (x86Policy_coreCompatible _)]; exact hn)

theorem float_maximum_of_num {a b : Float} (ha : isNaN a.toBits.toBitVec = false)
    (hb : isNaN b.toBits.toBitVec = false)
    (hz : ¬(isZero a.toBits.toBitVec = true ∧ isZero b.toBits.toBitVec = true)) :
    (Float.maximum a b).toBits.toBitVec = max a.toBits.toBitVec b.toBits.toBitVec := by
  rw [Core.float64_maximum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt true _ _).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN true ha hb),
    Core.minMaxSel_true_of_num hz]
  rfl

theorem max_eq_float_maximum {a b : BitVec 64} (ha : isNaN a = false) (hb : isNaN b = false)
    (hz : ¬(isZero a = true ∧ isZero b = true)) :
    max a b = (Float.maximum (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b))).toBits.toBitVec := by
  have hs : (IEEEFloat.Spec.maximum x86Policy fmt a b).1 = max a b := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a b).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.minMaxSel_true_of_num hz]; rfl
  have hn : (IEEEFloat.Spec.maximum x86Policy fmt a b).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a b).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb]; exact Core.minMaxSel_isNaN true ha hb
  rw [← hs]
  exact Core.eq64_maximum (x86Policy_coreCompatible _) a b (by rw [← Core.isNaN64_maximum (x86Policy_coreCompatible _)]; exact hn)

/-! ### Integer conversions -/

theorem float_toUInt32 {a : Float} {u : UInt32} (h : toUInt32? a.toBits.toBitVec = some u) :
    a.toUInt32 = u := by
  unfold toUInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float64_toUInt32_of_some ht

/-- In range, the model's `toInt32` is `cvtt32` (the signed conversions of `Float` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt32_cvtt {a : Float} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toModel.toInt32 = i ∧ a.toModel.toInt32.toBitVec = cvtt32 a.toBits.toBitVec := by
  unfold toInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model64_toInt32_of_some ht, ?_⟩
    rw [Core.model64_toInt32_of_some ht]
    exact (Core.spec_toInt_of_some (P := x86Policy) rfl true 32 ht).symm

theorem ofUInt32_toFloat (n : UInt32) : n.toFloat.toBits.toBitVec = ofUInt32 n.toBitVec :=
  Core.ofUInt32_toFloat (P := x86Policy) rfl n

theorem model_ofInt32 (n : Int32) : (Float.Model.ofInt32 n).toBits.toBitVec = ofInt32 n.toBitVec :=
  Core.model64_ofInt32 (P := x86Policy) rfl n

theorem float_toUInt64 {a : Float} {u : UInt64} (h : toUInt64? a.toBits.toBitVec = some u) :
    a.toUInt64 = u := by
  unfold toUInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float64_toUInt64_of_some ht

/-- In range, the model's `toInt64` is `cvtt64` (the signed conversions of `Float` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt64_cvtt {a : Float} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toModel.toInt64 = i ∧ a.toModel.toInt64.toBitVec = cvtt64 a.toBits.toBitVec := by
  unfold toInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model64_toInt64_of_some ht, ?_⟩
    rw [Core.model64_toInt64_of_some ht]
    exact (Core.spec_toInt_of_some (P := x86Policy) rfl true 64 ht).symm

theorem ofUInt64_toFloat (n : UInt64) : n.toFloat.toBits.toBitVec = ofUInt64 n.toBitVec :=
  Core.ofUInt64_toFloat (P := x86Policy) rfl n

theorem model_ofInt64 (n : Int64) : (Float.Model.ofInt64 n).toBits.toBitVec = ofInt64 n.toBitVec :=
  Core.model64_ofInt64 (P := x86Policy) rfl n

end F64

namespace F32

/-! ### Comparisons, classification, sign operations -/

theorem float_lt (a b : Float32) : a.lt b = lt a.toBits.toBitVec b.toBits.toBitVec :=
  Core.lt_eq (f := fmt) _ _

theorem lt_eq_float_lt (a b : BitVec 32) : lt a b = (Float32.ofBits (.ofBitVec a)).lt (Float32.ofBits (.ofBitVec b)) :=
  (Core.spec_lt (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits32_lt rfl a b)

theorem float_le (a b : Float32) : a.le b = le a.toBits.toBitVec b.toBits.toBitVec :=
  Core.le_eq (f := fmt) _ _

theorem le_eq_float_le (a b : BitVec 32) : le a b = (Float32.ofBits (.ofBitVec a)).le (Float32.ofBits (.ofBitVec b)) :=
  (Core.spec_le (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits32_le rfl a b)

theorem float_beq (a b : Float32) : a.beq b = eq a.toBits.toBitVec b.toBits.toBitVec :=
  Core.beq_eq (f := fmt) _ _

theorem eq_eq_float_beq (a b : BitVec 32) : eq a b = (Float32.ofBits (.ofBitVec a)).beq (Float32.ofBits (.ofBitVec b)) :=
  (Core.spec_eq (P := x86Policy) (f := fmt) rfl a b).symm.trans (Core.ofBits32_beq rfl a b)

theorem float_isNaN (a : Float32) : a.isNaN = isNaN a.toBits.toBitVec := Core.float32_isNaN a

theorem isNaN_eq_float (a : BitVec 32) : isNaN a = (Float32.ofBits (.ofBitVec a)).isNaN := Core.ofBits32_isNaN a

theorem float_isInf (a : Float32) : a.isInf = isInf a.toBits.toBitVec := Core.float32_isInf a

theorem isInf_eq_float (a : BitVec 32) : isInf a = (Float32.ofBits (.ofBitVec a)).isInf := Core.ofBits32_isInf a

theorem float_isFinite (a : Float32) : a.isFinite = isFinite a.toBits.toBitVec := Core.float32_isFinite a

theorem isFinite_eq_float (a : BitVec 32) : isFinite a = (Float32.ofBits (.ofBitVec a)).isFinite := Core.ofBits32_isFinite a

theorem float_neg (a : Float32) : (-a).toBits.toBitVec = Core.canon (f := fmt) (neg a.toBits.toBitVec) :=
  Core.float32_neg a

theorem isNaN_neg (a : BitVec 32) :
    Bits.isNaN (f := fmt) (neg a) = Bits.isNaN (f := fmt) (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec := Core.isNaN32_neg a

theorem neg_eq_float (a : BitVec 32) (h : Bits.isNaN (f := fmt) (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    neg a = (-(Float32.ofBits (.ofBitVec a))).toBits.toBitVec := Core.eq32_neg a h

theorem float_abs (a : Float32) : (Float32.abs a).toBits.toBitVec = Core.canon (f := fmt) (abs a.toBits.toBitVec) :=
  Core.float32_abs a

theorem isNaN_abs (a : BitVec 32) :
    Bits.isNaN (f := fmt) (abs a) = Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := Core.isNaN32_abs a

theorem abs_eq_float (a : BitVec 32) (h : Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    abs a = (Float32.abs (Float32.ofBits (.ofBitVec a))).toBits.toBitVec := Core.eq32_abs a h

/-! ### `minimum`/`maximum` against `minsd`/`maxsd` where they agree: numbers, not both zeros -/

theorem float_minimum_of_num {a b : Float32} (ha : isNaN a.toBits.toBitVec = false)
    (hb : isNaN b.toBits.toBitVec = false)
    (hz : ¬(isZero a.toBits.toBitVec = true ∧ isZero b.toBits.toBitVec = true)) :
    (Float32.minimum a b).toBits.toBitVec = min a.toBits.toBitVec b.toBits.toBitVec := by
  rw [Core.float32_minimum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt false _ _).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN false ha hb),
    Core.minMaxSel_false_of_num ha hb hz]
  rfl

theorem min_eq_float_minimum {a b : BitVec 32} (ha : isNaN a = false) (hb : isNaN b = false)
    (hz : ¬(isZero a = true ∧ isZero b = true)) :
    min a b = (Float32.minimum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  have hs : (IEEEFloat.Spec.minimum x86Policy fmt a b).1 = min a b := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a b).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.minMaxSel_false_of_num ha hb hz]; rfl
  have hn : (IEEEFloat.Spec.minimum x86Policy fmt a b).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a b).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb]; exact Core.minMaxSel_isNaN false ha hb
  rw [← hs]
  exact Core.eq32_minimum (x86Policy_coreCompatible _) a b (by rw [← Core.isNaN32_minimum (x86Policy_coreCompatible _)]; exact hn)

theorem float_maximum_of_num {a b : Float32} (ha : isNaN a.toBits.toBitVec = false)
    (hb : isNaN b.toBits.toBitVec = false)
    (hz : ¬(isZero a.toBits.toBitVec = true ∧ isZero b.toBits.toBitVec = true)) :
    (Float32.maximum a b).toBits.toBitVec = max a.toBits.toBitVec b.toBits.toBitVec := by
  rw [Core.float32_maximum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt true _ _).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN true ha hb),
    Core.minMaxSel_true_of_num hz]
  rfl

theorem max_eq_float_maximum {a b : BitVec 32} (ha : isNaN a = false) (hb : isNaN b = false)
    (hz : ¬(isZero a = true ∧ isZero b = true)) :
    max a b = (Float32.maximum (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b))).toBits.toBitVec := by
  have hs : (IEEEFloat.Spec.maximum x86Policy fmt a b).1 = max a b := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a b).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.minMaxSel_true_of_num hz]; rfl
  have hn : (IEEEFloat.Spec.maximum x86Policy fmt a b).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a b).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb]; exact Core.minMaxSel_isNaN true ha hb
  rw [← hs]
  exact Core.eq32_maximum (x86Policy_coreCompatible _) a b (by rw [← Core.isNaN32_maximum (x86Policy_coreCompatible _)]; exact hn)

/-! ### Integer conversions -/

theorem float_toUInt32 {a : Float32} {u : UInt32} (h : toUInt32? a.toBits.toBitVec = some u) :
    a.toUInt32 = u := by
  unfold toUInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float32_toUInt32_of_some ht

/-- In range, the model's `toInt32` is `cvtt32` (the signed conversions of `Float32` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt32_cvtt {a : Float32} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toModel.toInt32 = i ∧ a.toModel.toInt32.toBitVec = cvtt32 a.toBits.toBitVec := by
  unfold toInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model32_toInt32_of_some ht, ?_⟩
    rw [Core.model32_toInt32_of_some ht]
    exact (Core.spec_toInt_of_some (P := x86Policy) rfl true 32 ht).symm

theorem ofUInt32_toFloat32 (n : UInt32) : n.toFloat32.toBits.toBitVec = ofUInt32 n.toBitVec :=
  Core.ofUInt32_toFloat32 (P := x86Policy) rfl n

theorem model_ofInt32 (n : Int32) : (Float32.Model.ofInt32 n).toBits.toBitVec = ofInt32 n.toBitVec :=
  Core.model32_ofInt32 (P := x86Policy) rfl n

theorem float_toUInt64 {a : Float32} {u : UInt64} (h : toUInt64? a.toBits.toBitVec = some u) :
    a.toUInt64 = u := by
  unfold toUInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float32_toUInt64_of_some ht

/-- In range, the model's `toInt64` is `cvtt64` (the signed conversions of `Float32` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt64_cvtt {a : Float32} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toModel.toInt64 = i ∧ a.toModel.toInt64.toBitVec = cvtt64 a.toBits.toBitVec := by
  unfold toInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model32_toInt64_of_some ht, ?_⟩
    rw [Core.model32_toInt64_of_some ht]
    exact (Core.spec_toInt_of_some (P := x86Policy) rfl true 64 ht).symm

theorem ofUInt64_toFloat32 (n : UInt64) : n.toFloat32.toBits.toBitVec = ofUInt64 n.toBitVec :=
  Core.ofUInt64_toFloat32 (P := x86Policy) rfl n

theorem model_ofInt64 (n : Int64) : (Float32.Model.ofInt64 n).toBits.toBitVec = ofInt64 n.toBitVec :=
  Core.model32_ofInt64 (P := x86Policy) rfl n

end F32

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloat
public import IEEEFloat.Core.LeanFloatCompare
public import IEEEFloat.Core.LeanFloatInt
public import X86Float.API.Basic
public import X86Float.Theory.Policy
public import X86Float.Theory.ClassTables

@[expose] public section

/-!
# Lean core's `Float` and `Float32` against the x86 model

In round to nearest even with the default MXCSR, core's model-defined
arithmetic on `Float` and `Float32` is the x86 scalar SSE/FMA arithmetic of
this library up to NaN canonicalisation (`IEEEFloat.Core.canon`, which maps
every NaN to `0x7FF8000000000000`, resp. `0x7FC00000`):

`(a + b).toBits.toBitVec = canon (X86Float.F64.add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits`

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
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_add (x86Policy_coreCompatible _) a b

theorem isNaN_add (a b : F64) :
    (add a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_add (x86Policy_coreCompatible _) a.toBits b.toBits

theorem add_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits.toBitVec = false) :
    add a b = ⟨((Float.ofBits a.bits) + (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_add (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sub (a b : Float) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_sub (x86Policy_coreCompatible _) a b

theorem isNaN_sub (a b : F64) :
    (sub a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_sub (x86Policy_coreCompatible _) a.toBits b.toBits

theorem sub_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits.toBitVec = false) :
    sub a b = ⟨((Float.ofBits a.bits) - (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_sub (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_mul (a b : Float) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_mul (x86Policy_coreCompatible _) a b

theorem isNaN_mul (a b : F64) :
    (mul a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_mul (x86Policy_coreCompatible _) a.toBits b.toBits

theorem mul_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits.toBitVec = false) :
    mul a b = ⟨((Float.ofBits a.bits) * (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_mul (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_div (a b : Float) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float64_div (x86Policy_coreCompatible _) a b

theorem isNaN_div (a b : F64) :
    (div a b).isNaN = Bits.isNaN (f := fmt) ((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN64_div (x86Policy_coreCompatible _) a.toBits b.toBits

theorem div_eq_float (a b : F64) (h : Bits.isNaN (f := fmt) ((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits.toBitVec = false) :
    div a b = ⟨((Float.ofBits a.bits) / (Float.ofBits b.bits)).toBits⟩ :=
  F64.ext (Core.eq64_div (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sqrt (a : Float) :
    (Float.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt ⟨a.toBits⟩).toBits :=
  Core.float64_sqrt (x86Policy_coreCompatible _) a

theorem isNaN_sqrt (a : F64) :
    (sqrt a).isNaN = Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits a.bits)).toBits.toBitVec :=
  Core.isNaN64_sqrt (x86Policy_coreCompatible _) a.toBits

theorem sqrt_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits a.bits)).toBits.toBitVec = false) :
    sqrt a = ⟨(Float.sqrt (Float.ofBits a.bits)).toBits⟩ :=
  F64.ext (Core.eq64_sqrt (x86Policy_coreCompatible _) a.toBits h)

theorem float_fma (a b c : Float) :
    (Float.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (fma ⟨a.toBits⟩ ⟨b.toBits⟩ ⟨c.toBits⟩).toBits :=
  Core.float64_fma (x86Policy_coreCompatible _) a b c

theorem isNaN_fma (a b c : F64) :
    (fma a b c).isNaN = Bits.isNaN (f := fmt) (Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits.toBitVec :=
  Core.isNaN64_fma (x86Policy_coreCompatible _) a.toBits b.toBits c.toBits

theorem fma_eq_float (a b c : F64) (h : Bits.isNaN (f := fmt) (Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits.toBitVec = false) :
    fma a b c = ⟨(Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits⟩ :=
  F64.ext (Core.eq64_fma (x86Policy_coreCompatible _) a.toBits b.toBits c.toBits h)

end F64

namespace F32

theorem float_add (a b : Float32) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_add (x86Policy_coreCompatible _) a b

theorem isNaN_add (a b : F32) :
    (add a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_add (x86Policy_coreCompatible _) a.toBits b.toBits

theorem add_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    add a b = ⟨((Float32.ofBits a.bits) + (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_add (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sub (a b : Float32) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_sub (x86Policy_coreCompatible _) a b

theorem isNaN_sub (a b : F32) :
    (sub a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_sub (x86Policy_coreCompatible _) a.toBits b.toBits

theorem sub_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    sub a b = ⟨((Float32.ofBits a.bits) - (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_sub (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_mul (a b : Float32) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_mul (x86Policy_coreCompatible _) a b

theorem isNaN_mul (a b : F32) :
    (mul a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_mul (x86Policy_coreCompatible _) a.toBits b.toBits

theorem mul_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    mul a b = ⟨((Float32.ofBits a.bits) * (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_mul (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_div (a b : Float32) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div ⟨a.toBits⟩ ⟨b.toBits⟩).toBits :=
  Core.float32_div (x86Policy_coreCompatible _) a b

theorem isNaN_div (a b : F32) :
    (div a b).isNaN = Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits.toBitVec :=
  Core.isNaN32_div (x86Policy_coreCompatible _) a.toBits b.toBits

theorem div_eq_float (a b : F32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits.toBitVec = false) :
    div a b = ⟨((Float32.ofBits a.bits) / (Float32.ofBits b.bits)).toBits⟩ :=
  F32.ext (Core.eq32_div (x86Policy_coreCompatible _) a.toBits b.toBits h)

theorem float_sqrt (a : Float32) :
    (Float32.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt ⟨a.toBits⟩).toBits :=
  Core.float32_sqrt (x86Policy_coreCompatible _) a

theorem isNaN_sqrt (a : F32) :
    (sqrt a).isNaN = Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits a.bits)).toBits.toBitVec :=
  Core.isNaN32_sqrt (x86Policy_coreCompatible _) a.toBits

theorem sqrt_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits a.bits)).toBits.toBitVec = false) :
    sqrt a = ⟨(Float32.sqrt (Float32.ofBits a.bits)).toBits⟩ :=
  F32.ext (Core.eq32_sqrt (x86Policy_coreCompatible _) a.toBits h)

theorem float_fma (a b c : Float32) :
    (Float32.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (fma ⟨a.toBits⟩ ⟨b.toBits⟩ ⟨c.toBits⟩).toBits :=
  Core.float32_fma (x86Policy_coreCompatible _) a b c

theorem isNaN_fma (a b c : F32) :
    (fma a b c).isNaN = Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits.toBitVec :=
  Core.isNaN32_fma (x86Policy_coreCompatible _) a.toBits b.toBits c.toBits

theorem fma_eq_float (a b c : F32) (h : Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits.toBitVec = false) :
    fma a b c = ⟨(Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits⟩ :=
  F32.ext (Core.eq32_fma (x86Policy_coreCompatible _) a.toBits b.toBits c.toBits h)

end F32

-- generated: comparisons and conversions

namespace F64

/-! ### Comparisons, classification, sign operations -/

theorem float_lt (a b : Float) : a.lt b = lt ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.lt_eq (f := fmt) _ _

theorem lt_eq_float (a b : F64) : lt a b = (Float.ofBits a.bits).lt (Float.ofBits b.bits) :=
  (Core.spec_lt (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits64_lt rfl a.toBits b.toBits)

theorem float_le (a b : Float) : a.le b = le ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.le_eq (f := fmt) _ _

theorem le_eq_float (a b : F64) : le a b = (Float.ofBits a.bits).le (Float.ofBits b.bits) :=
  (Core.spec_le (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits64_le rfl a.toBits b.toBits)

theorem float_beq (a b : Float) : a.beq b = eq ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.beq_eq (f := fmt) _ _

theorem eq_eq_float (a b : F64) : eq a b = (Float.ofBits a.bits).beq (Float.ofBits b.bits) :=
  (Core.spec_eq (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits64_beq rfl a.toBits b.toBits)

theorem float_isNaN (a : Float) : a.isNaN = (F64.mk a.toBits).isNaN := Core.float64_isNaN a

theorem isNaN_eq_float (a : F64) : a.isNaN = (Float.ofBits a.bits).isNaN := Core.ofBits64_isNaN a.toBits

theorem float_isInf (a : Float) : a.isInf = (F64.mk a.toBits).isInf := Core.float64_isInf a

theorem isInf_eq_float (a : F64) : a.isInf = (Float.ofBits a.bits).isInf := Core.ofBits64_isInf a.toBits

theorem float_isFinite (a : Float) : a.isFinite = (F64.mk a.toBits).isFinite := Core.float64_isFinite a

theorem isFinite_eq_float (a : F64) : a.isFinite = (Float.ofBits a.bits).isFinite := Core.ofBits64_isFinite a.toBits

theorem float_neg (a : Float) : (-a).toBits.toBitVec = Core.canon (f := fmt) (F64.mk a.toBits).neg.toBits :=
  Core.float64_neg a

theorem isNaN_neg (a : F64) :
    a.neg.isNaN = Bits.isNaN (f := fmt) (-(Float.ofBits a.bits)).toBits.toBitVec := Core.isNaN64_neg a.toBits

theorem neg_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (-(Float.ofBits a.bits)).toBits.toBitVec = false) :
    a.neg = ⟨(-(Float.ofBits a.bits)).toBits⟩ := F64.ext (Core.eq64_neg a.toBits h)

theorem float_abs (a : Float) : (Float.abs a).toBits.toBitVec = Core.canon (f := fmt) (F64.mk a.toBits).abs.toBits :=
  Core.float64_abs a

theorem isNaN_abs (a : F64) :
    a.abs.isNaN = Bits.isNaN (f := fmt) (Float.abs (Float.ofBits a.bits)).toBits.toBitVec := Core.isNaN64_abs a.toBits

theorem abs_eq_float (a : F64) (h : Bits.isNaN (f := fmt) (Float.abs (Float.ofBits a.bits)).toBits.toBitVec = false) :
    a.abs = ⟨(Float.abs (Float.ofBits a.bits)).toBits⟩ := F64.ext (Core.eq64_abs a.toBits h)

/-! ### `minimum`/`maximum` against `minsd`/`maxsd` where they agree: numbers, not both zeros -/

theorem float_minimum_of_num {a b : Float} (ha : (F64.mk a.toBits).isNaN = false)
    (hb : (F64.mk b.toBits).isNaN = false)
    (hz : ¬((F64.mk a.toBits).isZero = true ∧ (F64.mk b.toBits).isZero = true)) :
    (Float.minimum a b).toBits.toBitVec = (min ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_minimum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt false (F64.mk a.toBits).toBits (F64.mk b.toBits).toBits).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN false ha hb),
    Core.minMaxSel_false_of_num ha hb hz]
  rfl

theorem min_eq_float_of_num {a b : F64} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    min a b = ⟨(Float.minimum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  have hs : (IEEEFloat.Spec.minimum x86Policy fmt a.toBits b.toBits).1 = (min a b).toBits := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a.toBits b.toBits).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.minMaxSel_false_of_num ha hb hz]; rfl
  have hn : (IEEEFloat.Spec.minimum x86Policy fmt a.toBits b.toBits).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a.toBits b.toBits).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb]; exact Core.minMaxSel_isNaN false ha hb
  apply F64.ext
  rw [← hs]
  exact Core.eq64_minimum (x86Policy_coreCompatible _) a.toBits b.toBits
    (by rw [← Core.isNaN64_minimum (x86Policy_coreCompatible _)]; exact hn)

theorem float_maximum_of_num {a b : Float} (ha : (F64.mk a.toBits).isNaN = false)
    (hb : (F64.mk b.toBits).isNaN = false)
    (hz : ¬((F64.mk a.toBits).isZero = true ∧ (F64.mk b.toBits).isZero = true)) :
    (Float.maximum a b).toBits.toBitVec = (max ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float64_maximum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt true (F64.mk a.toBits).toBits (F64.mk b.toBits).toBits).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN true ha hb),
    Core.minMaxSel_true_of_num hz]
  rfl

theorem max_eq_float_of_num {a b : F64} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    max a b = ⟨(Float.maximum (Float.ofBits a.bits) (Float.ofBits b.bits)).toBits⟩ := by
  have hs : (IEEEFloat.Spec.maximum x86Policy fmt a.toBits b.toBits).1 = (max a b).toBits := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a.toBits b.toBits).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.minMaxSel_true_of_num hz]; rfl
  have hn : (IEEEFloat.Spec.maximum x86Policy fmt a.toBits b.toBits).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a.toBits b.toBits).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb]; exact Core.minMaxSel_isNaN true ha hb
  apply F64.ext
  rw [← hs]
  exact Core.eq64_maximum (x86Policy_coreCompatible _) a.toBits b.toBits
    (by rw [← Core.isNaN64_maximum (x86Policy_coreCompatible _)]; exact hn)

/-! ### Integer conversions -/

theorem float_toUInt32 {a : Float} {u : UInt32} (h : toUInt32? ⟨a.toBits⟩ = some u) :
    a.toUInt32 = u := by
  unfold toUInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) (F64.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float64_toUInt32_of_some ht

/-- In range, the model's `toInt32` is `cvtt32` (the signed conversions of `Float` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt32 {a : Float} {i : Int32} (h : toInt32? ⟨a.toBits⟩ = some i) :
    a.toModel.toInt32 = i ∧ a.toModel.toInt32 = cvtt32 ⟨a.toBits⟩ := by
  unfold toInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) (F64.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model64_toInt32_of_some ht, ?_⟩
    rw [Core.model64_toInt32_of_some ht]
    show _ = Int32.ofBitVec _
    rw [Core.spec_toInt_of_some (P := x86Policy) rfl true 32 ht]
    apply Int32.toBitVec_inj.1; simp [Int32.toBitVec_ofInt]

theorem uint32_toFloat (n : UInt32) : (F64.mk n.toFloat.toBits) = ofUInt32 n :=
  F64.ext (Core.ofUInt32_toFloat (P := x86Policy) rfl n)

theorem model_ofInt32 (n : Int32) : (F64.mk (Float.Model.ofInt32 n).toBits) = ofInt32 n :=
  F64.ext (Core.model64_ofInt32 (P := x86Policy) rfl n)

theorem float_toUInt64 {a : Float} {u : UInt64} (h : toUInt64? ⟨a.toBits⟩ = some u) :
    a.toUInt64 = u := by
  unfold toUInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) (F64.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float64_toUInt64_of_some ht

/-- In range, the model's `toInt64` is `cvtt64` (the signed conversions of `Float` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt64 {a : Float} {i : Int64} (h : toInt64? ⟨a.toBits⟩ = some i) :
    a.toModel.toInt64 = i ∧ a.toModel.toInt64 = cvtt64 ⟨a.toBits⟩ := by
  unfold toInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) (F64.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model64_toInt64_of_some ht, ?_⟩
    rw [Core.model64_toInt64_of_some ht]
    show _ = Int64.ofBitVec _
    rw [Core.spec_toInt_of_some (P := x86Policy) rfl true 64 ht]
    apply Int64.toBitVec_inj.1; simp [Int64.toBitVec_ofInt]

theorem uint64_toFloat (n : UInt64) : (F64.mk n.toFloat.toBits) = ofUInt64 n :=
  F64.ext (Core.ofUInt64_toFloat (P := x86Policy) rfl n)

theorem model_ofInt64 (n : Int64) : (F64.mk (Float.Model.ofInt64 n).toBits) = ofInt64 n :=
  F64.ext (Core.model64_ofInt64 (P := x86Policy) rfl n)

end F64

namespace F32

/-! ### Comparisons, classification, sign operations -/

theorem float_lt (a b : Float32) : a.lt b = lt ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.lt_eq (f := fmt) _ _

theorem lt_eq_float (a b : F32) : lt a b = (Float32.ofBits a.bits).lt (Float32.ofBits b.bits) :=
  (Core.spec_lt (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits32_lt rfl a.toBits b.toBits)

theorem float_le (a b : Float32) : a.le b = le ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.le_eq (f := fmt) _ _

theorem le_eq_float (a b : F32) : le a b = (Float32.ofBits a.bits).le (Float32.ofBits b.bits) :=
  (Core.spec_le (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits32_le rfl a.toBits b.toBits)

theorem float_beq (a b : Float32) : a.beq b = eq ⟨a.toBits⟩ ⟨b.toBits⟩ :=
  Core.beq_eq (f := fmt) _ _

theorem eq_eq_float (a b : F32) : eq a b = (Float32.ofBits a.bits).beq (Float32.ofBits b.bits) :=
  (Core.spec_eq (P := x86Policy) (f := fmt) rfl a.toBits b.toBits).symm.trans
    (Core.ofBits32_beq rfl a.toBits b.toBits)

theorem float_isNaN (a : Float32) : a.isNaN = (F32.mk a.toBits).isNaN := Core.float32_isNaN a

theorem isNaN_eq_float (a : F32) : a.isNaN = (Float32.ofBits a.bits).isNaN := Core.ofBits32_isNaN a.toBits

theorem float_isInf (a : Float32) : a.isInf = (F32.mk a.toBits).isInf := Core.float32_isInf a

theorem isInf_eq_float (a : F32) : a.isInf = (Float32.ofBits a.bits).isInf := Core.ofBits32_isInf a.toBits

theorem float_isFinite (a : Float32) : a.isFinite = (F32.mk a.toBits).isFinite := Core.float32_isFinite a

theorem isFinite_eq_float (a : F32) : a.isFinite = (Float32.ofBits a.bits).isFinite := Core.ofBits32_isFinite a.toBits

theorem float_neg (a : Float32) : (-a).toBits.toBitVec = Core.canon (f := fmt) (F32.mk a.toBits).neg.toBits :=
  Core.float32_neg a

theorem isNaN_neg (a : F32) :
    a.neg.isNaN = Bits.isNaN (f := fmt) (-(Float32.ofBits a.bits)).toBits.toBitVec := Core.isNaN32_neg a.toBits

theorem neg_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (-(Float32.ofBits a.bits)).toBits.toBitVec = false) :
    a.neg = ⟨(-(Float32.ofBits a.bits)).toBits⟩ := F32.ext (Core.eq32_neg a.toBits h)

theorem float_abs (a : Float32) : (Float32.abs a).toBits.toBitVec = Core.canon (f := fmt) (F32.mk a.toBits).abs.toBits :=
  Core.float32_abs a

theorem isNaN_abs (a : F32) :
    a.abs.isNaN = Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits a.bits)).toBits.toBitVec := Core.isNaN32_abs a.toBits

theorem abs_eq_float (a : F32) (h : Bits.isNaN (f := fmt) (Float32.abs (Float32.ofBits a.bits)).toBits.toBitVec = false) :
    a.abs = ⟨(Float32.abs (Float32.ofBits a.bits)).toBits⟩ := F32.ext (Core.eq32_abs a.toBits h)

/-! ### `minimum`/`maximum` against `minss`/`maxss` where they agree: numbers, not both zeros -/

theorem float_minimum_of_num {a b : Float32} (ha : (F32.mk a.toBits).isNaN = false)
    (hb : (F32.mk b.toBits).isNaN = false)
    (hz : ¬((F32.mk a.toBits).isZero = true ∧ (F32.mk b.toBits).isZero = true)) :
    (Float32.minimum a b).toBits.toBitVec = (min ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_minimum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt false (F32.mk a.toBits).toBits (F32.mk b.toBits).toBits).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN false ha hb),
    Core.minMaxSel_false_of_num ha hb hz]
  rfl

theorem min_eq_float_of_num {a b : F32} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    min a b = ⟨(Float32.minimum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  have hs : (IEEEFloat.Spec.minimum x86Policy fmt a.toBits b.toBits).1 = (min a b).toBits := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a.toBits b.toBits).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb, Core.minMaxSel_false_of_num ha hb hz]; rfl
  have hn : (IEEEFloat.Spec.minimum x86Policy fmt a.toBits b.toBits).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt false a.toBits b.toBits).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) false ha hb]; exact Core.minMaxSel_isNaN false ha hb
  apply F32.ext
  rw [← hs]
  exact Core.eq32_minimum (x86Policy_coreCompatible _) a.toBits b.toBits
    (by rw [← Core.isNaN32_minimum (x86Policy_coreCompatible _)]; exact hn)

theorem float_maximum_of_num {a b : Float32} (ha : (F32.mk a.toBits).isNaN = false)
    (hb : (F32.mk b.toBits).isNaN = false)
    (hz : ¬((F32.mk a.toBits).isZero = true ∧ (F32.mk b.toBits).isZero = true)) :
    (Float32.maximum a b).toBits.toBitVec = (max ⟨a.toBits⟩ ⟨b.toBits⟩).toBits := by
  rw [Core.float32_maximum (x86Policy_coreCompatible _)]
  show Core.canon (IEEEFloat.Spec.minMax754 x86Policy fmt true (F32.mk a.toBits).toBits (F32.mk b.toBits).toBits).1 = _
  rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.canon_of_not_isNaN (Core.minMaxSel_isNaN true ha hb),
    Core.minMaxSel_true_of_num hz]
  rfl

theorem max_eq_float_of_num {a b : F32} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hz : ¬(a.isZero = true ∧ b.isZero = true)) :
    max a b = ⟨(Float32.maximum (Float32.ofBits a.bits) (Float32.ofBits b.bits)).toBits⟩ := by
  have hs : (IEEEFloat.Spec.maximum x86Policy fmt a.toBits b.toBits).1 = (max a b).toBits := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a.toBits b.toBits).1 = _
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb, Core.minMaxSel_true_of_num hz]; rfl
  have hn : (IEEEFloat.Spec.maximum x86Policy fmt a.toBits b.toBits).1.isNaN = false := by
    show (IEEEFloat.Spec.minMax754 x86Policy fmt true a.toBits b.toBits).1.isNaN = false
    rw [Core.minMax754_num (x86Policy_coreCompatible _) true ha hb]; exact Core.minMaxSel_isNaN true ha hb
  apply F32.ext
  rw [← hs]
  exact Core.eq32_maximum (x86Policy_coreCompatible _) a.toBits b.toBits
    (by rw [← Core.isNaN32_maximum (x86Policy_coreCompatible _)]; exact hn)

/-! ### Integer conversions -/

theorem float_toUInt32 {a : Float32} {u : UInt32} (h : toUInt32? ⟨a.toBits⟩ = some u) :
    a.toUInt32 = u := by
  unfold toUInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) (F32.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float32_toUInt32_of_some ht

/-- In range, the model's `toInt32` is `cvtt32` (the signed conversions of `Float32` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt32 {a : Float32} {i : Int32} (h : toInt32? ⟨a.toBits⟩ = some i) :
    a.toModel.toInt32 = i ∧ a.toModel.toInt32 = cvtt32 ⟨a.toBits⟩ := by
  unfold toInt32? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) (F32.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model32_toInt32_of_some ht, ?_⟩
    rw [Core.model32_toInt32_of_some ht]
    show _ = Int32.ofBitVec _
    rw [Core.spec_toInt_of_some (P := x86Policy) rfl true 32 ht]
    apply Int32.toBitVec_inj.1; simp [Int32.toBitVec_ofInt]

theorem uint32_toFloat32 (n : UInt32) : (F32.mk n.toFloat32.toBits) = ofUInt32 n :=
  F32.ext (Core.ofUInt32_toFloat32 (P := x86Policy) rfl n)

theorem model_ofInt32 (n : Int32) : (F32.mk (Float32.Model.ofInt32 n).toBits) = ofInt32 n :=
  F32.ext (Core.model32_ofInt32 (P := x86Policy) rfl n)

theorem float_toUInt64 {a : Float32} {u : UInt64} (h : toUInt64? ⟨a.toBits⟩ = some u) :
    a.toUInt64 = u := by
  unfold toUInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) (F32.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; cases h; exact Core.float32_toUInt64_of_some ht

/-- In range, the model's `toInt64` is `cvtt64` (the signed conversions of `Float32` itself are in
`X86Float.LeanFloatSInt`). -/
theorem model_toInt64 {a : Float32} {i : Int64} (h : toInt64? ⟨a.toBits⟩ = some i) :
    a.toModel.toInt64 = i ∧ a.toModel.toInt64 = cvtt64 ⟨a.toBits⟩ := by
  unfold toInt64? at h
  cases ht : IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) (F32.mk a.toBits).toBits with
  | none => rw [ht] at h; cases h
  | some t =>
    rw [ht] at h; cases h
    refine ⟨Core.model32_toInt64_of_some ht, ?_⟩
    rw [Core.model32_toInt64_of_some ht]
    show _ = Int64.ofBitVec _
    rw [Core.spec_toInt_of_some (P := x86Policy) rfl true 64 ht]
    apply Int64.toBitVec_inj.1; simp [Int64.toBitVec_ofInt]

theorem uint64_toFloat32 (n : UInt64) : (F32.mk n.toFloat32.toBits) = ofUInt64 n :=
  F32.ext (Core.ofUInt64_toFloat32 (P := x86Policy) rfl n)

theorem model_ofInt64 (n : Int64) : (F32.mk (Float32.Model.ofInt64 n).toBits) = ofInt64 n :=
  F32.ext (Core.model32_ofInt64 (P := x86Policy) rfl n)

end F32

end X86Float

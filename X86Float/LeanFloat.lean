/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloat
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

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloat
public import AArch64Float.API
public import AArch64Float.Theory
public import AArch64Float.C.Quiet

@[expose] public section

/-!
# Lean core's `Float` and `Float32` against the A64 model

In the default environment (`FPCR = 0`: round to nearest even, no flushing,
no default NaN), core's model-defined arithmetic on `Float` and `Float32` is
the A64 scalar arithmetic of this library up to NaN canonicalisation
(`IEEEFloat.Core.canon`):

`(a + b).toBits.toBitVec = canon (AArch64Float.F64.add a.toBits.toBitVec b.toBits.toBitVec)`

and the same for `-`, `*`, `/`, `Float.sqrt` and `Float.fma` (`madd`).  On
raw encodings, `isNaN_add` and `add_eq_float` give the bit-level form.
-/

namespace AArch64Float

open IEEEFloat

theorem selectNaN_coreCompatible (f : Format) [hf : f.IsWF] {ops : List (Bits f)} {a : Bits f}
    (ha : a ∈ ops) (hn : a.isNaN = true) :
    (selectNaN Env.default.dn ops).map (·.1.isNaN) = some true := by
  obtain ⟨r, hr⟩ := C.selectNaN_isSome (dn := Env.default.dn) ha hn
  rw [hr]
  simp only [Option.map_some]
  rw [C.isNaN_of_isQNaN (C.selectNaN_isQNaN hf.wf hr)]

/-- The A64 policy of the default environment is one core's model can match
on every well-formed format. -/
theorem aarch64Policy_coreCompatible (f : Format) [hf : f.IsWF] :
    (aarch64Policy Env.default).CoreCompatible f where
  flushInput := by
    show flushInput Env.default f = none
    unfold flushInput; split <;> rfl
  flushOutput := by
    show flushOutput Env.default f = none
    unfold flushOutput; split <;> rfl
  lawful := aarch64Policy_nan_lawful Env.default
  nan1 a h := selectNaN_coreCompatible f (List.mem_singleton_self a) h
  nan2 a b h := by
    cases ha : a.isNaN
    · exact selectNaN_coreCompatible f (a := b) (by simp) (by simpa [ha] using h)
    · exact selectNaN_coreCompatible f (a := a) (by simp) ha
  nan3 x y z h := by
    cases hx : x.isNaN
    · cases hy : y.isNaN
      · exact selectNaN_coreCompatible f (a := z) (by simp) (by simpa [hx, hy] using h)
      · exact selectNaN_coreCompatible f (a := y) (by simp) hy
    · exact selectNaN_coreCompatible f (a := x) (by simp) hx

namespace F64

theorem float_add (a b : Float) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_add (aarch64Policy_coreCompatible _) a b

theorem isNaN_add (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (add a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_add (aarch64Policy_coreCompatible _) a b

theorem add_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    add a b = ((Float.ofBits (.ofBitVec a)) + (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_add (aarch64Policy_coreCompatible _) a b h

theorem float_sub (a b : Float) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_sub (aarch64Policy_coreCompatible _) a b

theorem isNaN_sub (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (sub a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_sub (aarch64Policy_coreCompatible _) a b

theorem sub_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    sub a b = ((Float.ofBits (.ofBitVec a)) - (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_sub (aarch64Policy_coreCompatible _) a b h

theorem float_mul (a b : Float) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_mul (aarch64Policy_coreCompatible _) a b

theorem isNaN_mul (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (mul a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_mul (aarch64Policy_coreCompatible _) a b

theorem mul_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    mul a b = ((Float.ofBits (.ofBitVec a)) * (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_mul (aarch64Policy_coreCompatible _) a b h

theorem float_div (a b : Float) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float64_div (aarch64Policy_coreCompatible _) a b

theorem isNaN_div (a b : BitVec 64) :
    Bits.isNaN (f := fmt) (div a b) = Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN64_div (aarch64Policy_coreCompatible _) a b

theorem div_eq_float (a b : BitVec 64) (h : Bits.isNaN (f := fmt) ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    div a b = ((Float.ofBits (.ofBitVec a)) / (Float.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq64_div (aarch64Policy_coreCompatible _) a b h

theorem float_sqrt (a : Float) :
    (Float.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt a.toBits.toBitVec) :=
  Core.float64_sqrt (aarch64Policy_coreCompatible _) a

theorem isNaN_sqrt (a : BitVec 64) :
    Bits.isNaN (f := fmt) (sqrt a) = Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.isNaN64_sqrt (aarch64Policy_coreCompatible _) a

theorem sqrt_eq_float (a : BitVec 64) (h : Bits.isNaN (f := fmt) (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    sqrt a = (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.eq64_sqrt (aarch64Policy_coreCompatible _) a h

theorem float_madd (a b c : Float) :
    (Float.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (madd a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec) :=
  Core.float64_fma (aarch64Policy_coreCompatible _) a b c

theorem isNaN_madd (a b c : BitVec 64) :
    Bits.isNaN (f := fmt) (madd a b c) = Bits.isNaN (f := fmt) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.isNaN64_fma (aarch64Policy_coreCompatible _) a b c

theorem madd_eq_float (a b c : BitVec 64) (h : Bits.isNaN (f := fmt) (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    madd a b c = (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.eq64_fma (aarch64Policy_coreCompatible _) a b c h

end F64

namespace F32

theorem float_add (a b : Float32) :
    (a + b).toBits.toBitVec = Core.canon (f := fmt) (add a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_add (aarch64Policy_coreCompatible _) a b

theorem isNaN_add (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (add a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_add (aarch64Policy_coreCompatible _) a b

theorem add_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    add a b = ((Float32.ofBits (.ofBitVec a)) + (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_add (aarch64Policy_coreCompatible _) a b h

theorem float_sub (a b : Float32) :
    (a - b).toBits.toBitVec = Core.canon (f := fmt) (sub a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_sub (aarch64Policy_coreCompatible _) a b

theorem isNaN_sub (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (sub a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_sub (aarch64Policy_coreCompatible _) a b

theorem sub_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    sub a b = ((Float32.ofBits (.ofBitVec a)) - (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_sub (aarch64Policy_coreCompatible _) a b h

theorem float_mul (a b : Float32) :
    (a * b).toBits.toBitVec = Core.canon (f := fmt) (mul a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_mul (aarch64Policy_coreCompatible _) a b

theorem isNaN_mul (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (mul a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_mul (aarch64Policy_coreCompatible _) a b

theorem mul_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    mul a b = ((Float32.ofBits (.ofBitVec a)) * (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_mul (aarch64Policy_coreCompatible _) a b h

theorem float_div (a b : Float32) :
    (a / b).toBits.toBitVec = Core.canon (f := fmt) (div a.toBits.toBitVec b.toBits.toBitVec) :=
  Core.float32_div (aarch64Policy_coreCompatible _) a b

theorem isNaN_div (a b : BitVec 32) :
    Bits.isNaN (f := fmt) (div a b) = Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.isNaN32_div (aarch64Policy_coreCompatible _) a b

theorem div_eq_float (a b : BitVec 32) (h : Bits.isNaN (f := fmt) ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec = false) :
    div a b = ((Float32.ofBits (.ofBitVec a)) / (Float32.ofBits (.ofBitVec b))).toBits.toBitVec :=
  Core.eq32_div (aarch64Policy_coreCompatible _) a b h

theorem float_sqrt (a : Float32) :
    (Float32.sqrt a).toBits.toBitVec = Core.canon (f := fmt) (sqrt a.toBits.toBitVec) :=
  Core.float32_sqrt (aarch64Policy_coreCompatible _) a

theorem isNaN_sqrt (a : BitVec 32) :
    Bits.isNaN (f := fmt) (sqrt a) = Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.isNaN32_sqrt (aarch64Policy_coreCompatible _) a

theorem sqrt_eq_float (a : BitVec 32) (h : Bits.isNaN (f := fmt) (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec = false) :
    sqrt a = (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits.toBitVec :=
  Core.eq32_sqrt (aarch64Policy_coreCompatible _) a h

theorem float_madd (a b c : Float32) :
    (Float32.fma a b c).toBits.toBitVec = Core.canon (f := fmt) (madd a.toBits.toBitVec b.toBits.toBitVec c.toBits.toBitVec) :=
  Core.float32_fma (aarch64Policy_coreCompatible _) a b c

theorem isNaN_madd (a b c : BitVec 32) :
    Bits.isNaN (f := fmt) (madd a b c) = Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.isNaN32_fma (aarch64Policy_coreCompatible _) a b c

theorem madd_eq_float (a b c : BitVec 32) (h : Bits.isNaN (f := fmt) (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec = false) :
    madd a b c = (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits.toBitVec :=
  Core.eq32_fma (aarch64Policy_coreCompatible _) a b c h

end F32

end AArch64Float

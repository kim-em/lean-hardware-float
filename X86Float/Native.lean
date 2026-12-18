/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Csimp
public import X86Float.C.Fast
public import X86Float.C
public import X86Float.LeanFloat
public import IEEEFloat.Fast.NaNMask
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

@[expose] public section

/-!
# The native path on x86-64

In the default environment (round to nearest even, MXCSR control bits as in
`0x1F80`), `F64.add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `fmadd132`,
`fmadd213` and `fmadd231`, the same `F32` operations, and the conversions
from integers `ofUInt32`, `ofUInt64`, `ofInt32` and `ofInt64` compile to Lean
core's `Float` and `Float32` operations.  These run on the host FPU.

An arithmetic entry point such as `Native.F64.add` reads the `bits` field of
its operands, tests them in integer code (`IEEEFloat.Fast.nan64`) and passes
them to core as `Float.ofBits a.bits`, with no conversion.  A NaN operand goes to the integer
implementation (`Fast.F64.add`), which applies x86's NaN rules, and never
reaches the host.  Otherwise the entry point runs core's operation.  If that
result is not a NaN it is the answer: the core-float bridge
(`F64.add_eq_float`) proves that the x86 operation has exactly those bits.
If it is a NaN (an invalid operation such as `∞ - ∞`), the entry point
discards it and runs the integer implementation, since core's NaN is
canonical and x86 returns its own default NaN.  A conversion from an integer
never gives a NaN, so its entry point is core's conversion alone.  Core
exposes the bodies of the signed conversions only through
`import all Init.Data.SInt.Float`, which this module uses for their proofs.

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input.  This module imports
`X86Float/Fast/Csimp.lean` and `X86Float/C/Fast.lean`, whose hooks to the
integer implementation stay in place for consumers that import only those
modules, so its own hooks come later in every import order and win.  The
flag-returning `…With` and `…Env` operations, the other rounding modes,
binary16 and the comparisons keep the integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`HardwareFloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace X86Float

open IEEEFloat

namespace Native

namespace F64

/-- `F64.add` on the host: `Float` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits then Fast.F64.add a b else
  let r := (Float.ofBits a.bits + Float.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.add a b else ⟨r⟩

/-- `F64.sub` on the host: `Float` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits then Fast.F64.sub a b else
  let r := (Float.ofBits a.bits - Float.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sub a b else ⟨r⟩

/-- `F64.mul` on the host: `Float` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits then Fast.F64.mul a b else
  let r := (Float.ofBits a.bits * Float.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.mul a b else ⟨r⟩

/-- `F64.div` on the host: `Float` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits then Fast.F64.div a b else
  let r := (Float.ofBits a.bits / Float.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.div a b else ⟨r⟩

/-- `F64.sqrt` on the host: `Float.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits then Fast.F64.sqrt a else
  let r := (Float.sqrt (Float.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sqrt a else ⟨r⟩

/-- `F64.fma` on the host: `Float.fma a b c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fma (a b c : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits || IEEEFloat.Fast.nan64 c.bits then Fast.F64.fma a b c else
  let r := (Float.fma (Float.ofBits a.bits) (Float.ofBits b.bits) (Float.ofBits c.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fma a b c else ⟨r⟩

/-- `F64.fmadd132` on the host: `Float.fma a c b`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd132 (a b c : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits || IEEEFloat.Fast.nan64 c.bits then Fast.F64.fmadd132 a b c else
  let r := (Float.fma (Float.ofBits a.bits) (Float.ofBits c.bits) (Float.ofBits b.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd132 a b c else ⟨r⟩

/-- `F64.fmadd213` on the host: `Float.fma b a c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd213 (a b c : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits || IEEEFloat.Fast.nan64 c.bits then Fast.F64.fmadd213 a b c else
  let r := (Float.fma (Float.ofBits b.bits) (Float.ofBits a.bits) (Float.ofBits c.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd213 a b c else ⟨r⟩

/-- `F64.fmadd231` on the host: `Float.fma b c a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd231 (a b c : F64) : F64 :=
  if IEEEFloat.Fast.nan64 a.bits || IEEEFloat.Fast.nan64 b.bits || IEEEFloat.Fast.nan64 c.bits then Fast.F64.fmadd231 a b c else
  let r := (Float.fma (Float.ofBits b.bits) (Float.ofBits c.bits) (Float.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd231 a b c else ⟨r⟩

/-- `F64.ofUInt32` on the host: `UInt32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : UInt32) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofUInt64` on the host: `UInt64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : UInt64) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofInt32` on the host: `Int32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : Int32) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofInt64` on the host: `Int64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : Int64) : F64 := ⟨n.toFloat.toBits⟩

end F64

namespace F32

/-- `F32.add` on the host: `Float32` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits then Fast.F32.add a b else
  let r := (Float32.ofBits a.bits + Float32.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.add a b else ⟨r⟩

/-- `F32.sub` on the host: `Float32` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits then Fast.F32.sub a b else
  let r := (Float32.ofBits a.bits - Float32.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sub a b else ⟨r⟩

/-- `F32.mul` on the host: `Float32` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits then Fast.F32.mul a b else
  let r := (Float32.ofBits a.bits * Float32.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.mul a b else ⟨r⟩

/-- `F32.div` on the host: `Float32` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits then Fast.F32.div a b else
  let r := (Float32.ofBits a.bits / Float32.ofBits b.bits).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.div a b else ⟨r⟩

/-- `F32.sqrt` on the host: `Float32.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits then Fast.F32.sqrt a else
  let r := (Float32.sqrt (Float32.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sqrt a else ⟨r⟩

/-- `F32.fma` on the host: `Float32.fma a b c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fma (a b c : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits || IEEEFloat.Fast.nan32 c.bits then Fast.F32.fma a b c else
  let r := (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits b.bits) (Float32.ofBits c.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fma a b c else ⟨r⟩

/-- `F32.fmadd132` on the host: `Float32.fma a c b`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd132 (a b c : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits || IEEEFloat.Fast.nan32 c.bits then Fast.F32.fmadd132 a b c else
  let r := (Float32.fma (Float32.ofBits a.bits) (Float32.ofBits c.bits) (Float32.ofBits b.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd132 a b c else ⟨r⟩

/-- `F32.fmadd213` on the host: `Float32.fma b a c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd213 (a b c : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits || IEEEFloat.Fast.nan32 c.bits then Fast.F32.fmadd213 a b c else
  let r := (Float32.fma (Float32.ofBits b.bits) (Float32.ofBits a.bits) (Float32.ofBits c.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd213 a b c else ⟨r⟩

/-- `F32.fmadd231` on the host: `Float32.fma b c a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd231 (a b c : F32) : F32 :=
  if IEEEFloat.Fast.nan32 a.bits || IEEEFloat.Fast.nan32 b.bits || IEEEFloat.Fast.nan32 c.bits then Fast.F32.fmadd231 a b c else
  let r := (Float32.fma (Float32.ofBits b.bits) (Float32.ofBits c.bits) (Float32.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd231 a b c else ⟨r⟩

/-- `F32.ofUInt32` on the host: `UInt32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : UInt32) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofUInt64` on the host: `UInt64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : UInt64) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofInt32` on the host: `Int32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : Int32) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofInt64` on the host: `Int64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : Int64) : F32 := ⟨n.toFloat32.toBits⟩

end F32

end Native

namespace F64

@[csimp] theorem add_eq_native : @add = @Native.F64.add := by
  funext a b
  simp only [Native.F64.add]
  split
  · rw [add_eq_fast]
  · split
    · rw [add_eq_fast]
    · next h =>
      exact add_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sub_eq_native : @sub = @Native.F64.sub := by
  funext a b
  simp only [Native.F64.sub]
  split
  · rw [sub_eq_fast]
  · split
    · rw [sub_eq_fast]
    · next h =>
      exact sub_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem mul_eq_native : @mul = @Native.F64.mul := by
  funext a b
  simp only [Native.F64.mul]
  split
  · rw [mul_eq_fast]
  · split
    · rw [mul_eq_fast]
    · next h =>
      exact mul_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem div_eq_native : @div = @Native.F64.div := by
  funext a b
  simp only [Native.F64.div]
  split
  · rw [div_eq_fast]
  · split
    · rw [div_eq_fast]
    · next h =>
      exact div_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F64.sqrt := by
  funext a
  simp only [Native.F64.sqrt]
  split
  · rw [sqrt_eq_fast]
  · split
    · rw [sqrt_eq_fast]
    · next h =>
      exact sqrt_eq_float a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fma_eq_native : @fma = @Native.F64.fma := by
  funext a b c
  simp only [Native.F64.fma]
  split
  · rw [fma_eq_fast]
  · split
    · rw [fma_eq_fast]
    · next h =>
      show fma a b c = _
      exact fma_eq_float a b c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd132_eq_native : @fmadd132 = @Native.F64.fmadd132 := by
  funext a b c
  simp only [Native.F64.fmadd132]
  split
  · rw [fmadd132_eq_fast]
  · split
    · rw [fmadd132_eq_fast]
    · next h =>
      show fma a c b = _
      exact fma_eq_float a c b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd213_eq_native : @fmadd213 = @Native.F64.fmadd213 := by
  funext a b c
  simp only [Native.F64.fmadd213]
  split
  · rw [fmadd213_eq_fast]
  · split
    · rw [fmadd213_eq_fast]
    · next h =>
      show fma b a c = _
      exact fma_eq_float b a c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd231_eq_native : @fmadd231 = @Native.F64.fmadd231 := by
  funext a b c
  simp only [Native.F64.fmadd231]
  split
  · rw [fmadd231_eq_fast]
  · split
    · rw [fmadd231_eq_fast]
    · next h =>
      show fma b c a = _
      exact fma_eq_float b c a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F64.ofUInt32 := by
  funext n; exact (uint32_toFloat n).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F64.ofUInt64 := by
  funext n; exact (uint64_toFloat n).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F64.ofInt32 := by
  funext n; exact (model_ofInt32 n).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F64.ofInt64 := by
  funext n; exact (model_ofInt64 n).symm

end F64

namespace F32

@[csimp] theorem add_eq_native : @add = @Native.F32.add := by
  funext a b
  simp only [Native.F32.add]
  split
  · rw [add_eq_fast]
  · split
    · rw [add_eq_fast]
    · next h =>
      exact add_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem sub_eq_native : @sub = @Native.F32.sub := by
  funext a b
  simp only [Native.F32.sub]
  split
  · rw [sub_eq_fast]
  · split
    · rw [sub_eq_fast]
    · next h =>
      exact sub_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem mul_eq_native : @mul = @Native.F32.mul := by
  funext a b
  simp only [Native.F32.mul]
  split
  · rw [mul_eq_fast]
  · split
    · rw [mul_eq_fast]
    · next h =>
      exact mul_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem div_eq_native : @div = @Native.F32.div := by
  funext a b
  simp only [Native.F32.div]
  split
  · rw [div_eq_fast]
  · split
    · rw [div_eq_fast]
    · next h =>
      exact div_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F32.sqrt := by
  funext a
  simp only [Native.F32.sqrt]
  split
  · rw [sqrt_eq_fast]
  · split
    · rw [sqrt_eq_fast]
    · next h =>
      exact sqrt_eq_float a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fma_eq_native : @fma = @Native.F32.fma := by
  funext a b c
  simp only [Native.F32.fma]
  split
  · rw [fma_eq_fast]
  · split
    · rw [fma_eq_fast]
    · next h =>
      show fma a b c = _
      exact fma_eq_float a b c (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd132_eq_native : @fmadd132 = @Native.F32.fmadd132 := by
  funext a b c
  simp only [Native.F32.fmadd132]
  split
  · rw [fmadd132_eq_fast]
  · split
    · rw [fmadd132_eq_fast]
    · next h =>
      show fma a c b = _
      exact fma_eq_float a c b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd213_eq_native : @fmadd213 = @Native.F32.fmadd213 := by
  funext a b c
  simp only [Native.F32.fmadd213]
  split
  · rw [fmadd213_eq_fast]
  · split
    · rw [fmadd213_eq_fast]
    · next h =>
      show fma b a c = _
      exact fma_eq_float b a c (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd231_eq_native : @fmadd231 = @Native.F32.fmadd231 := by
  funext a b c
  simp only [Native.F32.fmadd231]
  split
  · rw [fmadd231_eq_fast]
  · split
    · rw [fmadd231_eq_fast]
    · next h =>
      show fma b c a = _
      exact fma_eq_float b c a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F32.ofUInt32 := by
  funext n; exact (uint32_toFloat32 n).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F32.ofUInt64 := by
  funext n; exact (uint64_toFloat32 n).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F32.ofInt32 := by
  funext n; exact (model_ofInt32 n).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F32.ofInt64 := by
  funext n; exact (model_ofInt64 n).symm

end F32

/-! The C view's arithmetic and conversions from integers, compiled in `X86Float/C/Basic.lean` where
the hooks above are not visible, run the same entry points. -/

namespace C
open IEEEFloat.C

namespace Double

@[csimp] theorem add_eq_native : @add = @Native.F64.add := by
  funext a b; simp only [add, F64.add_eq_native]
@[csimp] theorem sub_eq_native : @sub = @Native.F64.sub := by
  funext a b; simp only [sub, F64.sub_eq_native]
@[csimp] theorem mul_eq_native : @mul = @Native.F64.mul := by
  funext a b; simp only [mul, F64.mul_eq_native]
@[csimp] theorem div_eq_native : @div = @Native.F64.div := by
  funext a b; simp only [div, F64.div_eq_native]
@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F64.sqrt := by
  funext a; simp only [sqrt, F64.sqrt_eq_native]
@[csimp] theorem fma_eq_native : @fma = @Native.F64.fma := by
  funext x y z; simp only [fma, F64.fma_eq_native]
@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F64.ofUInt32 := by
  funext n; simp only [ofUInt32, F64.ofUInt32_eq_native]
@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F64.ofUInt64 := by
  funext n; simp only [ofUInt64, F64.ofUInt64_eq_native]
@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F64.ofInt32 := by
  funext n; simp only [ofInt32, F64.ofInt32_eq_native]
@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F64.ofInt64 := by
  funext n; simp only [ofInt64, F64.ofInt64_eq_native]

end Double

namespace Single

@[csimp] theorem add_eq_native : @add = @Native.F32.add := by
  funext a b; simp only [add, F32.add_eq_native]
@[csimp] theorem sub_eq_native : @sub = @Native.F32.sub := by
  funext a b; simp only [sub, F32.sub_eq_native]
@[csimp] theorem mul_eq_native : @mul = @Native.F32.mul := by
  funext a b; simp only [mul, F32.mul_eq_native]
@[csimp] theorem div_eq_native : @div = @Native.F32.div := by
  funext a b; simp only [div, F32.div_eq_native]
@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F32.sqrt := by
  funext a; simp only [sqrt, F32.sqrt_eq_native]
@[csimp] theorem fma_eq_native : @fma = @Native.F32.fma := by
  funext x y z; simp only [fma, F32.fma_eq_native]
@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F32.ofUInt32 := by
  funext n; simp only [ofUInt32, F32.ofUInt32_eq_native]
@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F32.ofUInt64 := by
  funext n; simp only [ofUInt64, F32.ofUInt64_eq_native]
@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F32.ofInt32 := by
  funext n; simp only [ofInt32, F32.ofInt32_eq_native]
@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F32.ofInt64 := by
  funext n; simp only [ofInt64, F32.ofInt64_eq_native]

end Single

end C

end X86Float

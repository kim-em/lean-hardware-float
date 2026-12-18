/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Fast.Csimp
public import AArch64Float.LeanFloat
public import IEEEFloat.Fast.NaNMask
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

@[expose] public section

/-!
# The native path on AArch64

In the default environment (`FPCR = 0`: round to nearest even, no flushing,
no default NaN), `F64.add`, `sub`, `mul`, `div`, `sqrt` and `madd`, the same
`F32` operations, the conversions from integers `ofUInt32`, `ofUInt64`,
`ofInt32` and `ofInt64`, and the conversions to integers `cvtzs32`,
`cvtzs64`, `cvtzu32` and `cvtzu64` compile to Lean core's `Float` and
`Float32` operations.  These run on the host FPU.

An entry point with a floating-point operand tests it in integer code
(`IEEEFloat.Fast.nan64`).  A NaN operand goes to the integer implementation
(`Fast.F64.add`), which applies the A64 NaN rules, and never reaches the
host.  Otherwise the entry point runs core's operation.  If an arithmetic
result is not a NaN it is the answer: the core-float bridge
(`F64.add_eq_float`) proves that the A64 operation has exactly those bits.
If it is a NaN (an invalid operation such as `∞ - ∞`), the entry point
discards it and runs the integer implementation, since core's NaN is
canonical.  `fcvtzs` and `fcvtzu` saturate as core's conversions do, and a
conversion from an integer never gives a NaN, so those entry points have no
result test.  Core exposes the bodies of its signed conversions only through
`import all Init.Data.SInt.Float`, which this module uses for their proofs.

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input.  This module imports
`AArch64Float/Fast/Csimp.lean`, whose hooks to the integer implementation stay in
place for consumers that import only that module, so its own hooks come
later in every import order and win.  The `…With` and `…Env` operations,
every other FPCR setting (rounding modes, FZ, FZ16, DN, AHP), binary16,
bfloat16 and the comparisons keep the integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`HardwareFloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace AArch64Float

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

/-- `F64.madd` on the host: `Float.fma n m a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def madd (n m a : F64) : F64 :=
  if IEEEFloat.Fast.nan64 n.bits || IEEEFloat.Fast.nan64 m.bits || IEEEFloat.Fast.nan64 a.bits then Fast.F64.madd n m a else
  let r := (Float.fma (Float.ofBits n.bits) (Float.ofBits m.bits) (Float.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.madd n m a else ⟨r⟩

/-- `F64.ofUInt32` on the host: `UInt32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : UInt32) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofUInt64` on the host: `UInt64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : UInt64) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofInt32` on the host: `Int32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : Int32) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.ofInt64` on the host: `Int64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : Int64) : F64 := ⟨n.toFloat.toBits⟩

/-- `F64.cvtzs32` on the host: `Float.toInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs32 (a : F64) : Int32 :=
  if IEEEFloat.Fast.nan64 a.bits then Fast.F64.cvtzs32 a
  else (Float.ofBits a.bits).toInt32

/-- `F64.cvtzs64` on the host: `Float.toInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs64 (a : F64) : Int64 :=
  if IEEEFloat.Fast.nan64 a.bits then Fast.F64.cvtzs64 a
  else (Float.ofBits a.bits).toInt64

/-- `F64.cvtzu32` on the host: `Float.toUInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu32 (a : F64) : UInt32 :=
  if IEEEFloat.Fast.nan64 a.bits then Fast.F64.cvtzu32 a
  else (Float.ofBits a.bits).toUInt32

/-- `F64.cvtzu64` on the host: `Float.toUInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu64 (a : F64) : UInt64 :=
  if IEEEFloat.Fast.nan64 a.bits then Fast.F64.cvtzu64 a
  else (Float.ofBits a.bits).toUInt64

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

/-- `F32.madd` on the host: `Float32.fma n m a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def madd (n m a : F32) : F32 :=
  if IEEEFloat.Fast.nan32 n.bits || IEEEFloat.Fast.nan32 m.bits || IEEEFloat.Fast.nan32 a.bits then Fast.F32.madd n m a else
  let r := (Float32.fma (Float32.ofBits n.bits) (Float32.ofBits m.bits) (Float32.ofBits a.bits)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.madd n m a else ⟨r⟩

/-- `F32.ofUInt32` on the host: `UInt32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : UInt32) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofUInt64` on the host: `UInt64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : UInt64) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofInt32` on the host: `Int32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : Int32) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.ofInt64` on the host: `Int64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : Int64) : F32 := ⟨n.toFloat32.toBits⟩

/-- `F32.cvtzs32` on the host: `Float32.toInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs32 (a : F32) : Int32 :=
  if IEEEFloat.Fast.nan32 a.bits then Fast.F32.cvtzs32 a
  else (Float32.ofBits a.bits).toInt32

/-- `F32.cvtzs64` on the host: `Float32.toInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs64 (a : F32) : Int64 :=
  if IEEEFloat.Fast.nan32 a.bits then Fast.F32.cvtzs64 a
  else (Float32.ofBits a.bits).toInt64

/-- `F32.cvtzu32` on the host: `Float32.toUInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu32 (a : F32) : UInt32 :=
  if IEEEFloat.Fast.nan32 a.bits then Fast.F32.cvtzu32 a
  else (Float32.ofBits a.bits).toUInt32

/-- `F32.cvtzu64` on the host: `Float32.toUInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu64 (a : F32) : UInt64 :=
  if IEEEFloat.Fast.nan32 a.bits then Fast.F32.cvtzu64 a
  else (Float32.ofBits a.bits).toUInt64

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

@[csimp] theorem madd_eq_native : @madd = @Native.F64.madd := by
  funext n m a
  simp only [Native.F64.madd]
  split
  · rw [madd_eq_fast]
  · split
    · rw [madd_eq_fast]
    · next h =>
      exact madd_eq_float n m a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F64.ofUInt32 := by
  funext n
  exact (uint32_toFloat n).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F64.ofUInt64 := by
  funext n
  exact (uint64_toFloat n).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F64.ofInt32 := by
  funext n
  exact (model_ofInt32 n).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F64.ofInt64 := by
  funext n
  exact (model_ofInt64 n).symm

@[csimp] theorem cvtzs32_eq_native : @cvtzs32 = @Native.F64.cvtzs32 := by
  funext a
  simp only [Native.F64.cvtzs32]
  split
  · rw [cvtzs32_eq_fast]
  · exact cvtzs32_eq_model a

@[csimp] theorem cvtzs64_eq_native : @cvtzs64 = @Native.F64.cvtzs64 := by
  funext a
  simp only [Native.F64.cvtzs64]
  split
  · rw [cvtzs64_eq_fast]
  · exact cvtzs64_eq_model a

@[csimp] theorem cvtzu32_eq_native : @cvtzu32 = @Native.F64.cvtzu32 := by
  funext a
  simp only [Native.F64.cvtzu32]
  split
  · rw [cvtzu32_eq_fast]
  · exact cvtzu32_eq_float a

@[csimp] theorem cvtzu64_eq_native : @cvtzu64 = @Native.F64.cvtzu64 := by
  funext a
  simp only [Native.F64.cvtzu64]
  split
  · rw [cvtzu64_eq_fast]
  · exact cvtzu64_eq_float a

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

@[csimp] theorem madd_eq_native : @madd = @Native.F32.madd := by
  funext n m a
  simp only [Native.F32.madd]
  split
  · rw [madd_eq_fast]
  · split
    · rw [madd_eq_fast]
    · next h =>
      exact madd_eq_float n m a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F32.ofUInt32 := by
  funext n
  exact (uint32_toFloat32 n).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F32.ofUInt64 := by
  funext n
  exact (uint64_toFloat32 n).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F32.ofInt32 := by
  funext n
  exact (model_ofInt32 n).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F32.ofInt64 := by
  funext n
  exact (model_ofInt64 n).symm

@[csimp] theorem cvtzs32_eq_native : @cvtzs32 = @Native.F32.cvtzs32 := by
  funext a
  simp only [Native.F32.cvtzs32]
  split
  · rw [cvtzs32_eq_fast]
  · exact cvtzs32_eq_model a

@[csimp] theorem cvtzs64_eq_native : @cvtzs64 = @Native.F32.cvtzs64 := by
  funext a
  simp only [Native.F32.cvtzs64]
  split
  · rw [cvtzs64_eq_fast]
  · exact cvtzs64_eq_model a

@[csimp] theorem cvtzu32_eq_native : @cvtzu32 = @Native.F32.cvtzu32 := by
  funext a
  simp only [Native.F32.cvtzu32]
  split
  · rw [cvtzu32_eq_fast]
  · exact cvtzu32_eq_float a

@[csimp] theorem cvtzu64_eq_native : @cvtzu64 = @Native.F32.cvtzu64 := by
  funext a
  simp only [Native.F32.cvtzu64]
  split
  · rw [cvtzu64_eq_fast]
  · exact cvtzu64_eq_float a

end F32

end AArch64Float

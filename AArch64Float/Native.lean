/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Csimp
public import AArch64Float.LeanFloat
public import IEEEFloat.Fast.NaNMask

@[expose] public section

/-!
# The native path on AArch64 (milestone 18)

In the default environment (`FPCR = 0`: round to nearest even, no flushing,
no default NaN), `F64.add`, `sub`, `mul`, `div`, `sqrt` and `madd`, and the
same `F32` operations, compile to Lean core's `Float` and `Float32`
operations.  These run on the host FPU.  So do the conversions from unsigned
integers `F64.ofUInt32`, `F64.ofUInt64`, `F32.ofUInt32` and `F32.ofUInt64`,
which compile to `UInt32.toFloat` and the like.  Their result is never a NaN,
so they have no fallback.

Each entry point `Native.F64.add` computes core's operation on the inputs.
When that result is not a NaN it is the answer: milestone 17's bridge
(`F64.add_eq_float`) proves that the A64 operation has exactly those bits.
When it is a NaN, which is the case for every NaN input and every invalid
operation, the entry point discards it and runs the integer implementation
(`FastAPI.F64.add`), which applies the A64 NaN rules.  Core's NaN is
canonical and carries none of the A64 payload propagation.  The test on the
result is integer code (`IEEEFloat.Fast.nan64`).

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input, so code compiled where they are visible
runs the native path.  The `…With` and `…Env` operations, every other FPCR
setting (rounding modes, FZ, FZ16, DN, AHP), binary16 and bfloat16 keep the
integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`X86FloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace AArch64Float

open IEEEFloat

namespace Native

namespace F64

/-- `F64.add` on the host: `Float` `+`, or the integer implementation when its result is a NaN. -/
@[noinline] def add (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) + Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.add a b else r.toBitVec

/-- `F64.sub` on the host: `Float` `-`, or the integer implementation when its result is a NaN. -/
@[noinline] def sub (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) - Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.sub a b else r.toBitVec

/-- `F64.mul` on the host: `Float` `*`, or the integer implementation when its result is a NaN. -/
@[noinline] def mul (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) * Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.mul a b else r.toBitVec

/-- `F64.div` on the host: `Float` `/`, or the integer implementation when its result is a NaN. -/
@[noinline] def div (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) / Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.div a b else r.toBitVec

/-- `F64.sqrt` on the host: `Float.sqrt`, or the integer implementation when its result is a NaN. -/
@[noinline] def sqrt (a : BitVec 64) : BitVec 64 :=
  let r := (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.sqrt a else r.toBitVec

/-- `F64.madd` on the host: `Float.fma n m a`, or the integer implementation when its result is a NaN. -/
@[noinline] def madd (n m a : BitVec 64) : BitVec 64 :=
  let r := (Float.fma (Float.ofBits (.ofBitVec n)) (Float.ofBits (.ofBitVec m)) (Float.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.madd n m a else r.toBitVec

/-- `F64.ofUInt32` on the host: `UInt32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 64 := (UInt32.ofBitVec n).toFloat.toBits.toBitVec

/-- `F64.ofUInt64` on the host: `UInt64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 64 := (UInt64.ofBitVec n).toFloat.toBits.toBitVec

end F64

namespace F32

/-- `F32.add` on the host: `Float32` `+`, or the integer implementation when its result is a NaN. -/
@[noinline] def add (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) + Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.add a b else r.toBitVec

/-- `F32.sub` on the host: `Float32` `-`, or the integer implementation when its result is a NaN. -/
@[noinline] def sub (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) - Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.sub a b else r.toBitVec

/-- `F32.mul` on the host: `Float32` `*`, or the integer implementation when its result is a NaN. -/
@[noinline] def mul (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) * Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.mul a b else r.toBitVec

/-- `F32.div` on the host: `Float32` `/`, or the integer implementation when its result is a NaN. -/
@[noinline] def div (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) / Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.div a b else r.toBitVec

/-- `F32.sqrt` on the host: `Float32.sqrt`, or the integer implementation when its result is a NaN. -/
@[noinline] def sqrt (a : BitVec 32) : BitVec 32 :=
  let r := (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.sqrt a else r.toBitVec

/-- `F32.madd` on the host: `Float32.fma n m a`, or the integer implementation when its result is a NaN. -/
@[noinline] def madd (n m a : BitVec 32) : BitVec 32 :=
  let r := (Float32.fma (Float32.ofBits (.ofBitVec n)) (Float32.ofBits (.ofBitVec m)) (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.madd n m a else r.toBitVec

/-- `F32.ofUInt32` on the host: `UInt32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 32 := (UInt32.ofBitVec n).toFloat32.toBits.toBitVec

/-- `F32.ofUInt64` on the host: `UInt64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 32 := (UInt64.ofBitVec n).toFloat32.toBits.toBitVec

end F32

end Native

namespace F64

@[csimp] theorem add_eq_native : @add = @Native.F64.add := by
  funext a b
  simp only [Native.F64.add]
  split
  · rw [add_eq_fast]
  · next h => exact add_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sub_eq_native : @sub = @Native.F64.sub := by
  funext a b
  simp only [Native.F64.sub]
  split
  · rw [sub_eq_fast]
  · next h => exact sub_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem mul_eq_native : @mul = @Native.F64.mul := by
  funext a b
  simp only [Native.F64.mul]
  split
  · rw [mul_eq_fast]
  · next h => exact mul_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem div_eq_native : @div = @Native.F64.div := by
  funext a b
  simp only [Native.F64.div]
  split
  · rw [div_eq_fast]
  · next h => exact div_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F64.sqrt := by
  funext a
  simp only [Native.F64.sqrt]
  split
  · rw [sqrt_eq_fast]
  · next h => exact sqrt_eq_float a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem madd_eq_native : @madd = @Native.F64.madd := by
  funext n m a
  simp only [Native.F64.madd]
  split
  · rw [madd_eq_fast]
  · next h => exact madd_eq_float n m a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F64.ofUInt32 := by
  funext n
  simpa [Native.F64.ofUInt32] using (ofUInt32_toFloat (UInt32.ofBitVec n)).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F64.ofUInt64 := by
  funext n
  simpa [Native.F64.ofUInt64] using (ofUInt64_toFloat (UInt64.ofBitVec n)).symm

end F64

namespace F32

@[csimp] theorem add_eq_native : @add = @Native.F32.add := by
  funext a b
  simp only [Native.F32.add]
  split
  · rw [add_eq_fast]
  · next h => exact add_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem sub_eq_native : @sub = @Native.F32.sub := by
  funext a b
  simp only [Native.F32.sub]
  split
  · rw [sub_eq_fast]
  · next h => exact sub_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem mul_eq_native : @mul = @Native.F32.mul := by
  funext a b
  simp only [Native.F32.mul]
  split
  · rw [mul_eq_fast]
  · next h => exact mul_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem div_eq_native : @div = @Native.F32.div := by
  funext a b
  simp only [Native.F32.div]
  split
  · rw [div_eq_fast]
  · next h => exact div_eq_float a b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F32.sqrt := by
  funext a
  simp only [Native.F32.sqrt]
  split
  · rw [sqrt_eq_fast]
  · next h => exact sqrt_eq_float a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem madd_eq_native : @madd = @Native.F32.madd := by
  funext n m a
  simp only [Native.F32.madd]
  split
  · rw [madd_eq_fast]
  · next h => exact madd_eq_float n m a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F32.ofUInt32 := by
  funext n
  simpa [Native.F32.ofUInt32] using (ofUInt32_toFloat32 (UInt32.ofBitVec n)).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F32.ofUInt64 := by
  funext n
  simpa [Native.F32.ofUInt64] using (ofUInt64_toFloat32 (UInt64.ofBitVec n)).symm

end F32

end AArch64Float

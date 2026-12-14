/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Csimp
public import X86Float.LeanFloat
public import IEEEFloat.Fast.NaNMask

@[expose] public section

/-!
# The native path on x86-64 (milestone 18)

In the default environment (round to nearest even, MXCSR control bits as in
`0x1F80`), `F64.add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `fmadd132`,
`fmadd213` and `fmadd231`, and the same `F32` operations, compile to Lean
core's `Float` and `Float32` operations.  These run on the host FPU.

Each entry point `Native.F64.add` computes core's operation on the inputs.
When that result is not a NaN it is the answer: milestone 17's bridge
(`F64.add_eq_float`) proves that the x86 operation has exactly those bits.
When it is a NaN, which is the case for every NaN input and every invalid
operation, the entry point discards it and runs the integer implementation
(`Fast.F64.add`), which applies x86's NaN rules.  Core's NaN is canonical and
carries none of x86's payload propagation.  The test on the result is
integer code (`IEEEFloat.Fast.nan64`).

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input, so code compiled where they are visible
runs the native path.  The flag-returning `…With` and `…Env` operations,
the other rounding modes and binary16 keep the integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`X86FloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace X86Float

open IEEEFloat

namespace Native

namespace F64

/-- `F64.add` on the host: `Float` `+`, or the integer implementation when its result is a NaN. -/
@[noinline] def add (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) + Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.add a b else r.toBitVec

/-- `F64.sub` on the host: `Float` `-`, or the integer implementation when its result is a NaN. -/
@[noinline] def sub (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) - Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sub a b else r.toBitVec

/-- `F64.mul` on the host: `Float` `*`, or the integer implementation when its result is a NaN. -/
@[noinline] def mul (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) * Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.mul a b else r.toBitVec

/-- `F64.div` on the host: `Float` `/`, or the integer implementation when its result is a NaN. -/
@[noinline] def div (a b : BitVec 64) : BitVec 64 :=
  let r := (Float.ofBits (.ofBitVec a) / Float.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.div a b else r.toBitVec

/-- `F64.sqrt` on the host: `Float.sqrt`, or the integer implementation when its result is a NaN. -/
@[noinline] def sqrt (a : BitVec 64) : BitVec 64 :=
  let r := (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sqrt a else r.toBitVec

/-- `F64.fma` on the host: `Float.fma a b c`, or the integer implementation when its result is a NaN. -/
@[noinline] def fma (a b c : BitVec 64) : BitVec 64 :=
  let r := (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fma a b c else r.toBitVec

/-- `F64.fmadd132` on the host: `Float.fma a c b`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd132 (a b c : BitVec 64) : BitVec 64 :=
  let r := (Float.fma (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec c)) (Float.ofBits (.ofBitVec b))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd132 a b c else r.toBitVec

/-- `F64.fmadd213` on the host: `Float.fma b a c`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd213 (a b c : BitVec 64) : BitVec 64 :=
  let r := (Float.fma (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec a)) (Float.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd213 a b c else r.toBitVec

/-- `F64.fmadd231` on the host: `Float.fma b c a`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd231 (a b c : BitVec 64) : BitVec 64 :=
  let r := (Float.fma (Float.ofBits (.ofBitVec b)) (Float.ofBits (.ofBitVec c)) (Float.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd231 a b c else r.toBitVec

end F64

namespace F32

/-- `F32.add` on the host: `Float32` `+`, or the integer implementation when its result is a NaN. -/
@[noinline] def add (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) + Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.add a b else r.toBitVec

/-- `F32.sub` on the host: `Float32` `-`, or the integer implementation when its result is a NaN. -/
@[noinline] def sub (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) - Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sub a b else r.toBitVec

/-- `F32.mul` on the host: `Float32` `*`, or the integer implementation when its result is a NaN. -/
@[noinline] def mul (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) * Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.mul a b else r.toBitVec

/-- `F32.div` on the host: `Float32` `/`, or the integer implementation when its result is a NaN. -/
@[noinline] def div (a b : BitVec 32) : BitVec 32 :=
  let r := (Float32.ofBits (.ofBitVec a) / Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.div a b else r.toBitVec

/-- `F32.sqrt` on the host: `Float32.sqrt`, or the integer implementation when its result is a NaN. -/
@[noinline] def sqrt (a : BitVec 32) : BitVec 32 :=
  let r := (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sqrt a else r.toBitVec

/-- `F32.fma` on the host: `Float32.fma a b c`, or the integer implementation when its result is a NaN. -/
@[noinline] def fma (a b c : BitVec 32) : BitVec 32 :=
  let r := (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fma a b c else r.toBitVec

/-- `F32.fmadd132` on the host: `Float32.fma a c b`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd132 (a b c : BitVec 32) : BitVec 32 :=
  let r := (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec c)) (Float32.ofBits (.ofBitVec b))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd132 a b c else r.toBitVec

/-- `F32.fmadd213` on the host: `Float32.fma b a c`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd213 (a b c : BitVec 32) : BitVec 32 :=
  let r := (Float32.fma (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd213 a b c else r.toBitVec

/-- `F32.fmadd231` on the host: `Float32.fma b c a`, or the integer implementation when its result is a NaN. -/
@[noinline] def fmadd231 (a b c : BitVec 32) : BitVec 32 :=
  let r := (Float32.fma (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c)) (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd231 a b c else r.toBitVec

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

@[csimp] theorem fma_eq_native : @fma = @Native.F64.fma := by
  funext a b c
  simp only [Native.F64.fma]
  split
  · rw [fma_eq_fast]
  · next h =>
    show fma a b c = _
    exact fma_eq_float a b c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd132_eq_native : @fmadd132 = @Native.F64.fmadd132 := by
  funext a b c
  simp only [Native.F64.fmadd132]
  split
  · rw [fmadd132_eq_fast]
  · next h =>
    show fma a c b = _
    exact fma_eq_float a c b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd213_eq_native : @fmadd213 = @Native.F64.fmadd213 := by
  funext a b c
  simp only [Native.F64.fmadd213]
  split
  · rw [fmadd213_eq_fast]
  · next h =>
    show fma b a c = _
    exact fma_eq_float b a c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd231_eq_native : @fmadd231 = @Native.F64.fmadd231 := by
  funext a b c
  simp only [Native.F64.fmadd231]
  split
  · rw [fmadd231_eq_fast]
  · next h =>
    show fma b c a = _
    exact fma_eq_float b c a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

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

@[csimp] theorem fma_eq_native : @fma = @Native.F32.fma := by
  funext a b c
  simp only [Native.F32.fma]
  split
  · rw [fma_eq_fast]
  · next h =>
    show fma a b c = _
    exact fma_eq_float a b c (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd132_eq_native : @fmadd132 = @Native.F32.fmadd132 := by
  funext a b c
  simp only [Native.F32.fmadd132]
  split
  · rw [fmadd132_eq_fast]
  · next h =>
    show fma a c b = _
    exact fma_eq_float a c b (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd213_eq_native : @fmadd213 = @Native.F32.fmadd213 := by
  funext a b c
  simp only [Native.F32.fmadd213]
  split
  · rw [fmadd213_eq_fast]
  · next h =>
    show fma b a c = _
    exact fma_eq_float b a c (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

@[csimp] theorem fmadd231_eq_native : @fmadd231 = @Native.F32.fmadd231 := by
  funext a b c
  simp only [Native.F32.fmadd231]
  split
  · rw [fmadd231_eq_fast]
  · next h =>
    show fma b c a = _
    exact fma_eq_float b c a (by rw [← IEEEFloat.Fast.nan32_eq]; simpa using h)

end F32

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.Csimp
public import X86Float.Fast.C
public import X86Float.C
public import X86Float.LeanFloat
public import IEEEFloat.Fast.NaNMask
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

@[expose] public section

/-!
# The native path on x86-64 (milestone 18)

In the default environment (round to nearest even, MXCSR control bits as in
`0x1F80`), `F64.add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `fmadd132`,
`fmadd213` and `fmadd231`, the same `F32` operations, and the conversions
from integers `ofUInt32`, `ofUInt64`, `ofInt32` and `ofInt64` compile to Lean
core's `Float` and `Float32` operations.  These run on the host FPU.

An arithmetic entry point such as `Native.F64.add` tests its operands in
integer code (`IEEEFloat.Fast.nan64`).  A NaN operand goes to the integer
implementation (`Fast.F64.add`), which applies x86's NaN rules, and never
reaches the host.  Otherwise the entry point runs core's operation.  If that
result is not a NaN it is the answer: milestone 17's bridge
(`F64.add_eq_float`) proves that the x86 operation has exactly those bits.
If it is a NaN (an invalid operation such as `∞ - ∞`), the entry point
discards it and runs the integer implementation, since core's NaN is
canonical and x86 returns its own default NaN.  A conversion from an integer
never gives a NaN, so its entry point is core's conversion alone.  Core
exposes the bodies of the signed conversions only through
`import all Init.Data.SInt.Float`, which this module uses for their proofs.

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input.  This module imports
`X86Float/Fast/Csimp.lean` and `X86Float/Fast/C.lean`, whose hooks to the
integer implementation stay in place for consumers that import only those
modules, so its own hooks come later in every import order and win.  The
flag-returning `…With` and `…Env` operations, the other rounding modes,
binary16 and the comparisons keep the integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`X86FloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace X86Float

open IEEEFloat

namespace Native

namespace F64

/-- `F64.add` on the host: `Float` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then Fast.F64.add a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) + Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.add a b else r.toBitVec

/-- `F64.sub` on the host: `Float` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then Fast.F64.sub a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) - Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sub a b else r.toBitVec

/-- `F64.mul` on the host: `Float` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then Fast.F64.mul a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) * Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.mul a b else r.toBitVec

/-- `F64.div` on the host: `Float` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then Fast.F64.div a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) / Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.div a b else r.toBitVec

/-- `F64.sqrt` on the host: `Float.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then Fast.F64.sqrt a else
  let r := (Float.sqrt (Float.ofBits (IEEEFloat.Fast.toU64 a))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.sqrt a else r.toBitVec

/-- `F64.fma` on the host: `Float.fma a b c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fma (a b c : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 c) then Fast.F64.fma a b c else
  let r := (Float.fma (Float.ofBits (IEEEFloat.Fast.toU64 a)) (Float.ofBits (IEEEFloat.Fast.toU64 b)) (Float.ofBits (IEEEFloat.Fast.toU64 c))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fma a b c else r.toBitVec

/-- `F64.fmadd132` on the host: `Float.fma a c b`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd132 (a b c : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 c) then Fast.F64.fmadd132 a b c else
  let r := (Float.fma (Float.ofBits (IEEEFloat.Fast.toU64 a)) (Float.ofBits (IEEEFloat.Fast.toU64 c)) (Float.ofBits (IEEEFloat.Fast.toU64 b))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd132 a b c else r.toBitVec

/-- `F64.fmadd213` on the host: `Float.fma b a c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd213 (a b c : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 c) then Fast.F64.fmadd213 a b c else
  let r := (Float.fma (Float.ofBits (IEEEFloat.Fast.toU64 b)) (Float.ofBits (IEEEFloat.Fast.toU64 a)) (Float.ofBits (IEEEFloat.Fast.toU64 c))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd213 a b c else r.toBitVec

/-- `F64.fmadd231` on the host: `Float.fma b c a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd231 (a b c : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 c) then Fast.F64.fmadd231 a b c else
  let r := (Float.fma (Float.ofBits (IEEEFloat.Fast.toU64 b)) (Float.ofBits (IEEEFloat.Fast.toU64 c)) (Float.ofBits (IEEEFloat.Fast.toU64 a))).toBits
  if IEEEFloat.Fast.nan64 r then Fast.F64.fmadd231 a b c else r.toBitVec

/-- `F64.ofUInt32` on the host: `UInt32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 64 := (UInt32.ofBitVec n).toFloat.toBits.toBitVec

/-- `F64.ofUInt64` on the host: `UInt64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 64 := (IEEEFloat.Fast.toU64 n).toFloat.toBits.toBitVec

/-- `F64.ofInt32` on the host: `Int32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : BitVec 32) : BitVec 64 := (Int32.ofBitVec n).toFloat.toBits.toBitVec

/-- `F64.ofInt64` on the host: `Int64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : BitVec 64) : BitVec 64 := (IEEEFloat.Fast.toU64 n).toInt64.toFloat.toBits.toBitVec

end F64

namespace F32

/-- `F32.add` on the host: `Float32` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then Fast.F32.add a b else
  let r := (Float32.ofBits (.ofBitVec a) + Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.add a b else r.toBitVec

/-- `F32.sub` on the host: `Float32` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then Fast.F32.sub a b else
  let r := (Float32.ofBits (.ofBitVec a) - Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sub a b else r.toBitVec

/-- `F32.mul` on the host: `Float32` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then Fast.F32.mul a b else
  let r := (Float32.ofBits (.ofBitVec a) * Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.mul a b else r.toBitVec

/-- `F32.div` on the host: `Float32` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then Fast.F32.div a b else
  let r := (Float32.ofBits (.ofBitVec a) / Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.div a b else r.toBitVec

/-- `F32.sqrt` on the host: `Float32.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then Fast.F32.sqrt a else
  let r := (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.sqrt a else r.toBitVec

/-- `F32.fma` on the host: `Float32.fma a b c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fma (a b c : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) || IEEEFloat.Fast.nan32 (.ofBitVec c) then Fast.F32.fma a b c else
  let r := (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fma a b c else r.toBitVec

/-- `F32.fmadd132` on the host: `Float32.fma a c b`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd132 (a b c : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) || IEEEFloat.Fast.nan32 (.ofBitVec c) then Fast.F32.fmadd132 a b c else
  let r := (Float32.fma (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec c)) (Float32.ofBits (.ofBitVec b))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd132 a b c else r.toBitVec

/-- `F32.fmadd213` on the host: `Float32.fma b a c`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd213 (a b c : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) || IEEEFloat.Fast.nan32 (.ofBitVec c) then Fast.F32.fmadd213 a b c else
  let r := (Float32.fma (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec a)) (Float32.ofBits (.ofBitVec c))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd213 a b c else r.toBitVec

/-- `F32.fmadd231` on the host: `Float32.fma b c a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def fmadd231 (a b c : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) || IEEEFloat.Fast.nan32 (.ofBitVec c) then Fast.F32.fmadd231 a b c else
  let r := (Float32.fma (Float32.ofBits (.ofBitVec b)) (Float32.ofBits (.ofBitVec c)) (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then Fast.F32.fmadd231 a b c else r.toBitVec

/-- `F32.ofUInt32` on the host: `UInt32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 32 := (UInt32.ofBitVec n).toFloat32.toBits.toBitVec

/-- `F32.ofUInt64` on the host: `UInt64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 32 := (IEEEFloat.Fast.toU64 n).toFloat32.toBits.toBitVec

/-- `F32.ofInt32` on the host: `Int32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : BitVec 32) : BitVec 32 := (Int32.ofBitVec n).toFloat32.toBits.toBitVec

/-- `F32.ofInt64` on the host: `Int64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : BitVec 64) : BitVec 32 := (IEEEFloat.Fast.toU64 n).toInt64.toFloat32.toBits.toBitVec

end F32

end Native

namespace F64

@[csimp] theorem add_eq_native : @add = @Native.F64.add := by
  funext a b
  simp only [Native.F64.add, IEEEFloat.Fast.toU64_eq]
  split
  · rw [add_eq_fast]
  · split
    · rw [add_eq_fast]
    · next h =>
      exact add_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sub_eq_native : @sub = @Native.F64.sub := by
  funext a b
  simp only [Native.F64.sub, IEEEFloat.Fast.toU64_eq]
  split
  · rw [sub_eq_fast]
  · split
    · rw [sub_eq_fast]
    · next h =>
      exact sub_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem mul_eq_native : @mul = @Native.F64.mul := by
  funext a b
  simp only [Native.F64.mul, IEEEFloat.Fast.toU64_eq]
  split
  · rw [mul_eq_fast]
  · split
    · rw [mul_eq_fast]
    · next h =>
      exact mul_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem div_eq_native : @div = @Native.F64.div := by
  funext a b
  simp only [Native.F64.div, IEEEFloat.Fast.toU64_eq]
  split
  · rw [div_eq_fast]
  · split
    · rw [div_eq_fast]
    · next h =>
      exact div_eq_float a b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem sqrt_eq_native : @sqrt = @Native.F64.sqrt := by
  funext a
  simp only [Native.F64.sqrt, IEEEFloat.Fast.toU64_eq]
  split
  · rw [sqrt_eq_fast]
  · split
    · rw [sqrt_eq_fast]
    · next h =>
      exact sqrt_eq_float a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fma_eq_native : @fma = @Native.F64.fma := by
  funext a b c
  simp only [Native.F64.fma, IEEEFloat.Fast.toU64_eq]
  split
  · rw [fma_eq_fast]
  · split
    · rw [fma_eq_fast]
    · next h =>
      show fma a b c = _
      exact fma_eq_float a b c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd132_eq_native : @fmadd132 = @Native.F64.fmadd132 := by
  funext a b c
  simp only [Native.F64.fmadd132, IEEEFloat.Fast.toU64_eq]
  split
  · rw [fmadd132_eq_fast]
  · split
    · rw [fmadd132_eq_fast]
    · next h =>
      show fma a c b = _
      exact fma_eq_float a c b (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd213_eq_native : @fmadd213 = @Native.F64.fmadd213 := by
  funext a b c
  simp only [Native.F64.fmadd213, IEEEFloat.Fast.toU64_eq]
  split
  · rw [fmadd213_eq_fast]
  · split
    · rw [fmadd213_eq_fast]
    · next h =>
      show fma b a c = _
      exact fma_eq_float b a c (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem fmadd231_eq_native : @fmadd231 = @Native.F64.fmadd231 := by
  funext a b c
  simp only [Native.F64.fmadd231, IEEEFloat.Fast.toU64_eq]
  split
  · rw [fmadd231_eq_fast]
  · split
    · rw [fmadd231_eq_fast]
    · next h =>
      show fma b c a = _
      exact fma_eq_float b c a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

@[csimp] theorem ofUInt32_eq_native : @ofUInt32 = @Native.F64.ofUInt32 := by
  funext n
  simpa [Native.F64.ofUInt32] using (ofUInt32_toFloat (UInt32.ofBitVec n)).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F64.ofUInt64 := by
  funext n
  simpa [Native.F64.ofUInt64, IEEEFloat.Fast.toU64_eq] using (ofUInt64_toFloat (UInt64.ofBitVec n)).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F64.ofInt32 := by
  funext n
  exact (model_ofInt32 (Int32.ofBitVec n)).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F64.ofInt64 := by
  funext n
  simp only [Native.F64.ofInt64, IEEEFloat.Fast.toU64_eq, UInt64.toInt64_ofBitVec]
  exact (model_ofInt64 (Int64.ofBitVec n)).symm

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
  funext n
  simpa [Native.F32.ofUInt32] using (ofUInt32_toFloat32 (UInt32.ofBitVec n)).symm

@[csimp] theorem ofUInt64_eq_native : @ofUInt64 = @Native.F32.ofUInt64 := by
  funext n
  simpa [Native.F32.ofUInt64, IEEEFloat.Fast.toU64_eq] using (ofUInt64_toFloat32 (UInt64.ofBitVec n)).symm

@[csimp] theorem ofInt32_eq_native : @ofInt32 = @Native.F32.ofInt32 := by
  funext n
  exact (model_ofInt32 (Int32.ofBitVec n)).symm

@[csimp] theorem ofInt64_eq_native : @ofInt64 = @Native.F32.ofInt64 := by
  funext n
  simp only [Native.F32.ofInt64, IEEEFloat.Fast.toU64_eq, UInt64.toInt64_ofBitVec]
  exact (model_ofInt64 (Int64.ofBitVec n)).symm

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

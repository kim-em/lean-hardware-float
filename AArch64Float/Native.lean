/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Csimp
public import AArch64Float.LeanFloat
public import IEEEFloat.Fast.NaNMask
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

@[expose] public section

/-!
# The native path on AArch64 (milestone 18)

In the default environment (`FPCR = 0`: round to nearest even, no flushing,
no default NaN), `F64.add`, `sub`, `mul`, `div`, `sqrt` and `madd`, the same
`F32` operations, the conversions from integers `ofUInt32`, `ofUInt64`,
`ofInt32` and `ofInt64`, and the conversions to integers `cvtzs32`,
`cvtzs64`, `cvtzu32` and `cvtzu64` compile to Lean core's `Float` and
`Float32` operations.  These run on the host FPU.

An entry point with a floating-point operand tests it in integer code
(`IEEEFloat.Fast.nan64`).  A NaN operand goes to the integer implementation
(`FastAPI.F64.add`), which applies the A64 NaN rules, and never reaches the
host.  Otherwise the entry point runs core's operation.  If an arithmetic
result is not a NaN it is the answer: milestone 17's bridge
(`F64.add_eq_float`) proves that the A64 operation has exactly those bits.
If it is a NaN (an invalid operation such as `∞ - ∞`), the entry point
discards it and runs the integer implementation, since core's NaN is
canonical.  `fcvtzs` and `fcvtzu` saturate as core's conversions do, and a
conversion from an integer never gives a NaN, so those entry points have no
result test.  Core exposes the bodies of its signed conversions only through
`import all Init.Data.SInt.Float`, which this module uses for their proofs.

The `@[csimp]` lemmas `F64.add_eq_native : @F64.add = @Native.F64.add` state
bit-level equality on every input.  This module imports
`AArch64Float/Csimp.lean`, whose hooks to the integer implementation stay in
place for consumers that import only that module, so its own hooks come
later in every import order and win.  The `…With` and `…Env` operations,
every other FPCR setting (rounding modes, FZ, FZ16, DN, AHP), binary16,
bfloat16 and the comparisons keep the integer implementation.

The entry points are `@[noinline]`, so that compiled code reaches the host
operations only through them.  The audit (`X86FloatTest.NativeCheck`) checks
this on the compiled call graph.
-/

namespace AArch64Float

open IEEEFloat

namespace Native

namespace F64

/-- `F64.add` on the host: `Float` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then FastAPI.F64.add a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) + Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.add a b else r.toBitVec

/-- `F64.sub` on the host: `Float` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then FastAPI.F64.sub a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) - Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.sub a b else r.toBitVec

/-- `F64.mul` on the host: `Float` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then FastAPI.F64.mul a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) * Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.mul a b else r.toBitVec

/-- `F64.div` on the host: `Float` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 b) then FastAPI.F64.div a b else
  let r := (Float.ofBits (IEEEFloat.Fast.toU64 a) / Float.ofBits (IEEEFloat.Fast.toU64 b)).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.div a b else r.toBitVec

/-- `F64.sqrt` on the host: `Float.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.sqrt a else
  let r := (Float.sqrt (Float.ofBits (IEEEFloat.Fast.toU64 a))).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.sqrt a else r.toBitVec

/-- `F64.madd` on the host: `Float.fma n m a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def madd (n m a : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 n) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 m) || IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.madd n m a else
  let r := (Float.fma (Float.ofBits (IEEEFloat.Fast.toU64 n)) (Float.ofBits (IEEEFloat.Fast.toU64 m)) (Float.ofBits (IEEEFloat.Fast.toU64 a))).toBits
  if IEEEFloat.Fast.nan64 r then FastAPI.F64.madd n m a else r.toBitVec

/-- `F64.ofUInt32` on the host: `UInt32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 64 := (UInt32.ofBitVec n).toFloat.toBits.toBitVec

/-- `F64.ofUInt64` on the host: `UInt64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 64 := (IEEEFloat.Fast.toU64 n).toFloat.toBits.toBitVec

/-- `F64.ofInt32` on the host: `Int32.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : BitVec 32) : BitVec 64 := (Int32.ofBitVec n).toFloat.toBits.toBitVec

/-- `F64.ofInt64` on the host: `Int64.toFloat`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : BitVec 64) : BitVec 64 := (IEEEFloat.Fast.toU64 n).toInt64.toFloat.toBits.toBitVec

/-- `F64.cvtzs32` on the host: `Float.toInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs32 (a : BitVec 64) : BitVec 32 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.cvtzs32 a
  else (Float.ofBits (IEEEFloat.Fast.toU64 a)).toInt32.toBitVec

/-- `F64.cvtzs64` on the host: `Float.toInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs64 (a : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.cvtzs64 a
  else (Float.ofBits (IEEEFloat.Fast.toU64 a)).toInt64.toBitVec

/-- `F64.cvtzu32` on the host: `Float.toUInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu32 (a : BitVec 64) : BitVec 32 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.cvtzu32 a
  else (Float.ofBits (IEEEFloat.Fast.toU64 a)).toUInt32.toBitVec

/-- `F64.cvtzu64` on the host: `Float.toUInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu64 (a : BitVec 64) : BitVec 64 :=
  if IEEEFloat.Fast.nan64 (IEEEFloat.Fast.toU64 a) then FastAPI.F64.cvtzu64 a
  else (Float.ofBits (IEEEFloat.Fast.toU64 a)).toUInt64.toBitVec

end F64

namespace F32

/-- `F32.add` on the host: `Float32` `+`, or the integer implementation for a NaN operand or result. -/
@[noinline] def add (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then FastAPI.F32.add a b else
  let r := (Float32.ofBits (.ofBitVec a) + Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.add a b else r.toBitVec

/-- `F32.sub` on the host: `Float32` `-`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sub (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then FastAPI.F32.sub a b else
  let r := (Float32.ofBits (.ofBitVec a) - Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.sub a b else r.toBitVec

/-- `F32.mul` on the host: `Float32` `*`, or the integer implementation for a NaN operand or result. -/
@[noinline] def mul (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then FastAPI.F32.mul a b else
  let r := (Float32.ofBits (.ofBitVec a) * Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.mul a b else r.toBitVec

/-- `F32.div` on the host: `Float32` `/`, or the integer implementation for a NaN operand or result. -/
@[noinline] def div (a b : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) || IEEEFloat.Fast.nan32 (.ofBitVec b) then FastAPI.F32.div a b else
  let r := (Float32.ofBits (.ofBitVec a) / Float32.ofBits (.ofBitVec b)).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.div a b else r.toBitVec

/-- `F32.sqrt` on the host: `Float32.sqrt`, or the integer implementation for a NaN operand or result. -/
@[noinline] def sqrt (a : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.sqrt a else
  let r := (Float32.sqrt (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.sqrt a else r.toBitVec

/-- `F32.madd` on the host: `Float32.fma n m a`, or the integer implementation for a NaN operand or result. -/
@[noinline] def madd (n m a : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec n) || IEEEFloat.Fast.nan32 (.ofBitVec m) || IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.madd n m a else
  let r := (Float32.fma (Float32.ofBits (.ofBitVec n)) (Float32.ofBits (.ofBitVec m)) (Float32.ofBits (.ofBitVec a))).toBits
  if IEEEFloat.Fast.nan32 r then FastAPI.F32.madd n m a else r.toBitVec

/-- `F32.ofUInt32` on the host: `UInt32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt32 (n : BitVec 32) : BitVec 32 := (UInt32.ofBitVec n).toFloat32.toBits.toBitVec

/-- `F32.ofUInt64` on the host: `UInt64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofUInt64 (n : BitVec 64) : BitVec 32 := (IEEEFloat.Fast.toU64 n).toFloat32.toBits.toBitVec

/-- `F32.ofInt32` on the host: `Int32.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt32 (n : BitVec 32) : BitVec 32 := (Int32.ofBitVec n).toFloat32.toBits.toBitVec

/-- `F32.ofInt64` on the host: `Int64.toFloat32`.  Its result is never a NaN. -/
@[noinline] def ofInt64 (n : BitVec 64) : BitVec 32 := (IEEEFloat.Fast.toU64 n).toInt64.toFloat32.toBits.toBitVec

/-- `F32.cvtzs32` on the host: `Float32.toInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs32 (a : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.cvtzs32 a
  else (Float32.ofBits (.ofBitVec a)).toInt32.toBitVec

/-- `F32.cvtzs64` on the host: `Float32.toInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzs64 (a : BitVec 32) : BitVec 64 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.cvtzs64 a
  else (Float32.ofBits (.ofBitVec a)).toInt64.toBitVec

/-- `F32.cvtzu32` on the host: `Float32.toUInt32`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu32 (a : BitVec 32) : BitVec 32 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.cvtzu32 a
  else (Float32.ofBits (.ofBitVec a)).toUInt32.toBitVec

/-- `F32.cvtzu64` on the host: `Float32.toUInt64`, or the integer implementation for a NaN operand. -/
@[noinline] def cvtzu64 (a : BitVec 32) : BitVec 64 :=
  if IEEEFloat.Fast.nan32 (.ofBitVec a) then FastAPI.F32.cvtzu64 a
  else (Float32.ofBits (.ofBitVec a)).toUInt64.toBitVec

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

@[csimp] theorem madd_eq_native : @madd = @Native.F64.madd := by
  funext n m a
  simp only [Native.F64.madd, IEEEFloat.Fast.toU64_eq]
  split
  · rw [madd_eq_fast]
  · split
    · rw [madd_eq_fast]
    · next h =>
      exact madd_eq_float n m a (by rw [← IEEEFloat.Fast.nan64_eq]; simpa using h)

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

@[csimp] theorem cvtzs32_eq_native : @cvtzs32 = @Native.F64.cvtzs32 := by
  funext a
  simp only [Native.F64.cvtzs32, IEEEFloat.Fast.toU64_eq]
  split
  · rw [cvtzs32_eq_fast]
  · exact cvtzs32_eq_model a

@[csimp] theorem cvtzs64_eq_native : @cvtzs64 = @Native.F64.cvtzs64 := by
  funext a
  simp only [Native.F64.cvtzs64, IEEEFloat.Fast.toU64_eq]
  split
  · rw [cvtzs64_eq_fast]
  · exact cvtzs64_eq_model a

@[csimp] theorem cvtzu32_eq_native : @cvtzu32 = @Native.F64.cvtzu32 := by
  funext a
  simp only [Native.F64.cvtzu32, IEEEFloat.Fast.toU64_eq]
  split
  · rw [cvtzu32_eq_fast]
  · exact cvtzu32_eq_float a

@[csimp] theorem cvtzu64_eq_native : @cvtzu64 = @Native.F64.cvtzu64 := by
  funext a
  simp only [Native.F64.cvtzu64, IEEEFloat.Fast.toU64_eq]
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

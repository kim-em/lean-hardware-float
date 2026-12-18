/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Rng
import HardwareFloatTest.Fault
import HardwareFloatTest.A64Kat
import HardwareFloatTest.IntConvNarrowX86
import HardwareFloatTest.IntConvNarrowA64

/-!
# The native path against the integer implementation (block `native`)

The default-environment binary32 and binary64
arithmetic and integer conversions of both architectures compile to core's
`Float`/`Float32` operations
(`X86Float.Native`, `AArch64Float.Native`).  This block calls the rewritten
public entry points (`X86Float.F64.add`, …, the C view's `C.Double.add`, …,
and the native entry points themselves) on compiled code and compares their
exact result bits, NaN sign and payload included, with the integer
implementation: the `…With` forms in round to nearest even
(`F64.addWith .nearestEven`, on both architectures), which keep the
integer path.

The operands are every pair (or triple) of edge encodings, operand tuples
built to hit the special cases (exact cancellation, the rounding error of a
product as the fused addend, negated operands), and random encodings, with
exponents spread so that overflow, underflow to subnormals and zero, invalid
operations and NaN operands with payloads all occur.  The block counts how often the native branch (a result
that is not a NaN) and the integer fallback (a NaN result) were taken, and
fails if either was never taken for some operation.  The conversions from
integers have no fallback (their result is never a NaN); their operands are
integer edges at the precision boundaries and random integers of every
length.  The same conversions compiled in modules that import only
`X86Float.API` or `AArch64Float.API` (`HardwareFloatTest.IntConvNarrowX86`,
`IntConvNarrowA64`, which run the API's own hooks rather than the native
ones) are checked against `IEEEFloat.Spec.ofInt`, value and flags, in every
rounding mode their `…With` forms take, on the integer edges.  The A64 conversions to integers (`cvtzs32` …) take the integer path
for a NaN operand; their operands are every power of two from below one to
past `2^64`, its neighbours, and random values of each magnitude, both signs.

Under `--fault native` the results of the native branch are perturbed (the
lowest bit flipped), so the block must then fail.
-/

namespace HardwareFloatTest.NativeTest

open IEEEFloat

/-- One operation under test: its name, arity and width, and on raw encodings
the public entry points (each must agree with `int`) and the integer path. -/
structure Op where
  name : String
  arity : Nat
  bits : Nat
  native : List (String × (List Nat → Nat))
  int : List Nat → Nat
  /-- For a conversion from an unsigned integer: the integer's width.  Its
  result is never a NaN, so there is no fallback to count. -/
  conv : Option Nat := none
  /-- A conversion to an integer: `bits` is the operand's width, and a NaN
  operand (not the result) takes the integer path. -/
  toInt : Bool := false

def get (l : List Nat) (i : Nat) : Nat := l.getD i 0

section x86
open X86Float

def v64 (l : List Nat) (i : Nat) : F64 := ⟨(get l i).toUInt64⟩
def v32 (l : List Nat) (i : Nat) : F32 := ⟨(get l i).toUInt32⟩
def i32 (l : List Nat) (i : Nat) : Int32 := (get l i).toUInt32.toInt32
def i64 (l : List Nat) (i : Nat) : Int64 := (get l i).toUInt64.toInt64
def u32 (l : List Nat) (i : Nat) : UInt32 := (get l i).toUInt32
def u64 (l : List Nat) (i : Nat) : UInt64 := (get l i).toUInt64

def x86Ops : List Op := [
  { name := "x86 f64 add", arity := 2, bits := 64,
    native := [("F64.add", fun l => (F64.add (v64 l 0) (v64 l 1)).bits.toNat),
      ("C.Double.add", fun l => (C.Double.add (v64 l 0) (v64 l 1)).bits.toNat),
      ("Native.F64.add", fun l => (Native.F64.add (v64 l 0) (v64 l 1)).bits.toNat)],
    int := fun l => (F64.addWith .nearestEven (v64 l 0) (v64 l 1)).1.bits.toNat },
  { name := "x86 f64 sub", arity := 2, bits := 64,
    native := [("F64.sub", fun l => (F64.sub (v64 l 0) (v64 l 1)).bits.toNat),
      ("C.Double.sub", fun l => (C.Double.sub (v64 l 0) (v64 l 1)).bits.toNat)],
    int := fun l => (F64.subWith .nearestEven (v64 l 0) (v64 l 1)).1.bits.toNat },
  { name := "x86 f64 mul", arity := 2, bits := 64,
    native := [("F64.mul", fun l => (F64.mul (v64 l 0) (v64 l 1)).bits.toNat),
      ("C.Double.mul", fun l => (C.Double.mul (v64 l 0) (v64 l 1)).bits.toNat)],
    int := fun l => (F64.mulWith .nearestEven (v64 l 0) (v64 l 1)).1.bits.toNat },
  { name := "x86 f64 div", arity := 2, bits := 64,
    native := [("F64.div", fun l => (F64.div (v64 l 0) (v64 l 1)).bits.toNat),
      ("C.Double.div", fun l => (C.Double.div (v64 l 0) (v64 l 1)).bits.toNat)],
    int := fun l => (F64.divWith .nearestEven (v64 l 0) (v64 l 1)).1.bits.toNat },
  { name := "x86 f64 sqrt", arity := 1, bits := 64,
    native := [("F64.sqrt", fun l => (F64.sqrt (v64 l 0)).bits.toNat),
      ("C.Double.sqrt", fun l => (C.Double.sqrt (v64 l 0)).bits.toNat)],
    int := fun l => (F64.sqrtWith .nearestEven (v64 l 0)).1.bits.toNat },
  { name := "x86 f64 fma", arity := 3, bits := 64,
    native := [("F64.fma", fun l => (F64.fma (v64 l 0) (v64 l 1) (v64 l 2)).bits.toNat),
      ("C.Double.fma", fun l => (C.Double.fma (v64 l 0) (v64 l 1) (v64 l 2)).bits.toNat)],
    int := fun l => (F64.fmaWith .nearestEven (v64 l 0) (v64 l 1) (v64 l 2)).1.bits.toNat },
  { name := "x86 f64 fmadd132", arity := 3, bits := 64,
    native := [("F64.fmadd132", fun l => (F64.fmadd132 (v64 l 0) (v64 l 1) (v64 l 2)).bits.toNat)],
    int := fun l => (F64.fmadd132With .nearestEven (v64 l 0) (v64 l 1) (v64 l 2)).1.bits.toNat },
  { name := "x86 f64 fmadd213", arity := 3, bits := 64,
    native := [("F64.fmadd213", fun l => (F64.fmadd213 (v64 l 0) (v64 l 1) (v64 l 2)).bits.toNat)],
    int := fun l => (F64.fmadd213With .nearestEven (v64 l 0) (v64 l 1) (v64 l 2)).1.bits.toNat },
  { name := "x86 f64 fmadd231", arity := 3, bits := 64,
    native := [("F64.fmadd231", fun l => (F64.fmadd231 (v64 l 0) (v64 l 1) (v64 l 2)).bits.toNat)],
    int := fun l => (F64.fmadd231With .nearestEven (v64 l 0) (v64 l 1) (v64 l 2)).1.bits.toNat },
  { name := "x86 f32 add", arity := 2, bits := 32,
    native := [("F32.add", fun l => (F32.add (v32 l 0) (v32 l 1)).bits.toNat),
      ("C.Single.add", fun l => (C.Single.add (v32 l 0) (v32 l 1)).bits.toNat),
      ("Native.F32.add", fun l => (Native.F32.add (v32 l 0) (v32 l 1)).bits.toNat)],
    int := fun l => (F32.addWith .nearestEven (v32 l 0) (v32 l 1)).1.bits.toNat },
  { name := "x86 f32 sub", arity := 2, bits := 32,
    native := [("F32.sub", fun l => (F32.sub (v32 l 0) (v32 l 1)).bits.toNat),
      ("C.Single.sub", fun l => (C.Single.sub (v32 l 0) (v32 l 1)).bits.toNat)],
    int := fun l => (F32.subWith .nearestEven (v32 l 0) (v32 l 1)).1.bits.toNat },
  { name := "x86 f32 mul", arity := 2, bits := 32,
    native := [("F32.mul", fun l => (F32.mul (v32 l 0) (v32 l 1)).bits.toNat),
      ("C.Single.mul", fun l => (C.Single.mul (v32 l 0) (v32 l 1)).bits.toNat)],
    int := fun l => (F32.mulWith .nearestEven (v32 l 0) (v32 l 1)).1.bits.toNat },
  { name := "x86 f32 div", arity := 2, bits := 32,
    native := [("F32.div", fun l => (F32.div (v32 l 0) (v32 l 1)).bits.toNat),
      ("C.Single.div", fun l => (C.Single.div (v32 l 0) (v32 l 1)).bits.toNat)],
    int := fun l => (F32.divWith .nearestEven (v32 l 0) (v32 l 1)).1.bits.toNat },
  { name := "x86 f32 sqrt", arity := 1, bits := 32,
    native := [("F32.sqrt", fun l => (F32.sqrt (v32 l 0)).bits.toNat),
      ("C.Single.sqrt", fun l => (C.Single.sqrt (v32 l 0)).bits.toNat)],
    int := fun l => (F32.sqrtWith .nearestEven (v32 l 0)).1.bits.toNat },
  { name := "x86 f32 fma", arity := 3, bits := 32,
    native := [("F32.fma", fun l => (F32.fma (v32 l 0) (v32 l 1) (v32 l 2)).bits.toNat),
      ("C.Single.fma", fun l => (C.Single.fma (v32 l 0) (v32 l 1) (v32 l 2)).bits.toNat)],
    int := fun l => (F32.fmaWith .nearestEven (v32 l 0) (v32 l 1) (v32 l 2)).1.bits.toNat },
  { name := "x86 f32 fmadd132", arity := 3, bits := 32,
    native := [("F32.fmadd132", fun l => (F32.fmadd132 (v32 l 0) (v32 l 1) (v32 l 2)).bits.toNat)],
    int := fun l => (F32.fmadd132With .nearestEven (v32 l 0) (v32 l 1) (v32 l 2)).1.bits.toNat },
  { name := "x86 f32 fmadd213", arity := 3, bits := 32,
    native := [("F32.fmadd213", fun l => (F32.fmadd213 (v32 l 0) (v32 l 1) (v32 l 2)).bits.toNat)],
    int := fun l => (F32.fmadd213With .nearestEven (v32 l 0) (v32 l 1) (v32 l 2)).1.bits.toNat },
  { name := "x86 f32 fmadd231", arity := 3, bits := 32,
    native := [("F32.fmadd231", fun l => (F32.fmadd231 (v32 l 0) (v32 l 1) (v32 l 2)).bits.toNat)],
    int := fun l => (F32.fmadd231With .nearestEven (v32 l 0) (v32 l 1) (v32 l 2)).1.bits.toNat },
  { name := "x86 f64 ofUInt32", arity := 1, bits := 64, conv := some 32,
    native := [("F64.ofUInt32", fun l => (F64.ofUInt32 (u32 l 0)).bits.toNat),
      ("C.Double.ofUInt32", fun l => (C.Double.ofUInt32 (u32 l 0)).bits.toNat),
      ("Native.F64.ofUInt32", fun l => (Native.F64.ofUInt32 (u32 l 0)).bits.toNat)],
    int := fun l => (F64.ofUInt32With (u32 l 0)).1.bits.toNat },
  { name := "x86 f64 ofUInt64", arity := 1, bits := 64, conv := some 64,
    native := [("F64.ofUInt64", fun l => (F64.ofUInt64 (u64 l 0)).bits.toNat),
      ("C.Double.ofUInt64", fun l => (C.Double.ofUInt64 (u64 l 0)).bits.toNat),
      ("Native.F64.ofUInt64", fun l => (Native.F64.ofUInt64 (u64 l 0)).bits.toNat)],
    int := fun l => (F64.ofUInt64With .nearestEven (u64 l 0)).1.bits.toNat },
  { name := "x86 f32 ofUInt32", arity := 1, bits := 32, conv := some 32,
    native := [("F32.ofUInt32", fun l => (F32.ofUInt32 (u32 l 0)).bits.toNat),
      ("C.Single.ofUInt32", fun l => (C.Single.ofUInt32 (u32 l 0)).bits.toNat),
      ("Native.F32.ofUInt32", fun l => (Native.F32.ofUInt32 (u32 l 0)).bits.toNat)],
    int := fun l => (F32.ofUInt32With .nearestEven (u32 l 0)).1.bits.toNat },
  { name := "x86 f32 ofUInt64", arity := 1, bits := 32, conv := some 64,
    native := [("F32.ofUInt64", fun l => (F32.ofUInt64 (u64 l 0)).bits.toNat),
      ("C.Single.ofUInt64", fun l => (C.Single.ofUInt64 (u64 l 0)).bits.toNat),
      ("Native.F32.ofUInt64", fun l => (Native.F32.ofUInt64 (u64 l 0)).bits.toNat)],
    int := fun l => (F32.ofUInt64With .nearestEven (u64 l 0)).1.bits.toNat },
  { name := "x86 f64 ofInt32", arity := 1, bits := 64, conv := some 32,
    native := [("F64.ofInt32", fun l => (F64.ofInt32 (i32 l 0)).bits.toNat),
      ("C.Double.ofInt32", fun l => (C.Double.ofInt32 (i32 l 0)).bits.toNat),
      ("Native.F64.ofInt32", fun l => (Native.F64.ofInt32 (i32 l 0)).bits.toNat)],
    int := fun l => (F64.ofInt32With (i32 l 0)).1.bits.toNat },
  { name := "x86 f64 ofInt64", arity := 1, bits := 64, conv := some 64,
    native := [("F64.ofInt64", fun l => (F64.ofInt64 (i64 l 0)).bits.toNat),
      ("C.Double.ofInt64", fun l => (C.Double.ofInt64 (i64 l 0)).bits.toNat),
      ("Native.F64.ofInt64", fun l => (Native.F64.ofInt64 (i64 l 0)).bits.toNat)],
    int := fun l => (F64.ofInt64With .nearestEven (i64 l 0)).1.bits.toNat },
  { name := "x86 f32 ofInt32", arity := 1, bits := 32, conv := some 32,
    native := [("F32.ofInt32", fun l => (F32.ofInt32 (i32 l 0)).bits.toNat),
      ("C.Single.ofInt32", fun l => (C.Single.ofInt32 (i32 l 0)).bits.toNat),
      ("Native.F32.ofInt32", fun l => (Native.F32.ofInt32 (i32 l 0)).bits.toNat)],
    int := fun l => (F32.ofInt32With .nearestEven (i32 l 0)).1.bits.toNat },
  { name := "x86 f32 ofInt64", arity := 1, bits := 32, conv := some 64,
    native := [("F32.ofInt64", fun l => (F32.ofInt64 (i64 l 0)).bits.toNat),
      ("C.Single.ofInt64", fun l => (C.Single.ofInt64 (i64 l 0)).bits.toNat),
      ("Native.F32.ofInt64", fun l => (Native.F32.ofInt64 (i64 l 0)).bits.toNat)],
    int := fun l => (F32.ofInt64With .nearestEven (i64 l 0)).1.bits.toNat }]

end x86

section a64
open AArch64Float

def a64Ops : List Op := [
  { name := "a64 f64 add", arity := 2, bits := 64,
    native := [("F64.add", fun l => (F64.add (v64 l 0) (v64 l 1)).toBits.toNat),
      ("C.Double.add", fun l => (C.Double.add (v64 l 0) (v64 l 1)).toBits.toNat),
      ("Native.F64.add", fun l => (Native.F64.add (v64 l 0) (v64 l 1)).toBits.toNat)],
    int := fun l => (F64.addWith .nearestEven (v64 l 0) (v64 l 1)).1.toBits.toNat },
  { name := "a64 f64 sub", arity := 2, bits := 64,
    native := [("F64.sub", fun l => (F64.sub (v64 l 0) (v64 l 1)).toBits.toNat),
      ("C.Double.sub", fun l => (C.Double.sub (v64 l 0) (v64 l 1)).toBits.toNat)],
    int := fun l => (F64.subWith .nearestEven (v64 l 0) (v64 l 1)).1.toBits.toNat },
  { name := "a64 f64 mul", arity := 2, bits := 64,
    native := [("F64.mul", fun l => (F64.mul (v64 l 0) (v64 l 1)).toBits.toNat),
      ("C.Double.mul", fun l => (C.Double.mul (v64 l 0) (v64 l 1)).toBits.toNat)],
    int := fun l => (F64.mulWith .nearestEven (v64 l 0) (v64 l 1)).1.toBits.toNat },
  { name := "a64 f64 div", arity := 2, bits := 64,
    native := [("F64.div", fun l => (F64.div (v64 l 0) (v64 l 1)).toBits.toNat),
      ("C.Double.div", fun l => (C.Double.div (v64 l 0) (v64 l 1)).toBits.toNat)],
    int := fun l => (F64.divWith .nearestEven (v64 l 0) (v64 l 1)).1.toBits.toNat },
  { name := "a64 f64 sqrt", arity := 1, bits := 64,
    native := [("F64.sqrt", fun l => (F64.sqrt (v64 l 0)).toBits.toNat),
      ("C.Double.sqrt", fun l => (C.Double.sqrt (v64 l 0)).toBits.toNat)],
    int := fun l => (F64.sqrtWith .nearestEven (v64 l 0)).1.toBits.toNat },
  { name := "a64 f64 madd", arity := 3, bits := 64,
    native := [("F64.madd", fun l => (F64.madd (v64 l 0) (v64 l 1) (v64 l 2)).toBits.toNat),
      ("C.Double.fma", fun l => (C.Double.fma (v64 l 0) (v64 l 1) (v64 l 2)).toBits.toNat)],
    int := fun l => (F64.maddWith .nearestEven (v64 l 0) (v64 l 1) (v64 l 2)).1.toBits.toNat },
  { name := "a64 f32 add", arity := 2, bits := 32,
    native := [("F32.add", fun l => (F32.add (v32 l 0) (v32 l 1)).toBits.toNat),
      ("C.Single.add", fun l => (C.Single.add (v32 l 0) (v32 l 1)).toBits.toNat),
      ("Native.F32.add", fun l => (Native.F32.add (v32 l 0) (v32 l 1)).toBits.toNat)],
    int := fun l => (F32.addWith .nearestEven (v32 l 0) (v32 l 1)).1.toBits.toNat },
  { name := "a64 f32 sub", arity := 2, bits := 32,
    native := [("F32.sub", fun l => (F32.sub (v32 l 0) (v32 l 1)).toBits.toNat),
      ("C.Single.sub", fun l => (C.Single.sub (v32 l 0) (v32 l 1)).toBits.toNat)],
    int := fun l => (F32.subWith .nearestEven (v32 l 0) (v32 l 1)).1.toBits.toNat },
  { name := "a64 f32 mul", arity := 2, bits := 32,
    native := [("F32.mul", fun l => (F32.mul (v32 l 0) (v32 l 1)).toBits.toNat),
      ("C.Single.mul", fun l => (C.Single.mul (v32 l 0) (v32 l 1)).toBits.toNat)],
    int := fun l => (F32.mulWith .nearestEven (v32 l 0) (v32 l 1)).1.toBits.toNat },
  { name := "a64 f32 div", arity := 2, bits := 32,
    native := [("F32.div", fun l => (F32.div (v32 l 0) (v32 l 1)).toBits.toNat),
      ("C.Single.div", fun l => (C.Single.div (v32 l 0) (v32 l 1)).toBits.toNat)],
    int := fun l => (F32.divWith .nearestEven (v32 l 0) (v32 l 1)).1.toBits.toNat },
  { name := "a64 f32 sqrt", arity := 1, bits := 32,
    native := [("F32.sqrt", fun l => (F32.sqrt (v32 l 0)).toBits.toNat),
      ("C.Single.sqrt", fun l => (C.Single.sqrt (v32 l 0)).toBits.toNat)],
    int := fun l => (F32.sqrtWith .nearestEven (v32 l 0)).1.toBits.toNat },
  { name := "a64 f32 madd", arity := 3, bits := 32,
    native := [("F32.madd", fun l => (F32.madd (v32 l 0) (v32 l 1) (v32 l 2)).toBits.toNat),
      ("C.Single.fma", fun l => (C.Single.fma (v32 l 0) (v32 l 1) (v32 l 2)).toBits.toNat)],
    int := fun l => (F32.maddWith .nearestEven (v32 l 0) (v32 l 1) (v32 l 2)).1.toBits.toNat },
  { name := "a64 f64 ofUInt32", arity := 1, bits := 64, conv := some 32,
    native := [("F64.ofUInt32", fun l => (F64.ofUInt32 (u32 l 0)).toBits.toNat),
      ("C.Double.ofUInt32", fun l => (C.Double.ofUInt32 (u32 l 0)).toBits.toNat),
      ("Native.F64.ofUInt32", fun l => (Native.F64.ofUInt32 (u32 l 0)).toBits.toNat)],
    int := fun l => (F64.ofUInt32With (u32 l 0)).1.toBits.toNat },
  { name := "a64 f64 ofUInt64", arity := 1, bits := 64, conv := some 64,
    native := [("F64.ofUInt64", fun l => (F64.ofUInt64 (u64 l 0)).toBits.toNat),
      ("C.Double.ofUInt64", fun l => (C.Double.ofUInt64 (u64 l 0)).toBits.toNat),
      ("Native.F64.ofUInt64", fun l => (Native.F64.ofUInt64 (u64 l 0)).toBits.toNat)],
    int := fun l => (F64.ofUInt64With .nearestEven (u64 l 0)).1.toBits.toNat },
  { name := "a64 f32 ofUInt32", arity := 1, bits := 32, conv := some 32,
    native := [("F32.ofUInt32", fun l => (F32.ofUInt32 (u32 l 0)).toBits.toNat),
      ("C.Single.ofUInt32", fun l => (C.Single.ofUInt32 (u32 l 0)).toBits.toNat),
      ("Native.F32.ofUInt32", fun l => (Native.F32.ofUInt32 (u32 l 0)).toBits.toNat)],
    int := fun l => (F32.ofUInt32With .nearestEven (u32 l 0)).1.toBits.toNat },
  { name := "a64 f32 ofUInt64", arity := 1, bits := 32, conv := some 64,
    native := [("F32.ofUInt64", fun l => (F32.ofUInt64 (u64 l 0)).toBits.toNat),
      ("C.Single.ofUInt64", fun l => (C.Single.ofUInt64 (u64 l 0)).toBits.toNat),
      ("Native.F32.ofUInt64", fun l => (Native.F32.ofUInt64 (u64 l 0)).toBits.toNat)],
    int := fun l => (F32.ofUInt64With .nearestEven (u64 l 0)).1.toBits.toNat },
  { name := "a64 f64 ofInt32", arity := 1, bits := 64, conv := some 32,
    native := [("F64.ofInt32", fun l => (F64.ofInt32 (i32 l 0)).toBits.toNat),
      ("C.Double.ofInt32", fun l => (C.Double.ofInt32 (i32 l 0)).toBits.toNat),
      ("Native.F64.ofInt32", fun l => (Native.F64.ofInt32 (i32 l 0)).toBits.toNat)],
    int := fun l => (F64.ofInt32With (i32 l 0)).1.toBits.toNat },
  { name := "a64 f64 ofInt64", arity := 1, bits := 64, conv := some 64,
    native := [("F64.ofInt64", fun l => (F64.ofInt64 (i64 l 0)).toBits.toNat),
      ("C.Double.ofInt64", fun l => (C.Double.ofInt64 (i64 l 0)).toBits.toNat),
      ("Native.F64.ofInt64", fun l => (Native.F64.ofInt64 (i64 l 0)).toBits.toNat)],
    int := fun l => (F64.ofInt64With .nearestEven (i64 l 0)).1.toBits.toNat },
  { name := "a64 f32 ofInt32", arity := 1, bits := 32, conv := some 32,
    native := [("F32.ofInt32", fun l => (F32.ofInt32 (i32 l 0)).toBits.toNat),
      ("C.Single.ofInt32", fun l => (C.Single.ofInt32 (i32 l 0)).toBits.toNat),
      ("Native.F32.ofInt32", fun l => (Native.F32.ofInt32 (i32 l 0)).toBits.toNat)],
    int := fun l => (F32.ofInt32With .nearestEven (i32 l 0)).1.toBits.toNat },
  { name := "a64 f32 ofInt64", arity := 1, bits := 32, conv := some 64,
    native := [("F32.ofInt64", fun l => (F32.ofInt64 (i64 l 0)).toBits.toNat),
      ("C.Single.ofInt64", fun l => (C.Single.ofInt64 (i64 l 0)).toBits.toNat),
      ("Native.F32.ofInt64", fun l => (Native.F32.ofInt64 (i64 l 0)).toBits.toNat)],
    int := fun l => (F32.ofInt64With .nearestEven (i64 l 0)).1.toBits.toNat },
  { name := "a64 f64 cvtzs32", arity := 1, bits := 64, toInt := true,
    native := [("F64.cvtzs32", fun l => (F64.cvtzs32 (v64 l 0)).toBitVec.toNat),
      ("Native.F64.cvtzs32", fun l => (Native.F64.cvtzs32 (v64 l 0)).toBitVec.toNat)],
    int := fun l => (F64.cvtzs32With (v64 l 0)).1.toBitVec.toNat },
  { name := "a64 f64 cvtzs64", arity := 1, bits := 64, toInt := true,
    native := [("F64.cvtzs64", fun l => (F64.cvtzs64 (v64 l 0)).toBitVec.toNat),
      ("Native.F64.cvtzs64", fun l => (Native.F64.cvtzs64 (v64 l 0)).toBitVec.toNat)],
    int := fun l => (F64.cvtzs64With (v64 l 0)).1.toBitVec.toNat },
  { name := "a64 f64 cvtzu32", arity := 1, bits := 64, toInt := true,
    native := [("F64.cvtzu32", fun l => (F64.cvtzu32 (v64 l 0)).toBitVec.toNat),
      ("Native.F64.cvtzu32", fun l => (Native.F64.cvtzu32 (v64 l 0)).toBitVec.toNat)],
    int := fun l => (F64.cvtzu32With (v64 l 0)).1.toBitVec.toNat },
  { name := "a64 f64 cvtzu64", arity := 1, bits := 64, toInt := true,
    native := [("F64.cvtzu64", fun l => (F64.cvtzu64 (v64 l 0)).toBitVec.toNat),
      ("Native.F64.cvtzu64", fun l => (Native.F64.cvtzu64 (v64 l 0)).toBitVec.toNat)],
    int := fun l => (F64.cvtzu64With (v64 l 0)).1.toBitVec.toNat },
  { name := "a64 f32 cvtzs32", arity := 1, bits := 32, toInt := true,
    native := [("F32.cvtzs32", fun l => (F32.cvtzs32 (v32 l 0)).toBitVec.toNat),
      ("Native.F32.cvtzs32", fun l => (Native.F32.cvtzs32 (v32 l 0)).toBitVec.toNat)],
    int := fun l => (F32.cvtzs32With (v32 l 0)).1.toBitVec.toNat },
  { name := "a64 f32 cvtzs64", arity := 1, bits := 32, toInt := true,
    native := [("F32.cvtzs64", fun l => (F32.cvtzs64 (v32 l 0)).toBitVec.toNat),
      ("Native.F32.cvtzs64", fun l => (Native.F32.cvtzs64 (v32 l 0)).toBitVec.toNat)],
    int := fun l => (F32.cvtzs64With (v32 l 0)).1.toBitVec.toNat },
  { name := "a64 f32 cvtzu32", arity := 1, bits := 32, toInt := true,
    native := [("F32.cvtzu32", fun l => (F32.cvtzu32 (v32 l 0)).toBitVec.toNat),
      ("Native.F32.cvtzu32", fun l => (Native.F32.cvtzu32 (v32 l 0)).toBitVec.toNat)],
    int := fun l => (F32.cvtzu32With (v32 l 0)).1.toBitVec.toNat },
  { name := "a64 f32 cvtzu64", arity := 1, bits := 32, toInt := true,
    native := [("F32.cvtzu64", fun l => (F32.cvtzu64 (v32 l 0)).toBitVec.toNat),
      ("Native.F32.cvtzu64", fun l => (Native.F32.cvtzu64 (v32 l 0)).toBitVec.toNat)],
    int := fun l => (F32.cvtzu64With (v32 l 0)).1.toBitVec.toNat }]

end a64

/-- Edge encodings (positive; each also with the sign bit set): zero, the
subnormal extremes, the smallest normal, one and its neighbour, two, a half,
the largest finite, infinity, quiet and signalling NaNs with payloads, and
two values whose product or quotient is near the rounding boundaries. -/
def edges (bits : Nat) : List Nat :=
  let pos : List Nat := if bits == 64 then
      [0, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x3FF0000000000000, 0x3FF0000000000001,
       0x4000000000000000, 0x3FE0000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
       0x7FF8000000000000, 0x7FF0000000000001, 0x7FFC000000000123, 0x7FF4000000000456,
       0x3CA0000000000000, 0x0000000000000003, 0x5FE0000000000000, 0x2000000000000000]
    else
      [0, 1, 0x007FFFFF, 0x00800000, 0x3F800000, 0x3F800001, 0x40000000, 0x3F000000,
       0x7F7FFFFF, 0x7F800000, 0x7FC00000, 0x7F800001, 0x7FE00123, 0x7FA00456, 0x33800000, 3,
       0x5F000000, 0x20000000]
  pos ++ pos.map (· + 2 ^ (bits - 1))

/-- A random encoding: raw bits, or a value with an exponent near the middle
of the range, near the bottom (subnormal and tiny results), or near the top
(overflow). -/
def randEnc (bits : Nat) (g : Rng) : Nat × Rng := Id.run do
  let (x, g) := g.next
  let (k, g) := g.below 5
  let raw := x.toNat % 2 ^ bits
  let eb := if bits == 64 then 11 else 8
  let fb := bits - 1 - eb
  let top := 2 ^ eb - 1
  let mid := 2 ^ (eb - 1) - 1
  let e := match k with
    | 1 => mid - 4 + raw / 2 ^ fb % 8
    | 2 => raw / 2 ^ fb % 4
    | 3 => top - 1 - raw / 2 ^ fb % 4
    | _ => raw / 2 ^ fb % 2 ^ eb
  let v := if k == 0 then raw else
    (raw / 2 ^ (bits - 1)) * 2 ^ (bits - 1) + e * 2 ^ fb + raw % 2 ^ fb
  return (v, g)

/-- Integer edges for the conversions from a `bits`-bit unsigned integer:
small values, the powers of two and their neighbours at the precision
boundaries (`2^24`, `2^53`) and at the top, and ties between neighbouring
binary32 and binary64 values. -/
def intEdges (bits : Nat) : List Nat :=
  let ks := [0, 1, 2, 3, 23, 24, 25, 31, 32, 52, 53, 54, 62, 63].filter (· < bits)
  let near := ks.flatMap fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1]
  let ties := [0x1000001, 0x1000003, 0x20000000000001, 0x20000000000003, 0xFFFFFF80,
    0xFFFFFFFFFFFFFC00, 0xFFFFFFFFFFFFFBFF, 0xFFFFFF7FFFFFFFFF, 0xFFFFFF8000000000]
  (near ++ ties ++ [2 ^ bits - 1]).filter (· < 2 ^ bits)

/-- Operand tuples: every edge tuple (triples with a third edge from a short
list), special constructions, and `nRand` random tuples. -/
def operands (bits arity nRand : Nat) (seed : UInt64) (conv : Option Nat := none)
    (toInt : Bool := false) : Array (List Nat) := Id.run do
  if toInt then
    -- the edges, and values of every magnitude from below one to past `2^64`,
    -- both signs: each power of two, its neighbours, and random fractions
    let eb := if bits == 64 then 11 else 8
    let fb := bits - 1 - eb
    let bias := 2 ^ (eb - 1) - 1
    let mut out : Array (List Nat) := (edges bits).toArray.map ([·])
    let mut g := Rng.ofSeed seed
    for e in [bias - 3:bias + 67] do
      for sg in [0, 2 ^ (bits - 1)] do
        let p := sg + e * 2 ^ fb
        out := ((out.push [p]).push [p + 1]).push [p - 1]
        for _ in [0:nRand / 140 + 1] do
          let (x, g') := g.next
          g := g'
          out := out.push [p + x.toNat % 2 ^ fb]
    return out
  if let some w := conv then
    let mut out : Array (List Nat) := (intEdges w ++ edges w).toArray.map ([·])
    let mut g := Rng.ofSeed seed
    for _ in [0:nRand] do
      let (v, g') := randEnc w g
      let (k, g'') := g'.below (w + 1)
      g := g''
      -- raw bits, and the same value shortened to `k` bits
      out := (out.push [v]).push [v % 2 ^ k]
    return out
  let E := edges bits
  let mut out : Array (List Nat) := #[]
  match arity with
  | 1 => for a in E do out := out.push [a]
  | 2 => for a in E do for b in E do out := out.push [a, b]
  | _ => for a in E do for b in E do for c in E.take 10 do out := out.push [a, b, c]
  let mut g := Rng.ofSeed seed
  let sgn := 2 ^ (bits - 1)
  for _ in [0:nRand] do
    let mut l : List Nat := []
    for _ in [0:arity] do
      let (v, g') := randEnc bits g
      g := g'
      l := l ++ [v]
    out := out.push l
    -- exact cancellation (`a + -a`, `a - a`; `a * b - round(a * b)` for the fused
    -- forms, whose result is the rounding error of the product); for one operand,
    -- the negation
    match l with
    | a :: b :: _ =>
      let p := if bits == 64 then (Float.ofBits a.toUInt64 * Float.ofBits b.toUInt64).toBits.toNat
        else (Float32.ofBits a.toUInt32 * Float32.ofBits b.toUInt32).toBits.toNat
      out := out.push (if arity == 3 then [a, b, p ^^^ sgn] else [a, a ^^^ sgn])
      if arity == 2 then out := out.push [a, a]
    | [a] => out := out.push [a ^^^ sgn]
    | _ => pure ()
  return out

def isNaNBits (bits r : Nat) : Bool :=
  let fb := if bits == 64 then 52 else 23
  let eb := if bits == 64 then 11 else 8
  r / 2 ^ fb % 2 ^ eb == 2 ^ eb - 1 && r % 2 ^ fb != 0

def hex (x : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 x)

/-- The integer conversions compiled under the narrow `X86Float.API` and
`AArch64Float.API` imports against `IEEEFloat.Spec.ofInt` at the
architecture's policy, on the integer edges of each width: the `…With`
forms in every rounding mode they take (round to nearest even alone for
the exact `F64.ofInt32With`/`ofUInt32With`), the plain forms in round to
nearest even.  Returns (checks, failures). -/
def checkNarrowIntConv : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let modes : List RoundingMode := [.nearestEven, .nearestAway, .towardZero, .up, .down, .odd]
  let ck (name : String) (got want : Nat × Flags) (checked bad : Nat) : IO (Nat × Nat) := do
    if got != want then
      if bad < 5 then IO.println s!"  FAIL narrow-import {name}: {hex got.1} {repr got.2}, spec {hex want.1} {repr want.2}"
      return (checked + 1, bad + 1)
    return (checked + 1, bad)
  for (arch, P) in [("x86", X86Float.x86Policy), ("a64", AArch64Float.aarch64Policy .default)] do
    let x86 := arch == "x86"
    let sp (f : Format) (rm : RoundingMode) (n : Int) : Nat × Flags :=
      let r := IEEEFloat.Spec.ofInt P f rm n
      (r.1.toNat, r.2)
    let d (x : F64 × Flags) : Nat × Flags := (x.1.toBits.toNat, x.2)
    let s1 (x : F32 × Flags) : Nat × Flags := (x.1.toBits.toNat, x.2)
    for v in intEdges 32 do
      let i : Int32 := v.toUInt32.toInt32
      let u : UInt32 := v.toUInt32
      let rn := RoundingMode.nearestEven
      let (c, b) ← ck s!"{arch} F64.ofInt32With {i}" (d (if x86 then IntConvNarrowX86.f64OfInt32With i
        else IntConvNarrowA64.f64OfInt32With i)) (sp .binary64 rn i.toInt) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F64.ofUInt32With {u}" (d (if x86 then IntConvNarrowX86.f64OfUInt32With u
        else IntConvNarrowA64.f64OfUInt32With u)) (sp .binary64 rn u.toNat) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F64.ofInt32 {i}" ((if x86 then IntConvNarrowX86.f64OfInt32 i
        else IntConvNarrowA64.f64OfInt32 i).toBits.toNat, {}) ((sp .binary64 rn i.toInt).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F64.ofUInt32 {u}" ((if x86 then IntConvNarrowX86.f64OfUInt32 u
        else IntConvNarrowA64.f64OfUInt32 u).toBits.toNat, {}) ((sp .binary64 rn u.toNat).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F32.ofInt32 {i}" ((if x86 then IntConvNarrowX86.f32OfInt32 i
        else IntConvNarrowA64.f32OfInt32 i).toBits.toNat, {}) ((sp .binary32 rn i.toInt).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F32.ofUInt32 {u}" ((if x86 then IntConvNarrowX86.f32OfUInt32 u
        else IntConvNarrowA64.f32OfUInt32 u).toBits.toNat, {}) ((sp .binary32 rn u.toNat).1, {}) checked bad
      checked := c; bad := b
      for rm in modes do
        let (c, b) ← ck s!"{arch} F32.ofInt32With {repr rm} {i}" (s1 (if x86 then IntConvNarrowX86.f32OfInt32With rm i
          else IntConvNarrowA64.f32OfInt32With rm i)) (sp .binary32 rm i.toInt) checked bad
        checked := c; bad := b
        let (c, b) ← ck s!"{arch} F32.ofUInt32With {repr rm} {u}" (s1 (if x86 then IntConvNarrowX86.f32OfUInt32With rm u
          else IntConvNarrowA64.f32OfUInt32With rm u)) (sp .binary32 rm u.toNat) checked bad
        checked := c; bad := b
    for v in intEdges 64 do
      let i : Int64 := v.toUInt64.toInt64
      let u : UInt64 := v.toUInt64
      let rn := RoundingMode.nearestEven
      let (c, b) ← ck s!"{arch} F64.ofInt64 {i}" ((if x86 then IntConvNarrowX86.f64OfInt64 i
        else IntConvNarrowA64.f64OfInt64 i).toBits.toNat, {}) ((sp .binary64 rn i.toInt).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F64.ofUInt64 {u}" ((if x86 then IntConvNarrowX86.f64OfUInt64 u
        else IntConvNarrowA64.f64OfUInt64 u).toBits.toNat, {}) ((sp .binary64 rn u.toNat).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F32.ofInt64 {i}" ((if x86 then IntConvNarrowX86.f32OfInt64 i
        else IntConvNarrowA64.f32OfInt64 i).toBits.toNat, {}) ((sp .binary32 rn i.toInt).1, {}) checked bad
      checked := c; bad := b
      let (c, b) ← ck s!"{arch} F32.ofUInt64 {u}" ((if x86 then IntConvNarrowX86.f32OfUInt64 u
        else IntConvNarrowA64.f32OfUInt64 u).toBits.toNat, {}) ((sp .binary32 rn u.toNat).1, {}) checked bad
      checked := c; bad := b
      for rm in modes do
        let (c, b) ← ck s!"{arch} F64.ofInt64With {repr rm} {i}" (d (if x86 then IntConvNarrowX86.f64OfInt64With rm i
          else IntConvNarrowA64.f64OfInt64With rm i)) (sp .binary64 rm i.toInt) checked bad
        checked := c; bad := b
        let (c, b) ← ck s!"{arch} F64.ofUInt64With {repr rm} {u}" (d (if x86 then IntConvNarrowX86.f64OfUInt64With rm u
          else IntConvNarrowA64.f64OfUInt64With rm u)) (sp .binary64 rm u.toNat) checked bad
        checked := c; bad := b
        let (c, b) ← ck s!"{arch} F32.ofInt64With {repr rm} {i}" (s1 (if x86 then IntConvNarrowX86.f32OfInt64With rm i
          else IntConvNarrowA64.f32OfInt64With rm i)) (sp .binary32 rm i.toInt) checked bad
        checked := c; bad := b
        let (c, b) ← ck s!"{arch} F32.ofUInt64With {repr rm} {u}" (s1 (if x86 then IntConvNarrowX86.f32OfUInt64With rm u
          else IntConvNarrowA64.f32OfUInt64With rm u)) (sp .binary32 rm u.toNat) checked bad
        checked := c; bad := b
  IO.println s!"  integer conversions under the narrow API imports: {checked} checked, {bad} failures"
  return (checked, bad)

/-- Run the block: `(checked, failures)`. -/
def check (fault : FaultKind) (nRand : Nat := 20000) : IO (Nat × Nat) := do
  IO.println "native path against the integer implementation (x86 and A64, binary32 and binary64)"
  let mut checked := 0
  let mut failures := 0
  for op in x86Ops ++ a64Ops do
    let mut bad := 0
    let mut nNative := 0
    let mut nFallback := 0
    for l in operands op.bits op.arity nRand (Rng.deriveSeed 18 op.name) op.conv op.toInt do
      let want := op.int l
      -- the integer path: a NaN result (arithmetic), or a NaN operand (conversion to integer)
      let fallback := if op.toInt then isNaNBits op.bits (get l 0) else isNaNBits op.bits want
      if fallback then nFallback := nFallback + 1 else nNative := nNative + 1
      for (fn, f) in op.native do
        let got₀ := f l
        -- `native`: flip the lowest bit of a native-branch result
        let got := if fault == .native && !fallback then got₀ ^^^ 1 else got₀
        checked := checked + 1
        if got != want then
          bad := bad + 1
          if bad ≤ 5 then
            IO.println s!"  FAIL {op.name} {fn} {l.map hex}: native {hex got}, integer {hex want}"
    if nNative == 0 || (nFallback == 0 && op.conv.isNone) then
      IO.println s!"  FAIL {op.name}: native branch taken {nNative} times, integer fallback {nFallback} times"
      bad := bad + 1
    IO.println s!"  {op.name}: {nNative} native, {nFallback} {if op.toInt then "NaN operands" else "NaN results"}, {bad} failures"
    failures := failures + bad
  -- the `native` fault reaches the A64 conversions to integers in the hardware
  -- comparison (`A64.applyFault`, used by `a64hwdiff`): it changes the integer
  -- result for an operand that is not a NaN and leaves it for a NaN operand
  let mut faultBad := 0
  for (src, one, nan) in [("d", 0x3FF0000000000000, 0x7FF8000000000000), ("s", 0x3F800000, 0x7FC00000)] do
    for mn in ["fcvtzs", "fcvtzu"] do
      for dst in ["w", "x"] do
        let op := s!"{mn}_{src}2{dst}"
        for (a, isNaN) in [(one, false), (nan, true)] do
          checked := checked + 1
          let changed := match A64.applyFault .native op 0 (.ok 1 0) (some a) with
            | .ok x _ => x != 1
            | _ => true
          if changed == isNaN then
            faultBad := faultBad + 1
            IO.println s!"  FAIL fault native on {op} {hex a}: result changed {changed}"
  IO.println s!"  fault native on the A64 conversions to integers: {faultBad} failures"
  failures := failures + faultBad
  let (cn, fn) ← checkNarrowIntConv
  checked := checked + cn
  failures := failures + fn
  return (checked, failures)

end HardwareFloatTest.NativeTest

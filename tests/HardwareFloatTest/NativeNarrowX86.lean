/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Fast

open IEEEFloat

/-!
# Compiled x86 calls under the narrow import `X86Float.C.Fast`

A downstream `module` that imports the integer hooks without `X86Float` (so
without the native path).  `HardwareFloatTest.NativeCheck` requires each
definition here to call the fast integer implementation, never the API
function itself, which would run the rational specification.  Test code only.
-/

public section

namespace HardwareFloatTest.NativeNarrowX86

open X86Float

def f64add (a b : F64) : F64 := F64.add a b
def f64fma (a b c : F64) : F64 := F64.fma a b c
def f32div (a b : F32) : F32 := F32.div a b
def f32fmadd231 (a b c : F32) : F32 := F32.fmadd231 a b c
def f64ofUInt64 (n : UInt64) : F64 := F64.ofUInt64 n
def f32ofInt32 (n : Int32) : F32 := F32.ofInt32 n
def cDadd (a b : F64) : F64 := C.Double.add a b
def cSsqrt (a : F32) : F32 := C.Single.sqrt a
def cDofUInt32 (n : UInt32) : F64 := C.Double.ofUInt32 n
def cSofInt64 (n : Int64) : F32 := C.Single.ofInt64 n
def cSofUInt128 (n : BitVec 128) : F32 := C.Single.ofUInt128 n
def cDofInt128 (n : BitVec 128) : F64 := C.Double.ofInt128 n

end HardwareFloatTest.NativeNarrowX86

end

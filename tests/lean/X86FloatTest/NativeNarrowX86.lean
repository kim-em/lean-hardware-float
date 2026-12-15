/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Fast.C

open IEEEFloat

/-!
# Compiled x86 calls under the narrow import `X86Float.Fast.C`

A downstream `module` that imports the integer hooks without `X86Float` (so
without the native path).  `X86FloatTest.NativeCheck` requires each
definition here to call the fast integer implementation, never the API
function itself, which would run the rational specification.  Test code only.
-/

public section

namespace X86FloatTest.NativeNarrowX86

open X86Float

def f64add (a b : BitVec 64) : BitVec 64 := F64.add a b
def f64fma (a b c : BitVec 64) : BitVec 64 := F64.fma a b c
def f32div (a b : BitVec 32) : BitVec 32 := F32.div a b
def f32fmadd231 (a b c : BitVec 32) : BitVec 32 := F32.fmadd231 a b c
def f64ofUInt64 (n : BitVec 64) : BitVec 64 := F64.ofUInt64 n
def f32ofInt32 (n : BitVec 32) : BitVec 32 := F32.ofInt32 n
def cDadd (a b : BitVec 64) : BitVec 64 := C.Double.add a b
def cSsqrt (a : BitVec 32) : BitVec 32 := C.Single.sqrt a
def cDofUInt32 (n : BitVec 32) : BitVec 64 := C.Double.ofUInt32 n
def cSofInt64 (n : BitVec 64) : BitVec 32 := C.Single.ofInt64 n
def cSofUInt128 (n : BitVec 128) : BitVec 32 := C.Single.ofUInt128 n
def cDofInt128 (n : BitVec 128) : BitVec 64 := C.Double.ofInt128 n

end X86FloatTest.NativeNarrowX86

end

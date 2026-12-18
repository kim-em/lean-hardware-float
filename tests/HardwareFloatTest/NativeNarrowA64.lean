/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Fast.Csimp

open IEEEFloat

/-!
# Compiled AArch64 calls under the narrow import `AArch64Float.Fast.Csimp`

A downstream `module` that imports the integer hooks without `AArch64Float`
(so without the native path).  `HardwareFloatTest.NativeCheck` requires each
definition here to call the fast integer implementation, never the API
function itself, which would run the rational specification.  Test code only.
-/

public section

namespace HardwareFloatTest.NativeNarrowA64

open AArch64Float

def f64add (a b : F64) : F64 := F64.add a b
def f64madd (n m a : F64) : F64 := F64.madd n m a
def f32sqrt (a : F32) : F32 := F32.sqrt a
def f32sub (a b : F32) : F32 := F32.sub a b
def f64ofUInt32 (n : UInt32) : F64 := F64.ofUInt32 n
def f32ofInt64 (n : Int64) : F32 := F32.ofInt64 n
def f64cvtzs32 (a : F64) : Int32 := F64.cvtzs32 a
def f32cvtzu64 (a : F32) : UInt64 := F32.cvtzu64 a

end HardwareFloatTest.NativeNarrowA64

end

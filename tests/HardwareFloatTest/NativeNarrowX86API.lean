/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API
public import X86Float.APIEnv

open IEEEFloat

/-!
# Compiled x86 calls under the narrow imports `X86Float.API` and `X86Float.APIEnv`

A downstream `module` that imports only the API modules.  `HardwareFloatTest.NativeCheck`
requires each definition here to call the fast integer implementation, never
the API function itself, which would run the rational specification.  Test
code only.
-/

public section

namespace HardwareFloatTest.NativeNarrowX86API

open X86Float

def f64add (a b : F64) : F64 := F64.add a b
def f64fma (a b c : F64) : F64 := F64.fma a b c
def f32div (a b : F32) : F32 := F32.div a b
def f32fmadd231 (a b c : F32) : F32 := F32.fmadd231 a b c
def f64ofUInt64 (n : UInt64) : F64 := F64.ofUInt64 n
def f32ofInt32 (n : Int32) : F32 := F32.ofInt32 n
def f64addEnv (a b : F64) : Outcome F64 := F64.addEnv Env.default a b
def f32sqrtEnv (a : F32) : Outcome F32 := F32.sqrtEnv Env.default a

end HardwareFloatTest.NativeNarrowX86API

end

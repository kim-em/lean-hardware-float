/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.Model

open IEEEFloat

/-!
# The native path as a model of the x86 hardware driver (model `native`)

Predicts the result of each arithmetic op from the default-rounding API
function (`F64.add`, …, `F32.fmadd231`), and of the signed conversions
`cvtsi2sd`/`cvtsi2ss` from `F64.ofInt32`, …, `F32.ofInt64`.  (x86 has no
single unsigned conversion before AVX-512; `seqdiff` compares the unsigned
`F64.ofUInt64` and the others with the compiler's sequences
`seq_u64tosd` …, on the whole domain.)  Each is compiled through its
`@[csimp]` hook to the native entry point (`X86Float.Native`): the host
operation, or the integer implementation for a NaN result.  Contract: MXCSR
control bits `0x1F80`, any sticky bits; the whole result, NaN sign and payload
included; no flags, since the default-rounding functions return none.
-/
namespace X86FloatTest

open X86Float

def nativeModel : Model := fun op c =>
  if c.mxcsr &&& ~~~(0x3F : UInt32) != 0x1F80 then none else
  let a64 : BitVec 64 := BitVec.ofNat 64 c.a.toNat
  let b64 : BitVec 64 := BitVec.ofNat 64 c.b.toNat
  let c64 : BitVec 64 := BitVec.ofNat 64 c.c.toNat
  let a32 : BitVec 32 := BitVec.ofNat 32 c.a.toNat
  let b32 : BitVec 32 := BitVec.ofNat 32 c.b.toNat
  let c32 : BitVec 32 := BitVec.ofNat 32 c.c.toNat
  let r : Option Nat := match op.name with
    | "addsd" => some (F64.add a64 b64).toNat
    | "subsd" => some (F64.sub a64 b64).toNat
    | "mulsd" => some (F64.mul a64 b64).toNat
    | "divsd" => some (F64.div a64 b64).toNat
    | "sqrtsd" => some (F64.sqrt a64).toNat
    | "vfmadd132sd" => some (F64.fmadd132 a64 b64 c64).toNat
    | "vfmadd213sd" => some (F64.fmadd213 a64 b64 c64).toNat
    | "vfmadd231sd" => some (F64.fmadd231 a64 b64 c64).toNat
    | "addss" => some (F32.add a32 b32).toNat
    | "subss" => some (F32.sub a32 b32).toNat
    | "mulss" => some (F32.mul a32 b32).toNat
    | "divss" => some (F32.div a32 b32).toNat
    | "sqrtss" => some (F32.sqrt a32).toNat
    | "vfmadd132ss" => some (F32.fmadd132 a32 b32 c32).toNat
    | "vfmadd213ss" => some (F32.fmadd213 a32 b32 c32).toNat
    | "vfmadd231ss" => some (F32.fmadd231 a32 b32 c32).toNat
    | "cvtsi2sd32" => some (F64.ofInt32 a32).toNat
    | "cvtsi2sd64" => some (F64.ofInt64 a64).toNat
    | "cvtsi2ss32" => some (F32.ofInt32 a32).toNat
    | "cvtsi2ss64" => some (F32.ofInt64 a64).toNat
    | _ => none
  r.map fun r => { result := some r.toUInt64, flags := none }

end X86FloatTest

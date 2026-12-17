/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.LeanFloat
public import IEEEFloat.Core.LeanFloatSInt
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

open IEEEFloat

public section

/-!
# Core's signed integer conversions of `Float` and `Float32` against A64

Core's `Float.toInt32`, `Int32.toFloat` and the like do not expose their
definitions (see `IEEEFloat.Core.LeanFloatSInt`); this module imports them.
Core's saturating `Float.toInt32` and `Float.toInt64` are `fcvtzs` on every
input, and `Int32.toFloat` and `Int64.toFloat` are `scvtf`, in the default
environment.
-/

namespace AArch64Float

namespace F64

theorem float_toInt32 (a : Float) : a.toInt32.toBitVec = cvtzs32 a.toBits.toBitVec := model_toInt32 a

theorem cvtzs32_eq_float (a : BitVec 64) : cvtzs32 a = (Float.ofBits (.ofBitVec a)).toInt32.toBitVec :=
  cvtzs32_eq_model a

theorem ofInt32_toFloat (n : Int32) : n.toFloat.toBits.toBitVec = ofInt32 n.toBitVec := model_ofInt32 n

theorem float_toInt64 (a : Float) : a.toInt64.toBitVec = cvtzs64 a.toBits.toBitVec := model_toInt64 a

theorem cvtzs64_eq_float (a : BitVec 64) : cvtzs64 a = (Float.ofBits (.ofBitVec a)).toInt64.toBitVec :=
  cvtzs64_eq_model a

theorem ofInt64_toFloat (n : Int64) : n.toFloat.toBits.toBitVec = ofInt64 n.toBitVec := model_ofInt64 n

end F64

namespace F32

theorem float_toInt32 (a : Float32) : a.toInt32.toBitVec = cvtzs32 a.toBits.toBitVec := model_toInt32 a

theorem cvtzs32_eq_float (a : BitVec 32) : cvtzs32 a = (Float32.ofBits (.ofBitVec a)).toInt32.toBitVec :=
  cvtzs32_eq_model a

theorem ofInt32_toFloat32 (n : Int32) : n.toFloat32.toBits.toBitVec = ofInt32 n.toBitVec := model_ofInt32 n

theorem float_toInt64 (a : Float32) : a.toInt64.toBitVec = cvtzs64 a.toBits.toBitVec := model_toInt64 a

theorem cvtzs64_eq_float (a : BitVec 32) : cvtzs64 a = (Float32.ofBits (.ofBitVec a)).toInt64.toBitVec :=
  cvtzs64_eq_model a

theorem ofInt64_toFloat32 (n : Int64) : n.toFloat32.toBits.toBitVec = ofInt64 n.toBitVec := model_ofInt64 n

end F32

end AArch64Float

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

theorem float_toInt32 (a : Float) : a.toInt32 = cvtzs32 ⟨a.toBits⟩ := model_toInt32 a

theorem cvtzs32_eq_float (a : F64) : cvtzs32 a = (Float.ofBits a.bits).toInt32 :=
  cvtzs32_eq_model a

theorem int32_toFloat (n : Int32) : F64.mk n.toFloat.toBits = ofInt32 n := model_ofInt32 n

theorem float_toInt64 (a : Float) : a.toInt64 = cvtzs64 ⟨a.toBits⟩ := model_toInt64 a

theorem cvtzs64_eq_float (a : F64) : cvtzs64 a = (Float.ofBits a.bits).toInt64 :=
  cvtzs64_eq_model a

theorem int64_toFloat (n : Int64) : F64.mk n.toFloat.toBits = ofInt64 n := model_ofInt64 n

end F64

namespace F32

theorem float_toInt32 (a : Float32) : a.toInt32 = cvtzs32 ⟨a.toBits⟩ := model_toInt32 a

theorem cvtzs32_eq_float (a : F32) : cvtzs32 a = (Float32.ofBits a.bits).toInt32 :=
  cvtzs32_eq_model a

theorem int32_toFloat32 (n : Int32) : F32.mk n.toFloat32.toBits = ofInt32 n := model_ofInt32 n

theorem float_toInt64 (a : Float32) : a.toInt64 = cvtzs64 ⟨a.toBits⟩ := model_toInt64 a

theorem cvtzs64_eq_float (a : F32) : cvtzs64 a = (Float32.ofBits a.bits).toInt64 :=
  cvtzs64_eq_model a

theorem int64_toFloat32 (n : Int64) : F32.mk n.toFloat32.toBits = ofInt64 n := model_ofInt64 n

end F32

end AArch64Float

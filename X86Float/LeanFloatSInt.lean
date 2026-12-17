/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.LeanFloat
public import IEEEFloat.Core.LeanFloatSInt
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

open IEEEFloat

public section

/-!
# Core's signed integer conversions of `Float` and `Float32` against x86

Core's `Float.toInt32`, `Int32.toFloat` and the like do not expose their
definitions (see `IEEEFloat.Core.LeanFloatSInt`); this module imports them.
In range, `Float.toInt32` and `Float.toInt64` are the specification form
`F64.toInt32?` and the `cvttsd2si` result; `Int32.toFloat` and `Int64.toFloat`
are `cvtsi2sd`.  Outside the range core saturates and x86 returns the integer
indefinite value, by design.
-/

namespace X86Float

namespace F64

theorem float_toInt32 {a : Float} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toInt32 = i := (model_toInt32_cvtt h).1

theorem float_toInt32_cvtt {a : Float} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toInt32.toBitVec = cvtt32 a.toBits.toBitVec := (model_toInt32_cvtt h).2

theorem ofInt32_toFloat (n : Int32) : n.toFloat.toBits.toBitVec = ofInt32 n.toBitVec := model_ofInt32 n

theorem float_toInt64 {a : Float} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toInt64 = i := (model_toInt64_cvtt h).1

theorem float_toInt64_cvtt {a : Float} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toInt64.toBitVec = cvtt64 a.toBits.toBitVec := (model_toInt64_cvtt h).2

theorem ofInt64_toFloat (n : Int64) : n.toFloat.toBits.toBitVec = ofInt64 n.toBitVec := model_ofInt64 n

end F64

namespace F32

theorem float_toInt32 {a : Float32} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toInt32 = i := (model_toInt32_cvtt h).1

theorem float_toInt32_cvtt {a : Float32} {i : Int32} (h : toInt32? a.toBits.toBitVec = some i) :
    a.toInt32.toBitVec = cvtt32 a.toBits.toBitVec := (model_toInt32_cvtt h).2

theorem ofInt32_toFloat32 (n : Int32) : n.toFloat32.toBits.toBitVec = ofInt32 n.toBitVec := model_ofInt32 n

theorem float_toInt64 {a : Float32} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toInt64 = i := (model_toInt64_cvtt h).1

theorem float_toInt64_cvtt {a : Float32} {i : Int64} (h : toInt64? a.toBits.toBitVec = some i) :
    a.toInt64.toBitVec = cvtt64 a.toBits.toBitVec := (model_toInt64_cvtt h).2

theorem ofInt64_toFloat32 (n : Int64) : n.toFloat32.toBits.toBitVec = ofInt64 n.toBitVec := model_ofInt64 n

end F32

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Core.LeanFloatInt
public import IEEEFloat.Core.LeanFloatSize
import all Init.Data.SInt.Float
import all Init.Data.SInt.Float32

public section

/-!
# Core's signed integer conversions of `Float` and `Float32`

Core defines `Float.toInt8`, …, `Float.toInt64`, `Int8.toFloat`, … and their
`Float32` forms through its model, in `Init.Data.SInt.Float` and
`Init.Data.SInt.Float32`, which do not expose their definitions.  The bridge
states them for the model (`IEEEFloat.Core.model64_toInt32` and so on, on
`a.toModel.toInt32`); this module, which imports those definitions
(`import all`), restates them for `Float` and `Float32` themselves, `ISize`
(at `System.Platform.numBits`) included.  Every proof is the model
theorem.
-/

namespace IEEEFloat
namespace Core

variable {P : Policy}

/-! ## `Float` (`binary64`) -/

theorem float64_toInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toInt8.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 8 a.toBits.toBitVec).1 :=
  model64_toInt8 hP hs a

theorem ofBits64_toInt8 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 8 a).1 = (Float.ofBits (.ofBitVec a)).toInt8.toBitVec :=
  modelOfBits64_toInt8 hP hs a

theorem float64_toInt8_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 7)) (2 ^ 7 - 1) a.toBits.toBitVec = some t) :
    a.toInt8 = Int8.ofInt t :=
  model64_toInt8_of_some h

theorem ofInt8_toFloat (hP : P.flushOutput Format.binary64 = none) (n : Int8) :
    n.toFloat.toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 :=
  model64_ofInt8 hP n

theorem float64_toInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toInt16.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 16 a.toBits.toBitVec).1 :=
  model64_toInt16 hP hs a

theorem ofBits64_toInt16 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 16 a).1 = (Float.ofBits (.ofBitVec a)).toInt16.toBitVec :=
  modelOfBits64_toInt16 hP hs a

theorem float64_toInt16_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 15)) (2 ^ 15 - 1) a.toBits.toBitVec = some t) :
    a.toInt16 = Int16.ofInt t :=
  model64_toInt16_of_some h

theorem ofInt16_toFloat (hP : P.flushOutput Format.binary64 = none) (n : Int16) :
    n.toFloat.toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 :=
  model64_ofInt16 hP n

theorem float64_toInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toInt32.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 32 a.toBits.toBitVec).1 :=
  model64_toInt32 hP hs a

theorem ofBits64_toInt32 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 32 a).1 = (Float.ofBits (.ofBitVec a)).toInt32.toBitVec :=
  modelOfBits64_toInt32 hP hs a

theorem float64_toInt32_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec = some t) :
    a.toInt32 = Int32.ofInt t :=
  model64_toInt32_of_some h

theorem ofInt32_toFloat (hP : P.flushOutput Format.binary64 = none) (n : Int32) :
    n.toFloat.toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 :=
  model64_ofInt32 hP n

theorem float64_toInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toInt64.toBitVec = (Spec.toInt P Format.binary64 .towardZero true 64 a.toBits.toBitVec).1 :=
  model64_toInt64 hP hs a

theorem ofBits64_toInt64 (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true 64 a).1 = (Float.ofBits (.ofBitVec a)).toInt64.toBitVec :=
  modelOfBits64_toInt64 hP hs a

theorem float64_toInt64_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec = some t) :
    a.toInt64 = Int64.ofInt t :=
  model64_toInt64_of_some h

theorem ofInt64_toFloat (hP : P.flushOutput Format.binary64 = none) (n : Int64) :
    n.toFloat.toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 :=
  model64_ofInt64 hP n

/-! ## `Float32` (`binary32`) -/

theorem float32_toInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toInt8.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 8 a.toBits.toBitVec).1 :=
  model32_toInt8 hP hs a

theorem ofBits32_toInt8 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 8 a).1 = (Float32.ofBits (.ofBitVec a)).toInt8.toBitVec :=
  modelOfBits32_toInt8 hP hs a

theorem float32_toInt8_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 7)) (2 ^ 7 - 1) a.toBits.toBitVec = some t) :
    a.toInt8 = Int8.ofInt t :=
  model32_toInt8_of_some h

theorem ofInt8_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : Int8) :
    n.toFloat32.toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 :=
  model32_ofInt8 hP n

theorem float32_toInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toInt16.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 16 a.toBits.toBitVec).1 :=
  model32_toInt16 hP hs a

theorem ofBits32_toInt16 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 16 a).1 = (Float32.ofBits (.ofBitVec a)).toInt16.toBitVec :=
  modelOfBits32_toInt16 hP hs a

theorem float32_toInt16_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 15)) (2 ^ 15 - 1) a.toBits.toBitVec = some t) :
    a.toInt16 = Int16.ofInt t :=
  model32_toInt16_of_some h

theorem ofInt16_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : Int16) :
    n.toFloat32.toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 :=
  model32_ofInt16 hP n

theorem float32_toInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toInt32.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 32 a.toBits.toBitVec).1 :=
  model32_toInt32 hP hs a

theorem ofBits32_toInt32 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 32 a).1 = (Float32.ofBits (.ofBitVec a)).toInt32.toBitVec :=
  modelOfBits32_toInt32 hP hs a

theorem float32_toInt32_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits.toBitVec = some t) :
    a.toInt32 = Int32.ofInt t :=
  model32_toInt32_of_some h

theorem ofInt32_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : Int32) :
    n.toFloat32.toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 :=
  model32_ofInt32 hP n

theorem float32_toInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toInt64.toBitVec = (Spec.toInt P Format.binary32 .towardZero true 64 a.toBits.toBitVec).1 :=
  model32_toInt64 hP hs a

theorem ofBits32_toInt64 (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true 64 a).1 = (Float32.ofBits (.ofBitVec a)).toInt64.toBitVec :=
  modelOfBits32_toInt64 hP hs a

theorem float32_toInt64_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits.toBitVec = some t) :
    a.toInt64 = Int64.ofInt t :=
  model32_toInt64_of_some h

theorem ofInt64_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : Int64) :
    n.toFloat32.toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 :=
  model32_ofInt64 hP n

/-! ## `ISize` and `Float` -/

theorem float64_toISize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : Float) :
    a.toISize.toBitVec = (Spec.toInt P Format.binary64 .towardZero true System.Platform.numBits a.toBits.toBitVec).1 :=
  model64_toISize hP hs a

theorem ofBits64_toISize (hP : P.flushInput Format.binary64 = none) (hs : P.SaturatingInt Format.binary64) (a : BitVec 64) :
    (Spec.toInt P Format.binary64 .towardZero true System.Platform.numBits a).1 = (Float.ofBits (.ofBitVec a)).toISize.toBitVec :=
  modelOfBits64_toISize hP hs a

theorem float64_toISize_of_some {a : Float} {t : Int}
    (h : Spec.toInt? Format.binary64 (-(2 ^ (System.Platform.numBits - 1))) (2 ^ (System.Platform.numBits - 1) - 1)
      a.toBits.toBitVec = some t) :
    a.toISize = ISize.ofInt t :=
  model64_toISize_of_some h

theorem ofISize_toFloat (hP : P.flushOutput Format.binary64 = none) (n : ISize) :
    n.toFloat.toBits.toBitVec = (Spec.ofInt P Format.binary64 .nearestEven n.toInt).1 :=
  model64_ofISize hP n

/-! ## `ISize` and `Float32` -/

theorem float32_toISize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : Float32) :
    a.toISize.toBitVec = (Spec.toInt P Format.binary32 .towardZero true System.Platform.numBits a.toBits.toBitVec).1 :=
  model32_toISize hP hs a

theorem ofBits32_toISize (hP : P.flushInput Format.binary32 = none) (hs : P.SaturatingInt Format.binary32) (a : BitVec 32) :
    (Spec.toInt P Format.binary32 .towardZero true System.Platform.numBits a).1 = (Float32.ofBits (.ofBitVec a)).toISize.toBitVec :=
  modelOfBits32_toISize hP hs a

theorem float32_toISize_of_some {a : Float32} {t : Int}
    (h : Spec.toInt? Format.binary32 (-(2 ^ (System.Platform.numBits - 1))) (2 ^ (System.Platform.numBits - 1) - 1)
      a.toBits.toBitVec = some t) :
    a.toISize = ISize.ofInt t :=
  model32_toISize_of_some h

theorem ofISize_toFloat32 (hP : P.flushOutput Format.binary32 = none) (n : ISize) :
    n.toFloat32.toBits.toBitVec = (Spec.ofInt P Format.binary32 .nearestEven n.toInt).1 :=
  model32_ofISize hP n

end Core
end IEEEFloat

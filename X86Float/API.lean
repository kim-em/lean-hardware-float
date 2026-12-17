/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Spec.Ops

open IEEEFloat

@[expose] public section

/-!
# Public API: binary32 and binary64 on `BitVec 32` / `BitVec 64`

For each operation there are two functions, `F64.addWith rm a b` with an
explicit rounding mode and returning the flags, and `F64.add a b`, the
default-environment projection (round to nearest even, flags discarded).
The operand order matches the instruction: `F64.add a b` is `addsd` with
`a` in the destination register.  All of these are *definitionally* the
specification (`IEEEFloat.Spec.* x86Policy`, `X86Float.SSE`), so consumers can unfold them to the spec;
execution is made fast by proved `@[csimp]` replacements.

Kraken's SSE semantics uses exactly these types (`BitVec 32` and
`BitVec 64` lanes).
-/

namespace X86Float

/-! ## binary32 operations on `BitVec 32` -/
namespace F32

/-- The format. -/
abbrev fmt : Format := Format.binary32

/-- Addition (`addss`). -/
def addWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags := Spec.add x86Policy fmt rm a b
@[inherit_doc addWith] def add (a b : BitVec 32) : BitVec 32 := (addWith .nearestEven a b).1

/-- Subtraction `a - b` (`subss`). -/
def subWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags := Spec.sub x86Policy fmt rm a b
@[inherit_doc subWith] def sub (a b : BitVec 32) : BitVec 32 := (subWith .nearestEven a b).1

/-- Multiplication (`mulss`). -/
def mulWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags := Spec.mul x86Policy fmt rm a b
@[inherit_doc mulWith] def mul (a b : BitVec 32) : BitVec 32 := (mulWith .nearestEven a b).1

/-- Division `a / b` (`divss`). -/
def divWith (rm : RoundingMode) (a b : BitVec 32) : BitVec 32 × Flags := Spec.div x86Policy fmt rm a b
@[inherit_doc divWith] def div (a b : BitVec 32) : BitVec 32 := (divWith .nearestEven a b).1

/-- Square root (`sqrtss`). -/
def sqrtWith (rm : RoundingMode) (a : BitVec 32) : BitVec 32 × Flags := Spec.sqrt x86Policy fmt rm a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 32) : BitVec 32 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : BitVec 32) : BitVec 32 × Flags := Spec.fma x86Policy fmt rm x y z
@[inherit_doc fmaWith] def fma (x y z : BitVec 32) : BitVec 32 := (fmaWith .nearestEven x y z).1

/-- `vfmadd132ss` with Intel operands `(a, b, c)`: `a * c + b`. -/
def fmadd132With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := SSE.fmadd132 fmt rm a b c
/-- `vfmadd213ss` with Intel operands `(a, b, c)`: `b * a + c`. -/
def fmadd213With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := SSE.fmadd213 fmt rm a b c
/-- `vfmadd231ss` with Intel operands `(a, b, c)`: `b * c + a`. -/
def fmadd231With (rm : RoundingMode) (a b c : BitVec 32) : BitVec 32 × Flags := SSE.fmadd231 fmt rm a b c
@[inherit_doc fmadd132With] def fmadd132 (a b c : BitVec 32) : BitVec 32 := (fmadd132With .nearestEven a b c).1
@[inherit_doc fmadd213With] def fmadd213 (a b c : BitVec 32) : BitVec 32 := (fmadd213With .nearestEven a b c).1
@[inherit_doc fmadd231With] def fmadd231 (a b c : BitVec 32) : BitVec 32 := (fmadd231With .nearestEven a b c).1

/-- Negation: flip the sign bit (`xorps` with the sign mask). No flags. -/
def neg (a : BitVec 32) : BitVec 32 := Spec.neg fmt a
/-- Absolute value: clear the sign bit (`andps`). No flags. -/
def abs (a : BitVec 32) : BitVec 32 := Spec.abs fmt a

/-- `minss`: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : BitVec 32) : BitVec 32 × Flags := SSE.min fmt a b
@[inherit_doc minWith] def min (a b : BitVec 32) : BitVec 32 := (minWith a b).1
/-- `maxss`: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : BitVec 32) : BitVec 32 × Flags := SSE.max fmt a b
@[inherit_doc maxWith] def max (a b : BitVec 32) : BitVec 32 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : BitVec 32) : Spec.Cmp := Spec.cmp fmt a b
/-- `ucomiss`: the comparison and flags (invalid only for SNaN). -/
def ucomi (a b : BitVec 32) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a b
/-- `comiss`: the comparison and flags (invalid for any NaN). -/
def comi (a b : BitVec 32) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a b
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) after `ucomiss`/`comiss`. -/
def cmpRflags (a b : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : BitVec 32) : Bool := (Spec.eq x86Policy fmt a b).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : BitVec 32) : Bool := (Spec.lt x86Policy fmt a b).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : BitVec 32) : Bool := (Spec.le x86Policy fmt a b).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : BitVec 32) : Bool := (Spec.unordered x86Policy fmt a b).1

/-- Integer to float (`cvtsi2ss` from a 32-bit source). -/
def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Integer to float (`cvtsi2ss` from a 64-bit source). -/
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
@[inherit_doc ofInt32With] def ofInt32 (n : BitVec 32) : BitVec 32 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : BitVec 64) : BitVec 32 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : BitVec 32) : BitVec 32 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : BitVec 64) : BitVec 32 := (ofUInt64With .nearestEven n).1

/-- Signed 128-bit integer to float (C `__int128`), correctly rounded.  No
x86-64 instruction converts a 128-bit integer; this is the IEEE 754
conversion (`Spec.ofInt`), as `cvtsi2ss` is for 64 bits. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Unsigned 128-bit integer to float (C `unsigned __int128`), correctly rounded. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : BitVec 32 := (ofInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : BitVec 32 := (ofUInt128With .nearestEven n).1

/-- `cvttss2si` with a 32-bit destination: truncation, or the integer
indefinite value `0x80000000` with invalid. -/
def cvtt32With (a : BitVec 32) : BitVec 32 × Flags := Spec.toInt x86Policy fmt .towardZero true 32 a
/-- `cvttss2si` with a 64-bit destination. -/
def cvtt64With (a : BitVec 32) : BitVec 64 × Flags := Spec.toInt x86Policy fmt .towardZero true 64 a
@[inherit_doc cvtt32With] def cvtt32 (a : BitVec 32) : BitVec 32 := (cvtt32With a).1
@[inherit_doc cvtt64With] def cvtt64 (a : BitVec 32) : BitVec 64 := (cvtt64With a).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : BitVec 32) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : BitVec 32) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : BitVec 32) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : BitVec 32) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)

/-- Classification. -/
def cls (a : BitVec 32) : FpClass := Bits.cls (f := fmt) a
def isNaN (a : BitVec 32) : Bool := Bits.isNaN (f := fmt) a
def isSNaN (a : BitVec 32) : Bool := Bits.isSNaN (f := fmt) a
def isInf (a : BitVec 32) : Bool := Bits.isInf (f := fmt) a
def isZero (a : BitVec 32) : Bool := Bits.isZero (f := fmt) a
def isFinite (a : BitVec 32) : Bool := Bits.isFinite (f := fmt) a
def isSubnormal (a : BitVec 32) : Bool := Bits.isSubnormal (f := fmt) a
/-- The rational value of a finite value (`none` for infinities and NaNs). -/
def toRat? (a : BitVec 32) : Option Rat := Bits.toRat? (f := fmt) a

/-- The default NaN (QNaN floating-point indefinite). -/
def defaultNaN : BitVec 32 := NaN.default fmt

/-- `cvtss2sd`: exact widening; NaNs are quieted with the payload widened. -/
def toF64With (a : BitVec 32) : BitVec 64 × Flags :=
  Spec.convert x86Policy .nearestEven Format.binary32 Format.binary64 a
@[inherit_doc toF64With] def toF64 (a : BitVec 32) : BitVec 64 := (toF64With a).1

end F32

/-! ## binary64 operations on `BitVec 64` -/
namespace F64

/-- The format. -/
abbrev fmt : Format := Format.binary64

/-- Addition (`addsd`). -/
def addWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags := Spec.add x86Policy fmt rm a b
@[inherit_doc addWith] def add (a b : BitVec 64) : BitVec 64 := (addWith .nearestEven a b).1

/-- Subtraction `a - b` (`subsd`). -/
def subWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags := Spec.sub x86Policy fmt rm a b
@[inherit_doc subWith] def sub (a b : BitVec 64) : BitVec 64 := (subWith .nearestEven a b).1

/-- Multiplication (`mulsd`). -/
def mulWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags := Spec.mul x86Policy fmt rm a b
@[inherit_doc mulWith] def mul (a b : BitVec 64) : BitVec 64 := (mulWith .nearestEven a b).1

/-- Division `a / b` (`divsd`). -/
def divWith (rm : RoundingMode) (a b : BitVec 64) : BitVec 64 × Flags := Spec.div x86Policy fmt rm a b
@[inherit_doc divWith] def div (a b : BitVec 64) : BitVec 64 := (divWith .nearestEven a b).1

/-- Square root (`sqrtsd`). -/
def sqrtWith (rm : RoundingMode) (a : BitVec 64) : BitVec 64 × Flags := Spec.sqrt x86Policy fmt rm a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 64) : BitVec 64 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : BitVec 64) : BitVec 64 × Flags := Spec.fma x86Policy fmt rm x y z
@[inherit_doc fmaWith] def fma (x y z : BitVec 64) : BitVec 64 := (fmaWith .nearestEven x y z).1

/-- `vfmadd132sd` with Intel operands `(a, b, c)`: `a * c + b`. -/
def fmadd132With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := SSE.fmadd132 fmt rm a b c
/-- `vfmadd213sd` with Intel operands `(a, b, c)`: `b * a + c`. -/
def fmadd213With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := SSE.fmadd213 fmt rm a b c
/-- `vfmadd231sd` with Intel operands `(a, b, c)`: `b * c + a`. -/
def fmadd231With (rm : RoundingMode) (a b c : BitVec 64) : BitVec 64 × Flags := SSE.fmadd231 fmt rm a b c
@[inherit_doc fmadd132With] def fmadd132 (a b c : BitVec 64) : BitVec 64 := (fmadd132With .nearestEven a b c).1
@[inherit_doc fmadd213With] def fmadd213 (a b c : BitVec 64) : BitVec 64 := (fmadd213With .nearestEven a b c).1
@[inherit_doc fmadd231With] def fmadd231 (a b c : BitVec 64) : BitVec 64 := (fmadd231With .nearestEven a b c).1

/-- Negation: flip the sign bit (`xorps` with the sign mask). No flags. -/
def neg (a : BitVec 64) : BitVec 64 := Spec.neg fmt a
/-- Absolute value: clear the sign bit (`andps`). No flags. -/
def abs (a : BitVec 64) : BitVec 64 := Spec.abs fmt a

/-- `minsd`: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : BitVec 64) : BitVec 64 × Flags := SSE.min fmt a b
@[inherit_doc minWith] def min (a b : BitVec 64) : BitVec 64 := (minWith a b).1
/-- `maxsd`: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : BitVec 64) : BitVec 64 × Flags := SSE.max fmt a b
@[inherit_doc maxWith] def max (a b : BitVec 64) : BitVec 64 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : BitVec 64) : Spec.Cmp := Spec.cmp fmt a b
/-- `ucomisd`: the comparison and flags (invalid only for SNaN). -/
def ucomi (a b : BitVec 64) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a b
/-- `comisd`: the comparison and flags (invalid for any NaN). -/
def comi (a b : BitVec 64) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a b
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) after `ucomisd`/`comisd`. -/
def cmpRflags (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : BitVec 64) : Bool := (Spec.eq x86Policy fmt a b).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : BitVec 64) : Bool := (Spec.lt x86Policy fmt a b).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : BitVec 64) : Bool := (Spec.le x86Policy fmt a b).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : BitVec 64) : Bool := (Spec.unordered x86Policy fmt a b).1

/-- Integer to float (`cvtsi2sd` from a 32-bit source). -/
def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Integer to float (`cvtsi2sd` from a 64-bit source). -/
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
@[inherit_doc ofInt32With] def ofInt32 (n : BitVec 32) : BitVec 64 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : BitVec 64) : BitVec 64 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : BitVec 32) : BitVec 64 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : BitVec 64) : BitVec 64 := (ofUInt64With .nearestEven n).1

/-- Signed 128-bit integer to float (C `__int128`), correctly rounded.  No
x86-64 instruction converts a 128-bit integer; this is the IEEE 754
conversion (`Spec.ofInt`), as `cvtsi2sd` is for 64 bits. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toInt
/-- Unsigned 128-bit integer to float (C `unsigned __int128`), correctly rounded. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := Spec.ofInt x86Policy fmt rm n.toNat
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : BitVec 64 := (ofInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : BitVec 64 := (ofUInt128With .nearestEven n).1

/-- `cvttsd2si` with a 32-bit destination: truncation, or the integer
indefinite value `0x80000000` with invalid. -/
def cvtt32With (a : BitVec 64) : BitVec 32 × Flags := Spec.toInt x86Policy fmt .towardZero true 32 a
/-- `cvttsd2si` with a 64-bit destination. -/
def cvtt64With (a : BitVec 64) : BitVec 64 × Flags := Spec.toInt x86Policy fmt .towardZero true 64 a
@[inherit_doc cvtt32With] def cvtt32 (a : BitVec 64) : BitVec 32 := (cvtt32With a).1
@[inherit_doc cvtt64With] def cvtt64 (a : BitVec 64) : BitVec 64 := (cvtt64With a).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : BitVec 64) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : BitVec 64) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : BitVec 64) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : BitVec 64) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)

/-- Classification. -/
def cls (a : BitVec 64) : FpClass := Bits.cls (f := fmt) a
def isNaN (a : BitVec 64) : Bool := Bits.isNaN (f := fmt) a
def isSNaN (a : BitVec 64) : Bool := Bits.isSNaN (f := fmt) a
def isInf (a : BitVec 64) : Bool := Bits.isInf (f := fmt) a
def isZero (a : BitVec 64) : Bool := Bits.isZero (f := fmt) a
def isFinite (a : BitVec 64) : Bool := Bits.isFinite (f := fmt) a
def isSubnormal (a : BitVec 64) : Bool := Bits.isSubnormal (f := fmt) a
/-- The rational value of a finite value (`none` for infinities and NaNs). -/
def toRat? (a : BitVec 64) : Option Rat := Bits.toRat? (f := fmt) a

/-- The default NaN (QNaN floating-point indefinite). -/
def defaultNaN : BitVec 64 := NaN.default fmt

/-- `cvtsd2ss`: rounding narrowing; NaNs are quieted with the payload's low
bits dropped. -/
def toF32With (rm : RoundingMode) (a : BitVec 64) : BitVec 32 × Flags :=
  Spec.convert x86Policy rm Format.binary64 Format.binary32 a
@[inherit_doc toF32With] def toF32 (a : BitVec 64) : BitVec 32 := (toF32With .nearestEven a).1

end F64

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Spec.Ops
public import IEEEFloat.Types

open IEEEFloat

@[expose] public section

/-!
# Public API: binary32 and binary64 on `IEEEFloat.F32` / `IEEEFloat.F64`

The values are the shared value types `IEEEFloat.F32` and `IEEEFloat.F64`
(`IEEEFloat/Types.lean`), structures around the bit pattern as a `UInt32`
or `UInt64`.  The operations of x86 are here, in `X86Float.F32` and
`X86Float.F64`; the architecture-neutral functions (classification, `sign`,
`toRat?`, `neg`, `abs`) are the value types' own (`IEEEFloat.F64.isNaN`,
`x.isNaN`).

The suffixes:

* `F64.add a b : F64`: the default environment (MXCSR `0x1F80`), value only;
* `F64.addWith rm a b : F64 × Flags`: the IEEE 754 operation in rounding
  mode `rm`, with the flags it raises; operations that do not round
  (`minWith`, `cvtt32With`, `F32.toF64With`) take no mode;
* `F64.addEnv env a b : Outcome F64` (`X86Float/APIEnv.lean`): the whole
  MXCSR `env` (rounding control, FTZ, DAZ, masks), with faults for
  unmasked exceptions.

Integer operands and results are Lean core's `Int32`, `Int64`, `UInt32` and
`UInt64`; 128-bit integers are `BitVec 128`.  The operand order matches the
instruction: `F64.add a b` is `addsd` with `a` in the destination register.
All of these are *definitionally* the specification (`IEEEFloat.Spec.*
x86Policy` and `X86Float.SSE` on `toBits`), so consumers can unfold them to
it; execution is made fast by proved `@[csimp]` replacements that read the
`UInt` field directly.
-/

namespace X86Float

/-- A binary32 specification result on bit patterns, as a value. -/
@[inline] def F32.lift (r : BitVec 32 × Flags) : F32 × Flags := (F32.ofBits r.1, r.2)
/-- A binary64 specification result on bit patterns, as a value. -/
@[inline] def F64.lift (r : BitVec 64 × Flags) : F64 × Flags := (F64.ofBits r.1, r.2)

@[simp] theorem F32.lift_fst (r : BitVec 32 × Flags) : (F32.lift r).1 = F32.ofBits r.1 := rfl
@[simp] theorem F32.lift_snd (r : BitVec 32 × Flags) : (F32.lift r).2 = r.2 := rfl
@[simp] theorem F64.lift_fst (r : BitVec 64 × Flags) : (F64.lift r).1 = F64.ofBits r.1 := rfl
@[simp] theorem F64.lift_snd (r : BitVec 64 × Flags) : (F64.lift r).2 = r.2 := rfl

/-! ## binary32 -/
namespace F32

/-- The format. -/
abbrev fmt : Format := Format.binary32

/-- Addition (`addss`). -/
def addWith (rm : RoundingMode) (a b : F32) : F32 × Flags := lift (Spec.add x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F32) : F32 := (addWith .nearestEven a b).1

/-- Subtraction `a - b` (`subss`). -/
def subWith (rm : RoundingMode) (a b : F32) : F32 × Flags := lift (Spec.sub x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F32) : F32 := (subWith .nearestEven a b).1

/-- Multiplication (`mulss`). -/
def mulWith (rm : RoundingMode) (a b : F32) : F32 × Flags := lift (Spec.mul x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F32) : F32 := (mulWith .nearestEven a b).1

/-- Division `a / b` (`divss`). -/
def divWith (rm : RoundingMode) (a b : F32) : F32 × Flags := lift (Spec.div x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F32) : F32 := (divWith .nearestEven a b).1

/-- Square root (`sqrtss`). -/
def sqrtWith (rm : RoundingMode) (a : F32) : F32 × Flags := lift (Spec.sqrt x86Policy fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F32) : F32 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : F32) : F32 × Flags :=
  lift (Spec.fma x86Policy fmt rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : F32) : F32 := (fmaWith .nearestEven x y z).1

/-- `vfmadd132ss` with Intel operands `(a, b, c)`: `a * c + b`. -/
def fmadd132With (rm : RoundingMode) (a b c : F32) : F32 × Flags :=
  lift (SSE.fmadd132 fmt rm a.toBits b.toBits c.toBits)
/-- `vfmadd213ss` with Intel operands `(a, b, c)`: `b * a + c`. -/
def fmadd213With (rm : RoundingMode) (a b c : F32) : F32 × Flags :=
  lift (SSE.fmadd213 fmt rm a.toBits b.toBits c.toBits)
/-- `vfmadd231ss` with Intel operands `(a, b, c)`: `b * c + a`. -/
def fmadd231With (rm : RoundingMode) (a b c : F32) : F32 × Flags :=
  lift (SSE.fmadd231 fmt rm a.toBits b.toBits c.toBits)
@[inherit_doc fmadd132With] def fmadd132 (a b c : F32) : F32 := (fmadd132With .nearestEven a b c).1
@[inherit_doc fmadd213With] def fmadd213 (a b c : F32) : F32 := (fmadd213With .nearestEven a b c).1
@[inherit_doc fmadd231With] def fmadd231 (a b c : F32) : F32 := (fmadd231With .nearestEven a b c).1

/-- `minss`: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : F32) : F32 × Flags := lift (SSE.min fmt a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F32) : F32 := (minWith a b).1
/-- `maxss`: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : F32) : F32 × Flags := lift (SSE.max fmt a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F32) : F32 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : F32) : Spec.Cmp := Spec.cmp fmt a.toBits b.toBits
/-- `ucomiss`: the comparison and flags (invalid only for SNaN). -/
def ucomi (a b : F32) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a.toBits b.toBits
/-- `comiss`: the comparison and flags (invalid for any NaN). -/
def comi (a b : F32) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a.toBits b.toBits
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) after `ucomiss`/`comiss`. -/
def cmpRflags (a b : F32) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : F32) : Bool := (Spec.eq x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : F32) : Bool := (Spec.lt x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : F32) : Bool := (Spec.le x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : F32) : Bool := (Spec.unordered x86Policy fmt a.toBits b.toBits).1

/-- Integer to float (`cvtsi2ss` from a 32-bit source). -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Integer to float (`cvtsi2ss` from a 64-bit source). -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F32 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F32 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F32 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F32 := (ofUInt64With .nearestEven n).1

/-- Signed 128-bit integer to float (C `__int128`), correctly rounded.  No
x86-64 instruction converts a 128-bit integer; this is the IEEE 754
conversion (`Spec.ofInt`), as `cvtsi2ss` is for 64 bits. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 128-bit integer to float (C `unsigned __int128`), correctly rounded. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F32 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : F32 := (ofInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : F32 := (ofUInt128With .nearestEven n).1

/-- `cvttss2si` with a 32-bit destination: truncation, or the integer
indefinite value `0x80000000` with invalid. -/
def cvtt32With (a : F32) : Int32 × Flags :=
  let r := Spec.toInt x86Policy fmt .towardZero true 32 a.toBits
  (Int32.ofBitVec r.1, r.2)
/-- `cvttss2si` with a 64-bit destination. -/
def cvtt64With (a : F32) : Int64 × Flags :=
  let r := Spec.toInt x86Policy fmt .towardZero true 64 a.toBits
  (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtt32With] def cvtt32 (a : F32) : Int32 := (cvtt32With a).1
@[inherit_doc cvtt64With] def cvtt64 (a : F32) : Int64 := (cvtt64With a).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : F32) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : F32) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : F32) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : F32) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-- The default NaN (QNaN floating-point indefinite). -/
def defaultNaN : F32 := F32.ofBits (NaN.default fmt)

/-- `cvtss2sd`: exact widening; NaNs are quieted with the payload widened. -/
def toF64With (a : F32) : F64 × Flags :=
  F64.lift (Spec.convert x86Policy .nearestEven Format.binary32 Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : F32) : F64 := (toF64With a).1

end F32

/-! ## binary64 -/
namespace F64

/-- The format. -/
abbrev fmt : Format := Format.binary64

/-- Addition (`addsd`). -/
def addWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.add x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F64) : F64 := (addWith .nearestEven a b).1

/-- Subtraction `a - b` (`subsd`). -/
def subWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.sub x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F64) : F64 := (subWith .nearestEven a b).1

/-- Multiplication (`mulsd`). -/
def mulWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.mul x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F64) : F64 := (mulWith .nearestEven a b).1

/-- Division `a / b` (`divsd`). -/
def divWith (rm : RoundingMode) (a b : F64) : F64 × Flags := lift (Spec.div x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F64) : F64 := (divWith .nearestEven a b).1

/-- Square root (`sqrtsd`). -/
def sqrtWith (rm : RoundingMode) (a : F64) : F64 × Flags := lift (Spec.sqrt x86Policy fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F64) : F64 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : F64) : F64 × Flags :=
  lift (Spec.fma x86Policy fmt rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : F64) : F64 := (fmaWith .nearestEven x y z).1

/-- `vfmadd132sd` with Intel operands `(a, b, c)`: `a * c + b`. -/
def fmadd132With (rm : RoundingMode) (a b c : F64) : F64 × Flags :=
  lift (SSE.fmadd132 fmt rm a.toBits b.toBits c.toBits)
/-- `vfmadd213sd` with Intel operands `(a, b, c)`: `b * a + c`. -/
def fmadd213With (rm : RoundingMode) (a b c : F64) : F64 × Flags :=
  lift (SSE.fmadd213 fmt rm a.toBits b.toBits c.toBits)
/-- `vfmadd231sd` with Intel operands `(a, b, c)`: `b * c + a`. -/
def fmadd231With (rm : RoundingMode) (a b c : F64) : F64 × Flags :=
  lift (SSE.fmadd231 fmt rm a.toBits b.toBits c.toBits)
@[inherit_doc fmadd132With] def fmadd132 (a b c : F64) : F64 := (fmadd132With .nearestEven a b c).1
@[inherit_doc fmadd213With] def fmadd213 (a b c : F64) : F64 := (fmadd213With .nearestEven a b c).1
@[inherit_doc fmadd231With] def fmadd231 (a b c : F64) : F64 := (fmadd231With .nearestEven a b c).1

/-- `minsd`: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : F64) : F64 × Flags := lift (SSE.min fmt a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F64) : F64 := (minWith a b).1
/-- `maxsd`: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : F64) : F64 × Flags := lift (SSE.max fmt a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F64) : F64 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : F64) : Spec.Cmp := Spec.cmp fmt a.toBits b.toBits
/-- `ucomisd`: the comparison and flags (invalid only for SNaN). -/
def ucomi (a b : F64) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a.toBits b.toBits
/-- `comisd`: the comparison and flags (invalid for any NaN). -/
def comi (a b : F64) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a.toBits b.toBits
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) after `ucomisd`/`comisd`. -/
def cmpRflags (a b : F64) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : F64) : Bool := (Spec.eq x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : F64) : Bool := (Spec.lt x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : F64) : Bool := (Spec.le x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : F64) : Bool := (Spec.unordered x86Policy fmt a.toBits b.toBits).1

/-- Integer to float (`cvtsi2sd` from a 32-bit source). -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Integer to float (`cvtsi2sd` from a 64-bit source). -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F64 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F64 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F64 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F64 := (ofUInt64With .nearestEven n).1

/-- Signed 128-bit integer to float (C `__int128`), correctly rounded.  No
x86-64 instruction converts a 128-bit integer; this is the IEEE 754
conversion (`Spec.ofInt`), as `cvtsi2sd` is for 64 bits. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 128-bit integer to float (C `unsigned __int128`), correctly rounded. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : F64 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : F64 := (ofInt128With .nearestEven n).1
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : F64 := (ofUInt128With .nearestEven n).1

/-- `cvttsd2si` with a 32-bit destination: truncation, or the integer
indefinite value `0x80000000` with invalid. -/
def cvtt32With (a : F64) : Int32 × Flags :=
  let r := Spec.toInt x86Policy fmt .towardZero true 32 a.toBits
  (Int32.ofBitVec r.1, r.2)
/-- `cvttsd2si` with a 64-bit destination. -/
def cvtt64With (a : F64) : Int64 × Flags :=
  let r := Spec.toInt x86Policy fmt .towardZero true 64 a.toBits
  (Int64.ofBitVec r.1, r.2)
@[inherit_doc cvtt32With] def cvtt32 (a : F64) : Int32 := (cvtt32With a).1
@[inherit_doc cvtt64With] def cvtt64 (a : F64) : Int64 := (cvtt64With a).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : F64) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : F64) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : F64) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : F64) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-- The default NaN (QNaN floating-point indefinite). -/
def defaultNaN : F64 := F64.ofBits (NaN.default fmt)

/-- `cvtsd2ss`: rounding narrowing; NaNs are quieted with the payload's low
bits dropped. -/
def toF32With (rm : RoundingMode) (a : F64) : F32 × Flags :=
  F32.lift (Spec.convert x86Policy rm Format.binary64 Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : F64) : F32 := (toF32With .nearestEven a).1

end F64

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API

open IEEEFloat

@[expose] public section

/-!
# Public API: binary16 and bfloat16 on `IEEEFloat.F16` / `IEEEFloat.BF16`

The secondary formats (PLAN.md, *Scope*): `F16` is IEEE 754 binary16
(`Format.binary16 = ⟨5, 11⟩`) and `BF16` is bfloat16
(`Format.bfloat16 = ⟨8, 8⟩`, the upper half of a binary32).  The values are
the shared value types `IEEEFloat.F16` and `IEEEFloat.BF16`
(`IEEEFloat/Types.lean`), structures around the bit pattern as a `UInt16`;
classification, `sign`, `toRat?`, `neg` and `abs` are the value types' own
(`x.isNaN`).  The operations mirror the `F32`/`F64` API of
`X86Float/API.lean`: `addWith rm a b : F16 × Flags` with an explicit
rounding mode, returning the flags, and `add a b`, the nearest-even result.
The conversions with binary32 and binary64 take and return
`IEEEFloat.F32`/`F64`, and the integer conversions Lean core's `Int32`,
`Int64`, `UInt32` and `UInt64`.  Every function is *definitionally* the
generic specification (`IEEEFloat.Spec.* x86Policy`) at that format on
`toBits`, with the x86 NaN rules (first NaN operand quieted, default NaN
`sign 1, quiet bit`, SSE `min`/`max` operand forwarding) and the SSE flag
rules.  Compiled code runs the specification.

x86-64 has no scalar SSE arithmetic on these formats.  The operations here
are what the SSE rules give at this format: they are *not* models of the
F16C, AVX512-FP16 or AVX512-BF16 instructions (for example, `vcvtph2ps`
raises no denormal-operand flag and `vcvtneps2bf16` treats subnormals as
zero and raises no flags; see `docs/SPEC.md`, §14).

Integer conversions are the generic specification at this format:
`ofInt32With`, …, `ofUInt64With` (integer to float, rounded in the given
mode, the SSE flags) and the specification forms `toInt32?`, …,
`toUInt64?` (truncation; `none` for NaN, infinity or out of range), as for
`F32`/`F64`.  There is no x86 instruction behind them.  The x86 form `cvtt`
(integer indefinite value) is not provided: it is defined by
`cvttss2si`/`cvttsd2si`, which have no counterpart at these widths
(`Spec.toInt x86Policy f .towardZero true w` is generic and can be used directly).

Tested exhaustively against independent oracles: `tests/half`,
`lake exe halftest`, and `tests/ORACLES.md`; the bit examples of
`docs/SPEC.md` §14 are `X86FloatTest.HalfExamples`.
-/

namespace X86Float

/-- A binary16 specification result on bit patterns, as a value. -/
@[inline] def F16.lift (r : BitVec 16 × Flags) : F16 × Flags := (F16.ofBits r.1, r.2)
/-- A bfloat16 specification result on bit patterns, as a value. -/
@[inline] def BF16.lift (r : BitVec 16 × Flags) : BF16 × Flags := (BF16.ofBits r.1, r.2)

@[simp] theorem F16.lift_fst (r : BitVec 16 × Flags) : (F16.lift r).1 = F16.ofBits r.1 := rfl
@[simp] theorem F16.lift_snd (r : BitVec 16 × Flags) : (F16.lift r).2 = r.2 := rfl
@[simp] theorem BF16.lift_fst (r : BitVec 16 × Flags) : (BF16.lift r).1 = BF16.ofBits r.1 := rfl
@[simp] theorem BF16.lift_snd (r : BitVec 16 × Flags) : (BF16.lift r).2 = r.2 := rfl

/-! ## binary16 -/
namespace F16

/-- The format. -/
abbrev fmt : Format := Format.binary16

/-- Addition. -/
def addWith (rm : RoundingMode) (a b : F16) : F16 × Flags := lift (Spec.add x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F16) : F16 := (addWith .nearestEven a b).1

/-- Subtraction `a - b`. -/
def subWith (rm : RoundingMode) (a b : F16) : F16 × Flags := lift (Spec.sub x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F16) : F16 := (subWith .nearestEven a b).1

/-- Multiplication. -/
def mulWith (rm : RoundingMode) (a b : F16) : F16 × Flags := lift (Spec.mul x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F16) : F16 := (mulWith .nearestEven a b).1

/-- Division `a / b`. -/
def divWith (rm : RoundingMode) (a b : F16) : F16 × Flags := lift (Spec.div x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F16) : F16 := (divWith .nearestEven a b).1

/-- Square root. -/
def sqrtWith (rm : RoundingMode) (a : F16) : F16 × Flags := lift (Spec.sqrt x86Policy fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F16) : F16 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : F16) : F16 × Flags :=
  lift (Spec.fma x86Policy fmt rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : F16) : F16 := (fmaWith .nearestEven x y z).1

/-- SSE-style minimum: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : F16) : F16 × Flags := lift (SSE.min fmt a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : F16) : F16 := (minWith a b).1
/-- SSE-style maximum: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : F16) : F16 × Flags := lift (SSE.max fmt a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : F16) : F16 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : F16) : Spec.Cmp := Spec.cmp fmt a.toBits b.toBits
/-- `ucomis*`-style comparison and flags (invalid only for SNaN). -/
def ucomi (a b : F16) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a.toBits b.toBits
/-- `comis*`-style comparison and flags (invalid for any NaN). -/
def comi (a b : F16) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a.toBits b.toBits
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) of `cmp`. -/
def cmpRflags (a b : F16) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : F16) : Bool := (Spec.eq x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : F16) : Bool := (Spec.lt x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : F16) : Bool := (Spec.le x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : F16) : Bool := (Spec.unordered x86Policy fmt a.toBits b.toBits).1

/-- Signed 32-bit integer to float, rounded in mode `rm`. -/
def ofInt32With (rm : RoundingMode) (n : Int32) : F16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Signed 64-bit integer to float. -/
def ofInt64With (rm : RoundingMode) (n : Int64) : F16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : F16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : F16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : F16 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : F16 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : F16 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : F16 := (ofUInt64With .nearestEven n).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : F16) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : F16) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : F16) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : F16) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-- The default NaN (sign 1, quiet bit set, payload 0). -/
def defaultNaN : F16 := F16.ofBits (NaN.default fmt)

/-- Exact widening to binary32; NaNs are quieted with the payload widened. -/
def toF32With (a : F16) : F32 × Flags := F32.lift (Spec.convert x86Policy .nearestEven fmt Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : F16) : F32 := (toF32With a).1
/-- Exact widening to binary64; NaNs are quieted with the payload widened. -/
def toF64With (a : F16) : F64 × Flags := F64.lift (Spec.convert x86Policy .nearestEven fmt Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : F16) : F64 := (toF64With a).1
/-- Rounding narrowing from binary32; NaNs are quieted with the payload's
low bits dropped. -/
def ofF32With (rm : RoundingMode) (a : F32) : F16 × Flags :=
  lift (Spec.convert x86Policy rm Format.binary32 fmt a.toBits)
@[inherit_doc ofF32With] def ofF32 (a : F32) : F16 := (ofF32With .nearestEven a).1
/-- Rounding narrowing from binary64 (a single rounding, not via binary32). -/
def ofF64With (rm : RoundingMode) (a : F64) : F16 × Flags :=
  lift (Spec.convert x86Policy rm Format.binary64 fmt a.toBits)
@[inherit_doc ofF64With] def ofF64 (a : F64) : F16 := (ofF64With .nearestEven a).1

end F16

/-! ## bfloat16 -/
namespace BF16

/-- The format. -/
abbrev fmt : Format := Format.bfloat16

/-- Addition. -/
def addWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags := lift (Spec.add x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : BF16) : BF16 := (addWith .nearestEven a b).1

/-- Subtraction `a - b`. -/
def subWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags := lift (Spec.sub x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : BF16) : BF16 := (subWith .nearestEven a b).1

/-- Multiplication. -/
def mulWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags := lift (Spec.mul x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : BF16) : BF16 := (mulWith .nearestEven a b).1

/-- Division `a / b`. -/
def divWith (rm : RoundingMode) (a b : BF16) : BF16 × Flags := lift (Spec.div x86Policy fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : BF16) : BF16 := (divWith .nearestEven a b).1

/-- Square root. -/
def sqrtWith (rm : RoundingMode) (a : BF16) : BF16 × Flags := lift (Spec.sqrt x86Policy fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : BF16) : BF16 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : BF16) : BF16 × Flags :=
  lift (Spec.fma x86Policy fmt rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : BF16) : BF16 := (fmaWith .nearestEven x y z).1

/-- SSE-style minimum: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : BF16) : BF16 × Flags := lift (SSE.min fmt a.toBits b.toBits)
@[inherit_doc minWith] def min (a b : BF16) : BF16 := (minWith a b).1
/-- SSE-style maximum: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : BF16) : BF16 × Flags := lift (SSE.max fmt a.toBits b.toBits)
@[inherit_doc maxWith] def max (a b : BF16) : BF16 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : BF16) : Spec.Cmp := Spec.cmp fmt a.toBits b.toBits
/-- `ucomis*`-style comparison and flags (invalid only for SNaN). -/
def ucomi (a b : BF16) : Spec.Cmp × Flags := Spec.compare x86Policy fmt false a.toBits b.toBits
/-- `comis*`-style comparison and flags (invalid for any NaN). -/
def comi (a b : BF16) : Spec.Cmp × Flags := Spec.compare x86Policy fmt true a.toBits b.toBits
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) of `cmp`. -/
def cmpRflags (a b : BF16) : UInt64 := UInt64.ofNat (X86Float.SSE.rflags (cmp a b))

/-- IEEE `compareQuietEqual`. -/
def eq (a b : BF16) : Bool := (Spec.eq x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : BF16) : Bool := (Spec.lt x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : BF16) : Bool := (Spec.le x86Policy fmt a.toBits b.toBits).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : BF16) : Bool := (Spec.unordered x86Policy fmt a.toBits b.toBits).1

/-- Signed 32-bit integer to float, rounded in mode `rm`. -/
def ofInt32With (rm : RoundingMode) (n : Int32) : BF16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Signed 64-bit integer to float. -/
def ofInt64With (rm : RoundingMode) (n : Int64) : BF16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toInt)
/-- Unsigned 32-bit integer to float. -/
def ofUInt32With (rm : RoundingMode) (n : UInt32) : BF16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
/-- Unsigned 64-bit integer to float. -/
def ofUInt64With (rm : RoundingMode) (n : UInt64) : BF16 × Flags := lift (Spec.ofInt x86Policy fmt rm n.toNat)
@[inherit_doc ofInt32With] def ofInt32 (n : Int32) : BF16 := (ofInt32With .nearestEven n).1
@[inherit_doc ofInt64With] def ofInt64 (n : Int64) : BF16 := (ofInt64With .nearestEven n).1
@[inherit_doc ofUInt32With] def ofUInt32 (n : UInt32) : BF16 := (ofUInt32With .nearestEven n).1
@[inherit_doc ofUInt64With] def ofUInt64 (n : UInt64) : BF16 := (ofUInt64With .nearestEven n).1

/-- Specification form of float to `Int32`: truncation; `none` for NaN,
infinity, or out of range. -/
def toInt32? (a : BF16) : Option Int32 :=
  (Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
/-- Specification form of float to `Int64`. -/
def toInt64? (a : BF16) : Option Int64 :=
  (Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- Specification form of float to `UInt32`. -/
def toUInt32? (a : BF16) : Option UInt32 :=
  (Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
/-- Specification form of float to `UInt64`. -/
def toUInt64? (a : BF16) : Option UInt64 :=
  (Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)

/-- The default NaN (sign 1, quiet bit set, payload 0). -/
def defaultNaN : BF16 := BF16.ofBits (NaN.default fmt)

/-- Exact widening to binary32; NaNs are quieted with the payload widened. -/
def toF32With (a : BF16) : F32 × Flags := F32.lift (Spec.convert x86Policy .nearestEven fmt Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : BF16) : F32 := (toF32With a).1
/-- Exact widening to binary64; NaNs are quieted with the payload widened. -/
def toF64With (a : BF16) : F64 × Flags := F64.lift (Spec.convert x86Policy .nearestEven fmt Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : BF16) : F64 := (toF64With a).1
/-- Rounding narrowing from binary32; NaNs are quieted with the payload's
low bits dropped. -/
def ofF32With (rm : RoundingMode) (a : F32) : BF16 × Flags :=
  lift (Spec.convert x86Policy rm Format.binary32 fmt a.toBits)
@[inherit_doc ofF32With] def ofF32 (a : F32) : BF16 := (ofF32With .nearestEven a).1
/-- Rounding narrowing from binary64 (a single rounding, not via binary32). -/
def ofF64With (rm : RoundingMode) (a : F64) : BF16 × Flags :=
  lift (Spec.convert x86Policy rm Format.binary64 fmt a.toBits)
@[inherit_doc ofF64With] def ofF64 (a : F64) : BF16 := (ofF64With .nearestEven a).1

end BF16

end X86Float

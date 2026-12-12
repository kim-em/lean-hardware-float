/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Spec.Ops

/-!
# Public API: binary16 and bfloat16 on `BitVec 16`

The secondary formats (PLAN.md, *Scope*): `F16` is IEEE 754 binary16
(`Format.binary16 = ⟨5, 11⟩`) and `BF16` is bfloat16
(`Format.bfloat16 = ⟨8, 8⟩`, the upper half of a binary32).  The
operations mirror the `F32`/`F64` API of `X86Float/API.lean`: `addWith rm a b`
with an explicit rounding mode, returning the flags, and `add a b`, the
nearest-even projection.  Every function is *definitionally* the generic
specification (`X86Float.Spec`) at that format, with the x86 NaN rules
(first NaN operand quieted, default NaN `sign 1, quiet bit`, SSE
`min`/`max` operand forwarding) and the SSE flag rules.

x86-64 has no scalar SSE arithmetic on these formats.  The operations here
are what the SSE rules give at this format: they are *not* models of the
F16C, AVX512-FP16 or AVX512-BF16 instructions (for example, `vcvtph2ps`
raises no denormal-operand flag and `vcvtneps2bf16` treats subnormals as
zero and raises no flags; see `docs/SPEC.md`, §14).

Not provided: integer conversions and `cvtt`, which have no x86
counterpart at these widths (`Spec.ofInt` and `Spec.toInt?` are generic and
can be used directly).

Tested exhaustively against independent oracles: `tests/half`,
`lake exe halftest`, and `tests/ORACLES.md`.
-/

namespace X86Float

/-! ## binary16 operations on `BitVec 16` -/
namespace F16

/-- The format. -/
abbrev fmt : Format := Format.binary16

/-- Addition. -/
def addWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.add fmt rm a b
@[inherit_doc addWith] def add (a b : BitVec 16) : BitVec 16 := (addWith .nearestEven a b).1

/-- Subtraction `a - b`. -/
def subWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.sub fmt rm a b
@[inherit_doc subWith] def sub (a b : BitVec 16) : BitVec 16 := (subWith .nearestEven a b).1

/-- Multiplication. -/
def mulWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.mul fmt rm a b
@[inherit_doc mulWith] def mul (a b : BitVec 16) : BitVec 16 := (mulWith .nearestEven a b).1

/-- Division `a / b`. -/
def divWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.div fmt rm a b
@[inherit_doc divWith] def div (a b : BitVec 16) : BitVec 16 := (divWith .nearestEven a b).1

/-- Square root. -/
def sqrtWith (rm : RoundingMode) (a : BitVec 16) : BitVec 16 × Flags := Spec.sqrt fmt rm a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 16) : BitVec 16 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : BitVec 16) : BitVec 16 × Flags := Spec.fma fmt rm x y z
@[inherit_doc fmaWith] def fma (x y z : BitVec 16) : BitVec 16 := (fmaWith .nearestEven x y z).1

/-- Negation: flip the sign bit. No flags. -/
def neg (a : BitVec 16) : BitVec 16 := Spec.neg fmt a
/-- Absolute value: clear the sign bit. No flags. -/
def abs (a : BitVec 16) : BitVec 16 := Spec.abs fmt a

/-- SSE-style minimum: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : BitVec 16) : BitVec 16 × Flags := Spec.min fmt a b
@[inherit_doc minWith] def min (a b : BitVec 16) : BitVec 16 := (minWith a b).1
/-- SSE-style maximum: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : BitVec 16) : BitVec 16 × Flags := Spec.max fmt a b
@[inherit_doc maxWith] def max (a b : BitVec 16) : BitVec 16 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : BitVec 16) : Spec.Cmp := Spec.cmp fmt a b
/-- `ucomis*`-style comparison and flags (invalid only for SNaN). -/
def ucomi (a b : BitVec 16) : Spec.Cmp × Flags := Spec.ucomi fmt a b
/-- `comis*`-style comparison and flags (invalid for any NaN). -/
def comi (a b : BitVec 16) : Spec.Cmp × Flags := Spec.comi fmt a b
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) of `cmp`. -/
def cmpRflags (a b : BitVec 16) : BitVec 64 := BitVec.ofNat 64 (cmp a b).rflags

/-- IEEE `compareQuietEqual`. -/
def eq (a b : BitVec 16) : Bool := (Spec.eq fmt a b).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : BitVec 16) : Bool := (Spec.lt fmt a b).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : BitVec 16) : Bool := (Spec.le fmt a b).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : BitVec 16) : Bool := (Spec.unordered fmt a b).1

/-- Classification. -/
def cls (a : BitVec 16) : FpClass := Bits.cls (f := fmt) a
def isNaN (a : BitVec 16) : Bool := Bits.isNaN (f := fmt) a
def isSNaN (a : BitVec 16) : Bool := Bits.isSNaN (f := fmt) a
def isQNaN (a : BitVec 16) : Bool := Bits.isQNaN (f := fmt) a
def isInf (a : BitVec 16) : Bool := Bits.isInf (f := fmt) a
def isZero (a : BitVec 16) : Bool := Bits.isZero (f := fmt) a
def isFinite (a : BitVec 16) : Bool := Bits.isFinite (f := fmt) a
def isSubnormal (a : BitVec 16) : Bool := Bits.isSubnormal (f := fmt) a
/-- The rational value of a finite value (`none` for infinities and NaNs). -/
def toRat? (a : BitVec 16) : Option Rat := Bits.toRat? (f := fmt) a

/-- The default NaN (sign 1, quiet bit set, payload 0). -/
def defaultNaN : BitVec 16 := Bits.defaultNaN fmt

/-- Exact widening to binary32; NaNs are quieted with the payload widened. -/
def toF32With (a : BitVec 16) : BitVec 32 × Flags := Spec.convert fmt Format.binary32 .nearestEven a
@[inherit_doc toF32With] def toF32 (a : BitVec 16) : BitVec 32 := (toF32With a).1
/-- Exact widening to binary64; NaNs are quieted with the payload widened. -/
def toF64With (a : BitVec 16) : BitVec 64 × Flags := Spec.convert fmt Format.binary64 .nearestEven a
@[inherit_doc toF64With] def toF64 (a : BitVec 16) : BitVec 64 := (toF64With a).1
/-- Rounding narrowing from binary32; NaNs are quieted with the payload's
low bits dropped. -/
def ofF32With (rm : RoundingMode) (a : BitVec 32) : BitVec 16 × Flags :=
  Spec.convert Format.binary32 fmt rm a
@[inherit_doc ofF32With] def ofF32 (a : BitVec 32) : BitVec 16 := (ofF32With .nearestEven a).1
/-- Rounding narrowing from binary64 (a single rounding, not via binary32). -/
def ofF64With (rm : RoundingMode) (a : BitVec 64) : BitVec 16 × Flags :=
  Spec.convert Format.binary64 fmt rm a
@[inherit_doc ofF64With] def ofF64 (a : BitVec 64) : BitVec 16 := (ofF64With .nearestEven a).1

end F16

/-! ## bfloat16 operations on `BitVec 16` -/
namespace BF16

/-- The format. -/
abbrev fmt : Format := Format.bfloat16

/-- Addition. -/
def addWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.add fmt rm a b
@[inherit_doc addWith] def add (a b : BitVec 16) : BitVec 16 := (addWith .nearestEven a b).1

/-- Subtraction `a - b`. -/
def subWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.sub fmt rm a b
@[inherit_doc subWith] def sub (a b : BitVec 16) : BitVec 16 := (subWith .nearestEven a b).1

/-- Multiplication. -/
def mulWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.mul fmt rm a b
@[inherit_doc mulWith] def mul (a b : BitVec 16) : BitVec 16 := (mulWith .nearestEven a b).1

/-- Division `a / b`. -/
def divWith (rm : RoundingMode) (a b : BitVec 16) : BitVec 16 × Flags := Spec.div fmt rm a b
@[inherit_doc divWith] def div (a b : BitVec 16) : BitVec 16 := (divWith .nearestEven a b).1

/-- Square root. -/
def sqrtWith (rm : RoundingMode) (a : BitVec 16) : BitVec 16 × Flags := Spec.sqrt fmt rm a
@[inherit_doc sqrtWith] def sqrt (a : BitVec 16) : BitVec 16 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `x * y + z`, single rounding, NaN priority `x, y, z`. -/
def fmaWith (rm : RoundingMode) (x y z : BitVec 16) : BitVec 16 × Flags := Spec.fma fmt rm x y z
@[inherit_doc fmaWith] def fma (x y z : BitVec 16) : BitVec 16 := (fmaWith .nearestEven x y z).1

/-- Negation: flip the sign bit. No flags. -/
def neg (a : BitVec 16) : BitVec 16 := Spec.neg fmt a
/-- Absolute value: clear the sign bit. No flags. -/
def abs (a : BitVec 16) : BitVec 16 := Spec.abs fmt a

/-- SSE-style minimum: `a < b ? a : b`, else the second operand unchanged. -/
def minWith (a b : BitVec 16) : BitVec 16 × Flags := Spec.min fmt a b
@[inherit_doc minWith] def min (a b : BitVec 16) : BitVec 16 := (minWith a b).1
/-- SSE-style maximum: `a > b ? a : b`, else the second operand unchanged. -/
def maxWith (a b : BitVec 16) : BitVec 16 × Flags := Spec.max fmt a b
@[inherit_doc maxWith] def max (a b : BitVec 16) : BitVec 16 := (maxWith a b).1

/-- Four-way comparison (`-0 = +0`; NaN is unordered). -/
def cmp (a b : BitVec 16) : Spec.Cmp := Spec.cmp fmt a b
/-- `ucomis*`-style comparison and flags (invalid only for SNaN). -/
def ucomi (a b : BitVec 16) : Spec.Cmp × Flags := Spec.ucomi fmt a b
/-- `comis*`-style comparison and flags (invalid for any NaN). -/
def comi (a b : BitVec 16) : Spec.Cmp × Flags := Spec.comi fmt a b
/-- The RFLAGS value (`ZF PF CF` in place, `OF SF AF` clear) of `cmp`. -/
def cmpRflags (a b : BitVec 16) : BitVec 64 := BitVec.ofNat 64 (cmp a b).rflags

/-- IEEE `compareQuietEqual`. -/
def eq (a b : BitVec 16) : Bool := (Spec.eq fmt a b).1
/-- IEEE `compareSignalingLess`. -/
def lt (a b : BitVec 16) : Bool := (Spec.lt fmt a b).1
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : BitVec 16) : Bool := (Spec.le fmt a b).1
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : BitVec 16) : Bool := (Spec.unordered fmt a b).1

/-- Classification. -/
def cls (a : BitVec 16) : FpClass := Bits.cls (f := fmt) a
def isNaN (a : BitVec 16) : Bool := Bits.isNaN (f := fmt) a
def isSNaN (a : BitVec 16) : Bool := Bits.isSNaN (f := fmt) a
def isQNaN (a : BitVec 16) : Bool := Bits.isQNaN (f := fmt) a
def isInf (a : BitVec 16) : Bool := Bits.isInf (f := fmt) a
def isZero (a : BitVec 16) : Bool := Bits.isZero (f := fmt) a
def isFinite (a : BitVec 16) : Bool := Bits.isFinite (f := fmt) a
def isSubnormal (a : BitVec 16) : Bool := Bits.isSubnormal (f := fmt) a
/-- The rational value of a finite value (`none` for infinities and NaNs). -/
def toRat? (a : BitVec 16) : Option Rat := Bits.toRat? (f := fmt) a

/-- The default NaN (sign 1, quiet bit set, payload 0). -/
def defaultNaN : BitVec 16 := Bits.defaultNaN fmt

/-- Exact widening to binary32; NaNs are quieted with the payload widened. -/
def toF32With (a : BitVec 16) : BitVec 32 × Flags := Spec.convert fmt Format.binary32 .nearestEven a
@[inherit_doc toF32With] def toF32 (a : BitVec 16) : BitVec 32 := (toF32With a).1
/-- Exact widening to binary64; NaNs are quieted with the payload widened. -/
def toF64With (a : BitVec 16) : BitVec 64 × Flags := Spec.convert fmt Format.binary64 .nearestEven a
@[inherit_doc toF64With] def toF64 (a : BitVec 16) : BitVec 64 := (toF64With a).1
/-- Rounding narrowing from binary32; NaNs are quieted with the payload's
low bits dropped. -/
def ofF32With (rm : RoundingMode) (a : BitVec 32) : BitVec 16 × Flags :=
  Spec.convert Format.binary32 fmt rm a
@[inherit_doc ofF32With] def ofF32 (a : BitVec 32) : BitVec 16 := (ofF32With .nearestEven a).1
/-- Rounding narrowing from binary64 (a single rounding, not via binary32). -/
def ofF64With (rm : RoundingMode) (a : BitVec 64) : BitVec 16 × Flags :=
  Spec.convert Format.binary64 fmt rm a
@[inherit_doc ofF64With] def ofF64 (a : BitVec 64) : BitVec 16 := (ofF64With .nearestEven a).1

end BF16

/-! ## Bit examples

Checked by the kernel (`decide +kernel` evaluates the specification), and
also by the independent oracles of `tests/half` (`halftest`). -/
namespace HalfExamples

-- binary16
/-- `1 + 1 = 2`. -/
theorem f16_one_add_one : F16.addWith .nearestEven 0x3C00#16 0x3C00#16 = (0x4000#16, {}) := by
  decide +kernel
/-- `65504 + 16 = 65520` is halfway to `2^16`: overflow to `+∞` (OE, PE). -/
theorem f16_overflow_tie :
    F16.addWith .nearestEven 0x7BFF#16 0x4C00#16 = (0x7C00#16, { overflow := true, precision := true }) := by
  decide +kernel
/-- Toward zero, `65520` truncates to the largest finite value: inexact, but
no overflow, since the result rounded with an unbounded exponent is not
above it. -/
theorem f16_rtz_no_overflow :
    F16.addWith .towardZero 0x7BFF#16 0x4C00#16 = (0x7BFF#16, { precision := true }) := by
  decide +kernel
/-- Half the smallest subnormal ties to `+0`: DE (subnormal operand), UE, PE. -/
theorem f16_min_subnormal_half :
    F16.mulWith .nearestEven 0x0001#16 0x3800#16 =
      (0x0000#16, { denormal := true, underflow := true, precision := true }) := by
  decide +kernel
/-- `1 - 1 = -0` when rounding down. -/
theorem f16_sub_self_down : F16.subWith .down 0x3C00#16 0x3C00#16 = (0x8000#16, {}) := by
  decide +kernel
/-- `√(−0) = −0`. -/
theorem f16_sqrt_neg_zero : F16.sqrtWith .nearestEven 0x8000#16 = (0x8000#16, {}) := by
  decide +kernel
/-- `0 / 0` is the default NaN `0xFE00`, with invalid. -/
theorem f16_zero_div_zero :
    F16.divWith .nearestEven 0x0000#16 0x0000#16 = (0xFE00#16, { invalid := true }) := by
  decide +kernel
/-- `1 / 0 = +∞` with divide-by-zero. -/
theorem f16_one_div_zero :
    F16.divWith .nearestEven 0x3C00#16 0x0000#16 = (0x7C00#16, { divByZero := true }) := by
  decide +kernel
/-- binary32 `2^-14 − 2^-25` rounds up to the smallest normal, but is tiny
with an unbounded exponent: UE and PE (tininess after rounding). -/
theorem f16_ofF32_tiny_after_rounding :
    F16.ofF32With .nearestEven 0x387FE000#32 = (0x0400#16, { underflow := true, precision := true }) := by
  decide +kernel
/-- binary64 `1 + 2^-11` is halfway: ties to even `1.0` in one rounding. -/
theorem f16_ofF64_tie : F16.ofF64With .nearestEven 0x3FF0020000000000#64 = (0x3C00#16, { precision := true }) := by
  decide +kernel
/-- A signalling NaN widens quieted, payload shifted, with invalid. -/
theorem f16_toF32_snan : F16.toF32With 0x7C01#16 = (0x7FC02000#32, { invalid := true }) := by
  decide +kernel
/-- The smallest subnormal widens exactly to `2^-24`, raising DE. -/
theorem f16_toF64_subnormal :
    F16.toF64With 0x0001#16 = (0x3E70000000000000#64, { denormal := true }) := by
  decide +kernel

-- bfloat16
/-- `1 / 3`. -/
theorem bf16_one_div_three : BF16.divWith .nearestEven 0x3F80#16 0x4040#16 = (0x3EAB#16, { precision := true }) := by
  decide +kernel
/-- `√2`. -/
theorem bf16_sqrt_two : BF16.sqrtWith .nearestEven 0x4000#16 = (0x3FB5#16, { precision := true }) := by
  decide +kernel
/-- Twice the largest finite value overflows. -/
theorem bf16_overflow :
    BF16.addWith .nearestEven 0x7F7F#16 0x7F7F#16 = (0x7F80#16, { overflow := true, precision := true }) := by
  decide +kernel
/-- A subnormal tie rounds to even, with UE and PE (no operand is subnormal). -/
theorem bf16_subnormal_tie :
    BF16.mulWith .nearestEven 0x0081#16 0x3F00#16 = (0x0040#16, { underflow := true, precision := true }) := by
  decide +kernel
/-- binary32 `1 + 2^-8` is halfway between two bfloat16 values: ties to even. -/
theorem bf16_ofF32_tie : BF16.ofF32With .nearestEven 0x3F808000#32 = (0x3F80#16, { precision := true }) := by
  decide +kernel
/-- … and `1 + 3·2^-8` ties up to the even neighbour. -/
theorem bf16_ofF32_tie_up : BF16.ofF32With .nearestEven 0x3F818000#32 = (0x3F82#16, { precision := true }) := by
  decide +kernel
/-- A binary32 signalling NaN narrows to a quiet bfloat16 NaN, with invalid. -/
theorem bf16_ofF32_snan : BF16.ofF32With .nearestEven 0x7F800001#32 = (0x7FC0#16, { invalid := true }) := by
  decide +kernel
/-- Widening is the bit shift `a <<< 16`; a subnormal raises DE. -/
theorem bf16_toF32_subnormal : BF16.toF32With 0x0001#16 = (0x00010000#32, { denormal := true }) := by
  decide +kernel

end HalfExamples

end X86Float

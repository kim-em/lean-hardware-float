/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# binary16 and bfloat16 bit examples

The bit examples of `docs/SPEC.md` §14 on the x86 `F16`/`BF16` API,
checked by the kernel (`decide +kernel` evaluates the specification).  The
arithmetic and format-conversion results also agree with the independent
oracles of `tests/half` (`halftest`).  Compiled as part of `lake -d tests
build unittests` (imported by `HardwareFloatTest.Main`).
-/

namespace HardwareFloatTest.HalfExamples
open IEEEFloat X86Float

-- binary16
/-- `1 + 1 = 2`. -/
theorem f16_one_add_one : F16.addWith .nearestEven ⟨0x3C00⟩ ⟨0x3C00⟩ = (⟨0x4000⟩, {}) := by
  decide +kernel
/-- `65504 + 16 = 65520` is halfway to `2^16`: overflow to `+∞` (OE, PE). -/
theorem f16_overflow_tie :
    F16.addWith .nearestEven ⟨0x7BFF⟩ ⟨0x4C00⟩ = (⟨0x7C00⟩, { overflow := true, precision := true }) := by
  decide +kernel
/-- Toward zero, `65520` truncates to the largest finite value: inexact, but
no overflow, since the result rounded with an unbounded exponent is not
above it. -/
theorem f16_rtz_no_overflow :
    F16.addWith .towardZero ⟨0x7BFF⟩ ⟨0x4C00⟩ = (⟨0x7BFF⟩, { precision := true }) := by
  decide +kernel
/-- Half the smallest subnormal ties to `+0`: DE (subnormal operand), UE, PE. -/
theorem f16_min_subnormal_half :
    F16.mulWith .nearestEven ⟨0x0001⟩ ⟨0x3800⟩ =
      (⟨0x0000⟩, { denormal := true, underflow := true, precision := true }) := by
  decide +kernel
/-- `1 - 1 = -0` when rounding down. -/
theorem f16_sub_self_down : F16.subWith .down ⟨0x3C00⟩ ⟨0x3C00⟩ = (⟨0x8000⟩, {}) := by
  decide +kernel
/-- `√(−0) = −0`. -/
theorem f16_sqrt_neg_zero : F16.sqrtWith .nearestEven ⟨0x8000⟩ = (⟨0x8000⟩, {}) := by
  decide +kernel
/-- `0 / 0` is the default NaN `0xFE00`, with invalid. -/
theorem f16_zero_div_zero :
    F16.divWith .nearestEven ⟨0x0000⟩ ⟨0x0000⟩ = (⟨0xFE00⟩, { invalid := true }) := by
  decide +kernel
/-- `1 / 0 = +∞` with divide-by-zero. -/
theorem f16_one_div_zero :
    F16.divWith .nearestEven ⟨0x3C00⟩ ⟨0x0000⟩ = (⟨0x7C00⟩, { divByZero := true }) := by
  decide +kernel
/-- binary32 `2^-14 − 2^-25` rounds up to the smallest normal, but is tiny
with an unbounded exponent: UE and PE (tininess after rounding). -/
theorem f16_ofF32_tiny_after_rounding :
    F16.ofF32With .nearestEven ⟨0x387FE000⟩ = (⟨0x0400⟩, { underflow := true, precision := true }) := by
  decide +kernel
/-- binary64 `1 + 2^-11` is halfway: ties to even `1.0` in one rounding. -/
theorem f16_ofF64_tie : F16.ofF64With .nearestEven ⟨0x3FF0020000000000⟩ = (⟨0x3C00⟩, { precision := true }) := by
  decide +kernel
/-- A signalling NaN widens quieted, payload shifted, with invalid. -/
theorem f16_toF32_snan : F16.toF32With ⟨0x7C01⟩ = (⟨0x7FC02000⟩, { invalid := true }) := by
  decide +kernel
/-- The smallest subnormal widens exactly to `2^-24`, raising DE. -/
theorem f16_toF64_subnormal :
    F16.toF64With ⟨0x0001⟩ = (⟨0x3E70000000000000⟩, { denormal := true }) := by
  decide +kernel

/-- Integer to float: `1`. -/
theorem f16_ofInt32_one : F16.ofInt32With .nearestEven 1 = (⟨0x3C00⟩, {}) := by
  decide +kernel
/-- `-2049` is halfway between `-2048` and `-2050`: ties to even `-2048`. -/
theorem f16_ofInt32_tie : F16.ofInt32With .nearestEven (-2049) = (⟨0xE800⟩, { precision := true }) := by
  decide +kernel
/-- `65520` is halfway to `2^16`: overflow to `+∞` in nearest-even, -/
theorem f16_ofUInt64_overflow :
    F16.ofUInt64With .nearestEven 65520 = (⟨0x7C00⟩, { overflow := true, precision := true }) := by
  decide +kernel
/-- and the largest finite value toward zero. -/
theorem f16_ofUInt64_rtz : F16.ofUInt64With .towardZero 65520 = (⟨0x7BFF⟩, { precision := true }) := by
  decide +kernel
/-- The specification form of float to integer: `+∞` has no value. -/
theorem f16_toInt32_inf : F16.toInt32? ⟨0x7C00⟩ = none := by decide +kernel
/-- `-2.5` truncates to `-2`. -/
theorem f16_toInt32_neg : F16.toInt32? ⟨0xC100⟩ = some (-2) := by decide +kernel
/-- The largest finite value fits `UInt32`; `-1` does not. -/
theorem f16_toUInt32_max : F16.toUInt32? ⟨0x7BFF⟩ = some 65504 := by decide +kernel
theorem f16_toUInt32_neg_one : F16.toUInt32? ⟨0xBC00⟩ = none := by decide +kernel
/-- A NaN has no integer value. -/
theorem f16_toInt64_nan : F16.toInt64? ⟨0x7E00⟩ = none := by decide +kernel

-- bfloat16
/-- `1 / 3`. -/
theorem bf16_one_div_three : BF16.divWith .nearestEven ⟨0x3F80⟩ ⟨0x4040⟩ = (⟨0x3EAB⟩, { precision := true }) := by
  decide +kernel
/-- `√2`. -/
theorem bf16_sqrt_two : BF16.sqrtWith .nearestEven ⟨0x4000⟩ = (⟨0x3FB5⟩, { precision := true }) := by
  decide +kernel
/-- Twice the largest finite value overflows. -/
theorem bf16_overflow :
    BF16.addWith .nearestEven ⟨0x7F7F⟩ ⟨0x7F7F⟩ = (⟨0x7F80⟩, { overflow := true, precision := true }) := by
  decide +kernel
/-- A subnormal tie rounds to even, with UE and PE (no operand is subnormal). -/
theorem bf16_subnormal_tie :
    BF16.mulWith .nearestEven ⟨0x0081⟩ ⟨0x3F00⟩ = (⟨0x0040⟩, { underflow := true, precision := true }) := by
  decide +kernel
/-- binary32 `1 + 2^-8` is halfway between two bfloat16 values: ties to even. -/
theorem bf16_ofF32_tie : BF16.ofF32With .nearestEven ⟨0x3F808000⟩ = (⟨0x3F80⟩, { precision := true }) := by
  decide +kernel
/-- … and `1 + 3·2^-8` ties up to the even neighbour. -/
theorem bf16_ofF32_tie_up : BF16.ofF32With .nearestEven ⟨0x3F818000⟩ = (⟨0x3F82⟩, { precision := true }) := by
  decide +kernel
/-- A binary32 signalling NaN narrows to a quiet bfloat16 NaN, with invalid. -/
theorem bf16_ofF32_snan : BF16.ofF32With .nearestEven ⟨0x7F800001⟩ = (⟨0x7FC0⟩, { invalid := true }) := by
  decide +kernel
/-- Widening is the bit shift `a <<< 16`; a subnormal raises DE. -/
theorem bf16_toF32_subnormal : BF16.toF32With ⟨0x0001⟩ = (⟨0x00010000⟩, { denormal := true }) := by
  decide +kernel

/-- Integer to float: `1`. -/
theorem bf16_ofInt32_one : BF16.ofInt32With .nearestEven 1 = (⟨0x3F80⟩, {}) := by
  decide +kernel
/-- `257` ties to even `256`. -/
theorem bf16_ofUInt32_tie : BF16.ofUInt32With .nearestEven 257 = (⟨0x4380⟩, { precision := true }) := by
  decide +kernel
/-- `2^64 - 1` rounds up to `2^64`, well inside bfloat16's range. -/
theorem bf16_ofUInt64_max : BF16.ofUInt64 0xFFFFFFFFFFFFFFFF = ⟨0x5F80⟩ := by decide +kernel
/-- `-2^63` is exact. -/
theorem bf16_ofInt64_min : BF16.ofInt64 Int64.minValue = ⟨0xDF00⟩ := by decide +kernel
/-- `-0.5` truncates to `0`, which is in range even for an unsigned type. -/
theorem bf16_toUInt32_neg_half : BF16.toUInt32? ⟨0xBF00⟩ = some 0 := by decide +kernel
/-- `2^31` is out of range for `Int32` but not for `Int64`. -/
theorem bf16_toInt32_two_pow_31 : BF16.toInt32? ⟨0x4F00⟩ = none := by decide +kernel
theorem bf16_toInt64_two_pow_31 : BF16.toInt64? ⟨0x4F00⟩ = some 2147483648 := by decide +kernel
/-- `2^64` is out of range for `UInt64`; `2^63` is not. -/
theorem bf16_toUInt64_two_pow_64 : BF16.toUInt64? ⟨0x5F80⟩ = none := by decide +kernel
theorem bf16_toUInt64_two_pow_63 : BF16.toUInt64? ⟨0x5F00⟩ = some 0x8000000000000000 := by decide +kernel

end HardwareFloatTest.HalfExamples

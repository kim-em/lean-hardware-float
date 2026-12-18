/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.DoubleRounding
public import IEEEFloat.Theory.Characterisation
public import X86Float.Theory.Representable
public import IEEEFloat.Theory.RoundBasic
public import IEEEFloat.Spec.Round
public import X86Float.Ref.Correct
public import IEEEFloat.Theory.RoundInterval
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Value
public import X86Float.Spec.Ops
public import X86Float.API.Basic

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Theory.DoubleRounding`; this module has the x86-specific rest. -/

namespace X86Float

/-! ## The non-theorem: two round-to-nearest steps are not one -/

/-- **Double rounding to nearest is not single rounding.**  For the 64-bit integer
`n = 2^60 + 2^36 + 1`, converting to `double` (`cvtsi2sd`) rounds to `2^60 + 2^36`, the
midpoint between the neighbouring floats `2^60` and `2^60 + 2^37`; converting that to `float`
(`cvtsd2ss`) breaks the tie to the even `2^60` (`0x5D800000`).  Converting `n` directly
(`cvtsi2ss`) gives `2^60 + 2^37` (`0x5D800001`), since `n` is above the midpoint. -/
theorem double_rounding_nearest_counterexample :
    F64.toF32 (F64.ofInt64 (0x1000001000000001 : Int64)) = F32.ofBits 0x5D800000#32 ∧
      F32.ofInt64 (0x1000001000000001 : Int64) = F32.ofBits 0x5D800001#32 := by
  constructor <;> decide +kernel

theorem double_rounding_nearest_ne :
    F64.toF32 (F64.ofInt64 (0x1000001000000001 : Int64)) ≠ F32.ofInt64 (0x1000001000000001 : Int64) := by
  rw [double_rounding_nearest_counterexample.1, double_rounding_nearest_counterexample.2]
  decide

end X86Float

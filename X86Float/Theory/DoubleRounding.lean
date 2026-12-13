/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.DoubleRounding
public import X86Float.Theory.Characterisation
public import X86Float.Theory.RoundBasic
public import X86Float.Theory.RoundInterval
public import X86Float.API

@[expose] public section

/-! The pre-split module `X86Float.Theory.DoubleRounding`: its architecture-neutral content is in `IEEEFloat.Theory.DoubleRounding`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
namespace X86Float.Nat
export IEEEFloat.Nat (or_one_eq)
end X86Float.Nat
namespace X86Float
export IEEEFloat (emin_add_emax floor_cell representable_natMul representable_two_pow round_eq_of_low_cell round_eq_of_odd_neighbour round_odd_nat round_odd_nat_shift1)
export IEEEFloat (round_round_odd round_round_odd_of_minQuantumExp sig_even_of_cell_end signed_eq_signRat sub_end)
end X86Float
-- END GENERATED ALIASES

namespace X86Float

/-! ## The non-theorem: two round-to-nearest steps are not one -/

/-- **Double rounding to nearest is not single rounding.**  For the 64-bit integer
`n = 2^60 + 2^36 + 1`, converting to `double` (`cvtsi2sd`) rounds to `2^60 + 2^36`, the
midpoint between the neighbouring floats `2^60` and `2^60 + 2^37`; converting that to `float`
(`cvtsd2ss`) breaks the tie to the even `2^60` (`0x5D800000`).  Converting `n` directly
(`cvtsi2ss`) gives `2^60 + 2^37` (`0x5D800001`), since `n` is above the midpoint. -/
theorem double_rounding_nearest_counterexample :
    F64.toF32 (F64.ofInt64 0x1000001000000001#64) = 0x5D800000#32 ∧
      F32.ofInt64 0x1000001000000001#64 = 0x5D800001#32 := by
  constructor <;> decide +kernel

theorem double_rounding_nearest_ne :
    F64.toF32 (F64.ofInt64 0x1000001000000001#64) ≠ F32.ofInt64 0x1000001000000001#64 := by
  rw [double_rounding_nearest_counterexample.1, double_rounding_nearest_counterexample.2]
  decide

end X86Float

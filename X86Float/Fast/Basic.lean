/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Basic
public import X86Float.Fast.Core
public import X86Float.Spec.Bijection
public import X86Float.Spec.NaN

@[expose] public section

/-! The pre-split module `X86Float.Fast.Basic`: its architecture-neutral content is in `IEEEFloat.Fast.Basic`; the `X86Float` names are aliases (`export`) for the `IEEEFloat` ones. -/

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.Bits.isNaN.eq_1
  have := @IEEEFloat.Bits.isSubnormal.eq_1
  have := @IEEEFloat.Value.isSubnormal.eq_1
  trivial
namespace X86Float.Bits
export IEEEFloat.Bits (isNaN.eq_1 isSubnormal.eq_1)
end X86Float.Bits
namespace X86Float.Fast
export IEEEFloat.Fast (bexpU bexpU_toNat decode_finite finNZ finNZ_spec fracMask_toNat fracU fracU_toNat)
export IEEEFloat.Fast (isNaN_of_finite isSubnormal_of_finite isZero_of_finite maxBE_eq maxBE_toNat ofNat_toNat_bits qexpU qexpU_eq)
export IEEEFloat.Fast (sgnSh_toNat sigU sigU_lt sigU_toNat signU signU_eq subn_eq toNat_lt64)
export IEEEFloat.Fast (toU_toNat width_le)
end X86Float.Fast
namespace X86Float.Value
export IEEEFloat.Value (isSubnormal.eq_1)
end X86Float.Value
-- END GENERATED ALIASES

namespace X86Float
namespace Fast

variable {f : Format}

theorem propagate2_none {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    NaN.propagate [a, b] = none := by
  simp [NaN.propagate, List.find?, ha, hb]

theorem propagate1_none {a : Bits f} (ha : a.isNaN = false) :
    NaN.propagate [a] = none := by
  simp [NaN.propagate, List.find?, ha]

theorem propagate3_none {a b c : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hc : c.isNaN = false) : NaN.propagate [a, b, c] = none := by
  simp [NaN.propagate, List.find?, ha, hb, hc]

end Fast
end X86Float

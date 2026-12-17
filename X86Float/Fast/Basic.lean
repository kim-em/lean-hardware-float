/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Fast.Basic
public import IEEEFloat.Fast.Core
public import IEEEFloat.Fast.Round
public import X86Float.Ref.Correct
public import IEEEFloat.Fast.Log2
public import IEEEFloat.Spec.Bijection
public import IEEEFloat.Spec.Value
public import X86Float.Spec.NaN

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Fast.Basic`; this module has the x86-specific rest. -/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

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

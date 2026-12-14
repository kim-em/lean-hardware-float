/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Value
public import IEEEFloat.Format

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Spec.Value`; this module has the x86-specific rest. -/

namespace X86Float

/-- QNaN floating-point indefinite, the x86 default NaN: sign 1, quiet bit
set, payload 0. -/
def Value.defaultNaN (f : Format) : Value f := .nan true (Value.quietBit f)

/-- The x86 default NaN encoding. -/
def Bits.defaultNaN (f : Format) : Bits f := encode (Value.defaultNaN f)

end X86Float


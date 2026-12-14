/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.ConvertCorrect
public import X86Float.Literal.Convert
public import X86Float.Literal.RoundNatCorrect

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Literal.ConvertCorrect`; this module has the x86-specific rest. -/


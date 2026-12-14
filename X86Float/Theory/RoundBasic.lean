/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.RoundBasic
public import X86Float.Spec.Round
public import X86Float.Ref.Correct

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Theory.RoundBasic`; this module has the x86-specific rest. -/


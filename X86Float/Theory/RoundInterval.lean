/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Theory.RoundInterval
public import X86Float.Spec.Round
public import X86Float.Spec.Bijection
public import X86Float.Spec.Ops

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Theory.RoundInterval`; this module has the x86-specific rest. -/


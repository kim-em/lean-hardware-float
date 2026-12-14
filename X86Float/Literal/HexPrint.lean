/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.HexPrint
public import X86Float.Literal.Digits
public import X86Float.Literal.Value
public import X86Float.Theory.RoundInterval

open IEEEFloat

@[expose] public section

/-! The architecture-neutral part is in `IEEEFloat.Literal.HexPrint`; this module has the x86-specific rest. -/


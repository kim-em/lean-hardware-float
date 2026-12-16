/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.PC.Basic
public import X86Float.X87.CsimpPC

@[expose] public section

/-!
# x87 precision control, with its hooks

The definitions are in `X86Float/X87/PC/Basic.lean`; this module adds their
`@[csimp]` hooks (`X86Float/X87/CsimpPC.lean`), so code that imports
`X86Float.X87.PC` is compiled through the fast implementation.
-/

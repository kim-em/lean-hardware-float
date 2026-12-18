/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.API.Basic
public import X86Float.X87.Fast.Csimp

/-!
# Public API: the x87 instructions on `X87.Ext`, with their hooks

The definitions are in `X86Float/X87/API/Basic.lean`; this module adds the
`@[csimp]` hooks (`X86Float/X87/Fast/Csimp.lean`), so that code importing only
`X86Float.X87.API` compiles every operation to the fast implementation.
-/

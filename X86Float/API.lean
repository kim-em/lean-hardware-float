/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.API.Basic
public import X86Float.Fast.Csimp

/-!
# Public API: binary32 and binary64, with their hooks

The definitions are in `X86Float/API/Basic.lean`; this module adds the
`@[csimp]` hooks (`X86Float/Fast/Csimp.lean`), so that code importing only
`X86Float.API` compiles every operation to the fast implementation.
-/

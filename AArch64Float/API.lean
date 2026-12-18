/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.API.Basic
public import AArch64Float.Csimp

/-!
# Public API: A64 half, single and double precision, with their hooks

The definitions are in `AArch64Float/API/Basic.lean`; this module adds the
`@[csimp]` hooks (`AArch64Float/Csimp.lean`), so that code importing only
`AArch64Float.API` compiles every operation to the fast implementation.
-/

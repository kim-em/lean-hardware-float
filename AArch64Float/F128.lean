/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Policy
public import AArch64Float.F128.Basic
public import AArch64Float.F128.Csimp

@[expose] public section

/-!
# binary128, C's `long double` on AArch64 (milestone 21)

The observed policy of the soft-float routines (`AArch64Float/F128/Policy.lean`)
and the operations on `BitVec 128` (`AArch64Float/F128/Basic.lean`), with
their `@[csimp]` hooks, so that code importing only `AArch64Float.F128`
compiles every operation to the fast implementation.
-/

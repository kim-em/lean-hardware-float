/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIHalf.Basic
public import X86Float.Fast.CsimpHalf

/-!
# Public API: binary16 and bfloat16, with their hooks

The definitions are in `X86Float/APIHalf/Basic.lean`; this module adds the
`@[csimp]` hooks (`X86Float/Fast/CsimpHalf.lean`), so that code importing
only `X86Float.APIHalf` compiles every operation to the fast implementation.
-/

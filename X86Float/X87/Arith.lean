/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Arith.Basic
public import X86Float.X87.Spec
public import X86Float.X87.CsimpArith

@[expose] public section

/-!
# x87 extended: arithmetic and comparisons, with their hooks

The definitions are in `X86Float/X87/Arith/Basic.lean`; this module adds
their `@[csimp]` hooks (`X86Float/X87/CsimpArith.lean`) and those of the
conversions (`X86Float.X87.Spec`), so code that imports only
`X86Float.X87.Arith` is compiled through the fast implementation.
-/

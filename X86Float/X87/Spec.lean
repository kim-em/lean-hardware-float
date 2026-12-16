/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Basic
public import X86Float.X87.Csimp

@[expose] public section

/-!
# x87 extended: encodings, classification and conversions, with their hooks

The definitions are in `X86Float/X87/Spec/Basic.lean`; this module adds
their `@[csimp]` hooks (`X86Float/X87/Csimp.lean`), so code that imports
only `X86Float.X87.Spec` is compiled through the fast implementation.
-/

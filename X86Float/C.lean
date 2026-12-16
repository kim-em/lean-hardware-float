/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.Fast.C

@[expose] public section

/-!
# The C view (C11 Annex F), with its compiler hooks

The definitions of `C.Double` and `C.Single` are in `X86Float/C/Basic.lean`;
this module adds their `@[csimp]` hooks (`X86Float/Fast/C.lean`), so code
that imports only `X86Float.C` is compiled through the fast implementation
and never runs the specification.
-/

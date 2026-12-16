/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Exec.Basic
public import X86Float.X87.CsimpExec

@[expose] public section

/-!
# x87 instructions under the full control word, with their hooks

The definitions are in `X86Float/X87/Exec/Basic.lean`; this module adds
their `@[csimp]` hooks (`X86Float/X87/CsimpExec.lean`), so code that
imports `X86Float.X87.Exec` is compiled through the fast implementation.
-/

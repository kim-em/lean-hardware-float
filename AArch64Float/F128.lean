/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Policy
public import AArch64Float.F128.Basic
public import AArch64Float.F128.Fast.Csimp
public import AArch64Float.F128.RoundInt
public import AArch64Float.F128.Theory
public import AArch64Float.F128.Literal.API
public import AArch64Float.F128.Literal.Print

@[expose] public section

/-!
# binary128, C's `long double` on AArch64

The observed policy of the soft-float routines (`AArch64Float/F128/Policy.lean`),
the operations on the value type `IEEEFloat.F128` (`AArch64Float/F128/Basic.lean`)
and their theory (`AArch64Float/F128/Theory.lean`), with their `@[csimp]` hooks, so
that code importing only `AArch64Float.F128` compiles every operation to the
fast implementation; `L`-suffix literals (`AArch64Float/F128/Literal/API.lean`)
and hex and shortest decimal printing (`AArch64Float/F128/Literal/Print.lean`).
-/

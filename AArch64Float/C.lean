/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import AArch64Float.C.Fast
public import AArch64Float.CmpPred
public import AArch64Float.C.LongDouble

open IEEEFloat

@[expose] public section

/-!
# The C view on AArch64

The definitions (`AArch64Float/C/Basic.lean`) and the `@[csimp]` hooks of
the C-view functions that are not API calls (`AArch64Float/C/Fast.lean`),
and the comparison with a predicate argument (`AArch64Float/CmpPred.lean`,
`C.Double.cmpPred`, `C.Single.cmpPred`), and `long double`
(`AArch64Float/C/LongDouble.lean`, `C.LongDouble`, binary128), so that a downstream module importing only `AArch64Float.C` compiles every
C-view call to the implementation.
-/

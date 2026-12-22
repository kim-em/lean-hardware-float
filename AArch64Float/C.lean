/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Basic
public import AArch64Float.CmpPred
public import AArch64Float.C.LongDouble
public import AArch64Float.C.Printf
public import AArch64Float.C.Round

open IEEEFloat

@[expose] public section

/-!
# The C view on AArch64

The definitions (`AArch64Float/C/Basic.lean`, compiled through the hooks of
the API and of the target-independent part `IEEEFloat/C/Types.lean`), the comparison with a predicate argument (`AArch64Float/CmpPred.lean`,
`C.Double.cmpPred`, `C.Single.cmpPred`), and `long double`
(`AArch64Float/C/LongDouble.lean`, `C.LongDouble`, binary128), and the
`printf` conversions (`AArch64Float/C/Printf.lean`, `C.formatDouble` and
its siblings), so that a downstream module importing only `AArch64Float.C` compiles every
C-view call to the implementation.
-/

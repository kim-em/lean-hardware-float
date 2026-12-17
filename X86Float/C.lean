/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.C.Basic
public import X86Float.Fast.C
public import X86Float.CmpPred
public import X86Float.C.LongDouble

/-!
# The C view (C11 Annex F), with its compiler hooks

The definitions of `C.Double` and `C.Single` (`X86Float/C/Basic.lean`) and
their `@[csimp]` hooks (`X86Float/Fast/C.lean`), the comparison with a
predicate argument (`X86Float/CmpPred.lean`, `C.Double.cmpPred`,
`C.Single.cmpPred`), and `long double` (`X86Float/C/LongDouble.lean`,
`C.LongDouble`, the x87 format), so that a downstream module importing only
`X86Float.C` compiles every C-view call to the implementation and never runs
the specification.
-/

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

@[expose] public section

/-!
# AArch64Float: the AArch64 layer (skeleton)

The A64 scalar floating-point instructions will be specified here (PLAN.md,
milestones 11–16) as the generic operations of the core
(`IEEEFloat.Spec.add` and the rest) at an AArch64 `IEEEFloat.Policy`,
following the Arm Architecture Reference Manual's pseudocode: NaN selection
`FPProcessNaNs`/`FPProcessNaNs3` (signalling before quiet; the fused order
`Va, Vn, Vm`), the default NaN with sign 0, `0 × ∞ + qNaN` invalid, tininess
before rounding, `FZ`/`FZ16` input and output flushing, `DN` inside NaN
processing, and saturating float-to-integer conversions.  The policy will
be a function of the modelled FPCR (`RMode`, `FZ`, `FZ16`, `DN`, `AHP`).

Nothing is defined yet.
-/

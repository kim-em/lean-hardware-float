/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import IEEEFloat

/-!
# A negative case for the audit's check of compiler substitutions

A `scoped` `@[csimp]` rule that replaces an ordinary function by a bridge
definition (`IEEEFloat.Spec.Cmp.toOrdering`, in `IEEEFloat/Core/Compare.lean`).  It is not in the active `@[csimp]` map
after import, yet a caller that opens the namespace compiles to the bridge.
`HardwareFloatTest.AuditCsimpCheck` requires `csimpProblems` to report it.  A global
`@[csimp]` onto host float arithmetic (`slowAdd` to `hostAdd`) must be reported
too, and permitted only when the pair is an approved native substitution.  Test
code only.
-/

namespace HardwareFloatTest.AuditFixture

open IEEEFloat

/-- An ordinary function, defined as the bridge's `Spec.Cmp.toOrdering`. -/
def slowToOrdering (c : Spec.Cmp) : Option Ordering := Spec.Cmp.toOrdering c

theorem slowToOrdering_eq_toOrdering : @slowToOrdering = @Spec.Cmp.toOrdering := rfl

attribute [scoped csimp] slowToOrdering_eq_toOrdering

/-- Host float arithmetic, standing in for a native entry point. -/
def hostAdd (a b : BitVec 64) : BitVec 64 :=
  (Float.ofBits (.ofBitVec a) + Float.ofBits (.ofBitVec b)).toBits.toBitVec

/-- An ordinary function, defined as `hostAdd`. -/
def slowAdd (a b : BitVec 64) : BitVec 64 := hostAdd a b

theorem slowAdd_eq_hostAdd : @slowAdd = @hostAdd := rfl

/- A global `@[csimp]` onto the host.  `HardwareFloatTest.AuditCsimpCheck` requires
`csimpProblems` to report it, unless `slowAdd` to `hostAdd` is given as an approved
native substitution. -/
attribute [csimp] slowAdd_eq_hostAdd

end HardwareFloatTest.AuditFixture

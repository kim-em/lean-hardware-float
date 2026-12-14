/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import IEEEFloat

/-!
# A negative case for the audit's check of compiler substitutions

A `scoped` `@[csimp]` rule that replaces an ordinary function by a bridge
definition (`IEEEFloat.Core.canon`).  It is not in the active `@[csimp]` map
after import, yet a caller that opens the namespace compiles to the bridge.
`X86FloatTest.AuditCsimpCheck` requires `csimpProblems` to report it.  Test
code only.
-/

namespace X86FloatTest.AuditFixture

open IEEEFloat

/-- An ordinary function, defined as the bridge's `canon`. -/
def slowCanon {f : Format} (b : Bits f) : Bits f := Core.canon b

theorem slowCanon_eq_canon : @slowCanon = @Core.canon := rfl

attribute [scoped csimp] slowCanon_eq_canon

end X86FloatTest.AuditFixture

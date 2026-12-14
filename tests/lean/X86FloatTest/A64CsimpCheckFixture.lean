/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import IEEEFloat

open IEEEFloat

/-!
# A negative case for `A64CsimpCheck`

`slowHelper` has a name inside the implementation's namespace but calls the
specification; `caller` calls it.  The audit's walk must report the
specification call behind the helper (it would be missed if the walk
stopped at the first implementation-named callee).  Test code only.
-/

namespace AArch64Float.Fast.AuditFixture

/-- Not `@[inline]`, so that `caller` calls it. -/
@[noinline] def slowHelper (a : BitVec 64) : Option Int :=
  IEEEFloat.Spec.toInt? IEEEFloat.Format.binary64 0 100 a

def caller (a : BitVec 64) : Option Int := slowHelper a

end AArch64Float.Fast.AuditFixture

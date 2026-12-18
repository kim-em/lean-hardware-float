/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import AArch64Float.C.LongDouble.Basic

/-!
# Negative cases for `F128CsimpCheck`

This module imports `AArch64Float.F128.Basic` without the hooks of
`AArch64Float/F128/Fast/Csimp.lean`, so `noHook` is compiled against the
definition of `F128.add`, which runs the specification.  `slowHelper` has a
name inside the fast implementation's namespace but calls the
specification, and `behindHelper` calls it.  `F128CsimpCheck` must report
both: a missing hook, and a rational call behind an integer-named helper.
`noHookC` calls the C view's `fminl` without the hooks of
`AArch64Float/C/LongDouble/Fast.lean`: the generic `IEEEFloat.C.fmin`, which
decodes, and the unhooked comparison; the check must report it too.
Test code only.
-/

public section

namespace AArch64Float.F128.Fast.AuditFixture

/-- Not `@[inline]`, so that `behindHelper` calls it. -/
@[noinline] def slowHelper (a b : BitVec 128) : BitVec 128 :=
  (IEEEFloat.Spec.add AArch64Float.F128.f128Policy AArch64Float.F128.fmt .nearestEven a b).1

def behindHelper (a b : BitVec 128) : BitVec 128 := slowHelper a b

end AArch64Float.F128.Fast.AuditFixture

namespace HardwareFloatTest.F128CsimpFixture

def noHook (a b : IEEEFloat.F128) : IEEEFloat.F128 := AArch64Float.F128.add a b

def noHookC (a b : IEEEFloat.F128) : IEEEFloat.F128 := AArch64Float.C.LongDouble.fmin a b

end HardwareFloatTest.F128CsimpFixture

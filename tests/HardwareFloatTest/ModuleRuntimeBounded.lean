/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bounded

/-!
# Compiled string-to-bits conversion under the narrow `import IEEEFloat.Literal.Bounded`

An ordinary definition in a `module` that imports only
`IEEEFloat.Literal.Bounded`, without the Clinger fast path.  When this file
is compiled, `Literal.parseToBits` is replaced by the bounded
scan-and-convert `Literal.parseToBitsImpl` (`parseToBits_eq_impl`), which
never reads a long significand into one integer.
`HardwareFloatTest.RuntimeCheck` times it on a 300000-digit significand,
and `HardwareFloatTest/LiteralCsimpCheck.lean` (run by `scripts/audit.sh`)
checks on its compiled code that it calls `parseToBitsImpl` and never the
exact `parseToBits`.  Test code only.
-/

public section

namespace HardwareFloatTest.ModuleRuntimeBounded

open IEEEFloat

def parseToBits64 (s : String) : Except ParseError (Bits Format.binary64 × Flags) :=
  Literal.parseToBits Format.binary64 .nearestEven s

end HardwareFloatTest.ModuleRuntimeBounded

end

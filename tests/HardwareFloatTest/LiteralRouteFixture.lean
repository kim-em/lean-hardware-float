/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Clinger

/-!
# Negative case for the Clinger routing walk

`slowBefore` parses like the AArch64 binary64 parser but converts with
`LitConv.DLit.toBitsBefore`, whose body (`IEEEFloat/Literal/Tiny.lean`) was
compiled before the Clinger `@[csimp]` lemmas and so runs the exact quotient.
The routing walk of `LiteralCsimpCheck.lean` must report it.  Test code only.
-/

public section

namespace HardwareFloatTest.LiteralRouteFixture

open IEEEFloat

@[noinline] def slowBefore (s : String) : Except ParseError (BitVec 64 × Flags) := do
  let l ← parseCFloatDs s
  pure (IEEEFloat.LitConv.DLit.toBitsBefore Format.binary64 .nearestEven l)

end HardwareFloatTest.LiteralRouteFixture

end

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Convert

/-!
# Negative cases for the degenerate-format guard

Two variants of `IEEEFloat.LitConv.ofDecimalImpl` that the routing walks of
`LiteralCsimpCheck.lean` and `F128CsimpCheck.lean` must report: `ratInWF`
rounds the exact rational in the well-formed branch, and `swapped` calls the
degenerate worker there (the branches exchanged).  `DegenGuard.lean` must not
find the guard in either.  Test code only.
-/

public section

namespace HardwareFloatTest.DegenGuardFixture

open IEEEFloat IEEEFloat.LitConv

@[noinline] def ratInWF (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  if wfB f then roundBits f rm ((m : Rat) * (10 : Rat) ^ e) else ofDecimalDegen f rm m e

@[noinline] def swapped (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  if wfB f then ofDecimalDegen f rm m e else ofDecimalWF f rm m e

end HardwareFloatTest.DegenGuardFixture

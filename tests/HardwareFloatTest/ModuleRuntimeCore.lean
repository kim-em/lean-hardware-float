/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

/-!
# Compiled literal conversion from a downstream `module` of the core

Ordinary definitions in a `module` that imports only `IEEEFloat`.  When this
file is compiled, the core's `@[csimp]` lemmas replace `ofDecimal` and
`ofHex` by their bounded implementations; `CLiteral.toBits` is compiled in
the core after them, and `Literal.parseToBits` runs the bounded
scan-and-convert, which never reads a long significand into one integer.  `HardwareFloatTest.RuntimeCheck` times these on written
exponents far outside every format's range.
-/

public section

namespace HardwareFloatTest.ModuleRuntimeCore

open IEEEFloat

def toBits64 (l : CLiteral) : Bits Format.binary64 × Flags := l.toBits Format.binary64 .nearestEven
def ofDecimal64 (m : Nat) (e : Int) : Bits Format.binary64 × Flags :=
  ofDecimal Format.binary64 .nearestEven m e
def ofHex64 (m : Nat) (e : Int) : Bits Format.binary64 × Flags :=
  ofHex Format.binary64 .nearestEven m e
def parseToBits64 (s : String) : Except ParseError (Bits Format.binary64 × Flags) :=
  Literal.parseToBits Format.binary64 .nearestEven s

end HardwareFloatTest.ModuleRuntimeCore

end

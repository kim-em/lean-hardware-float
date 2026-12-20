/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat

/-!
# Compiled generic shortest printing under `import IEEEFloat`

Ordinary definitions in a downstream `module` that call the generic printer
`Literal.toShortestDecimal` at binary64, x87 and binary128.
`HardwareFloatTest/LiteralCsimpCheck.lean` (run by `scripts/audit.sh`)
checks on their compiled code that they reach the search `shortestCoreInc`
and never the rational `shortestCore`.  Test code only.
-/

public section

namespace HardwareFloatTest.LiteralPrintProbe

open IEEEFloat

def generic64 (b : Bits Format.binary64) : String := Literal.toShortestDecimal Format.binary64 b

def genericX87 (b : Bits Format.x87) : String := Literal.toShortestDecimal Format.x87 b

def generic128 (b : Bits Format.binary128) : String := Literal.toShortestDecimal Format.binary128 b

end HardwareFloatTest.LiteralPrintProbe

end

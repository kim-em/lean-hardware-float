/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Policy

/-!
# Compiled callers of the x87 entry points under `import X86Float.X87.Policy`

A downstream `module` that imports only `X86Float.X87.Policy` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake env lean --run tests/lean/X86FloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

namespace X86FloatTest.X87ProbePolicy

def «p_X86Float_X87_nanRank» := @X86Float.X87.nanRank
def «p_X86Float_X87_nanWins» := @X86Float.X87.nanWins
def «p_X86Float_X87_propagate» := @X86Float.X87.propagate

end X86FloatTest.X87ProbePolicy

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float

open IEEEFloat

/-!
# Compiled API calls from a downstream `module`

Ordinary (non-`meta`) definitions in a `module` that imports only
`X86Float`, as a consumer's runtime code would be.  When this file is
compiled, the `@[csimp]` hooks visible through `import X86Float` replace each
API call by the fast implementation.  `X86FloatTest.RuntimeCheck` (run by
`lake test`) calls these wrappers and fails if one of them runs at the speed
of the reference implementation or the specification instead.
-/

public section

namespace X86FloatTest.ModuleRuntime

open X86Float

def add64 (a b : BitVec 64) : BitVec 64 := F64.add a b
def addEnv64 (a b : BitVec 64) : Outcome (BitVec 64) := F64.addEnv Env.default a b
def fma64 (x y z : BitVec 64) : BitVec 64 := F64.fma x y z
def sqrt32 (a : BitVec 32) : BitVec 32 := F32.sqrt a
def cAdd64 (a b : BitVec 64) : BitVec 64 := C.Double.add a b
def cFmin64 (a b : BitVec 64) : BitVec 64 := C.Double.fmin a b
def toBits64 (l : CLiteral) : Bits Format.binary64 × Flags := l.toBits Format.binary64 .nearestEven
def ofDecimal64 (m : Nat) (e : Int) : Bits Format.binary64 × Flags :=
  ofDecimal Format.binary64 .nearestEven m e

end X86FloatTest.ModuleRuntime

end

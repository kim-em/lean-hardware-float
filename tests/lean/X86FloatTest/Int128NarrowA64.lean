/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C.Int128

open IEEEFloat

/-!
# Compiled 128-bit conversions under the narrow import `AArch64Float.C.Int128`

A downstream `module` that imports only `AArch64Float.C.Int128`.
`tests/lean/X86FloatTest/Int128CsimpCheck.lean` (run by `scripts/audit.sh`)
requires each definition here to compile to the fast integer
implementation, never the specification, `Rat` or the reference.  Test code
only.
-/

public section

namespace X86FloatTest.Int128NarrowA64

open AArch64Float

def cSofUInt128 (n : BitVec 128) : BitVec 32 := C.Single.ofUInt128 n
def cSofInt128 (n : BitVec 128) : BitVec 32 := C.Single.ofInt128 n
def cDofUInt128 (n : BitVec 128) : BitVec 64 := C.Double.ofUInt128 n
def cDofInt128 (n : BitVec 128) : BitVec 64 := C.Double.ofInt128 n

end X86FloatTest.Int128NarrowA64

end

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# Negative cases for the audit's integer-only boundary

`X86FloatTest.NativeCheck fixture` runs `nativeBoundaryProblems` on this
module and requires exactly these reports: `F64.addWith`, an excluded name
whose compiled code calls the rewritten `F64.add` and so reaches
`Native.F64.add`; and `F64.mulWith`, whose own code is the integer
implementation but whose active `@[csimp]` substitution (`mulHost`) reaches
`Native.F64.mul`.  `F64.subWith` (the integer implementation) and `addOk` (not
an excluded name) must not be reported.  Test code only.
-/

namespace X86FloatTest.NativeBoundary

def F64.addWith (a b : BitVec 64) : BitVec 64 := X86Float.F64.add a b

def F64.subWith (a b : BitVec 64) : BitVec 64 := (X86Float.F64.subWith .nearestEven a b).1

def addOk (a b : BitVec 64) : BitVec 64 := X86Float.F64.add a b

def F64.mulWith (a b : BitVec 64) : BitVec 64 := (X86Float.F64.mulWith .nearestEven a b).1

def mulHost (a b : BitVec 64) : BitVec 64 := X86Float.F64.mul a b

@[csimp] theorem mulWith_eq_mulHost : @F64.mulWith = @mulHost := rfl

end X86FloatTest.NativeBoundary

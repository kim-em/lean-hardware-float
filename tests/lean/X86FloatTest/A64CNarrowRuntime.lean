/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.C

open IEEEFloat

/-!
# Compiled C-view calls under the narrow import

Ordinary definitions in a `module` that imports only `AArch64Float.C`, as a
downstream C semantics might.  `X86FloatTest/A64CsimpCheck.lean` (run by
`scripts/audit.sh`) walks their compiled code and requires that each reaches
the implementation and never the specification: the hooks of
`AArch64Float/C/Fast.lean` must be visible through this import.
-/

public section

namespace X86FloatTest.A64CNarrowRuntime

open AArch64Float

def dToInt32 (a : BitVec 64) : Option Int32 := C.Double.toInt32? a
def dToInt64 (a : BitVec 64) : Option Int64 := C.Double.toInt64? a
def dToUInt32 (a : BitVec 64) : Option UInt32 := C.Double.toUInt32? a
def dToUInt64 (a : BitVec 64) : Option UInt64 := C.Double.toUInt64? a
def dSignbit (a : BitVec 64) : Bool := C.Double.signbit a
def dIsnan (a : BitVec 64) : Bool := C.Double.isnan a
def dIsinf (a : BitVec 64) : Bool := C.Double.isinf a
def dIsfinite (a : BitVec 64) : Bool := C.Double.isfinite a
def dIsnormal (a : BitVec 64) : Bool := C.Double.isnormal a
def dFpclassify (a : BitVec 64) : C.FpCategory := C.Double.fpclassify a
def dNeg (a : BitVec 64) : BitVec 64 := C.Double.neg a
def dFabs (a : BitVec 64) : BitVec 64 := C.Double.fabs a
def dAdd (a b : BitVec 64) : BitVec 64 := C.Double.add a b
def sToInt32 (a : BitVec 32) : Option Int32 := C.Single.toInt32? a
def sToUInt64 (a : BitVec 32) : Option UInt64 := C.Single.toUInt64? a
def sIsnan (a : BitVec 32) : Bool := C.Single.isnan a
def sFpclassify (a : BitVec 32) : C.FpCategory := C.Single.fpclassify a
def sIsnormal (a : BitVec 32) : Bool := C.Single.isnormal a
def sFabs (a : BitVec 32) : BitVec 32 := C.Single.fabs a
def dCmpPred (p : IEEEFloat.CmpPred) (a b : BitVec 64) : Bool := C.Double.cmpPred p a b
def sCmpPred (p : IEEEFloat.CmpPred) (a b : BitVec 32) : Bool := C.Single.cmpPred p a b

end X86FloatTest.A64CNarrowRuntime

end

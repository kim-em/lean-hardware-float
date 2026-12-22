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
downstream C semantics might.  `HardwareFloatTest/A64CsimpCheck.lean` (run by
`scripts/audit.sh`) walks their compiled code and requires that each reaches
the implementation and never the specification: the hooks of the API
and of `IEEEFloat/C/Types.lean` must be visible through this import.
-/

public section

namespace HardwareFloatTest.A64CNarrowRuntime

open AArch64Float

def dToInt32 (a : C.Double.T) : Option Int32 := C.Double.toInt32? a
def dToInt64 (a : C.Double.T) : Option Int64 := C.Double.toInt64? a
def dToUInt32 (a : C.Double.T) : Option UInt32 := C.Double.toUInt32? a
def dToUInt64 (a : C.Double.T) : Option UInt64 := C.Double.toUInt64? a
def dSignbit (a : C.Double.T) : Bool := C.Double.signbit a
def dIsnan (a : C.Double.T) : Bool := C.Double.isnan a
def dIsinf (a : C.Double.T) : Bool := C.Double.isinf a
def dIsfinite (a : C.Double.T) : Bool := C.Double.isfinite a
def dIsnormal (a : C.Double.T) : Bool := C.Double.isnormal a
def dFpclassify (a : C.Double.T) : C.FpCategory := C.Double.fpclassify a
def dNeg (a : C.Double.T) : C.Double.T := C.Double.neg a
def dFabs (a : C.Double.T) : C.Double.T := C.Double.fabs a
def dAdd (a b : C.Double.T) : C.Double.T := C.Double.add a b
def sToInt32 (a : C.Single.T) : Option Int32 := C.Single.toInt32? a
def sToUInt64 (a : C.Single.T) : Option UInt64 := C.Single.toUInt64? a
def sIsnan (a : C.Single.T) : Bool := C.Single.isnan a
def sFpclassify (a : C.Single.T) : C.FpCategory := C.Single.fpclassify a
def sIsnormal (a : C.Single.T) : Bool := C.Single.isnormal a
def sFabs (a : C.Single.T) : C.Single.T := C.Single.fabs a
def dCmpPred (p : IEEEFloat.CmpPred) (a b : C.Double.T) : Bool := C.Double.cmpPred p a b
def sCmpPred (p : IEEEFloat.CmpPred) (a b : C.Single.T) : Bool := C.Single.cmpPred p a b

def dFmod (a b : C.Double.T) : C.Double.T := C.Double.fmod a b
def dRemquo (a b : C.Double.T) : C.Double.T × Int := C.Double.remquo a b
def dFrexp (a : C.Double.T) : C.Double.T × Int := C.Double.frexp a
def dScalbn (a : C.Double.T) (n : Int32) : C.Double.T := C.Double.scalbn a n
def dIlogb (a : C.Double.T) : Int32 := C.Double.ilogb a
def dNextafter (a b : C.Double.T) : C.Double.T := C.Double.nextafter a b
def dFdim (a b : C.Double.T) : C.Double.T := C.Double.fdim a b
def sRemainder (a b : C.Single.T) : C.Single.T := C.Single.remainder a b
def sLogb (a : C.Single.T) : C.Single.T := C.Single.logb a
def sNexttoward (a : C.Single.T) (b : IEEEFloat.F128) : C.Single.T := C.Single.nexttoward a b
end HardwareFloatTest.A64CNarrowRuntime

end

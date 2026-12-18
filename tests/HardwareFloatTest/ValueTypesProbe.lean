/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Types

/-!
# Compiled callers of the value types' neutral functions

A downstream `module` that imports only `IEEEFloat.Types` and calls each
architecture-neutral function of `F16`, `BF16`, `F32`, `F64` and `F128`
once, one definition per function.  `HardwareFloatTest/ValueTypesCsimpCheck.lean` walks
the compiled code of each one.  Test code only.
-/

public section

namespace HardwareFloatTest.ValueTypesProbe

open IEEEFloat

namespace F16

abbrev T := IEEEFloat.F16

def p_cls (a : T) : FpClass := a.cls
def p_isNaN (a : T) : Bool := a.isNaN
def p_isSNaN (a : T) : Bool := a.isSNaN
def p_isQNaN (a : T) : Bool := a.isQNaN
def p_isInf (a : T) : Bool := a.isInf
def p_isZero (a : T) : Bool := a.isZero
def p_isFinite (a : T) : Bool := a.isFinite
def p_isSubnormal (a : T) : Bool := a.isSubnormal
def p_isNormal (a : T) : Bool := a.isNormal
def p_sign (a : T) : Bool := a.sign
def p_toRat? (a : T) : Option Rat := a.toRat?
def p_neg (a : T) : T := a.neg
def p_abs (a : T) : T := a.abs

end F16

namespace BF16

abbrev T := IEEEFloat.BF16

def p_cls (a : T) : FpClass := a.cls
def p_isNaN (a : T) : Bool := a.isNaN
def p_isSNaN (a : T) : Bool := a.isSNaN
def p_isQNaN (a : T) : Bool := a.isQNaN
def p_isInf (a : T) : Bool := a.isInf
def p_isZero (a : T) : Bool := a.isZero
def p_isFinite (a : T) : Bool := a.isFinite
def p_isSubnormal (a : T) : Bool := a.isSubnormal
def p_isNormal (a : T) : Bool := a.isNormal
def p_sign (a : T) : Bool := a.sign
def p_toRat? (a : T) : Option Rat := a.toRat?
def p_neg (a : T) : T := a.neg
def p_abs (a : T) : T := a.abs

end BF16

namespace F32

abbrev T := IEEEFloat.F32

def p_cls (a : T) : FpClass := a.cls
def p_isNaN (a : T) : Bool := a.isNaN
def p_isSNaN (a : T) : Bool := a.isSNaN
def p_isQNaN (a : T) : Bool := a.isQNaN
def p_isInf (a : T) : Bool := a.isInf
def p_isZero (a : T) : Bool := a.isZero
def p_isFinite (a : T) : Bool := a.isFinite
def p_isSubnormal (a : T) : Bool := a.isSubnormal
def p_isNormal (a : T) : Bool := a.isNormal
def p_sign (a : T) : Bool := a.sign
def p_toRat? (a : T) : Option Rat := a.toRat?
def p_neg (a : T) : T := a.neg
def p_abs (a : T) : T := a.abs

end F32

namespace F64

abbrev T := IEEEFloat.F64

def p_cls (a : T) : FpClass := a.cls
def p_isNaN (a : T) : Bool := a.isNaN
def p_isSNaN (a : T) : Bool := a.isSNaN
def p_isQNaN (a : T) : Bool := a.isQNaN
def p_isInf (a : T) : Bool := a.isInf
def p_isZero (a : T) : Bool := a.isZero
def p_isFinite (a : T) : Bool := a.isFinite
def p_isSubnormal (a : T) : Bool := a.isSubnormal
def p_isNormal (a : T) : Bool := a.isNormal
def p_sign (a : T) : Bool := a.sign
def p_toRat? (a : T) : Option Rat := a.toRat?
def p_neg (a : T) : T := a.neg
def p_abs (a : T) : T := a.abs

end F64

namespace F128

abbrev T := IEEEFloat.F128

def p_cls (a : T) : FpClass := a.cls
def p_isNaN (a : T) : Bool := a.isNaN
def p_isSNaN (a : T) : Bool := a.isSNaN
def p_isQNaN (a : T) : Bool := a.isQNaN
def p_isInf (a : T) : Bool := a.isInf
def p_isZero (a : T) : Bool := a.isZero
def p_isFinite (a : T) : Bool := a.isFinite
def p_isSubnormal (a : T) : Bool := a.isSubnormal
def p_isNormal (a : T) : Bool := a.isNormal
def p_sign (a : T) : Bool := a.sign
def p_toRat? (a : T) : Option Rat := a.toRat?
def p_neg (a : T) : T := a.neg
def p_abs (a : T) : T := a.abs

end F128

end HardwareFloatTest.ValueTypesProbe

end

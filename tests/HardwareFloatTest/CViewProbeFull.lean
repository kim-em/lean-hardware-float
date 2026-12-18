/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float

open IEEEFloat

/-!
# Compiled callers of the C view under `X86Float`, the main entry module

A downstream `module` that imports only `X86Float` and calls every entry point
of `C.Double` and `C.Single` it provides, one definition per entry point.
`HardwareFloatTest/CViewCsimpCheck.lean` walks the compiled code of each one.
Test code only.
-/

public section

namespace HardwareFloatTest.CViewProbeFull

open X86Float

namespace Double

abbrev T := F64

def p_add (a b : T) : T := C.Double.add a b
def p_sub (a b : T) : T := C.Double.sub a b
def p_mul (a b : T) : T := C.Double.mul a b
def p_div (a b : T) : T := C.Double.div a b
def p_sqrt (a : T) : T := C.Double.sqrt a
def p_fma (a b c : T) : T := C.Double.fma a b c
def p_neg (a : T) : T := C.Double.neg a
def p_fabs (a : T) : T := C.Double.fabs a
def p_fmin (a b : T) : T := C.Double.fmin a b
def p_fmax (a b : T) : T := C.Double.fmax a b
def p_copysign (a b : T) : T := C.Double.copysign a b
def p_signbit (a : T) : Bool := C.Double.signbit a
def p_isnan (a : T) : Bool := C.Double.isnan a
def p_isinf (a : T) : Bool := C.Double.isinf a
def p_isfinite (a : T) : Bool := C.Double.isfinite a
def p_isnormal (a : T) : Bool := C.Double.isnormal a
def p_fpclassify (a : T) : C.FpCategory := C.Double.fpclassify a
def p_eq (a b : T) : Bool := C.Double.eq a b
def p_ne (a b : T) : Bool := C.Double.ne a b
def p_lt (a b : T) : Bool := C.Double.lt a b
def p_le (a b : T) : Bool := C.Double.le a b
def p_gt (a b : T) : Bool := C.Double.gt a b
def p_ge (a b : T) : Bool := C.Double.ge a b
def p_ofInt32 (n : Int32) : T := C.Double.ofInt32 n
def p_ofInt64 (n : Int64) : T := C.Double.ofInt64 n
def p_ofUInt32 (n : UInt32) : T := C.Double.ofUInt32 n
def p_ofUInt64 (n : UInt64) : T := C.Double.ofUInt64 n
def p_ofInt128 (n : BitVec 128) : T := C.Double.ofInt128 n
def p_ofUInt128 (n : BitVec 128) : T := C.Double.ofUInt128 n
def p_toInt32Q (a : T) : Option Int32 := C.Double.toInt32? a
def p_toInt64Q (a : T) : Option Int64 := C.Double.toInt64? a
def p_toUInt32Q (a : T) : Option UInt32 := C.Double.toUInt32? a
def p_toUInt64Q (a : T) : Option UInt64 := C.Double.toUInt64? a
def p_toInt32AnnexF (a : T) : Int32 × Flags := C.Double.toInt32AnnexF a
def p_toInt64AnnexF (a : T) : Int64 × Flags := C.Double.toInt64AnnexF a
def p_toUInt32AnnexF (a : T) : UInt32 × Flags := C.Double.toUInt32AnnexF a
def p_toUInt64AnnexF (a : T) : UInt64 × Flags := C.Double.toUInt64AnnexF a
def p_toFloat (a : T) : F32 := C.Double.toFloat a
def p_cmpPred (p : IEEEFloat.CmpPred) (a b : T) : Bool := C.Double.cmpPred p a b

end Double

namespace Single

abbrev T := F32

def p_add (a b : T) : T := C.Single.add a b
def p_sub (a b : T) : T := C.Single.sub a b
def p_mul (a b : T) : T := C.Single.mul a b
def p_div (a b : T) : T := C.Single.div a b
def p_sqrt (a : T) : T := C.Single.sqrt a
def p_fma (a b c : T) : T := C.Single.fma a b c
def p_neg (a : T) : T := C.Single.neg a
def p_fabs (a : T) : T := C.Single.fabs a
def p_fmin (a b : T) : T := C.Single.fmin a b
def p_fmax (a b : T) : T := C.Single.fmax a b
def p_copysign (a b : T) : T := C.Single.copysign a b
def p_signbit (a : T) : Bool := C.Single.signbit a
def p_isnan (a : T) : Bool := C.Single.isnan a
def p_isinf (a : T) : Bool := C.Single.isinf a
def p_isfinite (a : T) : Bool := C.Single.isfinite a
def p_isnormal (a : T) : Bool := C.Single.isnormal a
def p_fpclassify (a : T) : C.FpCategory := C.Single.fpclassify a
def p_eq (a b : T) : Bool := C.Single.eq a b
def p_ne (a b : T) : Bool := C.Single.ne a b
def p_lt (a b : T) : Bool := C.Single.lt a b
def p_le (a b : T) : Bool := C.Single.le a b
def p_gt (a b : T) : Bool := C.Single.gt a b
def p_ge (a b : T) : Bool := C.Single.ge a b
def p_ofInt32 (n : Int32) : T := C.Single.ofInt32 n
def p_ofInt64 (n : Int64) : T := C.Single.ofInt64 n
def p_ofUInt32 (n : UInt32) : T := C.Single.ofUInt32 n
def p_ofUInt64 (n : UInt64) : T := C.Single.ofUInt64 n
def p_ofInt128 (n : BitVec 128) : T := C.Single.ofInt128 n
def p_ofUInt128 (n : BitVec 128) : T := C.Single.ofUInt128 n
def p_toInt32Q (a : T) : Option Int32 := C.Single.toInt32? a
def p_toInt64Q (a : T) : Option Int64 := C.Single.toInt64? a
def p_toUInt32Q (a : T) : Option UInt32 := C.Single.toUInt32? a
def p_toUInt64Q (a : T) : Option UInt64 := C.Single.toUInt64? a
def p_toInt32AnnexF (a : T) : Int32 × Flags := C.Single.toInt32AnnexF a
def p_toInt64AnnexF (a : T) : Int64 × Flags := C.Single.toInt64AnnexF a
def p_toUInt32AnnexF (a : T) : UInt32 × Flags := C.Single.toUInt32AnnexF a
def p_toUInt64AnnexF (a : T) : UInt64 × Flags := C.Single.toUInt64AnnexF a
def p_toDouble (a : T) : F64 := C.Single.toDouble a
def p_ofUInt128InRange (n : BitVec 128) : Bool := C.Single.ofUInt128InRange n
def p_ofUInt128RoundsFinite (n : BitVec 128) : Bool := C.Single.ofUInt128RoundsFinite n
def p_cmpPred (p : IEEEFloat.CmpPred) (a b : T) : Bool := C.Single.cmpPred p a b

end Single

end HardwareFloatTest.CViewProbeFull

end

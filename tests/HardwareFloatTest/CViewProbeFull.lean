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
def p_rintWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.rintWith rm a
def p_rint (a : T) : T := C.Double.rint a
def p_nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.nearbyintWith rm a
def p_nearbyint (a : T) : T := C.Double.nearbyint a
def p_floorWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.floorWith rm a
def p_floor (a : T) : T := C.Double.floor a
def p_ceilWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.ceilWith rm a
def p_ceil (a : T) : T := C.Double.ceil a
def p_truncWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.truncWith rm a
def p_trunc (a : T) : T := C.Double.trunc a
def p_roundevenWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.roundevenWith rm a
def p_roundeven (a : T) : T := C.Double.roundeven a
def p_roundWith (rm : RoundingMode) (a : T) : T × Flags := C.Double.roundWith rm a
def p_round (a : T) : T := C.Double.round a
def p_lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := C.Double.lrintWith rm a
def p_lrint (a : T) : Int64 := C.Double.lrint a
def p_llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := C.Double.llrintWith rm a
def p_llrint (a : T) : Int64 := C.Double.llrint a
def p_roundWithFast (rm : RoundingMode) (a : T) : T × Flags := C.Double.roundWithFast rm a
def p_roundFns : List (IEEEFloat.C.RoundFn × (RoundingMode → T → T × Flags)) := C.Double.roundFns

-- the exactly specified library functions (X86Float/C/Libm.lean)
def p_fmodWith (a b : T) : T × Flags := C.Double.fmodWith a b
def p_remainderWith (a b : T) : T × Flags := C.Double.remainderWith a b
def p_remquoWith (a b : T) : (T × Flags) × Int := C.Double.remquoWith a b
def p_frexpWith (a : T) : (T × Flags) × Int := C.Double.frexpWith a
def p_ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := C.Double.ldexpWith rm a n
def p_scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := C.Double.scalbnWith rm a n
def p_scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags := C.Double.scalblnWith rm a n
def p_ilogbWith (a : T) : Int32 × Flags := C.Double.ilogbWith a
def p_logbWith (a : T) : T × Flags := C.Double.logbWith a
def p_nextafterWith (a b : T) : T × Flags := C.Double.nextafterWith a b
def p_nexttowardWith (a : T) (b : C.LongDouble.T) : T × Flags := C.Double.nexttowardWith a b
def p_fdimWith (rm : RoundingMode) (a b : T) : T × Flags := C.Double.fdimWith rm a b
def p_fmod (a b : T) : T := C.Double.fmod a b
def p_remainder (a b : T) : T := C.Double.remainder a b
def p_remquo (a b : T) : T × Int := C.Double.remquo a b
def p_frexp (a : T) : T × Int := C.Double.frexp a
def p_ldexp (a : T) (n : Int32) : T := C.Double.ldexp a n
def p_scalbn (a : T) (n : Int32) : T := C.Double.scalbn a n
def p_scalbln (a : T) (n : Int64) : T := C.Double.scalbln a n
def p_ilogb (a : T) : Int32 := C.Double.ilogb a
def p_logb (a : T) : T := C.Double.logb a
def p_nextafter (a b : T) : T := C.Double.nextafter a b
def p_nexttoward (a : T) (b : C.LongDouble.T) : T := C.Double.nexttoward a b
def p_fdim (a b : T) : T := C.Double.fdim a b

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
def p_rintWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.rintWith rm a
def p_rint (a : T) : T := C.Single.rint a
def p_nearbyintWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.nearbyintWith rm a
def p_nearbyint (a : T) : T := C.Single.nearbyint a
def p_floorWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.floorWith rm a
def p_floor (a : T) : T := C.Single.floor a
def p_ceilWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.ceilWith rm a
def p_ceil (a : T) : T := C.Single.ceil a
def p_truncWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.truncWith rm a
def p_trunc (a : T) : T := C.Single.trunc a
def p_roundevenWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.roundevenWith rm a
def p_roundeven (a : T) : T := C.Single.roundeven a
def p_roundWith (rm : RoundingMode) (a : T) : T × Flags := C.Single.roundWith rm a
def p_round (a : T) : T := C.Single.round a
def p_lrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := C.Single.lrintWith rm a
def p_lrint (a : T) : Int64 := C.Single.lrint a
def p_llrintWith (rm : RoundingMode) (a : T) : Int64 × Flags := C.Single.llrintWith rm a
def p_llrint (a : T) : Int64 := C.Single.llrint a
def p_roundWithFast (rm : RoundingMode) (a : T) : T × Flags := C.Single.roundWithFast rm a
def p_roundFns : List (IEEEFloat.C.RoundFn × (RoundingMode → T → T × Flags)) := C.Single.roundFns

-- the exactly specified library functions (X86Float/C/Libm.lean)
def p_fmodWith (a b : T) : T × Flags := C.Single.fmodWith a b
def p_remainderWith (a b : T) : T × Flags := C.Single.remainderWith a b
def p_remquoWith (a b : T) : (T × Flags) × Int := C.Single.remquoWith a b
def p_frexpWith (a : T) : (T × Flags) × Int := C.Single.frexpWith a
def p_ldexpWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := C.Single.ldexpWith rm a n
def p_scalbnWith (rm : RoundingMode) (a : T) (n : Int32) : T × Flags := C.Single.scalbnWith rm a n
def p_scalblnWith (rm : RoundingMode) (a : T) (n : Int64) : T × Flags := C.Single.scalblnWith rm a n
def p_ilogbWith (a : T) : Int32 × Flags := C.Single.ilogbWith a
def p_logbWith (a : T) : T × Flags := C.Single.logbWith a
def p_nextafterWith (a b : T) : T × Flags := C.Single.nextafterWith a b
def p_nexttowardWith (a : T) (b : C.LongDouble.T) : T × Flags := C.Single.nexttowardWith a b
def p_fdimWith (rm : RoundingMode) (a b : T) : T × Flags := C.Single.fdimWith rm a b
def p_fmod (a b : T) : T := C.Single.fmod a b
def p_remainder (a b : T) : T := C.Single.remainder a b
def p_remquo (a b : T) : T × Int := C.Single.remquo a b
def p_frexp (a : T) : T × Int := C.Single.frexp a
def p_ldexp (a : T) (n : Int32) : T := C.Single.ldexp a n
def p_scalbn (a : T) (n : Int32) : T := C.Single.scalbn a n
def p_scalbln (a : T) (n : Int64) : T := C.Single.scalbln a n
def p_ilogb (a : T) : Int32 := C.Single.ilogb a
def p_logb (a : T) : T := C.Single.logb a
def p_nextafter (a b : T) : T := C.Single.nextafter a b
def p_nexttoward (a : T) (b : C.LongDouble.T) : T := C.Single.nexttoward a b
def p_fdim (a b : T) : T := C.Single.fdim a b

end Single

end HardwareFloatTest.CViewProbeFull

end

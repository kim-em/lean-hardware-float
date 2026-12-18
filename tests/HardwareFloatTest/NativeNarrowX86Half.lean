/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.APIHalf

open IEEEFloat

/-!
# Compiled x86 binary16 and bfloat16 calls under the narrow import `X86Float.APIHalf`

A downstream `module` that imports only `X86Float.APIHalf` and calls every
hooked function of `X86Float.F16` and `X86Float.BF16`, one definition per
function.  `HardwareFloatTest.NativeCheck` requires each definition here to call
the fast integer implementation, never the API function itself, which would
run the rational specification; `HardwareFloatTest.HalfCsimpCheck` checks each
function's hook target and walks the compiled code of each definition.
Test code only.
-/

public section

namespace HardwareFloatTest.NativeNarrowX86Half


namespace F16

abbrev T := IEEEFloat.F16

def p_addWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.F16.addWith rm a b
def p_add (a b : T) : T := X86Float.F16.add a b
def p_subWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.F16.subWith rm a b
def p_sub (a b : T) : T := X86Float.F16.sub a b
def p_mulWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.F16.mulWith rm a b
def p_mul (a b : T) : T := X86Float.F16.mul a b
def p_divWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.F16.divWith rm a b
def p_div (a b : T) : T := X86Float.F16.div a b
def p_sqrtWith (rm : RoundingMode) (a : T) : T × Flags := X86Float.F16.sqrtWith rm a
def p_sqrt (a : T) : T := X86Float.F16.sqrt a
def p_fmaWith (rm : RoundingMode) (a b c : T) : T × Flags := X86Float.F16.fmaWith rm a b c
def p_fma (a b c : T) : T := X86Float.F16.fma a b c
def p_minWith (a b : T) : T × Flags := X86Float.F16.minWith a b
def p_min (a b : T) : T := X86Float.F16.min a b
def p_maxWith (a b : T) : T × Flags := X86Float.F16.maxWith a b
def p_max (a b : T) : T := X86Float.F16.max a b
def p_cmp (a b : T) : Spec.Cmp := X86Float.F16.cmp a b
def p_ucomi (a b : T) : Spec.Cmp × Flags := X86Float.F16.ucomi a b
def p_comi (a b : T) : Spec.Cmp × Flags := X86Float.F16.comi a b
def p_cmpRflags (a b : T) : UInt64 := X86Float.F16.cmpRflags a b
def p_eq (a b : T) : Bool := X86Float.F16.eq a b
def p_lt (a b : T) : Bool := X86Float.F16.lt a b
def p_le (a b : T) : Bool := X86Float.F16.le a b
def p_unordered (a b : T) : Bool := X86Float.F16.unordered a b
def p_ofInt32With (rm : RoundingMode) (n : Int32) : T × Flags := X86Float.F16.ofInt32With rm n
def p_ofInt64With (rm : RoundingMode) (n : Int64) : T × Flags := X86Float.F16.ofInt64With rm n
def p_ofUInt32With (rm : RoundingMode) (n : UInt32) : T × Flags := X86Float.F16.ofUInt32With rm n
def p_ofUInt64With (rm : RoundingMode) (n : UInt64) : T × Flags := X86Float.F16.ofUInt64With rm n
def p_ofInt32 (n : Int32) : T := X86Float.F16.ofInt32 n
def p_ofInt64 (n : Int64) : T := X86Float.F16.ofInt64 n
def p_ofUInt32 (n : UInt32) : T := X86Float.F16.ofUInt32 n
def p_ofUInt64 (n : UInt64) : T := X86Float.F16.ofUInt64 n
def p_toInt32? (a : T) : Option Int32 := X86Float.F16.toInt32? a
def p_toInt64? (a : T) : Option Int64 := X86Float.F16.toInt64? a
def p_toUInt32? (a : T) : Option UInt32 := X86Float.F16.toUInt32? a
def p_toUInt64? (a : T) : Option UInt64 := X86Float.F16.toUInt64? a
def p_toF32With (a : T) : F32 × Flags := X86Float.F16.toF32With a
def p_toF32 (a : T) : F32 := X86Float.F16.toF32 a
def p_toF64With (a : T) : F64 × Flags := X86Float.F16.toF64With a
def p_toF64 (a : T) : F64 := X86Float.F16.toF64 a
def p_ofF32With (rm : RoundingMode) (a : F32) : T × Flags := X86Float.F16.ofF32With rm a
def p_ofF32 (a : F32) : T := X86Float.F16.ofF32 a
def p_ofF64With (rm : RoundingMode) (a : F64) : T × Flags := X86Float.F16.ofF64With rm a
def p_ofF64 (a : F64) : T := X86Float.F16.ofF64 a

end F16

namespace BF16

abbrev T := IEEEFloat.BF16

def p_addWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.BF16.addWith rm a b
def p_add (a b : T) : T := X86Float.BF16.add a b
def p_subWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.BF16.subWith rm a b
def p_sub (a b : T) : T := X86Float.BF16.sub a b
def p_mulWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.BF16.mulWith rm a b
def p_mul (a b : T) : T := X86Float.BF16.mul a b
def p_divWith (rm : RoundingMode) (a b : T) : T × Flags := X86Float.BF16.divWith rm a b
def p_div (a b : T) : T := X86Float.BF16.div a b
def p_sqrtWith (rm : RoundingMode) (a : T) : T × Flags := X86Float.BF16.sqrtWith rm a
def p_sqrt (a : T) : T := X86Float.BF16.sqrt a
def p_fmaWith (rm : RoundingMode) (a b c : T) : T × Flags := X86Float.BF16.fmaWith rm a b c
def p_fma (a b c : T) : T := X86Float.BF16.fma a b c
def p_minWith (a b : T) : T × Flags := X86Float.BF16.minWith a b
def p_min (a b : T) : T := X86Float.BF16.min a b
def p_maxWith (a b : T) : T × Flags := X86Float.BF16.maxWith a b
def p_max (a b : T) : T := X86Float.BF16.max a b
def p_cmp (a b : T) : Spec.Cmp := X86Float.BF16.cmp a b
def p_ucomi (a b : T) : Spec.Cmp × Flags := X86Float.BF16.ucomi a b
def p_comi (a b : T) : Spec.Cmp × Flags := X86Float.BF16.comi a b
def p_cmpRflags (a b : T) : UInt64 := X86Float.BF16.cmpRflags a b
def p_eq (a b : T) : Bool := X86Float.BF16.eq a b
def p_lt (a b : T) : Bool := X86Float.BF16.lt a b
def p_le (a b : T) : Bool := X86Float.BF16.le a b
def p_unordered (a b : T) : Bool := X86Float.BF16.unordered a b
def p_ofInt32With (rm : RoundingMode) (n : Int32) : T × Flags := X86Float.BF16.ofInt32With rm n
def p_ofInt64With (rm : RoundingMode) (n : Int64) : T × Flags := X86Float.BF16.ofInt64With rm n
def p_ofUInt32With (rm : RoundingMode) (n : UInt32) : T × Flags := X86Float.BF16.ofUInt32With rm n
def p_ofUInt64With (rm : RoundingMode) (n : UInt64) : T × Flags := X86Float.BF16.ofUInt64With rm n
def p_ofInt32 (n : Int32) : T := X86Float.BF16.ofInt32 n
def p_ofInt64 (n : Int64) : T := X86Float.BF16.ofInt64 n
def p_ofUInt32 (n : UInt32) : T := X86Float.BF16.ofUInt32 n
def p_ofUInt64 (n : UInt64) : T := X86Float.BF16.ofUInt64 n
def p_toInt32? (a : T) : Option Int32 := X86Float.BF16.toInt32? a
def p_toInt64? (a : T) : Option Int64 := X86Float.BF16.toInt64? a
def p_toUInt32? (a : T) : Option UInt32 := X86Float.BF16.toUInt32? a
def p_toUInt64? (a : T) : Option UInt64 := X86Float.BF16.toUInt64? a
def p_toF32With (a : T) : F32 × Flags := X86Float.BF16.toF32With a
def p_toF32 (a : T) : F32 := X86Float.BF16.toF32 a
def p_toF64With (a : T) : F64 × Flags := X86Float.BF16.toF64With a
def p_toF64 (a : T) : F64 := X86Float.BF16.toF64 a
def p_ofF32With (rm : RoundingMode) (a : F32) : T × Flags := X86Float.BF16.ofF32With rm a
def p_ofF32 (a : F32) : T := X86Float.BF16.ofF32 a
def p_ofF64With (rm : RoundingMode) (a : F64) : T × Flags := X86Float.BF16.ofF64With rm a
def p_ofF64 (a : F64) : T := X86Float.BF16.ofF64 a

end BF16

end HardwareFloatTest.NativeNarrowX86Half

end

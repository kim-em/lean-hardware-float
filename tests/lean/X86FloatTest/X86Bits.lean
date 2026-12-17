/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float

/-!
# Bit-pattern adapters for the x86 binary32/binary64 API

The harnesses read operands and compare results as bit patterns. These
wrappers take and return `BitVec 32`/`BitVec 64` and call the public API on
`IEEEFloat.F32`/`F64` (and its C view), so a harness written against bit
patterns runs the same compiled code as a downstream caller.
-/

namespace X86FloatTest.X86Bits
open IEEEFloat X86Float

namespace F32
def addWith (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.addWith rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def add (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.add (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def subWith (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.subWith rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def sub (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.sub (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def mulWith (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.mulWith rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def mul (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.mul (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def divWith (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.divWith rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def div (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.div (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def sqrtWith (rm : RoundingMode) (a : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.sqrtWith rm (IEEEFloat.F32.ofBits a); (r.1.toBits, r.2))
def sqrt (a : BitVec 32) : BitVec 32 := (X86Float.F32.sqrt (IEEEFloat.F32.ofBits a)).toBits
def fmaWith (rm : RoundingMode) (x : BitVec 32) (y : BitVec 32) (z : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.fmaWith rm (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y) (IEEEFloat.F32.ofBits z); (r.1.toBits, r.2))
def fma (x : BitVec 32) (y : BitVec 32) (z : BitVec 32) : BitVec 32 := (X86Float.F32.fma (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y) (IEEEFloat.F32.ofBits z)).toBits
def fmadd132With (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.fmadd132With rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c); (r.1.toBits, r.2))
def fmadd213With (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.fmadd213With rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c); (r.1.toBits, r.2))
def fmadd231With (rm : RoundingMode) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.fmadd231With rm (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c); (r.1.toBits, r.2))
def fmadd132 (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 := (X86Float.F32.fmadd132 (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).toBits
def fmadd213 (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 := (X86Float.F32.fmadd213 (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).toBits
def fmadd231 (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : BitVec 32 := (X86Float.F32.fmadd231 (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).toBits
def neg (a : BitVec 32) : BitVec 32 := (IEEEFloat.F32.neg (IEEEFloat.F32.ofBits a)).toBits
def abs (a : BitVec 32) : BitVec 32 := (IEEEFloat.F32.abs (IEEEFloat.F32.ofBits a)).toBits
def minWith (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.minWith (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def min (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.min (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def maxWith (a : BitVec 32) (b : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.maxWith (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b); (r.1.toBits, r.2))
def max (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.F32.max (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def cmp (a : BitVec 32) (b : BitVec 32) : Spec.Cmp := X86Float.F32.cmp (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def ucomi (a : BitVec 32) (b : BitVec 32) : Spec.Cmp × Flags := X86Float.F32.ucomi (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def comi (a : BitVec 32) (b : BitVec 32) : Spec.Cmp × Flags := X86Float.F32.comi (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def cmpRflags (a : BitVec 32) (b : BitVec 32) : BitVec 64 := (X86Float.F32.cmpRflags (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBitVec
def eq (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.F32.eq (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def lt (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.F32.lt (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def le (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.F32.le (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def unordered (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.F32.unordered (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.ofInt32With rm (Int32.ofBitVec n); (r.1.toBits, r.2))
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.F32.ofInt64With rm (Int64.ofBitVec n); (r.1.toBits, r.2))
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.ofUInt32With rm (UInt32.ofBitVec n); (r.1.toBits, r.2))
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.F32.ofUInt64With rm (UInt64.ofBitVec n); (r.1.toBits, r.2))
def ofInt32 (n : BitVec 32) : BitVec 32 := (X86Float.F32.ofInt32 (Int32.ofBitVec n)).toBits
def ofInt64 (n : BitVec 64) : BitVec 32 := (X86Float.F32.ofInt64 (Int64.ofBitVec n)).toBits
def ofUInt32 (n : BitVec 32) : BitVec 32 := (X86Float.F32.ofUInt32 (UInt32.ofBitVec n)).toBits
def ofUInt64 (n : BitVec 64) : BitVec 32 := (X86Float.F32.ofUInt64 (UInt64.ofBitVec n)).toBits
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := (let r := X86Float.F32.ofInt128With rm n; (r.1.toBits, r.2))
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 32 × Flags := (let r := X86Float.F32.ofUInt128With rm n; (r.1.toBits, r.2))
def ofInt128 (n : BitVec 128) : BitVec 32 := (X86Float.F32.ofInt128 n).toBits
def ofUInt128 (n : BitVec 128) : BitVec 32 := (X86Float.F32.ofUInt128 n).toBits
def cvtt32With (a : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.F32.cvtt32With (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
def cvtt64With (a : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.F32.cvtt64With (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
def cvtt32 (a : BitVec 32) : BitVec 32 := (X86Float.F32.cvtt32 (IEEEFloat.F32.ofBits a)).toBitVec
def cvtt64 (a : BitVec 32) : BitVec 64 := (X86Float.F32.cvtt64 (IEEEFloat.F32.ofBits a)).toBitVec
def toInt32? (a : BitVec 32) : Option Int32 := X86Float.F32.toInt32? (IEEEFloat.F32.ofBits a)
def toInt64? (a : BitVec 32) : Option Int64 := X86Float.F32.toInt64? (IEEEFloat.F32.ofBits a)
def toUInt32? (a : BitVec 32) : Option UInt32 := X86Float.F32.toUInt32? (IEEEFloat.F32.ofBits a)
def toUInt64? (a : BitVec 32) : Option UInt64 := X86Float.F32.toUInt64? (IEEEFloat.F32.ofBits a)
def cls (a : BitVec 32) : FpClass := IEEEFloat.F32.cls (IEEEFloat.F32.ofBits a)
def isNaN (a : BitVec 32) : Bool := IEEEFloat.F32.isNaN (IEEEFloat.F32.ofBits a)
def isSNaN (a : BitVec 32) : Bool := IEEEFloat.F32.isSNaN (IEEEFloat.F32.ofBits a)
def isInf (a : BitVec 32) : Bool := IEEEFloat.F32.isInf (IEEEFloat.F32.ofBits a)
def isZero (a : BitVec 32) : Bool := IEEEFloat.F32.isZero (IEEEFloat.F32.ofBits a)
def isFinite (a : BitVec 32) : Bool := IEEEFloat.F32.isFinite (IEEEFloat.F32.ofBits a)
def isSubnormal (a : BitVec 32) : Bool := IEEEFloat.F32.isSubnormal (IEEEFloat.F32.ofBits a)
def toRat? (a : BitVec 32) : Option Rat := IEEEFloat.F32.toRat? (IEEEFloat.F32.ofBits a)
def defaultNaN : BitVec 32 := (X86Float.F32.defaultNaN).toBits
def toF64With (a : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.F32.toF64With (IEEEFloat.F32.ofBits a); (r.1.toBits, r.2))
def toF64 (a : BitVec 32) : BitVec 64 := (X86Float.F32.toF64 (IEEEFloat.F32.ofBits a)).toBits
def addEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.addEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def subEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.subEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def mulEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.mulEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def divEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.divEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def sqrtEnv (env : Env) (a : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.sqrtEnv env (IEEEFloat.F32.ofBits a)).map ((·.toBits)))
def fmaEnv (env : Env) (x : BitVec 32) (y : BitVec 32) (z : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.fmaEnv env (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y) (IEEEFloat.F32.ofBits z)).map ((·.toBits)))
def fmadd132Env (env : Env) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.fmadd132Env env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).map ((·.toBits)))
def fmadd213Env (env : Env) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.fmadd213Env env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).map ((·.toBits)))
def fmadd231Env (env : Env) (a : BitVec 32) (b : BitVec 32) (c : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.fmadd231Env env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b) (IEEEFloat.F32.ofBits c)).map ((·.toBits)))
def minEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.minEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def maxEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.maxEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).map ((·.toBits)))
def ucomiEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome Spec.Cmp := X86Float.F32.ucomiEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def comiEnv (env : Env) (a : BitVec 32) (b : BitVec 32) : Outcome Spec.Cmp := X86Float.F32.comiEnv env (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.ofInt32Env env (Int32.ofBitVec n)).map ((·.toBits)))
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := ((X86Float.F32.ofInt64Env env (Int64.ofBitVec n)).map ((·.toBits)))
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.ofUInt32Env env (UInt32.ofBitVec n)).map ((·.toBits)))
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 32) := ((X86Float.F32.ofUInt64Env env (UInt64.ofBitVec n)).map ((·.toBits)))
def cvtt32Env (env : Env) (a : BitVec 32) : Outcome (BitVec 32) := ((X86Float.F32.cvtt32Env env (IEEEFloat.F32.ofBits a)).map ((·.toBitVec)))
def cvtt64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) := ((X86Float.F32.cvtt64Env env (IEEEFloat.F32.ofBits a)).map ((·.toBitVec)))
def toF64Env (env : Env) (a : BitVec 32) : Outcome (BitVec 64) := ((X86Float.F32.toF64Env env (IEEEFloat.F32.ofBits a)).map ((·.toBits)))
end F32

namespace F64
def addWith (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.addWith rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def add (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.add (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def subWith (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.subWith rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def sub (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.sub (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def mulWith (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.mulWith rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def mul (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.mul (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def divWith (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.divWith rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def div (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.div (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def sqrtWith (rm : RoundingMode) (a : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.sqrtWith rm (IEEEFloat.F64.ofBits a); (r.1.toBits, r.2))
def sqrt (a : BitVec 64) : BitVec 64 := (X86Float.F64.sqrt (IEEEFloat.F64.ofBits a)).toBits
def fmaWith (rm : RoundingMode) (x : BitVec 64) (y : BitVec 64) (z : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.fmaWith rm (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y) (IEEEFloat.F64.ofBits z); (r.1.toBits, r.2))
def fma (x : BitVec 64) (y : BitVec 64) (z : BitVec 64) : BitVec 64 := (X86Float.F64.fma (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y) (IEEEFloat.F64.ofBits z)).toBits
def fmadd132With (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.fmadd132With rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c); (r.1.toBits, r.2))
def fmadd213With (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.fmadd213With rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c); (r.1.toBits, r.2))
def fmadd231With (rm : RoundingMode) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.fmadd231With rm (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c); (r.1.toBits, r.2))
def fmadd132 (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 := (X86Float.F64.fmadd132 (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).toBits
def fmadd213 (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 := (X86Float.F64.fmadd213 (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).toBits
def fmadd231 (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : BitVec 64 := (X86Float.F64.fmadd231 (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).toBits
def neg (a : BitVec 64) : BitVec 64 := (IEEEFloat.F64.neg (IEEEFloat.F64.ofBits a)).toBits
def abs (a : BitVec 64) : BitVec 64 := (IEEEFloat.F64.abs (IEEEFloat.F64.ofBits a)).toBits
def minWith (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.minWith (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def min (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.min (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def maxWith (a : BitVec 64) (b : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.maxWith (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b); (r.1.toBits, r.2))
def max (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.max (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def cmp (a : BitVec 64) (b : BitVec 64) : Spec.Cmp := X86Float.F64.cmp (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def ucomi (a : BitVec 64) (b : BitVec 64) : Spec.Cmp × Flags := X86Float.F64.ucomi (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def comi (a : BitVec 64) (b : BitVec 64) : Spec.Cmp × Flags := X86Float.F64.comi (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def cmpRflags (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.F64.cmpRflags (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBitVec
def eq (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.F64.eq (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def lt (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.F64.lt (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def le (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.F64.le (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def unordered (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.F64.unordered (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def ofInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.F64.ofInt32With rm (Int32.ofBitVec n); (r.1.toBits, r.2))
def ofInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.ofInt64With rm (Int64.ofBitVec n); (r.1.toBits, r.2))
def ofUInt32With (rm : RoundingMode) (n : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.F64.ofUInt32With rm (UInt32.ofBitVec n); (r.1.toBits, r.2))
def ofUInt64With (rm : RoundingMode) (n : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.ofUInt64With rm (UInt64.ofBitVec n); (r.1.toBits, r.2))
def ofInt32 (n : BitVec 32) : BitVec 64 := (X86Float.F64.ofInt32 (Int32.ofBitVec n)).toBits
def ofInt64 (n : BitVec 64) : BitVec 64 := (X86Float.F64.ofInt64 (Int64.ofBitVec n)).toBits
def ofUInt32 (n : BitVec 32) : BitVec 64 := (X86Float.F64.ofUInt32 (UInt32.ofBitVec n)).toBits
def ofUInt64 (n : BitVec 64) : BitVec 64 := (X86Float.F64.ofUInt64 (UInt64.ofBitVec n)).toBits
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := (let r := X86Float.F64.ofInt128With rm n; (r.1.toBits, r.2))
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : BitVec 64 × Flags := (let r := X86Float.F64.ofUInt128With rm n; (r.1.toBits, r.2))
def ofInt128 (n : BitVec 128) : BitVec 64 := (X86Float.F64.ofInt128 n).toBits
def ofUInt128 (n : BitVec 128) : BitVec 64 := (X86Float.F64.ofUInt128 n).toBits
def cvtt32With (a : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.F64.cvtt32With (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
def cvtt64With (a : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.F64.cvtt64With (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
def cvtt32 (a : BitVec 64) : BitVec 32 := (X86Float.F64.cvtt32 (IEEEFloat.F64.ofBits a)).toBitVec
def cvtt64 (a : BitVec 64) : BitVec 64 := (X86Float.F64.cvtt64 (IEEEFloat.F64.ofBits a)).toBitVec
def toInt32? (a : BitVec 64) : Option Int32 := X86Float.F64.toInt32? (IEEEFloat.F64.ofBits a)
def toInt64? (a : BitVec 64) : Option Int64 := X86Float.F64.toInt64? (IEEEFloat.F64.ofBits a)
def toUInt32? (a : BitVec 64) : Option UInt32 := X86Float.F64.toUInt32? (IEEEFloat.F64.ofBits a)
def toUInt64? (a : BitVec 64) : Option UInt64 := X86Float.F64.toUInt64? (IEEEFloat.F64.ofBits a)
def cls (a : BitVec 64) : FpClass := IEEEFloat.F64.cls (IEEEFloat.F64.ofBits a)
def isNaN (a : BitVec 64) : Bool := IEEEFloat.F64.isNaN (IEEEFloat.F64.ofBits a)
def isSNaN (a : BitVec 64) : Bool := IEEEFloat.F64.isSNaN (IEEEFloat.F64.ofBits a)
def isInf (a : BitVec 64) : Bool := IEEEFloat.F64.isInf (IEEEFloat.F64.ofBits a)
def isZero (a : BitVec 64) : Bool := IEEEFloat.F64.isZero (IEEEFloat.F64.ofBits a)
def isFinite (a : BitVec 64) : Bool := IEEEFloat.F64.isFinite (IEEEFloat.F64.ofBits a)
def isSubnormal (a : BitVec 64) : Bool := IEEEFloat.F64.isSubnormal (IEEEFloat.F64.ofBits a)
def toRat? (a : BitVec 64) : Option Rat := IEEEFloat.F64.toRat? (IEEEFloat.F64.ofBits a)
def defaultNaN : BitVec 64 := (X86Float.F64.defaultNaN).toBits
def toF32With (rm : RoundingMode) (a : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.F64.toF32With rm (IEEEFloat.F64.ofBits a); (r.1.toBits, r.2))
def toF32 (a : BitVec 64) : BitVec 32 := (X86Float.F64.toF32 (IEEEFloat.F64.ofBits a)).toBits
def addEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.addEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def subEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.subEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def mulEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.mulEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def divEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.divEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def sqrtEnv (env : Env) (a : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.sqrtEnv env (IEEEFloat.F64.ofBits a)).map ((·.toBits)))
def fmaEnv (env : Env) (x : BitVec 64) (y : BitVec 64) (z : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.fmaEnv env (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y) (IEEEFloat.F64.ofBits z)).map ((·.toBits)))
def fmadd132Env (env : Env) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.fmadd132Env env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).map ((·.toBits)))
def fmadd213Env (env : Env) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.fmadd213Env env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).map ((·.toBits)))
def fmadd231Env (env : Env) (a : BitVec 64) (b : BitVec 64) (c : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.fmadd231Env env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b) (IEEEFloat.F64.ofBits c)).map ((·.toBits)))
def minEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.minEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def maxEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.maxEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).map ((·.toBits)))
def ucomiEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome Spec.Cmp := X86Float.F64.ucomiEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def comiEnv (env : Env) (a : BitVec 64) (b : BitVec 64) : Outcome Spec.Cmp := X86Float.F64.comiEnv env (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def ofInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := ((X86Float.F64.ofInt32Env env (Int32.ofBitVec n)).map ((·.toBits)))
def ofInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.ofInt64Env env (Int64.ofBitVec n)).map ((·.toBits)))
def ofUInt32Env (env : Env) (n : BitVec 32) : Outcome (BitVec 64) := ((X86Float.F64.ofUInt32Env env (UInt32.ofBitVec n)).map ((·.toBits)))
def ofUInt64Env (env : Env) (n : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.ofUInt64Env env (UInt64.ofBitVec n)).map ((·.toBits)))
def cvtt32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) := ((X86Float.F64.cvtt32Env env (IEEEFloat.F64.ofBits a)).map ((·.toBitVec)))
def cvtt64Env (env : Env) (a : BitVec 64) : Outcome (BitVec 64) := ((X86Float.F64.cvtt64Env env (IEEEFloat.F64.ofBits a)).map ((·.toBitVec)))
def toF32Env (env : Env) (a : BitVec 64) : Outcome (BitVec 32) := ((X86Float.F64.toF32Env env (IEEEFloat.F64.ofBits a)).map ((·.toBits)))
end F64

namespace C.Double
abbrev T := BitVec 64
def add (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.add (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def sub (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.sub (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def mul (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.mul (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def div (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.div (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def sqrt (a : BitVec 64) : BitVec 64 := (X86Float.C.Double.sqrt (IEEEFloat.F64.ofBits a)).toBits
def fma (x : BitVec 64) (y : BitVec 64) (z : BitVec 64) : BitVec 64 := (X86Float.C.Double.fma (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y) (IEEEFloat.F64.ofBits z)).toBits
def neg (a : BitVec 64) : BitVec 64 := (X86Float.C.Double.neg (IEEEFloat.F64.ofBits a)).toBits
def fabs (a : BitVec 64) : BitVec 64 := (X86Float.C.Double.fabs (IEEEFloat.F64.ofBits a)).toBits
def fmin (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.fmin (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def fmax (a : BitVec 64) (b : BitVec 64) : BitVec 64 := (X86Float.C.Double.fmax (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)).toBits
def copysign (x : BitVec 64) (y : BitVec 64) : BitVec 64 := (X86Float.C.Double.copysign (IEEEFloat.F64.ofBits x) (IEEEFloat.F64.ofBits y)).toBits
def signbit (a : BitVec 64) : Bool := X86Float.C.Double.signbit (IEEEFloat.F64.ofBits a)
def isnan (a : BitVec 64) : Bool := X86Float.C.Double.isnan (IEEEFloat.F64.ofBits a)
def isinf (a : BitVec 64) : Bool := X86Float.C.Double.isinf (IEEEFloat.F64.ofBits a)
def isfinite (a : BitVec 64) : Bool := X86Float.C.Double.isfinite (IEEEFloat.F64.ofBits a)
def fpclassify (a : BitVec 64) : X86Float.C.FpCategory := X86Float.C.Double.fpclassify (IEEEFloat.F64.ofBits a)
def eq (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.eq (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def ne (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.ne (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def lt (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.lt (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def le (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.le (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def gt (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.gt (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def ge (a : BitVec 64) (b : BitVec 64) : Bool := X86Float.C.Double.ge (IEEEFloat.F64.ofBits a) (IEEEFloat.F64.ofBits b)
def toFloat (a : BitVec 64) : BitVec 32 := (X86Float.C.Double.toFloat (IEEEFloat.F64.ofBits a)).toBits
def ofInt32 (n : BitVec 32) : BitVec 64 := (X86Float.C.Double.ofInt32 (Int32.ofBitVec n)).toBits
def ofInt64 (n : BitVec 64) : BitVec 64 := (X86Float.C.Double.ofInt64 (Int64.ofBitVec n)).toBits
def ofUInt32 (n : BitVec 32) : BitVec 64 := (X86Float.C.Double.ofUInt32 (UInt32.ofBitVec n)).toBits
def ofUInt64 (n : BitVec 64) : BitVec 64 := (X86Float.C.Double.ofUInt64 (UInt64.ofBitVec n)).toBits
def ofInt128 (n : BitVec 128) : BitVec 64 := (X86Float.C.Double.ofInt128 n).toBits
def ofUInt128 (n : BitVec 128) : BitVec 64 := (X86Float.C.Double.ofUInt128 n).toBits
def toInt32? (a : BitVec 64) : Option Int32 := X86Float.C.Double.toInt32? (IEEEFloat.F64.ofBits a)
def toInt64? (a : BitVec 64) : Option Int64 := X86Float.C.Double.toInt64? (IEEEFloat.F64.ofBits a)
def toUInt32? (a : BitVec 64) : Option UInt32 := X86Float.C.Double.toUInt32? (IEEEFloat.F64.ofBits a)
def toUInt64? (a : BitVec 64) : Option UInt64 := X86Float.C.Double.toUInt64? (IEEEFloat.F64.ofBits a)
def toInt32AnnexF (a : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.C.Double.toInt32AnnexF (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
def toInt64AnnexF (a : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.C.Double.toInt64AnnexF (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
def toUInt32AnnexF (a : BitVec 64) : BitVec 32 × Flags := (let r := X86Float.C.Double.toUInt32AnnexF (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
def toUInt64AnnexF (a : BitVec 64) : BitVec 64 × Flags := (let r := X86Float.C.Double.toUInt64AnnexF (IEEEFloat.F64.ofBits a); (r.1.toBitVec, r.2))
end C.Double

namespace C.Single
abbrev T := BitVec 32
def add (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.add (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def sub (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.sub (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def mul (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.mul (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def div (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.div (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def sqrt (a : BitVec 32) : BitVec 32 := (X86Float.C.Single.sqrt (IEEEFloat.F32.ofBits a)).toBits
def fma (x : BitVec 32) (y : BitVec 32) (z : BitVec 32) : BitVec 32 := (X86Float.C.Single.fma (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y) (IEEEFloat.F32.ofBits z)).toBits
def neg (a : BitVec 32) : BitVec 32 := (X86Float.C.Single.neg (IEEEFloat.F32.ofBits a)).toBits
def fabs (a : BitVec 32) : BitVec 32 := (X86Float.C.Single.fabs (IEEEFloat.F32.ofBits a)).toBits
def fmin (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.fmin (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def fmax (a : BitVec 32) (b : BitVec 32) : BitVec 32 := (X86Float.C.Single.fmax (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)).toBits
def copysign (x : BitVec 32) (y : BitVec 32) : BitVec 32 := (X86Float.C.Single.copysign (IEEEFloat.F32.ofBits x) (IEEEFloat.F32.ofBits y)).toBits
def signbit (a : BitVec 32) : Bool := X86Float.C.Single.signbit (IEEEFloat.F32.ofBits a)
def isnan (a : BitVec 32) : Bool := X86Float.C.Single.isnan (IEEEFloat.F32.ofBits a)
def isinf (a : BitVec 32) : Bool := X86Float.C.Single.isinf (IEEEFloat.F32.ofBits a)
def isfinite (a : BitVec 32) : Bool := X86Float.C.Single.isfinite (IEEEFloat.F32.ofBits a)
def fpclassify (a : BitVec 32) : X86Float.C.FpCategory := X86Float.C.Single.fpclassify (IEEEFloat.F32.ofBits a)
def eq (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.eq (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def ne (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.ne (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def lt (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.lt (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def le (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.le (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def gt (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.gt (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def ge (a : BitVec 32) (b : BitVec 32) : Bool := X86Float.C.Single.ge (IEEEFloat.F32.ofBits a) (IEEEFloat.F32.ofBits b)
def toDouble (a : BitVec 32) : BitVec 64 := (X86Float.C.Single.toDouble (IEEEFloat.F32.ofBits a)).toBits
def ofInt32 (n : BitVec 32) : BitVec 32 := (X86Float.C.Single.ofInt32 (Int32.ofBitVec n)).toBits
def ofInt64 (n : BitVec 64) : BitVec 32 := (X86Float.C.Single.ofInt64 (Int64.ofBitVec n)).toBits
def ofUInt32 (n : BitVec 32) : BitVec 32 := (X86Float.C.Single.ofUInt32 (UInt32.ofBitVec n)).toBits
def ofUInt64 (n : BitVec 64) : BitVec 32 := (X86Float.C.Single.ofUInt64 (UInt64.ofBitVec n)).toBits
def ofInt128 (n : BitVec 128) : BitVec 32 := (X86Float.C.Single.ofInt128 n).toBits
def ofUInt128 (n : BitVec 128) : BitVec 32 := (X86Float.C.Single.ofUInt128 n).toBits
def ofUInt128InRange (n : BitVec 128) : Bool := X86Float.C.Single.ofUInt128InRange n
def ofUInt128RoundsFinite (n : BitVec 128) : Bool := X86Float.C.Single.ofUInt128RoundsFinite n
def toInt32? (a : BitVec 32) : Option Int32 := X86Float.C.Single.toInt32? (IEEEFloat.F32.ofBits a)
def toInt64? (a : BitVec 32) : Option Int64 := X86Float.C.Single.toInt64? (IEEEFloat.F32.ofBits a)
def toUInt32? (a : BitVec 32) : Option UInt32 := X86Float.C.Single.toUInt32? (IEEEFloat.F32.ofBits a)
def toUInt64? (a : BitVec 32) : Option UInt64 := X86Float.C.Single.toUInt64? (IEEEFloat.F32.ofBits a)
def toInt32AnnexF (a : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.C.Single.toInt32AnnexF (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
def toInt64AnnexF (a : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.C.Single.toInt64AnnexF (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
def toUInt32AnnexF (a : BitVec 32) : BitVec 32 × Flags := (let r := X86Float.C.Single.toUInt32AnnexF (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
def toUInt64AnnexF (a : BitVec 32) : BitVec 64 × Flags := (let r := X86Float.C.Single.toUInt64AnnexF (IEEEFloat.F32.ofBits a); (r.1.toBitVec, r.2))
end C.Single

end X86FloatTest.X86Bits

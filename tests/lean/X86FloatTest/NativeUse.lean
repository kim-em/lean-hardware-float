/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

import X86Float
import AArch64Float

open IEEEFloat

/-!
# Downstream calls of the native operations

A downstream module calling the public API and the C view.  Its compiled code
must call the native entry points (`X86FloatTest.NativeCheck`, run by
`scripts/audit.sh`).  Test code only.
-/

namespace X86FloatTest.NativeUse

public def x64add (a b : BitVec 64) : BitVec 64 := X86Float.F64.add a b
public def x64sub (a b : BitVec 64) : BitVec 64 := X86Float.F64.sub a b
public def x64mul (a b : BitVec 64) : BitVec 64 := X86Float.F64.mul a b
public def x64div (a b : BitVec 64) : BitVec 64 := X86Float.F64.div a b
public def x64sqrt (a : BitVec 64) : BitVec 64 := X86Float.F64.sqrt a
public def x64fma (a b c : BitVec 64) : BitVec 64 := X86Float.F64.fma a b c
public def x64fmadd132 (a b c : BitVec 64) : BitVec 64 := X86Float.F64.fmadd132 a b c
public def x64fmadd213 (a b c : BitVec 64) : BitVec 64 := X86Float.F64.fmadd213 a b c
public def x64fmadd231 (a b c : BitVec 64) : BitVec 64 := X86Float.F64.fmadd231 a b c
public def x32add (a b : BitVec 32) : BitVec 32 := X86Float.F32.add a b
public def x32sqrt (a : BitVec 32) : BitVec 32 := X86Float.F32.sqrt a
public def x32fma (a b c : BitVec 32) : BitVec 32 := X86Float.F32.fma a b c
public def xCdiv (a b : BitVec 64) : BitVec 64 := X86Float.C.Double.div a b
public def xCfma (a b c : BitVec 32) : BitVec 32 := X86Float.C.Single.fma a b c
public def a64add (a b : BitVec 64) : BitVec 64 := AArch64Float.F64.add a b
public def a64madd (a b c : BitVec 64) : BitVec 64 := AArch64Float.F64.madd a b c
public def a32div (a b : BitVec 32) : BitVec 32 := AArch64Float.F32.div a b
public def a32sqrt (a : BitVec 32) : BitVec 32 := AArch64Float.F32.sqrt a
public def aCmul (a b : BitVec 64) : BitVec 64 := AArch64Float.C.Double.mul a b
public def aCsub (a b : BitVec 32) : BitVec 32 := AArch64Float.C.Single.sub a b
public def x64ofU32 (n : BitVec 32) : BitVec 64 := X86Float.F64.ofUInt32 n
public def x32ofU64 (n : BitVec 64) : BitVec 32 := X86Float.F32.ofUInt64 n
public def xCofU64 (n : BitVec 64) : BitVec 64 := X86Float.C.Double.ofUInt64 n
public def a64ofU64 (n : BitVec 64) : BitVec 64 := AArch64Float.F64.ofUInt64 n
public def a32ofU32 (n : BitVec 32) : BitVec 32 := AArch64Float.F32.ofUInt32 n
public def x64ofI64 (n : BitVec 64) : BitVec 64 := X86Float.F64.ofInt64 n
public def xCofI32 (n : BitVec 32) : BitVec 32 := X86Float.C.Single.ofInt32 n
public def a64cvtzs32 (a : BitVec 64) : BitVec 32 := AArch64Float.F64.cvtzs32 a
public def a32cvtzu64 (a : BitVec 32) : BitVec 64 := AArch64Float.F32.cvtzu64 a
public def a32ofI32 (n : BitVec 32) : BitVec 32 := AArch64Float.F32.ofInt32 n

end X86FloatTest.NativeUse

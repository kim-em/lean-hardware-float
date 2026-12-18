/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

/-!
# Negative cases for the audit's check of the compiled call graph

`HardwareFloatTest.NativeCheck` runs `nativeIRProblems` on this module with
`entryOk` and `entryBad` as the entry points, and requires exactly these
reports: `leak` (host float arithmetic outside an entry point), `leakDeep` (the
same behind a helper and a closure), `leakConv` (a core conversion with a float
result), and `entryBad` (an entry point that runs an operation not in the
allowed list).  `viaEntry`, which calls an entry point, must not be reported.
Test code only.
-/

namespace HardwareFloatTest.NativeFixture

@[noinline] def entryOk (a b : BitVec 64) : BitVec 64 :=
  (Float.ofBits (.ofBitVec a) + Float.ofBits (.ofBitVec b)).toBits.toBitVec

@[noinline] def entryBad (a : BitVec 64) : BitVec 64 :=
  (Float.exp (Float.ofBits (.ofBitVec a))).toBits.toBitVec

def viaEntry (a b : BitVec 64) : BitVec 64 := entryOk a b

def leak (a b : BitVec 64) : BitVec 64 :=
  (Float.ofBits (.ofBitVec a) * Float.ofBits (.ofBitVec b)).toBits.toBitVec

@[noinline] def helper (a : BitVec 64) : BitVec 64 :=
  (Float.sqrt (Float.ofBits (.ofBitVec a))).toBits.toBitVec

def leakDeep (xs : List (BitVec 64)) : List (BitVec 64) := xs.map fun x => helper x

def leakConv (n : UInt64) : UInt64 := n.toFloat.toBits

end HardwareFloatTest.NativeFixture

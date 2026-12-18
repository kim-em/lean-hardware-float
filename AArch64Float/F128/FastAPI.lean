/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import AArch64Float.F128.Fast

@[expose] public section

/-!
# The binary128 operations in integer arithmetic

`AArch64Float.Fast.F128.addWith` and the rest: one definition for each
operation of `AArch64Float/F128/Basic.lean`, with the same name and type,
computed by the `Nat` kernels of `AArch64Float/F128/Fast.lean` at
`Format.binary128` on the bit pattern (`toBits`), the result read back into
the two words (`ofBits`).  `AArch64Float/F128/Csimp.lean` proves each equal
to the operation it implements and installs it with `@[csimp]`.
-/

namespace AArch64Float
namespace Fast
namespace F128

open IEEEFloat
open IEEEFloat.F128 (lift)
open AArch64Float.F128 (fmt)

def addWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (addG fmt rm false a.toBits b.toBits)
def add (a b : F128) : F128 := F128.ofBits (addG fmt .nearestEven false a.toBits b.toBits).1
def subWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (addG fmt rm true a.toBits b.toBits)
def sub (a b : F128) : F128 := F128.ofBits (addG fmt .nearestEven true a.toBits b.toBits).1
def mulWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (mulG fmt rm a.toBits b.toBits)
def mul (a b : F128) : F128 := F128.ofBits (mulG fmt .nearestEven a.toBits b.toBits).1
def divWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (divG fmt rm a.toBits b.toBits)
def div (a b : F128) : F128 := F128.ofBits (divG fmt .nearestEven a.toBits b.toBits).1
def sqrtWith (rm : RoundingMode) (a : F128) : F128 × Flags := lift (sqrtG fmt rm a.toBits)
def sqrt (a : F128) : F128 := F128.ofBits (sqrtG fmt .nearestEven a.toBits).1
def fmaWith (rm : RoundingMode) (x y z : F128) : F128 × Flags := lift (fmaG fmt rm x.toBits y.toBits z.toBits)
def fma (x y z : F128) : F128 := F128.ofBits (fmaG fmt .nearestEven x.toBits y.toBits z.toBits).1

def compareWith (signaling : Bool) (a b : F128) : Spec.Cmp × Flags :=
  (cmpG fmt a.toBits b.toBits, cmpFlagsG fmt signaling a.toBits b.toBits)
def cmp (a b : F128) : Spec.Cmp := cmpG fmt a.toBits b.toBits
def eqWith (a b : F128) : Bool × Flags := eqG fmt a.toBits b.toBits
def eq (a b : F128) : Bool := (eqG fmt a.toBits b.toBits).1
def ltWith (a b : F128) : Bool × Flags := ltG fmt a.toBits b.toBits
def lt (a b : F128) : Bool := (ltG fmt a.toBits b.toBits).1
def leWith (a b : F128) : Bool × Flags := leG fmt a.toBits b.toBits
def le (a b : F128) : Bool := (leG fmt a.toBits b.toBits).1
def unorderedWith (a b : F128) : Bool × Flags := unorderedG fmt a.toBits b.toBits
def unordered (a b : F128) : Bool := (unorderedG fmt a.toBits b.toBits).1

def toF16With (rm : RoundingMode) (a : F128) : F16 × Flags := F16.lift (convG fmt Format.binary16 rm a.toBits)
def toF16 (a : F128) : F16 := F16.ofBits (convG fmt Format.binary16 .nearestEven a.toBits).1
def ofF16With (a : F16) : F128 × Flags := lift (convG Format.binary16 fmt .nearestEven a.toBits)
def ofF16 (a : F16) : F128 := F128.ofBits (convG Format.binary16 fmt .nearestEven a.toBits).1
def toF32With (rm : RoundingMode) (a : F128) : F32 × Flags := F32.lift (convG fmt Format.binary32 rm a.toBits)
def toF32 (a : F128) : F32 := F32.ofBits (convG fmt Format.binary32 .nearestEven a.toBits).1
def ofF32With (a : F32) : F128 × Flags := lift (convG Format.binary32 fmt .nearestEven a.toBits)
def ofF32 (a : F32) : F128 := F128.ofBits (convG Format.binary32 fmt .nearestEven a.toBits).1
def toF64With (rm : RoundingMode) (a : F128) : F64 × Flags := F64.lift (convG fmt Format.binary64 rm a.toBits)
def toF64 (a : F128) : F64 := F64.ofBits (convG fmt Format.binary64 .nearestEven a.toBits).1
def ofF64With (a : F64) : F128 × Flags := lift (convG Format.binary64 fmt .nearestEven a.toBits)
def ofF64 (a : F64) : F128 := F128.ofBits (convG Format.binary64 fmt .nearestEven a.toBits).1

def ofInt32With (rm : RoundingMode) (x : Int32) : F128 × Flags := lift (ofIntG fmt rm x.toInt)
def ofInt32 (x : Int32) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofInt64With (rm : RoundingMode) (x : Int64) : F128 × Flags := lift (ofIntG fmt rm x.toInt)
def ofInt64 (x : Int64) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags := lift (ofIntG fmt rm x.toInt)
def ofInt128 (x : BitVec 128) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofUInt32With (rm : RoundingMode) (x : UInt32) : F128 × Flags := lift (ofIntG fmt rm (x.toNat : Int))
def ofUInt32 (x : UInt32) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1
def ofUInt64With (rm : RoundingMode) (x : UInt64) : F128 × Flags := lift (ofIntG fmt rm (x.toNat : Int))
def ofUInt64 (x : UInt64) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1
def ofUInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags := lift (ofIntG fmt rm (x.toNat : Int))
def ofUInt128 (x : BitVec 128) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1

def truncInt32With (a : F128) : Int32 × Flags :=
  let r := truncG fmt true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
def truncInt32 (a : F128) : Int32 := Int32.ofBitVec (truncG fmt true 32 a.toBits).1
def truncInt64With (a : F128) : Int64 × Flags :=
  let r := truncG fmt true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
def truncInt64 (a : F128) : Int64 := Int64.ofBitVec (truncG fmt true 64 a.toBits).1
def truncInt128With (a : F128) : BitVec 128 × Flags := truncG fmt true 128 a.toBits
def truncInt128 (a : F128) : BitVec 128 := (truncG fmt true 128 a.toBits).1
def truncUInt32With (a : F128) : UInt32 × Flags :=
  let r := truncG fmt false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
def truncUInt32 (a : F128) : UInt32 := UInt32.ofBitVec (truncG fmt false 32 a.toBits).1
def truncUInt64With (a : F128) : UInt64 × Flags :=
  let r := truncG fmt false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
def truncUInt64 (a : F128) : UInt64 := UInt64.ofBitVec (truncG fmt false 64 a.toBits).1
def truncUInt128With (a : F128) : BitVec 128 × Flags := truncG fmt false 128 a.toBits
def truncUInt128 (a : F128) : BitVec 128 := (truncG fmt false 128 a.toBits).1

def toInt32? (a : F128) : Option Int32 := (toIntQ fmt 32 (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
def toInt64? (a : F128) : Option Int64 := (toIntQ fmt 64 (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
def toInt128? (a : F128) : Option (BitVec 128) :=
  (toIntQ fmt 128 (-(2 ^ 127)) (2 ^ 127 - 1) a.toBits).map (BitVec.ofInt 128)
def toUInt32? (a : F128) : Option UInt32 :=
  (toIntQ fmt 32 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : F128) : Option UInt64 :=
  (toIntQ fmt 64 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)
def toUInt128? (a : F128) : Option (BitVec 128) :=
  (toIntQ fmt 128 0 (2 ^ 128 - 1) a.toBits).map (BitVec.ofInt 128)

end F128
end Fast
end AArch64Float

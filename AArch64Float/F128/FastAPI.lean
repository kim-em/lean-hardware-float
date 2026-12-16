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
`Format.binary128`.  `AArch64Float/F128/Csimp.lean` proves each equal to
the operation it implements and installs it with `@[csimp]`.
-/

namespace AArch64Float
namespace Fast
namespace F128

open IEEEFloat
open AArch64Float.F128 (fmt T)

def addWith (env : Env) (a b : T) : T × Flags := addG fmt env.mode false a b
def add (a b : T) : T := (addG fmt Env.default.mode false a b).1
def subWith (env : Env) (a b : T) : T × Flags := addG fmt env.mode true a b
def sub (a b : T) : T := (addG fmt Env.default.mode true a b).1
def mulWith (env : Env) (a b : T) : T × Flags := mulG fmt env.mode a b
def mul (a b : T) : T := (mulG fmt Env.default.mode a b).1
def divWith (env : Env) (a b : T) : T × Flags := divG fmt env.mode a b
def div (a b : T) : T := (divG fmt Env.default.mode a b).1
def sqrtWith (env : Env) (a : T) : T × Flags := sqrtG fmt env.mode a
def sqrt (a : T) : T := (sqrtG fmt Env.default.mode a).1
def fmaWith (env : Env) (x y z : T) : T × Flags := fmaG fmt env.mode x y z
def fma (x y z : T) : T := (fmaG fmt Env.default.mode x y z).1
def neg (a : T) : T := negG fmt a
def abs (a : T) : T := absG fmt a

def compareWith (signaling : Bool) (a b : T) : Spec.Cmp × Flags := (cmpG fmt a b, cmpFlagsG fmt signaling a b)
def cmp (a b : T) : Spec.Cmp := cmpG fmt a b
def eqWith (a b : T) : Bool × Flags := eqG fmt a b
def eq (a b : T) : Bool := (eqG fmt a b).1
def ltWith (a b : T) : Bool × Flags := ltG fmt a b
def lt (a b : T) : Bool := (ltG fmt a b).1
def leWith (a b : T) : Bool × Flags := leG fmt a b
def le (a b : T) : Bool := (leG fmt a b).1
def unorderedWith (a b : T) : Bool × Flags := unorderedG fmt a b
def unordered (a b : T) : Bool := (unorderedG fmt a b).1

def isNaN (a : T) : Bool := isNaNG fmt a
def isSNaN (a : T) : Bool := isSNaNG fmt a
def isInf (a : T) : Bool := isInfG fmt a
def isFinite (a : T) : Bool := isFiniteG fmt a
def isZero (a : T) : Bool := isZeroG fmt a
def isSubnormal (a : T) : Bool := isSubnormalG fmt a
def signbit (a : T) : Bool := signbitG fmt a

def toF16With (env : Env) (a : T) : BitVec 16 × Flags := convG fmt Format.binary16 env.mode a
def toF16 (a : T) : BitVec 16 := (convG fmt Format.binary16 Env.default.mode a).1
def ofF16With (env : Env) (a : BitVec 16) : T × Flags := convG Format.binary16 fmt env.mode a
def ofF16 (a : BitVec 16) : T := (convG Format.binary16 fmt Env.default.mode a).1
def toF32With (env : Env) (a : T) : BitVec 32 × Flags := convG fmt Format.binary32 env.mode a
def toF32 (a : T) : BitVec 32 := (convG fmt Format.binary32 Env.default.mode a).1
def ofF32With (env : Env) (a : BitVec 32) : T × Flags := convG Format.binary32 fmt env.mode a
def ofF32 (a : BitVec 32) : T := (convG Format.binary32 fmt Env.default.mode a).1
def toF64With (env : Env) (a : T) : BitVec 64 × Flags := convG fmt Format.binary64 env.mode a
def toF64 (a : T) : BitVec 64 := (convG fmt Format.binary64 Env.default.mode a).1
def ofF64With (env : Env) (a : BitVec 64) : T × Flags := convG Format.binary64 fmt env.mode a
def ofF64 (a : BitVec 64) : T := (convG Format.binary64 fmt Env.default.mode a).1

def ofInt32With (env : Env) (x : BitVec 32) : T × Flags := ofIntG fmt env.mode x.toInt
def ofInt32 (x : BitVec 32) : T := (ofIntG fmt Env.default.mode x.toInt).1
def ofInt64With (env : Env) (x : BitVec 64) : T × Flags := ofIntG fmt env.mode x.toInt
def ofInt64 (x : BitVec 64) : T := (ofIntG fmt Env.default.mode x.toInt).1
def ofInt128With (env : Env) (x : BitVec 128) : T × Flags := ofIntG fmt env.mode x.toInt
def ofInt128 (x : BitVec 128) : T := (ofIntG fmt Env.default.mode x.toInt).1
def ofUInt32With (env : Env) (x : BitVec 32) : T × Flags := ofIntG fmt env.mode (x.toNat : Int)
def ofUInt32 (x : BitVec 32) : T := (ofIntG fmt Env.default.mode (x.toNat : Int)).1
def ofUInt64With (env : Env) (x : BitVec 64) : T × Flags := ofIntG fmt env.mode (x.toNat : Int)
def ofUInt64 (x : BitVec 64) : T := (ofIntG fmt Env.default.mode (x.toNat : Int)).1
def ofUInt128With (env : Env) (x : BitVec 128) : T × Flags := ofIntG fmt env.mode (x.toNat : Int)
def ofUInt128 (x : BitVec 128) : T := (ofIntG fmt Env.default.mode (x.toNat : Int)).1

def truncInt32 (a : T) : BitVec 32 × Flags := truncG fmt true 32 a
def truncInt64 (a : T) : BitVec 64 × Flags := truncG fmt true 64 a
def truncInt128 (a : T) : BitVec 128 × Flags := truncG fmt true 128 a
def truncUInt32 (a : T) : BitVec 32 × Flags := truncG fmt false 32 a
def truncUInt64 (a : T) : BitVec 64 × Flags := truncG fmt false 64 a
def truncUInt128 (a : T) : BitVec 128 × Flags := truncG fmt false 128 a

def toInt32? (a : T) : Option Int32 := (toIntQ fmt 32 (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
def toInt64? (a : T) : Option Int64 := (toIntQ fmt 64 (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
def toInt128? (a : T) : Option (BitVec 128) :=
  (toIntQ fmt 128 (-(2 ^ 127)) (2 ^ 127 - 1) a).map (BitVec.ofInt 128)
def toUInt32? (a : T) : Option UInt32 :=
  (toIntQ fmt 32 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : T) : Option UInt64 :=
  (toIntQ fmt 64 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)
def toUInt128? (a : T) : Option (BitVec 128) :=
  (toIntQ fmt 128 0 (2 ^ 128 - 1) a).map (BitVec.ofInt 128)

end F128
end Fast
end AArch64Float

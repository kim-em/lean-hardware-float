/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Policy
public import AArch64Float.Env

@[expose] public section

/-!
# binary128 on AArch64: the operations on `BitVec 128`

`AArch64Float.F128` is C's `long double` on AArch64 (IEEE 754-2019
binary128, `⟨15, 113⟩`), computed by soft-float routines rather than
instructions.  Each operation is the core's generic specification at
`Format.binary128` under the observed policy `f128Policy` (`sqrt`:
`f128SqrtPolicy`), in the FPCR rounding mode, returning the IEEE flags it
raises as FPSR cumulative flags would record them:

* `F128.addWith env a b`: the result and flags under the FPCR `env`, of
  which only the rounding mode `env.rmode` is read (the routines ignore
  `FZ`, `DN`, `AHP` and the trap enables; `PLAN.md`, *binary128*);
* `F128.add a b`: round to nearest even, flags discarded.

Operand order is C's: `fma x y z` is `fmal(x, y, z) = x * y + z`.  The
conversions to integers are C's truncating casts as the runtime performs
them (`truncInt32` … `truncUInt128`: saturating, NaNs by their sign, with
invalid), and their specification forms `toInt32?` … `toUInt128?` (`none`
where C11 6.3.1.4 leaves the conversion undefined).  `docs/SPEC.md` §28
states the rules.
-/

namespace AArch64Float

open IEEEFloat

namespace F128

/-- The format. -/
abbrev fmt : Format := Format.binary128

/-- A binary128 encoding. -/
abbrev T := BitVec 128

/-- Addition `a + b` (`__addtf3`). -/
def addWith (env : Env) (a b : T) : T × Flags := IEEEFloat.Spec.add f128Policy fmt env.mode a b
@[inherit_doc addWith] def add (a b : T) : T := (addWith Env.default a b).1

/-- Subtraction `a - b` (`__subtf3`). -/
def subWith (env : Env) (a b : T) : T × Flags := IEEEFloat.Spec.sub f128Policy fmt env.mode a b
@[inherit_doc subWith] def sub (a b : T) : T := (subWith Env.default a b).1

/-- Multiplication `a * b` (`__multf3`). -/
def mulWith (env : Env) (a b : T) : T × Flags := IEEEFloat.Spec.mul f128Policy fmt env.mode a b
@[inherit_doc mulWith] def mul (a b : T) : T := (mulWith Env.default a b).1

/-- Division `a / b` (`__divtf3`). -/
def divWith (env : Env) (a b : T) : T × Flags := IEEEFloat.Spec.div f128Policy fmt env.mode a b
@[inherit_doc divWith] def div (a b : T) : T := (divWith Env.default a b).1

/-- Square root (`sqrtl`), with the A64 default NaN (`f128SqrtPolicy`). -/
def sqrtWith (env : Env) (a : T) : T × Flags := IEEEFloat.Spec.sqrt f128SqrtPolicy fmt env.mode a
@[inherit_doc sqrtWith] def sqrt (a : T) : T := (sqrtWith Env.default a).1

/-- Fused multiply-add `fmal(x, y, z) = x * y + z`, rounded once. -/
def fmaWith (env : Env) (x y z : T) : T × Flags := IEEEFloat.Spec.fma f128Policy fmt env.mode x y z
@[inherit_doc fmaWith] def fma (x y z : T) : T := (fmaWith Env.default x y z).1

/-- Negation `-x`: the sign bit flipped, no flags, NaNs included. -/
def neg (a : T) : T := IEEEFloat.Spec.neg fmt a
/-- `fabsl`: the sign bit cleared, no flags, NaNs included. -/
def abs (a : T) : T := IEEEFloat.Spec.abs fmt a

/-! ## Comparisons -/

/-- The four-way comparison, `signaling` (invalid for any NaN, `<` and
`<=`) or quiet (invalid for a signalling NaN only, `==` and `isless`). -/
def compareWith (signaling : Bool) (a b : T) : IEEEFloat.Spec.Cmp × Flags :=
  IEEEFloat.Spec.compare f128Policy fmt signaling a b
/-- The four-way comparison, flags discarded. -/
def cmp (a b : T) : IEEEFloat.Spec.Cmp := (compareWith false a b).1

/-- IEEE `compareQuietEqual` (C `==`). -/
def eqWith (a b : T) : Bool × Flags := IEEEFloat.Spec.eq f128Policy fmt a b
@[inherit_doc eqWith] def eq (a b : T) : Bool := (eqWith a b).1
/-- IEEE `compareSignalingLess` (C `<`). -/
def ltWith (a b : T) : Bool × Flags := IEEEFloat.Spec.lt f128Policy fmt a b
@[inherit_doc ltWith] def lt (a b : T) : Bool := (ltWith a b).1
/-- IEEE `compareSignalingLessEqual` (C `<=`). -/
def leWith (a b : T) : Bool × Flags := IEEEFloat.Spec.le f128Policy fmt a b
@[inherit_doc leWith] def le (a b : T) : Bool := (leWith a b).1
/-- IEEE `compareQuietUnordered` (C `isunordered`). -/
def unorderedWith (a b : T) : Bool × Flags := IEEEFloat.Spec.unordered f128Policy fmt a b
@[inherit_doc unorderedWith] def unordered (a b : T) : Bool := (unorderedWith a b).1

/-! ## Classification -/

def isNaN (a : T) : Bool := Bits.isNaN (f := fmt) a
def isSNaN (a : T) : Bool := Bits.isSNaN (f := fmt) a
def isInf (a : T) : Bool := Bits.isInf (f := fmt) a
def isFinite (a : T) : Bool := Bits.isFinite (f := fmt) a
def isZero (a : T) : Bool := Bits.isZero (f := fmt) a
def isSubnormal (a : T) : Bool := Bits.isSubnormal (f := fmt) a
def signbit (a : T) : Bool := Bits.sign (f := fmt) a

/-! ## Conversions between formats -/

/-- To binary16 (`(_Float16) x`, `(float) x`, `(double) x`), rounded. -/
def toF16With (env : Env) (a : T) : BitVec 16 × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode fmt Format.binary16 a
@[inherit_doc toF16With] def toF16 (a : T) : BitVec 16 := (toF16With Env.default a).1
/-- From binary16: exact (a signalling NaN is quieted with invalid). -/
def ofF16With (env : Env) (a : BitVec 16) : T × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode Format.binary16 fmt a
@[inherit_doc ofF16With] def ofF16 (a : BitVec 16) : T := (ofF16With Env.default a).1

/-- To binary32 (`(_Float16) x`, `(float) x`, `(double) x`), rounded. -/
def toF32With (env : Env) (a : T) : BitVec 32 × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode fmt Format.binary32 a
@[inherit_doc toF32With] def toF32 (a : T) : BitVec 32 := (toF32With Env.default a).1
/-- From binary32: exact (a signalling NaN is quieted with invalid). -/
def ofF32With (env : Env) (a : BitVec 32) : T × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode Format.binary32 fmt a
@[inherit_doc ofF32With] def ofF32 (a : BitVec 32) : T := (ofF32With Env.default a).1

/-- To binary64 (`(_Float16) x`, `(float) x`, `(double) x`), rounded. -/
def toF64With (env : Env) (a : T) : BitVec 64 × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode fmt Format.binary64 a
@[inherit_doc toF64With] def toF64 (a : T) : BitVec 64 := (toF64With Env.default a).1
/-- From binary64: exact (a signalling NaN is quieted with invalid). -/
def ofF64With (env : Env) (a : BitVec 64) : T × Flags :=
  IEEEFloat.Spec.convert f128Policy env.mode Format.binary64 fmt a
@[inherit_doc ofF64With] def ofF64 (a : BitVec 64) : T := (ofF64With Env.default a).1

/-! ## Integers to binary128 -/

/-- From a signed 32-bit integer, rounded once (exact below 128 bits). -/
def ofInt32With (env : Env) (x : BitVec 32) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode x.toInt
@[inherit_doc ofInt32With] def ofInt32 (x : BitVec 32) : T := (ofInt32With Env.default x).1

/-- From a signed 64-bit integer, rounded once (exact below 128 bits). -/
def ofInt64With (env : Env) (x : BitVec 64) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode x.toInt
@[inherit_doc ofInt64With] def ofInt64 (x : BitVec 64) : T := (ofInt64With Env.default x).1

/-- From a signed 128-bit integer, rounded once. -/
def ofInt128With (env : Env) (x : BitVec 128) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode x.toInt
@[inherit_doc ofInt128With] def ofInt128 (x : BitVec 128) : T := (ofInt128With Env.default x).1

/-- From a unsigned 32-bit integer, rounded once (exact below 128 bits). -/
def ofUInt32With (env : Env) (x : BitVec 32) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode (x.toNat : Int)
@[inherit_doc ofUInt32With] def ofUInt32 (x : BitVec 32) : T := (ofUInt32With Env.default x).1

/-- From a unsigned 64-bit integer, rounded once (exact below 128 bits). -/
def ofUInt64With (env : Env) (x : BitVec 64) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode (x.toNat : Int)
@[inherit_doc ofUInt64With] def ofUInt64 (x : BitVec 64) : T := (ofUInt64With Env.default x).1

/-- From a unsigned 128-bit integer, rounded once. -/
def ofUInt128With (env : Env) (x : BitVec 128) : T × Flags := IEEEFloat.Spec.ofInt f128Policy fmt env.mode (x.toNat : Int)
@[inherit_doc ofUInt128With] def ofUInt128 (x : BitVec 128) : T := (ofUInt128With Env.default x).1

/-! ## binary128 to integers

C's conversions truncate (C11 6.3.1.4), whatever the rounding mode. -/

/-- `(32-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncInt32 (a : T) : BitVec 32 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 32 a

/-- `(64-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncInt64 (a : T) : BitVec 64 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 64 a

/-- `(128-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncInt128 (a : T) : BitVec 128 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 128 a

/-- `(unsigned 32-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncUInt32 (a : T) : BitVec 32 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 32 a

/-- `(unsigned 64-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncUInt64 (a : T) : BitVec 64 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 64 a

/-- `(unsigned 128-bit) x` as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/
def truncUInt128 (a : T) : BitVec 128 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 128 a

/-! ## Specification forms (`none` where C11 6.3.1.4 is undefined) -/

def toInt32? (a : T) : Option Int32 :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
def toInt64? (a : T) : Option Int64 :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
/-- To `__int128`, as a `BitVec 128`. -/
def toInt128? (a : T) : Option (BitVec 128) :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 127)) (2 ^ 127 - 1) a).map (BitVec.ofInt 128)
def toUInt32? (a : T) : Option UInt32 :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : T) : Option UInt64 :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)
/-- To `unsigned __int128`, as a `BitVec 128`. -/
def toUInt128? (a : T) : Option (BitVec 128) :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 128 - 1) a).map (BitVec.ofInt 128)

end F128

end AArch64Float

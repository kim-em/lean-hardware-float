/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Policy
public import IEEEFloat.Types

@[expose] public section

/-!
# binary128 on AArch64: the operations on `IEEEFloat.F128`

`AArch64Float.F128` is C's `long double` on AArch64 (IEEE 754-2019
binary128, `⟨15, 113⟩`), computed by soft-float routines rather than
instructions.  The values are the shared value type `IEEEFloat.F128`
(`IEEEFloat/Types.lean`), the bit pattern in two `UInt64` words; the
architecture-neutral functions (classification, `sign`, `toRat?`, `neg`
and `abs`) are the value type's own (`x.isNaN`, `x.neg`).  Each operation
is the core's generic specification at `Format.binary128` under the
observed policy `f128Policy` (`sqrt`: `f128SqrtPolicy`), returning the
IEEE flags it raises as FPSR cumulative flags would record them:

* `F128.addWith rm a b : F128 × Flags`: the result and flags in rounding
  mode `rm`.  The routines read only `FPCR.RMode` (they ignore `FZ`, `DN`,
  `AHP` and the trap enables; `AArch64Float/F128/Policy.lean`), so the
  operation under an FPCR `env` is `F128.addWith env.mode a b`, and there
  are no `…Env` forms.  Operations that do not round (the comparisons, the
  exact widenings `ofF16With` … `ofF64With` and the truncating conversions
  to integers) take no mode;
* `F128.add a b : F128`: round to nearest even, flags discarded.

Operand order is C's: `fma x y z` is `fmal(x, y, z) = x * y + z`.  Integer
operands and results are Lean core's `Int32`, `Int64`, `UInt32` and
`UInt64`; 128-bit integers are `BitVec 128`.  The conversions to integers
are C's truncating casts as the runtime performs them (`truncInt32With` …
`truncUInt128With`: saturating, NaNs by their sign, with invalid), and
their specification forms `toInt32?` … `toUInt128?` (`none` where C11
6.3.1.4 leaves the conversion undefined).  `docs/SPEC.md` §28 states the
rules.
-/

namespace AArch64Float

open IEEEFloat

namespace F128

open IEEEFloat.F128 (lift)

/-- The format. -/
abbrev fmt : Format := Format.binary128

/-- Addition `a + b` (`__addtf3`). -/
def addWith (rm : RoundingMode) (a b : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.add f128Policy fmt rm a.toBits b.toBits)
@[inherit_doc addWith] def add (a b : F128) : F128 := (addWith .nearestEven a b).1

/-- Subtraction `a - b` (`__subtf3`). -/
def subWith (rm : RoundingMode) (a b : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.sub f128Policy fmt rm a.toBits b.toBits)
@[inherit_doc subWith] def sub (a b : F128) : F128 := (subWith .nearestEven a b).1

/-- Multiplication `a * b` (`__multf3`). -/
def mulWith (rm : RoundingMode) (a b : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.mul f128Policy fmt rm a.toBits b.toBits)
@[inherit_doc mulWith] def mul (a b : F128) : F128 := (mulWith .nearestEven a b).1

/-- Division `a / b` (`__divtf3`). -/
def divWith (rm : RoundingMode) (a b : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.div f128Policy fmt rm a.toBits b.toBits)
@[inherit_doc divWith] def div (a b : F128) : F128 := (divWith .nearestEven a b).1

/-- Square root (`sqrtl`), with the A64 default NaN (`f128SqrtPolicy`). -/
def sqrtWith (rm : RoundingMode) (a : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.sqrt f128SqrtPolicy fmt rm a.toBits)
@[inherit_doc sqrtWith] def sqrt (a : F128) : F128 := (sqrtWith .nearestEven a).1

/-- Fused multiply-add `fmal(x, y, z) = x * y + z`, rounded once. -/
def fmaWith (rm : RoundingMode) (x y z : F128) : F128 × Flags :=
  lift (IEEEFloat.Spec.fma f128Policy fmt rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : F128) : F128 := (fmaWith .nearestEven x y z).1

/-! ## Comparisons -/

/-- The four-way comparison, `signaling` (invalid for any NaN, `<` and
`<=`) or quiet (invalid for a signalling NaN only, `==` and `isless`). -/
def compareWith (signaling : Bool) (a b : F128) : IEEEFloat.Spec.Cmp × Flags :=
  IEEEFloat.Spec.compare f128Policy fmt signaling a.toBits b.toBits
/-- The four-way comparison, flags discarded. -/
def cmp (a b : F128) : IEEEFloat.Spec.Cmp := (compareWith false a b).1

/-- IEEE `compareQuietEqual` (C `==`). -/
def eqWith (a b : F128) : Bool × Flags := IEEEFloat.Spec.eq f128Policy fmt a.toBits b.toBits
@[inherit_doc eqWith] def eq (a b : F128) : Bool := (eqWith a b).1
/-- IEEE `compareSignalingLess` (C `<`). -/
def ltWith (a b : F128) : Bool × Flags := IEEEFloat.Spec.lt f128Policy fmt a.toBits b.toBits
@[inherit_doc ltWith] def lt (a b : F128) : Bool := (ltWith a b).1
/-- IEEE `compareSignalingLessEqual` (C `<=`). -/
def leWith (a b : F128) : Bool × Flags := IEEEFloat.Spec.le f128Policy fmt a.toBits b.toBits
@[inherit_doc leWith] def le (a b : F128) : Bool := (leWith a b).1
/-- IEEE `compareQuietUnordered` (C `isunordered`). -/
def unorderedWith (a b : F128) : Bool × Flags := IEEEFloat.Spec.unordered f128Policy fmt a.toBits b.toBits
@[inherit_doc unorderedWith] def unordered (a b : F128) : Bool := (unorderedWith a b).1

/-! ## Conversions between formats -/

/-- To binary16 (`(_Float16) x`), rounded. -/
def toF16With (rm : RoundingMode) (a : F128) : F16 × Flags :=
  F16.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary16 a.toBits)
@[inherit_doc toF16With] def toF16 (a : F128) : F16 := (toF16With .nearestEven a).1
/-- From binary16: exact (a signalling NaN is quieted with invalid). -/
def ofF16With (a : F16) : F128 × Flags :=
  lift (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary16 fmt a.toBits)
@[inherit_doc ofF16With] def ofF16 (a : F16) : F128 := (ofF16With a).1

/-- To binary32 (`(float) x`), rounded. -/
def toF32With (rm : RoundingMode) (a : F128) : F32 × Flags :=
  F32.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary32 a.toBits)
@[inherit_doc toF32With] def toF32 (a : F128) : F32 := (toF32With .nearestEven a).1
/-- From binary32: exact (a signalling NaN is quieted with invalid). -/
def ofF32With (a : F32) : F128 × Flags :=
  lift (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary32 fmt a.toBits)
@[inherit_doc ofF32With] def ofF32 (a : F32) : F128 := (ofF32With a).1

/-- To binary64 (`(double) x`), rounded. -/
def toF64With (rm : RoundingMode) (a : F128) : F64 × Flags :=
  F64.lift (IEEEFloat.Spec.convert f128Policy rm fmt Format.binary64 a.toBits)
@[inherit_doc toF64With] def toF64 (a : F128) : F64 := (toF64With .nearestEven a).1
/-- From binary64: exact (a signalling NaN is quieted with invalid). -/
def ofF64With (a : F64) : F128 × Flags :=
  lift (IEEEFloat.Spec.convert f128Policy .nearestEven Format.binary64 fmt a.toBits)
@[inherit_doc ofF64With] def ofF64 (a : F64) : F128 := (ofF64With a).1

/-! ## Integers to binary128 -/

/-- From a signed 32-bit integer (exact). -/
def ofInt32With (rm : RoundingMode) (x : Int32) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm x.toInt)
@[inherit_doc ofInt32With] def ofInt32 (x : Int32) : F128 := (ofInt32With .nearestEven x).1

/-- From a signed 64-bit integer (exact). -/
def ofInt64With (rm : RoundingMode) (x : Int64) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm x.toInt)
@[inherit_doc ofInt64With] def ofInt64 (x : Int64) : F128 := (ofInt64With .nearestEven x).1

/-- From a signed 128-bit integer, rounded once. -/
def ofInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm x.toInt)
@[inherit_doc ofInt128With] def ofInt128 (x : BitVec 128) : F128 := (ofInt128With .nearestEven x).1

/-- From an unsigned 32-bit integer (exact). -/
def ofUInt32With (rm : RoundingMode) (x : UInt32) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm (x.toNat : Int))
@[inherit_doc ofUInt32With] def ofUInt32 (x : UInt32) : F128 := (ofUInt32With .nearestEven x).1

/-- From an unsigned 64-bit integer (exact). -/
def ofUInt64With (rm : RoundingMode) (x : UInt64) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm (x.toNat : Int))
@[inherit_doc ofUInt64With] def ofUInt64 (x : UInt64) : F128 := (ofUInt64With .nearestEven x).1

/-- From an unsigned 128-bit integer, rounded once. -/
def ofUInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags :=
  lift (IEEEFloat.Spec.ofInt f128Policy fmt rm (x.toNat : Int))
@[inherit_doc ofUInt128With] def ofUInt128 (x : BitVec 128) : F128 := (ofUInt128With .nearestEven x).1

/-! ## binary128 to integers

C's conversions truncate (C11 6.3.1.4), whatever the rounding mode.  Each
`trunc…With` is the conversion as the runtime computes it: truncated, with
inexact when that changes the value; a NaN, an infinity or an out-of-range
value gives the bound on its side (a NaN by its sign) with invalid. -/

/-- `(int32_t) x` (`__fixtfsi`). -/
def truncInt32With (a : F128) : Int32 × Flags :=
  let r := IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 32 a.toBits; (Int32.ofBitVec r.1, r.2)
@[inherit_doc truncInt32With] def truncInt32 (a : F128) : Int32 := (truncInt32With a).1

/-- `(int64_t) x` (`__fixtfdi`). -/
def truncInt64With (a : F128) : Int64 × Flags :=
  let r := IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 64 a.toBits; (Int64.ofBitVec r.1, r.2)
@[inherit_doc truncInt64With] def truncInt64 (a : F128) : Int64 := (truncInt64With a).1

/-- `(__int128) x` (`__fixtfti`), as a `BitVec 128`. -/
def truncInt128With (a : F128) : BitVec 128 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero true 128 a.toBits
@[inherit_doc truncInt128With] def truncInt128 (a : F128) : BitVec 128 := (truncInt128With a).1

/-- `(uint32_t) x` (`__fixunstfsi`). -/
def truncUInt32With (a : F128) : UInt32 × Flags :=
  let r := IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 32 a.toBits; (UInt32.ofBitVec r.1, r.2)
@[inherit_doc truncUInt32With] def truncUInt32 (a : F128) : UInt32 := (truncUInt32With a).1

/-- `(uint64_t) x` (`__fixunstfdi`). -/
def truncUInt64With (a : F128) : UInt64 × Flags :=
  let r := IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 64 a.toBits; (UInt64.ofBitVec r.1, r.2)
@[inherit_doc truncUInt64With] def truncUInt64 (a : F128) : UInt64 := (truncUInt64With a).1

/-- `(unsigned __int128) x` (`__fixunstfti`), as a `BitVec 128`. -/
def truncUInt128With (a : F128) : BitVec 128 × Flags :=
  IEEEFloat.Spec.toInt f128Policy fmt .towardZero false 128 a.toBits
@[inherit_doc truncUInt128With] def truncUInt128 (a : F128) : BitVec 128 := (truncUInt128With a).1

/-! ## Specification forms (`none` where C11 6.3.1.4 is undefined) -/

def toInt32? (a : F128) : Option Int32 :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 31)) (2 ^ 31 - 1) a.toBits).map Int32.ofInt
def toInt64? (a : F128) : Option Int64 :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 63)) (2 ^ 63 - 1) a.toBits).map Int64.ofInt
/-- To `__int128`, as a `BitVec 128`. -/
def toInt128? (a : F128) : Option (BitVec 128) :=
  (IEEEFloat.Spec.toInt? fmt (-(2 ^ 127)) (2 ^ 127 - 1) a.toBits).map (BitVec.ofInt 128)
def toUInt32? (a : F128) : Option UInt32 :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 32 - 1) a.toBits).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : F128) : Option UInt64 :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 64 - 1) a.toBits).map (fun t => UInt64.ofNat t.toNat)
/-- To `unsigned __int128`, as a `BitVec 128`. -/
def toUInt128? (a : F128) : Option (BitVec 128) :=
  (IEEEFloat.Spec.toInt? fmt 0 (2 ^ 128 - 1) a.toBits).map (BitVec.ofInt 128)

end F128

end AArch64Float

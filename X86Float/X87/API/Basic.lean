/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Ext
public import X86Float.X87.Spec.Arith

open IEEEFloat

@[expose] public section

/-!
# Public API: the x87 instructions on `X86Float.X87.Ext`

The operations of the x87 unit on its 80-bit values `X86Float.X87.Ext`
(`X86Float/X87/Ext.lean`), in `X86Float.X87.Ext`, so that they read as
methods (`x.cls`, `x.neg`, `Ext.addWith rm x y`).  The suffixes follow the
binary32/binary64 API (`X86Float/API.lean`):

* `Ext.add x y : Ext`: round to nearest, the value only;
* `Ext.addWith rm x y : Ext × Status`: rounding mode `rm` (the `RC` field)
  at precision control extended, with the flags the instruction raises and
  the `C1` bit it writes (`Status`); the operations that do not round
  (`ofF32With`, `cvtt32With`) take no mode;
* `Ext.addEnv env x y` and `Ext.arithEnv env op x y`
  (`X86Float/X87/APIEnv.lean`): the whole control and status word.

Integer operands and results are Lean core's `Int16`, `Int32`, `Int64` and
`UInt64`; 128-bit integers are `BitVec 128`.  The binary32 and binary64
operands are the value types `IEEEFloat.F32` and `IEEEFloat.F64`.  The
operand order matches the instruction: `Ext.subWith rm x y` is `fsub` with
`x` in `ST(0)`, `x - y`.

All of these are *definitionally* the specification (`X86Float/X87/Spec/Basic.lean`,
`X86Float/X87/Spec/Arith.lean`) on `toBits`, so consumers can unfold them to it;
execution is made fast by the proved `@[csimp]` replacements of
`X86Float/X87/Fast/Csimp.lean`, which work on the two words.
-/

namespace X86Float
namespace X87
namespace Ext

/-! ## Constants and classification -/

/-- The QNaN floating-point indefinite (`0xFFFF C000000000000000`). -/
def indefinite : Ext := ofBits X87.indefinite

/-- The class of the encoding: a canonical class, or one of the
non-canonical encodings. -/
def cls (x : Ext) : XClass := X87.cls x.toBits
/-- Is the `J` bit the one the biased exponent implies? -/
def isCanonical (x : Ext) : Bool := XBits.isCanonical x.toBits
/-- Is the encoding one the arithmetic instructions reject (an unnormal, a
pseudo-infinity or a pseudo-NaN)? -/
def isUnsupported (x : Ext) : Bool := (X87.cls x.toBits).isUnsupported
/-- The sign bit. -/
def sign (x : Ext) : Bool := XBits.sign x.toBits
/-- The value of a finite encoding (a pseudo-denormal read as its value). -/
def toRat? (x : Ext) : Option Rat := XBits.toRat? x.toBits
/-- The class `fxam` writes to `C3 C2 C0`. -/
def fxamClass (x : Ext) : FxamClass := X87.fxamClass x.toBits
/-- `fxam`: the class, and the sign it writes to `C1`. -/
def fxam (x : Ext) : FxamClass × Bool := X87.fxam x.toBits

/-- `fchs`: the sign bit flipped, on every encoding. -/
def neg (x : Ext) : Ext := ofBits (X87.fchs x.toBits).1
/-- `fabs`: the sign bit cleared, on every encoding. -/
def abs (x : Ext) : Ext := ofBits (X87.fabs x.toBits).1

/-! ## Conversions between floating formats -/

/-- `fld m32fp`: exact; invalid for an SNaN (quieted), denormal for a
subnormal. -/
def ofF32With (a : F32) : Ext × Status := lift (X87.fld32 a.toBits)
@[inherit_doc ofF32With] def ofF32 (a : F32) : Ext := (ofF32With a).1

/-- `fld m64fp`. -/
def ofF64With (a : F64) : Ext × Status := lift (X87.fld64 a.toBits)
@[inherit_doc ofF64With] def ofF64 (a : F64) : Ext := (ofF64With a).1

/-- `fst m32fp`, rounding in mode `rm`. -/
def toF32With (rm : RoundingMode) (x : Ext) : F32 × Status :=
  (F32.ofBits (X87.fst32 rm x.toBits).1, (X87.fst32 rm x.toBits).2)
@[inherit_doc toF32With] def toF32 (x : Ext) : F32 := (toF32With .nearestEven x).1

/-- `fst m64fp`, rounding in mode `rm`. -/
def toF64With (rm : RoundingMode) (x : Ext) : F64 × Status :=
  (F64.ofBits (X87.fst64 rm x.toBits).1, (X87.fst64 rm x.toBits).2)
@[inherit_doc toF64With] def toF64 (x : Ext) : F64 := (toF64With .nearestEven x).1

/-! ## Integers -/

/-- An integer rounded in mode `rm` (exact below `2^64`). -/
def ofIntWith (rm : RoundingMode) (n : Int) : Ext × Status := lift (X87.ofInt rm n)
@[inherit_doc ofIntWith] def ofInt (n : Int) : Ext := (ofIntWith .nearestEven n).1

/-- `fild m16int`: exact. -/
def ofInt16 (n : Int16) : Ext := ofBits (X87.fild 16 n.toBitVec).1
/-- `fild m32int`: exact. -/
def ofInt32 (n : Int32) : Ext := ofBits (X87.fild 32 n.toBitVec).1
/-- `fild m64int`: exact. -/
def ofInt64 (n : Int64) : Ext := ofBits (X87.ofInt64 n)
/-- A 64-bit unsigned integer: exact. -/
def ofUInt64 (n : UInt64) : Ext := ofBits (X87.ofUInt64 n)
/-- A 128-bit signed integer, rounded in mode `rm`. -/
def ofInt128With (rm : RoundingMode) (n : BitVec 128) : Ext × Status := lift (X87.ofInt128With rm n)
@[inherit_doc ofInt128With] def ofInt128 (n : BitVec 128) : Ext := (ofInt128With .nearestEven n).1
/-- A 128-bit unsigned integer, rounded in mode `rm`. -/
def ofUInt128With (rm : RoundingMode) (n : BitVec 128) : Ext × Status := lift (X87.ofUInt128With rm n)
@[inherit_doc ofUInt128With] def ofUInt128 (n : BitVec 128) : Ext := (ofUInt128With .nearestEven n).1

/-- `fist m16int`, rounding in mode `rm`; the integer indefinite with
invalid for a NaN, an infinity, an unsupported encoding or an out-of-range
value. -/
def cvt16With (rm : RoundingMode) (x : Ext) : Int16 × Status :=
  (Int16.ofBitVec (X87.fist rm 16 x.toBits).1, (X87.fist rm 16 x.toBits).2)
/-- `fist m32int`. -/
def cvt32With (rm : RoundingMode) (x : Ext) : Int32 × Status :=
  (Int32.ofBitVec (X87.fist rm 32 x.toBits).1, (X87.fist rm 32 x.toBits).2)
/-- `fistp m64int`. -/
def cvt64With (rm : RoundingMode) (x : Ext) : Int64 × Status :=
  (Int64.ofBitVec (X87.fist rm 64 x.toBits).1, (X87.fist rm 64 x.toBits).2)
@[inherit_doc cvt16With] def cvt16 (x : Ext) : Int16 := (cvt16With .nearestEven x).1
@[inherit_doc cvt32With] def cvt32 (x : Ext) : Int32 := (cvt32With .nearestEven x).1
@[inherit_doc cvt64With] def cvt64 (x : Ext) : Int64 := (cvt64With .nearestEven x).1

/-- `fisttp m16int`: truncation, whatever the rounding mode. -/
def cvtt16With (x : Ext) : Int16 × Status :=
  (Int16.ofBitVec (X87.fisttp 16 x.toBits).1, (X87.fisttp 16 x.toBits).2)
/-- `fisttp m32int`. -/
def cvtt32With (x : Ext) : Int32 × Status :=
  (Int32.ofBitVec (X87.fisttp 32 x.toBits).1, (X87.fisttp 32 x.toBits).2)
/-- `fisttp m64int`. -/
def cvtt64With (x : Ext) : Int64 × Status :=
  (Int64.ofBitVec (X87.fisttp 64 x.toBits).1, (X87.fisttp 64 x.toBits).2)
@[inherit_doc cvtt16With] def cvtt16 (x : Ext) : Int16 := (cvtt16With x).1
@[inherit_doc cvtt32With] def cvtt32 (x : Ext) : Int32 := (cvtt32With x).1
@[inherit_doc cvtt64With] def cvtt64 (x : Ext) : Int64 := (cvtt64With x).1

/-- Truncation to an integer type, `none` for a NaN, an infinity, an
unsupported encoding or a value out of range (C11 6.3.1.4). -/
def toInt16? (x : Ext) : Option Int16 := X87.toInt16? x.toBits
@[inherit_doc toInt16?] def toInt32? (x : Ext) : Option Int32 := X87.toInt32? x.toBits
@[inherit_doc toInt16?] def toInt64? (x : Ext) : Option Int64 := X87.toInt64? x.toBits
@[inherit_doc toInt16?] def toUInt16? (x : Ext) : Option UInt16 := X87.toUInt16? x.toBits
@[inherit_doc toInt16?] def toUInt32? (x : Ext) : Option UInt32 := X87.toUInt32? x.toBits
@[inherit_doc toInt16?] def toUInt64? (x : Ext) : Option UInt64 := X87.toUInt64? x.toBits
@[inherit_doc toInt16?] def toInt128? (x : Ext) : Option (BitVec 128) := X87.toInt128? x.toBits
@[inherit_doc toInt16?] def toUInt128? (x : Ext) : Option (BitVec 128) := X87.toUInt128? x.toBits

/-! ## Arithmetic -/

/-- An arithmetic instruction on two registers, `ST(0) op ST(i)` (`fsubr`
and `fdivr` reversed). -/
def arithWith (op : ArithOp) (rm : RoundingMode) (x y : Ext) : Ext × Status :=
  lift (X87.arithReg op rm x.toBits y.toBits)
/-- An arithmetic instruction on `ST(0)` and an `m32fp` operand. -/
def arithF32With (op : ArithOp) (rm : RoundingMode) (x : Ext) (m : F32) : Ext × Status :=
  lift (X87.arithM32 op rm x.toBits m.toBits)
/-- An arithmetic instruction on `ST(0)` and an `m64fp` operand. -/
def arithF64With (op : ArithOp) (rm : RoundingMode) (x : Ext) (m : F64) : Ext × Status :=
  lift (X87.arithM64 op rm x.toBits m.toBits)
/-- An arithmetic instruction on `ST(0)` and an `m16int` operand (`fiadd` …). -/
def arithInt16With (op : ArithOp) (rm : RoundingMode) (x : Ext) (n : Int16) : Ext × Status :=
  lift (X87.arithInt op rm 16 x.toBits n.toBitVec)
/-- An arithmetic instruction on `ST(0)` and an `m32int` operand. -/
def arithInt32With (op : ArithOp) (rm : RoundingMode) (x : Ext) (n : Int32) : Ext × Status :=
  lift (X87.arithInt op rm 32 x.toBits n.toBitVec)

/-- `fadd`. -/
def addWith (rm : RoundingMode) (x y : Ext) : Ext × Status := arithWith .add rm x y
@[inherit_doc addWith] def add (x y : Ext) : Ext := (addWith .nearestEven x y).1
/-- `fsub`: `x - y`. -/
def subWith (rm : RoundingMode) (x y : Ext) : Ext × Status := arithWith .sub rm x y
@[inherit_doc subWith] def sub (x y : Ext) : Ext := (subWith .nearestEven x y).1
/-- `fmul`. -/
def mulWith (rm : RoundingMode) (x y : Ext) : Ext × Status := arithWith .mul rm x y
@[inherit_doc mulWith] def mul (x y : Ext) : Ext := (mulWith .nearestEven x y).1
/-- `fdiv`: `x / y`. -/
def divWith (rm : RoundingMode) (x y : Ext) : Ext × Status := arithWith .div rm x y
@[inherit_doc divWith] def div (x y : Ext) : Ext := (divWith .nearestEven x y).1
/-- `fsqrt`. -/
def sqrtWith (rm : RoundingMode) (x : Ext) : Ext × Status := lift (X87.fsqrt rm x.toBits)
@[inherit_doc sqrtWith] def sqrt (x : Ext) : Ext := (sqrtWith .nearestEven x).1
/-- The fused multiply-add `x * y + z`, one rounding (no instruction; the
library's operation on the x87 format, with the x87 NaN and flag rules). -/
def fmaWith (rm : RoundingMode) (x y z : Ext) : Ext × Status :=
  lift (X87.fma rm x.toBits y.toBits z.toBits)
@[inherit_doc fmaWith] def fma (x y z : Ext) : Ext := (fmaWith .nearestEven x y z).1

/-! ## Comparisons -/

/-- `fcom ST(i)`: the codes for `C3 C2 C0`; invalid for any NaN. -/
def fcom (x y : Ext) : CmpOutcome := X87.fcom x.toBits y.toBits
/-- `fucom ST(i)`: invalid only for an SNaN. -/
def fucom (x y : Ext) : CmpOutcome := X87.fucom x.toBits y.toBits
/-- `fcomi ST(i)`: the codes for `ZF PF CF`. -/
def fcomi (x y : Ext) : CmpOutcome := X87.fcomi x.toBits y.toBits
/-- `fucomi ST(i)`. -/
def fucomi (x y : Ext) : CmpOutcome := X87.fucomi x.toBits y.toBits
/-- `ftst`: the comparison with `+0`. -/
def ftst (x : Ext) : CmpOutcome := X87.ftst x.toBits
/-- `fcom m32fp`. -/
def fcomF32 (x : Ext) (m : F32) : CmpOutcome := X87.fcomM32 x.toBits m.toBits
/-- `fcom m64fp`. -/
def fcomF64 (x : Ext) (m : F64) : CmpOutcome := X87.fcomM64 x.toBits m.toBits
/-- An IEEE 754 comparison predicate, with the flags of the signalling
(`signaling`) or quiet comparison. -/
def cmpPredWith (signaling : Bool) (p : CmpPred) (x y : Ext) : Bool × Flags :=
  X87.cmpPredWith signaling p x.toBits y.toBits
/-- An IEEE 754 comparison predicate. -/
def cmpPred (p : CmpPred) (x y : Ext) : Bool := X87.cmpPred p x.toBits y.toBits

end Ext
end X87
end X86Float

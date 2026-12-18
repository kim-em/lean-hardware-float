/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.F128.Basic
public import AArch64Float.F128.Fast.Basic

@[expose] public section

/-!
# The binary128 operations in integer arithmetic

`AArch64Float.F128.Fast.addWith` and the rest: one definition for each
operation of `AArch64Float/F128/Basic.lean`, with the same name and type,
computed from the two words by the `Nat` kernels of
`AArch64Float/F128/Fast/Basic.lean` at `Format.binary128`, the result read back into
the two words (`ofBits`).  The sign and biased exponent come from `hi` and
the fraction from both words (`fieldsOf`); the arithmetic kernels' field
forms (`addF`, …) build the bit pattern `toBits` only for a NaN result.  The
comparisons work on the words (`eqWith_eqG`, `key_lt_words`), narrowing
rounds a normal operand from a 63-bit round-to-odd significand (`sigOdd`,
`narrow_convG`), and truncation reads a magnitude below `2^48` from `hi`
(`truncW_eq`).
`AArch64Float/F128/Fast/Csimp.lean` proves each equal to the operation it
implements and installs it with `@[csimp]`.
-/

namespace AArch64Float
namespace F128
namespace Fast

open IEEEFloat
open IEEEFloat.F128 (lift)
open AArch64Float.F128 (fmt)

/-- The sign, biased exponent and fraction of `a`, read from the words. -/
@[inline] def fieldsOf (a : F128) : Bool × Nat × Nat :=
  (F128.Fast.sign a, (F128.Fast.bexp a).toNat, F128.Fast.frac a)
/-- `addF` on the fields read from the words. -/
@[inline] def addW (rm : RoundingMode) (negB : Bool) (a b : F128) : Bits fmt × Flags :=
  let (sa, ea, ma) := fieldsOf a
  let (sb, eb, mb) := fieldsOf b
  addF fmt rm negB (fun _ => a.toBits) (fun _ => b.toBits) sa ea ma sb eb mb
@[inline] def mulW (rm : RoundingMode) (a b : F128) : Bits fmt × Flags :=
  let (sa, ea, ma) := fieldsOf a
  let (sb, eb, mb) := fieldsOf b
  mulF fmt rm (fun _ => a.toBits) (fun _ => b.toBits) sa ea ma sb eb mb
@[inline] def divW (rm : RoundingMode) (a b : F128) : Bits fmt × Flags :=
  let (sa, ea, ma) := fieldsOf a
  let (sb, eb, mb) := fieldsOf b
  divF fmt rm (fun _ => a.toBits) (fun _ => b.toBits) sa ea ma sb eb mb
@[inline] def sqrtW (rm : RoundingMode) (a : F128) : Bits fmt × Flags :=
  let (sa, ea, ma) := fieldsOf a
  sqrtF fmt rm (fun _ => a.toBits) sa ea ma
@[inline] def fmaW (rm : RoundingMode) (x y z : F128) : Bits fmt × Flags :=
  let (sx, ex, mx) := fieldsOf x
  let (sy, ey, my) := fieldsOf y
  let (sz, ez, mz) := fieldsOf z
  fmaF fmt rm (fun _ => x.toBits) (fun _ => y.toBits) (fun _ => z.toBits) sx ex mx sy ey my sz ez mz

def addWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (addW rm false a b)
def add (a b : F128) : F128 := F128.ofBits (addW .nearestEven false a b).1
def subWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (addW rm true a b)
def sub (a b : F128) : F128 := F128.ofBits (addW .nearestEven true a b).1
def mulWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (mulW rm a b)
def mul (a b : F128) : F128 := F128.ofBits (mulW .nearestEven a b).1
def divWith (rm : RoundingMode) (a b : F128) : F128 × Flags := lift (divW rm a b)
def div (a b : F128) : F128 := F128.ofBits (divW .nearestEven a b).1
def sqrtWith (rm : RoundingMode) (a : F128) : F128 × Flags := lift (sqrtW rm a)
def sqrt (a : F128) : F128 := F128.ofBits (sqrtW .nearestEven a).1
def fmaWith (rm : RoundingMode) (x y z : F128) : F128 × Flags := lift (fmaW rm x y z)
def fma (x y z : F128) : F128 := F128.ofBits (fmaW .nearestEven x y z).1

/-- Both operands are zeros: every bit but the two signs is clear. -/
@[inline] def bothZero (a b : F128) : Bool :=
  (a.lo ||| b.lo) == 0 && ((a.hi ||| b.hi) &&& 0x7FFFFFFFFFFFFFFF) == 0
/-- `compareQuietEqual` on the words: neither operand a NaN, and the same
words or two zeros; invalid for a signalling NaN. -/
def eqWith (a b : F128) : Bool × Flags :=
  (!(F128.Fast.isNaN a || F128.Fast.isNaN b) && (a.lo == b.lo && a.hi == b.hi || bothZero a b),
    { invalid := F128.Fast.isSNaN a || F128.Fast.isSNaN b })
def eq (a b : F128) : Bool := (eqWith a b).1
/-- The magnitude of `a` (every bit but the sign) is below that of `b`. -/
@[inline] def magLt (a b : F128) : Bool :=
  let ah := a.hi &&& 0x7FFFFFFFFFFFFFFF
  let bh := b.hi &&& 0x7FFFFFFFFFFFFFFF
  ah < bh || (ah == bh && a.lo < b.lo)
/-- On non-NaN operands, `a` is below `b`: by magnitude for equal signs,
reversed when both are negative, and a negative below a positive unless
both are zeros. -/
@[inline] def keyLt (a b : F128) : Bool :=
  if F128.Fast.sign a then (if F128.Fast.sign b then magLt b a else !bothZero a b)
  else (if F128.Fast.sign b then false else magLt a b)
/-- The four-way comparison on the words. -/
@[inline] def order (a b : F128) : Spec.Cmp :=
  if F128.Fast.isNaN a || F128.Fast.isNaN b then .unordered
  else if keyLt a b then .lt else if keyLt b a then .gt else .eq
def compareWith (signaling : Bool) (a b : F128) : Spec.Cmp × Flags :=
  (order a b, { invalid := bif signaling then F128.Fast.isNaN a || F128.Fast.isNaN b
    else F128.Fast.isSNaN a || F128.Fast.isSNaN b })
def cmp (a b : F128) : Spec.Cmp := order a b
def ltWith (a b : F128) : Bool × Flags :=
  (!(F128.Fast.isNaN a || F128.Fast.isNaN b) && keyLt a b,
    { invalid := F128.Fast.isNaN a || F128.Fast.isNaN b })
def lt (a b : F128) : Bool := (ltWith a b).1
def leWith (a b : F128) : Bool × Flags :=
  (!(F128.Fast.isNaN a || F128.Fast.isNaN b) && !keyLt b a,
    { invalid := F128.Fast.isNaN a || F128.Fast.isNaN b })
def le (a b : F128) : Bool := (leWith a b).1
def unorderedWith (a b : F128) : Bool × Flags :=
  (F128.Fast.isNaN a || F128.Fast.isNaN b, { invalid := F128.Fast.isSNaN a || F128.Fast.isSNaN b })
def unordered (a b : F128) : Bool := (unorderedWith a b).1

/-- The significand of a finite `a` from the words: the fraction, with the
hidden bit unless the biased exponent is zero. -/
@[inline] def sigW (a : F128) : Nat :=
  let h := a.hi &&& 0xFFFFFFFFFFFF
  (if F128.Fast.bexp a == 0 then h else h + 0x1000000000000).toNat * 2 ^ 64 + a.lo.toNat
/-- For a normal `a`, the round-to-odd quotient of `sigW a` by `2^50`, which
fits in 63 bits, from the words. -/
@[inline] def sigOdd (a : F128) : Nat :=
  let t := ((a.hi &&& 0xFFFFFFFFFFFF) + 0x1000000000000).toNat * 2 ^ 14 + (a.lo >>> 50).toNat
  if a.lo &&& 0x3FFFFFFFFFFFF == 0 || t % 2 == 1 then t else t + 1
open IEEEFloat.Fast.N in
/-- Narrowing to `dst`: the sign and biased exponent read from `hi`.  A normal
`a` going to a precision of at most 60 bits is rounded from `sigOdd`, any
other finite `a` from `sigW`. -/
@[inline] def narrow (dst : Format) (rm : RoundingMode) (a : F128) : Bits dst × Flags :=
  let e := F128.Fast.bexp a
  let s := F128.Fast.sign a
  if e == 0x7FFF then convFields fmt dst rm s e.toNat (F128.Fast.frac a)
  else if e != 0 && 1 ≤ dst.p && dst.p ≤ 60 then roundB dst rm s (sigOdd a) (qexpN (NC.of fmt) e.toNat + 50)
  else roundOr dst rm s (sigW a) (qexpN (NC.of fmt) e.toNat) s

def toF16With (rm : RoundingMode) (a : F128) : F16 × Flags := F16.lift (narrow Format.binary16 rm a)
def toF16 (a : F128) : F16 := F16.ofBits (narrow Format.binary16 .nearestEven a).1
def ofF16With (a : F16) : F128 × Flags := lift (convG Format.binary16 fmt .nearestEven a.toBits)
def ofF16 (a : F16) : F128 := F128.ofBits (convG Format.binary16 fmt .nearestEven a.toBits).1
def toF32With (rm : RoundingMode) (a : F128) : F32 × Flags := F32.lift (narrow Format.binary32 rm a)
def toF32 (a : F128) : F32 := F32.ofBits (narrow Format.binary32 .nearestEven a).1
def ofF32With (a : F32) : F128 × Flags := lift (convG Format.binary32 fmt .nearestEven a.toBits)
def ofF32 (a : F32) : F128 := F128.ofBits (convG Format.binary32 fmt .nearestEven a.toBits).1
def toF64With (rm : RoundingMode) (a : F128) : F64 × Flags := F64.lift (narrow Format.binary64 rm a)
def toF64 (a : F128) : F64 := F64.ofBits (narrow Format.binary64 .nearestEven a).1
def ofF64With (a : F64) : F128 × Flags := lift (convG Format.binary64 fmt .nearestEven a.toBits)
def ofF64 (a : F64) : F128 := F128.ofBits (convG Format.binary64 fmt .nearestEven a.toBits).1

def ofInt32With (x : Int32) : F128 × Flags := lift (ofIntG fmt .nearestEven x.toInt)
def ofInt32 (x : Int32) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofInt64With (x : Int64) : F128 × Flags := lift (ofIntG fmt .nearestEven x.toInt)
def ofInt64 (x : Int64) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags := lift (ofIntG fmt rm x.toInt)
def ofInt128 (x : BitVec 128) : F128 := F128.ofBits (ofIntG fmt .nearestEven x.toInt).1
def ofUInt32With (x : UInt32) : F128 × Flags := lift (ofIntG fmt .nearestEven (x.toNat : Int))
def ofUInt32 (x : UInt32) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1
def ofUInt64With (x : UInt64) : F128 × Flags := lift (ofIntG fmt .nearestEven (x.toNat : Int))
def ofUInt64 (x : UInt64) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1
def ofUInt128With (rm : RoundingMode) (x : BitVec 128) : F128 × Flags := lift (ofIntG fmt rm (x.toNat : Int))
def ofUInt128 (x : BitVec 128) : F128 := F128.ofBits (ofIntG fmt .nearestEven (x.toNat : Int)).1

/-- `truncCore` on the words: a magnitude below `1`, or below `2^48` (whose
integer part lies in `hi`), read from `hi` and the zero test of `lo`; any other
from the fields. -/
@[inline] def truncW (w : Nat) (a : F128) : Option (Int × Bool) :=
  let e := F128.Fast.bexp a
  if e < 0x3FFF then some (0, e == 0 && F128.Fast.fracZero a)
  else if e < 0x402F then
    let sh := ((a.hi &&& 0xFFFFFFFFFFFF) + 0x1000000000000).toNat
    let j := 0x402F - e.toNat
    let n := sh >>> j
    some (if F128.Fast.sign a then -(n : Int) else n, a.lo == 0 && n <<< j == sh)
  else truncFields fmt w (F128.Fast.sign a) e.toNat (F128.Fast.frac a)
/-- Truncation to a `w`-bit integer on the words. -/
@[inline] def trunc (signed : Bool) (w : Nat) (a : F128) : BitVec w × Flags :=
  truncOut signed w (F128.Fast.sign a) (truncW w a)
/-- `toIntQ` on the words. -/
@[inline] def toIntW (w : Nat) (lo hi : Int) (a : F128) : Option Int :=
  toIntOut lo hi (truncW w a)

def truncInt32With (a : F128) : Int32 × Flags :=
  let r := trunc true 32 a; (Int32.ofBitVec r.1, r.2)
def truncInt32 (a : F128) : Int32 := Int32.ofBitVec (trunc true 32 a).1
def truncInt64With (a : F128) : Int64 × Flags :=
  let r := trunc true 64 a; (Int64.ofBitVec r.1, r.2)
def truncInt64 (a : F128) : Int64 := Int64.ofBitVec (trunc true 64 a).1
def truncInt128With (a : F128) : BitVec 128 × Flags := trunc true 128 a
def truncInt128 (a : F128) : BitVec 128 := (trunc true 128 a).1
def truncUInt32With (a : F128) : UInt32 × Flags :=
  let r := trunc false 32 a; (UInt32.ofBitVec r.1, r.2)
def truncUInt32 (a : F128) : UInt32 := UInt32.ofBitVec (trunc false 32 a).1
def truncUInt64With (a : F128) : UInt64 × Flags :=
  let r := trunc false 64 a; (UInt64.ofBitVec r.1, r.2)
def truncUInt64 (a : F128) : UInt64 := UInt64.ofBitVec (trunc false 64 a).1
def truncUInt128With (a : F128) : BitVec 128 × Flags := trunc false 128 a
def truncUInt128 (a : F128) : BitVec 128 := (trunc false 128 a).1

def toInt32? (a : F128) : Option Int32 := (toIntW 32 (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt
def toInt64? (a : F128) : Option Int64 := (toIntW 64 (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt
def toInt128? (a : F128) : Option (BitVec 128) :=
  (toIntW 128 (-(2 ^ 127)) (2 ^ 127 - 1) a).map (BitVec.ofInt 128)
def toUInt32? (a : F128) : Option UInt32 :=
  (toIntW 32 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat)
def toUInt64? (a : F128) : Option UInt64 :=
  (toIntW 64 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat)
def toUInt128? (a : F128) : Option (BitVec 128) :=
  (toIntW 128 0 (2 ^ 128 - 1) a).map (BitVec.ofInt 128)

/-! ## The word-level forms agree with the kernels -/

open IEEEFloat.Fast.N in
private theorem key_words (a b : F128) :
    (keyN (NC.of fmt) a.toBits.toNat == keyN (NC.of fmt) b.toBits.toNat) =
      (a.lo == b.lo && a.hi == b.hi || bothZero a b) := by
  have := a.lo.toNat_lt
  have := a.hi.toNat_lt
  have := b.lo.toNat_lt
  have := b.hi.toNat_lt
  unfold keyN signN bothZero
  simp only [NC.of_signBit, NC.of_sgnSh, F128.toNat_toBits]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, ← UInt64.toNat_inj, UInt64.toNat_or,
    UInt64.toNat_and, UInt64.toNat_zero, Nat.or_eq_zero_iff]
  have e : fmt.e + fmt.fracBits = 127 := rfl
  have m : UInt64.toNat 0x7FFFFFFFFFFFFFFF = 2 ^ 63 - 1 := rfl
  rw [e, m]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.or_mod_two_pow,
    Nat.or_eq_zero_iff]
  generalize a.hi.toNat = ah at *
  generalize a.lo.toNat = al at *
  generalize b.hi.toNat = bh at *
  generalize b.lo.toNat = bl at *
  split <;> split <;> lia

open IEEEFloat.Fast.N in
private theorem nanF_bits (x : Bits fmt) :
    isNaNF (NC.of fmt) (bexpN (NC.of fmt) x.toNat) (fracN (NC.of fmt) x.toNat) = Bits.isNaN x :=
  isNaNG_eq (f := fmt) x

open IEEEFloat.Fast.N in
private theorem snanF_bits (x : Bits fmt) :
    isSNaNF (NC.of fmt) (bexpN (NC.of fmt) x.toNat) (fracN (NC.of fmt) x.toNat) = Bits.isSNaN x :=
  isSNaNG_eq (f := fmt) x

private theorem nan_words (x : F128) : Bits.isNaN (f := fmt) x.toBits = F128.Fast.isNaN x :=
  congrFun IEEEFloat.F128.isNaN_eq_fast x

private theorem snan_words (x : F128) : Bits.isSNaN (f := fmt) x.toBits = F128.Fast.isSNaN x :=
  congrFun IEEEFloat.F128.isSNaN_eq_fast x

open IEEEFloat.Fast.N in
theorem key_lt_words (a b : F128) :
    decide (keyN (NC.of fmt) a.toBits.toNat < keyN (NC.of fmt) b.toBits.toNat) = keyLt a b := by
  have := a.lo.toNat_lt
  have := a.hi.toNat_lt
  have := b.lo.toNat_lt
  have := b.hi.toNat_lt
  unfold keyN signN keyLt magLt bothZero F128.Fast.sign
  simp only [NC.of_signBit, NC.of_sgnSh, F128.toNat_toBits]
  have e : fmt.e + fmt.fracBits = 127 := rfl
  have m : UInt64.toNat 0x7FFFFFFFFFFFFFFF = 2 ^ 63 - 1 := rfl
  rw [e]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have c63 : UInt64.toNat 63 % 64 = 63 := rfl
  have c1 : UInt64.toNat 1 = 1 := rfl
  simp only [UInt64.lt_iff_toNat_lt, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight,
    UInt64.toNat_and, m, c63, c1, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  split <;> split <;> split <;> split <;> rw [Bool.eq_iff_iff] <;>
    simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.false_eq_true, ← UInt64.toNat_inj, UInt64.toNat_and,
      UInt64.toNat_or, UInt64.toNat_zero, m, Nat.and_two_pow_sub_one_eq_mod, Nat.or_mod_two_pow, ne_eq,
      Nat.or_eq_zero_iff] <;>
    generalize a.hi.toNat = ah at * <;> generalize a.lo.toNat = al at * <;>
    generalize b.hi.toNat = bh at * <;> generalize b.lo.toNat = bl at * <;> lia

open IEEEFloat.Fast.N in
theorem eqWith_eqG (a b : F128) : eqWith a b = eqG fmt a.toBits b.toBits := by
  unfold eqWith eqG cmpFlagsG
  simp only [Bool.cond_false]
  rw [nanF_bits a.toBits, nanF_bits b.toBits, snanF_bits a.toBits, snanF_bits b.toBits, nan_words, nan_words,
    snan_words, snan_words]
  rw [show (a.lo == b.lo && a.hi == b.hi || bothZero a b) = _ from (key_words a b).symm]
  rfl

theorem compareWith_cmpG (signaling : Bool) (a b : F128) :
    compareWith signaling a b = (cmpG fmt a.toBits b.toBits, cmpFlagsG fmt signaling a.toBits b.toBits) := by
  unfold compareWith order cmpG cmpFlagsG
  simp only
  rw [nanF_bits a.toBits, nanF_bits b.toBits, snanF_bits a.toBits, snanF_bits b.toBits, nan_words, nan_words,
    snan_words, snan_words]
  rw [show keyLt a b = _ from (key_lt_words a b).symm, show keyLt b a = _ from (key_lt_words b a).symm]
  simp only [decide_eq_true_eq]
  rfl

theorem cmp_cmpG (a b : F128) : cmp a b = cmpG fmt a.toBits b.toBits :=
  congrArg Prod.fst (compareWith_cmpG false a b)

theorem ltWith_ltG (a b : F128) : ltWith a b = ltG fmt a.toBits b.toBits := by
  unfold ltWith ltG cmpFlagsG
  simp only [Bool.cond_true]
  rw [nanF_bits a.toBits, nanF_bits b.toBits, nan_words, nan_words]
  rw [show keyLt a b = _ from (key_lt_words a b).symm]
  rfl

theorem leWith_leG (a b : F128) : leWith a b = leG fmt a.toBits b.toBits := by
  unfold leWith leG cmpFlagsG
  simp only [Bool.cond_true]
  rw [nanF_bits a.toBits, nanF_bits b.toBits, nan_words, nan_words]
  rw [show keyLt b a = _ from (key_lt_words b a).symm, ← decide_not]
  simp only [Int.not_lt]
  rfl

theorem unorderedWith_unorderedG (a b : F128) : unorderedWith a b = unorderedG fmt a.toBits b.toBits := by
  unfold unorderedWith unorderedG cmpFlagsG
  simp only [Bool.cond_false]
  rw [nanF_bits a.toBits, nanF_bits b.toBits, snanF_bits a.toBits, snanF_bits b.toBits, nan_words, nan_words,
    snan_words, snan_words]

open IEEEFloat.Fast.N in
private theorem fields_words (a : F128) :
    signN (NC.of fmt) a.toBits.toNat = F128.Fast.sign a ∧
      bexpN (NC.of fmt) a.toBits.toNat = (F128.Fast.bexp a).toNat ∧
      fracN (NC.of fmt) a.toBits.toNat = F128.Fast.frac a :=
  ⟨(signN_eq (f := fmt) a.toBits).trans (IEEEFloat.F128.sign_eq a),
    (bexpN_eq (f := fmt) a.toBits).trans (IEEEFloat.F128.bexp_eq a),
    (fracN_eq (f := fmt) a.toBits).trans (IEEEFloat.F128.frac_toBits a)⟩

open IEEEFloat.Fast.N in
theorem sigW_eq (a : F128) : sigN (NC.of fmt) (F128.Fast.bexp a).toNat (F128.Fast.frac a) = sigW a := by
  have hmh : (a.hi &&& 0xFFFFFFFFFFFF).toNat < 2 ^ 48 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have c3 : (F128.Fast.bexp a == 0) = ((F128.Fast.bexp a).toNat == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  unfold sigN sigW F128.Fast.frac
  simp only [show (NC.of fmt).hidden = 2 ^ 112 from rfl, c3, beq_iff_eq]
  generalize a.hi &&& 281474976710655 = H at *
  have hsh : (H + 281474976710656).toNat = H.toNat + 2 ^ 48 := by
    rw [UInt64.toNat_add, show UInt64.toNat 281474976710656 = 2 ^ 48 from rfl]
    exact Nat.mod_eq_of_lt (by lia)
  split <;> simp only [hsh] <;> lia

theorem sigOdd_eq (a : F128) (h : (F128.Fast.bexp a).toNat ≠ 0) :
    sigOdd a = IEEEFloat.Fast.rto (sigW a) (2 ^ 50) := by
  have hmh : (a.hi &&& 0xFFFFFFFFFFFF).toNat < 2 ^ 48 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have c3 : (F128.Fast.bexp a == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; exact h
  have hlo := a.lo.toNat_lt
  have h1 : (a.lo >>> 50).toNat = a.lo.toNat / 2 ^ 50 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : (a.lo &&& 0x3FFFFFFFFFFFF == 0) = (a.lo.toNat % 2 ^ 50 == 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_zero,
      show UInt64.toNat 0x3FFFFFFFFFFFF = 2 ^ 50 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold sigOdd sigW
  rw [IEEEFloat.Fast.rto_eq, c3, h1, h2]
  simp only [Bool.false_eq_true, ite_false]
  generalize a.hi &&& 281474976710655 = H at *
  have hsh : (H + 281474976710656).toNat = H.toNat + 2 ^ 48 := by
    rw [UInt64.toNat_add, show UInt64.toNat 281474976710656 = 2 ^ 48 from rfl]
    exact Nat.mod_eq_of_lt (by lia)
  rw [hsh]
  generalize H.toNat = mh at *
  generalize a.lo.toNat = L at *
  simp only [Bool.or_eq_true, beq_iff_eq]
  have hd : ((mh + 2 ^ 48) * 2 ^ 64 + L) / 2 ^ 50 = (mh + 2 ^ 48) * 2 ^ 14 + L / 2 ^ 50 := by lia
  have hm : ((mh + 2 ^ 48) * 2 ^ 64 + L) % 2 ^ 50 = L % 2 ^ 50 := by lia
  rw [hd, hm]

open IEEEFloat.Fast.N in
private theorem narrow_fields (dst : Format) (rm : RoundingMode) (a : F128) :
    narrow dst rm a = convFields fmt dst rm (F128.Fast.sign a) (F128.Fast.bexp a).toNat (F128.Fast.frac a) := by
  unfold narrow
  simp only
  split
  · rfl
  · rename_i h
    have h' : (F128.Fast.bexp a).toNat ≠ (NC.of fmt).maxBE := by
      rw [show (NC.of fmt).maxBE = UInt64.toNat 0x7FFF from rfl]
      intro e; exact h (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
    unfold convFields
    rw [ite_eq_right h', sigW_eq]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, ← UInt64.toNat_inj,
        UInt64.toNat_zero] at hc
      obtain ⟨⟨he0, hp1⟩, hp60⟩ := hc
      have hs : 2 ^ 112 ≤ sigW a := by
        rw [← sigW_eq]; unfold sigN; rw [ite_eq_right he0]; simp only [NC.of_hidden]
        exact Nat.le_add_right _ _
      have hr : 2 ^ 62 ≤ IEEEFloat.Fast.rto (sigW a) (2 ^ 50) := by
        rw [IEEEFloat.Fast.rto_eq]
        have : 2 ^ 62 ≤ sigW a / 2 ^ 50 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 50)).mpr (by lia)
        split <;> lia
      have hq : 2 ^ (dst.p + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) (by lia)
      unfold roundOr
      rw [ite_eq_right (by lia), roundB_rto rm _ _ 50 _ hp1 (Nat.le_trans hq hr), sigOdd_eq a he0]
      rfl
    · rfl

theorem narrow_convG (dst : Format) (rm : RoundingMode) (a : F128) :
    narrow dst rm a = convG fmt dst rm a.toBits := by
  obtain ⟨hs, he, hm⟩ := fields_words a
  rw [narrow_fields]
  unfold convG
  exact congr (congr (congrArg (convFields fmt dst rm) hs.symm) he.symm) hm.symm

theorem addW_addG (rm : RoundingMode) (negB : Bool) (a b : F128) :
    addW rm negB a b = addG fmt rm negB a.toBits b.toBits := by
  obtain ⟨hsa, hea, hma⟩ := fields_words a
  obtain ⟨hsb, heb, hmb⟩ := fields_words b
  exact congr (congr (congr (congr (congr (congrArg
    (addF fmt rm negB (fun _ => a.toBits) (fun _ => b.toBits)) hsa.symm) hea.symm) hma.symm) hsb.symm)
    heb.symm) hmb.symm

theorem mulW_mulG (rm : RoundingMode) (a b : F128) : mulW rm a b = mulG fmt rm a.toBits b.toBits := by
  obtain ⟨hsa, hea, hma⟩ := fields_words a
  obtain ⟨hsb, heb, hmb⟩ := fields_words b
  exact congr (congr (congr (congr (congr (congrArg
    (mulF fmt rm (fun _ => a.toBits) (fun _ => b.toBits)) hsa.symm) hea.symm) hma.symm) hsb.symm)
    heb.symm) hmb.symm

theorem divW_divG (rm : RoundingMode) (a b : F128) : divW rm a b = divG fmt rm a.toBits b.toBits := by
  obtain ⟨hsa, hea, hma⟩ := fields_words a
  obtain ⟨hsb, heb, hmb⟩ := fields_words b
  exact congr (congr (congr (congr (congr (congrArg
    (divF fmt rm (fun _ => a.toBits) (fun _ => b.toBits)) hsa.symm) hea.symm) hma.symm) hsb.symm)
    heb.symm) hmb.symm

theorem sqrtW_sqrtG (rm : RoundingMode) (a : F128) : sqrtW rm a = sqrtG fmt rm a.toBits := by
  obtain ⟨hsa, hea, hma⟩ := fields_words a
  exact congr (congr (congrArg (sqrtF fmt rm (fun _ => a.toBits)) hsa.symm) hea.symm) hma.symm

theorem fmaW_fmaG (rm : RoundingMode) (x y z : F128) :
    fmaW rm x y z = fmaG fmt rm x.toBits y.toBits z.toBits := by
  obtain ⟨hsx, hex, hmx⟩ := fields_words x
  obtain ⟨hsy, hey, hmy⟩ := fields_words y
  obtain ⟨hsz, hez, hmz⟩ := fields_words z
  exact congr (congr (congr (congr (congr (congr (congr (congr (congrArg
    (fmaF fmt rm (fun _ => x.toBits) (fun _ => y.toBits) (fun _ => z.toBits)) hsx.symm) hex.symm)
    hmx.symm) hsy.symm) hey.symm) hmy.symm) hsz.symm) hez.symm) hmz.symm

open IEEEFloat.Fast.N in
private theorem truncW_fields (w : Nat) (a : F128) :
    truncW w a = truncFields fmt w (F128.Fast.sign a) (F128.Fast.bexp a).toNat (F128.Fast.frac a) := by
  have hmb : (NC.of fmt).maxBE = 32767 := rfl
  have hbf : (NC.of fmt).biasFb = 16495 := rfl
  have hhd : (NC.of fmt).hidden = 2 ^ 112 := rfl
  have hlo := a.lo.toNat_lt
  have hmh : (a.hi &&& 0xFFFFFFFFFFFF).toNat < 2 ^ 48 := by
    rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hbe : (F128.Fast.bexp a).toNat < 32767 ∨ (F128.Fast.bexp a).toNat = 32767 := by
    unfold F128.Fast.bexp; rw [UInt64.toNat_and]
    have := Nat.and_le_right (n := ((a.hi >>> 48).toNat)) (m := UInt64.toNat 0x7FFF)
    have h7 : UInt64.toNat 0x7FFF = 32767 := rfl
    lia
  have c1 : (F128.Fast.bexp a < 16383) ↔ (F128.Fast.bexp a).toNat < 16383 := UInt64.lt_iff_toNat_lt
  have c2 : (F128.Fast.bexp a < 16431) ↔ (F128.Fast.bexp a).toNat < 16431 := UInt64.lt_iff_toNat_lt
  have c3 : (F128.Fast.bexp a == 0) = ((F128.Fast.bexp a).toNat == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  have cl : (a.lo == 0) = (a.lo.toNat == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  unfold truncW truncFields
  simp only [hmb, hbf, hhd, sigN, qexpN, F128.Fast.frac, F128.Fast.fracZero, c1, c2, c3, cl]
  generalize a.hi &&& 281474976710655 = H at *
  have hsh : (H + 281474976710656).toNat = H.toNat + 2 ^ 48 := by
    rw [UInt64.toNat_add, show UInt64.toNat 281474976710656 = 2 ^ 48 from rfl]
    exact Nat.mod_eq_of_lt (by lia)
  have ch : (H == 0) = (H.toNat == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  rw [hsh, ch]
  generalize H.toNat = mh at *
  generalize a.lo.toNat = L at *
  generalize F128.Fast.sign a = s
  generalize (F128.Fast.bexp a).toNat = E at *
  by_cases h1 : E < 16383
  · have hq : ¬ (0 : Int) ≤ ((max E 1 : Nat) : Int) - 16495 := by lia
    simp only [h1, ite_true, show E ≠ 32767 by lia, ite_false, hq]
    have hk : (-(((max E 1 : Nat) : Int) - 16495)).toNat = 16495 - max E 1 := by lia
    have hp : 2 ^ 113 ≤ 2 ^ (16495 - max E 1) := Nat.pow_le_pow_right (by decide) (by lia)
    rw [hk]
    by_cases hE : E = 0
    · have hsig : mh * 2 ^ 64 + L < 2 ^ (16495 - max E 1) := by lia
      simp only [hE, ite_true, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hE ▸ hsig)]
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.natCast_zero, Int.neg_zero,
        Option.some.injEq, Prod.mk.injEq, true_and] <;> rw [Bool.eq_iff_iff] <;>
        simp only [beq_iff_eq, Bool.and_eq_true] <;> lia
    · have hsig : 2 ^ 112 + (mh * 2 ^ 64 + L) < 2 ^ (16495 - max E 1) := by lia
      simp only [hE, ite_false, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hsig]
      cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false, Int.natCast_zero, Int.neg_zero,
        Option.some.injEq, Prod.mk.injEq, true_and] <;> rw [Bool.eq_iff_iff] <;>
        simp only [beq_iff_eq, Bool.and_eq_true] <;> lia
  · simp only [h1, ite_false]
    by_cases h2 : E < 16431
    · have hq : ¬ (0 : Int) ≤ ((max E 1 : Nat) : Int) - 16495 := by lia
      simp only [h2, ite_true, show E ≠ 32767 by lia, ite_false, hq, show E ≠ 0 by lia]
      have hk : (-(((max E 1 : Nat) : Int) - 16495)).toNat = (16431 - E) + 64 := by lia
      rw [hk]
      generalize hj : 16431 - E = j
      have hj48 : j ≤ 48 := by lia
      have hsig : 2 ^ 112 + (mh * 2 ^ 64 + L) = (mh + 2 ^ 48) * 2 ^ 64 + L := by lia
      have hdiv : (2 ^ 112 + (mh * 2 ^ 64 + L)) >>> (j + 64) = (mh + 2 ^ 48) >>> j := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_comm (2 ^ j),
          ← Nat.div_div_eq_div_mul, hsig]
        have : ((mh + 2 ^ 48) * 2 ^ 64 + L) / 2 ^ 64 = mh + 2 ^ 48 := by lia
        rw [this]
      have hn : (mh + 2 ^ 48) >>> j ≠ 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : 2 ^ j ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) hj48
        exact Nat.ne_of_gt (Nat.div_pos (by lia) (Nat.two_pow_pos j))
      rw [hdiv, ite_eq_right hn]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, Bool.and_eq_true, Nat.shiftLeft_eq, Nat.pow_add, ← Nat.mul_assoc]
      generalize (mh + 2 ^ 48) >>> j * 2 ^ j = P
      lia
    · simp only [h2, ite_false]

open IEEEFloat.Fast.N in
theorem truncW_eq (w : Nat) (a : F128) : truncW w a = truncCore fmt w a.toBits := by
  obtain ⟨hs, he, hm⟩ := fields_words a
  rw [truncW_fields]
  exact congr (congr (congrArg (truncFields fmt w) hs.symm) he.symm) hm.symm

theorem trunc_truncG (signed : Bool) (w : Nat) (a : F128) :
    trunc signed w a = truncG fmt signed w a.toBits := by
  obtain ⟨hs, _, _⟩ := fields_words a
  unfold trunc
  exact (congr (congrArg (truncOut signed w) hs.symm) (truncW_eq w a)).trans
    (truncG_out (f := fmt) signed w a.toBits).symm

theorem toIntW_toIntQ (w : Nat) (lo hi : Int) (a : F128) :
    toIntW w lo hi a = toIntQ fmt w lo hi a.toBits := by
  unfold toIntW
  exact (congrArg (toIntOut lo hi) (truncW_eq w a)).trans (toIntQ_out (f := fmt) w lo hi a.toBits).symm

end Fast
end F128
end AArch64Float

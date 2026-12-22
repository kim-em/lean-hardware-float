/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import IEEEFloat.Fast.Bits
public import IEEEFloat.Literal.ShortestInc

@[expose] public section

/-!
# The value types `F16`, `BF16`, `F32`, `F64`, `F128`

`IEEEFloat.F64` is a binary64 value: a structure around its bit pattern as
a `UInt64` (field `bits`).  `F32` (binary32) wraps a `UInt32`, and `F16`
(binary16) and `BF16` (bfloat16) wrap a `UInt16`.  `F128` (binary128) is
two `UInt64` halves, `lo` (bits 0 to 63) and `hi` (bits 64 to 127, with the
sign, exponent and top of the significand).  The types are shared by
the architecture layers; their operations live there (`X86Float`,
`AArch64Float`), since results such as the NaN of `∞ − ∞` depend on the
architecture.

**The bit-pattern boundary.**  The specification works on `BitVec` bit
patterns (`Bits Format.binary64` is `BitVec 64`):

* `x.toBits : BitVec 64` and `F64.ofBits : BitVec 64 → F64` cross it, with
  `toBits_ofBits` and `ofBits_toBits` (`simp`, both `rfl`);
* `x.bits : UInt64` and the constructor `⟨u⟩` (`F64.mk u`) are the same
  value as an unsigned integer, for compiled code; `toNat_toUInt64` reads
  the field back from `toBits`.

For `F128`, `toBits` is `hi ++ lo : BitVec 128`, and `toBits_ofBits` and
`ofBits_toBits` are proved rather than `rfl`; `toNat_toBits` gives the
value as `hi * 2 ^ 64 + lo`.

There is no `OfNat` instance: a constant is written `F64.ofBits 0x…#64` or
`⟨0x…⟩`.  Equality is extensional through `toBits` (`F64.ext`).

**Instances.**  `DecidableEq` is equality of bit patterns, not IEEE 754
equality: `+0` and `−0` are different values, a NaN is equal to itself, and
two NaNs are equal exactly when their sign and payload agree.  `Hashable`
hashes the bits, `Inhabited` is `+0`, and `Repr` prints an expression that
reads back as the value with no namespace open,
`IEEEFloat.F64.ofBits 0x3ff0000000000000#64`.  `ToString`
prints the shortest decimal that reads back as a finite value
(`Literal.toShortestDec`, as `toShortestDecimal` renders it, with no C
suffix), and `[-]inf`, `[-]qnan:0xP` or `[-]snan:0xP` for an infinity or
NaN (as `toHexString` does).  There are no arithmetic or order instances
(`Add`, `Mul`, `LT`, `LE`, `Ord`): those are operations of an architecture.

**Architecture-neutral functions.**  Classification (`cls`, `isNaN`,
`isSNaN`, `isQNaN`, `isInf`, `isZero`, `isFinite`, `isSubnormal`,
`isNormal`), the sign bit (`sign`), the rational value (`toRat?`) and the
sign-bit operations `neg` and `abs` are defined in each type's namespace,
so dot notation reaches them, through `toBits` and the generic definitions
on `Bits`; each has its equation `…_def`, by `rfl`.  Compiled code runs
`F64.Fast.*` instead (`@[csimp]`, `…_eq_fast`): the `UInt64` kernels of
`IEEEFloat.Fast` (`isNaNU`, `clsU`, …) on the field, and `neg`/`abs` as an
`xor`/`and` of the sign bit, so no call allocates.  `F128.Fast` reads the
exponent and sign from `hi` and the fraction from both halves.

**Imports.**  The `IEEEFloat` umbrella imports this module, and both the
x86 API (`X86Float`) and the AArch64 API (`AArch64Float`) take these types.
-/

namespace IEEEFloat

namespace Literal

/-- The printed form of an encoding, as characters: the shortest
round-trip decimal of a finite encoding, unsuffixed, and the hex
printer's form of an infinity or NaN. -/
def toValueChars {f : Format} (b : Bits f) : List Char :=
  if b.bexp = f.maxBExp then toHexChars b else (toShortestDec b).render false

/-- `toValueChars` with the search on natural numbers. -/
def toValueCharsFast {f : Format} (b : Bits f) : List Char :=
  if b.bexp = f.maxBExp then toHexChars b
  else
    let r := shortestCoreFast b
    (⟨b.sign, r.1, r.2⟩ : Decimal).render false

/-- Compiled code runs the search on natural numbers. -/
@[csimp] theorem toValueChars_eq_fast : @toValueChars = @toValueCharsFast := by
  funext f b
  unfold toValueCharsFast toValueChars toShortestDec
  rw [shortestCoreFast_eq]

/-- The printed form is `toShortestDecimal` without the suffix, for every
encoding. -/
theorem toValueChars_eq (f : Format) (b : Bits f) :
    String.ofList (toValueChars b) = toShortestDecimal f b := rfl

/-- Off an infinity or NaN, the printed form is `toShortestDecimal`. -/
theorem toValueChars_of_ne {f : Format} {b : Bits f} (_h : b.bexp ≠ f.maxBExp) :
    String.ofList (toValueChars b) = toShortestDecimal f b := toValueChars_eq f b

end Literal

/-! ## `F16`: binary16 -/

/-- A binary16 value, as its bit pattern (`bits`). -/
structure F16 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt16
deriving DecidableEq

namespace F16

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F16) : BitVec 16 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 16) : F16 := ⟨UInt16.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 16) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F16) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt16) : (⟨u⟩ : F16).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 16) : (ofBits b).bits = UInt16.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F16) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F16} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt16.toBitVec_inj.1 h

theorem toBits_inj {x y : F16} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 16} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt16 (x : F16) : x.toBits.toNat.toUInt16 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F16) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F16 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F16 := ⟨⟨0⟩⟩
/-- `IEEEFloat.F16.ofBits 0x…#16`, the hex digits padded to the width. -/
instance : Repr F16 := ⟨fun x prec => Repr.addAppParen ("IEEEFloat.F16.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F16 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary16) x.toBits)⟩

theorem default_eq : (default : F16) = ofBits 0 := rfl
theorem toString_def (x : F16) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary16) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F16) : FpClass := Bits.cls (f := Format.binary16) x.toBits
def isNaN (x : F16) : Bool := Bits.isNaN (f := Format.binary16) x.toBits
def isSNaN (x : F16) : Bool := Bits.isSNaN (f := Format.binary16) x.toBits
def isQNaN (x : F16) : Bool := Bits.isQNaN (f := Format.binary16) x.toBits
def isInf (x : F16) : Bool := Bits.isInf (f := Format.binary16) x.toBits
def isZero (x : F16) : Bool := Bits.isZero (f := Format.binary16) x.toBits
def isFinite (x : F16) : Bool := Bits.isFinite (f := Format.binary16) x.toBits
def isSubnormal (x : F16) : Bool := Bits.isSubnormal (f := Format.binary16) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F16) : Bool := Bits.cls (f := Format.binary16) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F16) : Bool := Bits.sign (f := Format.binary16) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F16) : Option Rat := Bits.toRat? (f := Format.binary16) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F16) : F16 := ofBits (Spec.neg Format.binary16 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F16) : F16 := ofBits (Spec.abs Format.binary16 x.toBits)

theorem cls_def (x : F16) : x.cls = Bits.cls (f := Format.binary16) x.toBits := rfl
theorem isNaN_def (x : F16) : x.isNaN = Bits.isNaN (f := Format.binary16) x.toBits := rfl
theorem isSNaN_def (x : F16) : x.isSNaN = Bits.isSNaN (f := Format.binary16) x.toBits := rfl
theorem isQNaN_def (x : F16) : x.isQNaN = Bits.isQNaN (f := Format.binary16) x.toBits := rfl
theorem isInf_def (x : F16) : x.isInf = Bits.isInf (f := Format.binary16) x.toBits := rfl
theorem isZero_def (x : F16) : x.isZero = Bits.isZero (f := Format.binary16) x.toBits := rfl
theorem isFinite_def (x : F16) : x.isFinite = Bits.isFinite (f := Format.binary16) x.toBits := rfl
theorem isSubnormal_def (x : F16) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary16) x.toBits := rfl
theorem isNormal_def (x : F16) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F16) : x.sign = Bits.sign (f := Format.binary16) x.toBits := rfl
theorem toRat?_def (x : F16) : x.toRat? = Bits.toRat? (f := Format.binary16) x.toBits := rfl
@[simp] theorem toBits_neg (x : F16) : x.neg.toBits = Spec.neg Format.binary16 x.toBits := rfl
@[simp] theorem toBits_abs (x : F16) : x.abs.toBits = Spec.abs Format.binary16 x.toBits := rfl

/-! ### Compiled code on the field

The functions above run the generic decoder on a `Nat`; compiled code runs
these instead: the `UInt64` kernels of `IEEEFloat.Fast` on the field, and
the sign-bit operations as one `xor`/`and` of it. -/

namespace Fast
open IEEEFloat.Fast

/-- The binary16 constants of the kernels. -/
def consts : Consts := Consts.of Format.binary16
/-- The field, as the `UInt64` the kernels read. -/
@[inline] def word (x : F16) : UInt64 := x.bits.toUInt64

theorem word_eq (x : F16) : (x.toBits : Bits Format.binary16).toNat.toUInt64 = word x := by cases x; simp [word]

@[inline] def cls (x : F16) : FpClass := clsU consts (word x)
@[inline] def isNaN (x : F16) : Bool := isNaNU consts (word x)
@[inline] def isSNaN (x : F16) : Bool := isSNaNU consts (word x)
@[inline] def isQNaN (x : F16) : Bool := isQNaNU consts (word x)
@[inline] def isInf (x : F16) : Bool := isInfU consts (word x)
@[inline] def isZero (x : F16) : Bool := isZeroU consts (word x)
@[inline] def isFinite (x : F16) : Bool := isFiniteU consts (word x)
@[inline] def isSubnormal (x : F16) : Bool := isSubU consts (word x)
@[inline] def isNormal (x : F16) : Bool := clsU consts (word x) == .normal
@[inline] def sign (x : F16) : Bool := signU consts (word x)
def toRat? (x : F16) : Option Rat := toRatU consts (word x)
@[inline] def neg (x : F16) : F16 := ⟨x.bits ^^^ 0x8000⟩
@[inline] def abs (x : F16) : F16 := ⟨x.bits &&& 0x7FFF⟩

end Fast

open IEEEFloat.Fast in
@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x
  have h := clsU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (clsU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.isNaN := by
  funext x
  have h := isNaNU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.isSNaN := by
  funext x
  have h := isSNaNU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isSNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isQNaN_eq_fast : @isQNaN = @Fast.isQNaN := by
  funext x
  have h := isQNaNU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isQNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.isInf := by
  funext x
  have h := isInfU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isInfU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.isZero := by
  funext x
  have h := isZeroU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isZeroU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.isFinite := by
  funext x
  have h := isFiniteU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isFiniteU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.isSubnormal := by
  funext x
  have h := isSubU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (isSubU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNormal_eq_fast : @isNormal = @Fast.isNormal := by
  funext x
  have h := clsU_eq good_binary16 (f := Format.binary16) x.toBits
  exact (congrArg (· == FpClass.normal) h.symm).trans
    (congrArg (fun u => clsU Fast.consts u == FpClass.normal) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by
  funext x
  have h := signU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (signU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.toRat? := by
  funext x
  have h := toRatU_eq good_binary16 (f := Format.binary16) x.toBits
  exact h.symm.trans (congrArg (toRatU Fast.consts) (Fast.word_eq x))
@[csimp] theorem neg_eq_fast : @neg = @Fast.neg := by
  funext x; ext1; rw [toBits_neg]; show _ = x.toBits ^^^ _; rfl
@[csimp] theorem abs_eq_fast : @abs = @Fast.abs := by
  funext x; ext1; rw [toBits_abs]; show _ = x.toBits &&& _; rfl

/-- A binary16 specification result on bit patterns, as a value. -/
@[inline] def lift (r : BitVec 16 × Flags) : F16 × Flags := (ofBits r.1, r.2)

@[simp] theorem lift_fst (r : BitVec 16 × Flags) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd (r : BitVec 16 × Flags) : (lift r).2 = r.2 := rfl

end F16

/-! ## `BF16`: bfloat16 -/

/-- A bfloat16 value, as its bit pattern (`bits`). -/
structure BF16 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt16
deriving DecidableEq

namespace BF16

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : BF16) : BitVec 16 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 16) : BF16 := ⟨UInt16.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 16) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : BF16) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt16) : (⟨u⟩ : BF16).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 16) : (ofBits b).bits = UInt16.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : BF16) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : BF16} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt16.toBitVec_inj.1 h

theorem toBits_inj {x y : BF16} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 16} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt16 (x : BF16) : x.toBits.toNat.toUInt16 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : BF16) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable BF16 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited BF16 := ⟨⟨0⟩⟩
/-- `IEEEFloat.BF16.ofBits 0x…#16`, the hex digits padded to the width. -/
instance : Repr BF16 := ⟨fun x prec => Repr.addAppParen ("IEEEFloat.BF16.ofBits " ++ repr x.toBits) prec⟩
instance : ToString BF16 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.bfloat16) x.toBits)⟩

theorem default_eq : (default : BF16) = ofBits 0 := rfl
theorem toString_def (x : BF16) :
    toString x = String.ofList (Literal.toValueChars (f := Format.bfloat16) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : BF16) : FpClass := Bits.cls (f := Format.bfloat16) x.toBits
def isNaN (x : BF16) : Bool := Bits.isNaN (f := Format.bfloat16) x.toBits
def isSNaN (x : BF16) : Bool := Bits.isSNaN (f := Format.bfloat16) x.toBits
def isQNaN (x : BF16) : Bool := Bits.isQNaN (f := Format.bfloat16) x.toBits
def isInf (x : BF16) : Bool := Bits.isInf (f := Format.bfloat16) x.toBits
def isZero (x : BF16) : Bool := Bits.isZero (f := Format.bfloat16) x.toBits
def isFinite (x : BF16) : Bool := Bits.isFinite (f := Format.bfloat16) x.toBits
def isSubnormal (x : BF16) : Bool := Bits.isSubnormal (f := Format.bfloat16) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : BF16) : Bool := Bits.cls (f := Format.bfloat16) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : BF16) : Bool := Bits.sign (f := Format.bfloat16) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : BF16) : Option Rat := Bits.toRat? (f := Format.bfloat16) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : BF16) : BF16 := ofBits (Spec.neg Format.bfloat16 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : BF16) : BF16 := ofBits (Spec.abs Format.bfloat16 x.toBits)

theorem cls_def (x : BF16) : x.cls = Bits.cls (f := Format.bfloat16) x.toBits := rfl
theorem isNaN_def (x : BF16) : x.isNaN = Bits.isNaN (f := Format.bfloat16) x.toBits := rfl
theorem isSNaN_def (x : BF16) : x.isSNaN = Bits.isSNaN (f := Format.bfloat16) x.toBits := rfl
theorem isQNaN_def (x : BF16) : x.isQNaN = Bits.isQNaN (f := Format.bfloat16) x.toBits := rfl
theorem isInf_def (x : BF16) : x.isInf = Bits.isInf (f := Format.bfloat16) x.toBits := rfl
theorem isZero_def (x : BF16) : x.isZero = Bits.isZero (f := Format.bfloat16) x.toBits := rfl
theorem isFinite_def (x : BF16) : x.isFinite = Bits.isFinite (f := Format.bfloat16) x.toBits := rfl
theorem isSubnormal_def (x : BF16) :
    x.isSubnormal = Bits.isSubnormal (f := Format.bfloat16) x.toBits := rfl
theorem isNormal_def (x : BF16) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : BF16) : x.sign = Bits.sign (f := Format.bfloat16) x.toBits := rfl
theorem toRat?_def (x : BF16) : x.toRat? = Bits.toRat? (f := Format.bfloat16) x.toBits := rfl
@[simp] theorem toBits_neg (x : BF16) : x.neg.toBits = Spec.neg Format.bfloat16 x.toBits := rfl
@[simp] theorem toBits_abs (x : BF16) : x.abs.toBits = Spec.abs Format.bfloat16 x.toBits := rfl

/-! ### Compiled code on the field

The functions above run the generic decoder on a `Nat`; compiled code runs
these instead: the `UInt64` kernels of `IEEEFloat.Fast` on the field, and
the sign-bit operations as one `xor`/`and` of it. -/

namespace Fast
open IEEEFloat.Fast

/-- The bfloat16 constants of the kernels. -/
def consts : Consts := Consts.of Format.bfloat16
/-- The field, as the `UInt64` the kernels read. -/
@[inline] def word (x : BF16) : UInt64 := x.bits.toUInt64

theorem word_eq (x : BF16) : (x.toBits : Bits Format.bfloat16).toNat.toUInt64 = word x := by cases x; simp [word]

@[inline] def cls (x : BF16) : FpClass := clsU consts (word x)
@[inline] def isNaN (x : BF16) : Bool := isNaNU consts (word x)
@[inline] def isSNaN (x : BF16) : Bool := isSNaNU consts (word x)
@[inline] def isQNaN (x : BF16) : Bool := isQNaNU consts (word x)
@[inline] def isInf (x : BF16) : Bool := isInfU consts (word x)
@[inline] def isZero (x : BF16) : Bool := isZeroU consts (word x)
@[inline] def isFinite (x : BF16) : Bool := isFiniteU consts (word x)
@[inline] def isSubnormal (x : BF16) : Bool := isSubU consts (word x)
@[inline] def isNormal (x : BF16) : Bool := clsU consts (word x) == .normal
@[inline] def sign (x : BF16) : Bool := signU consts (word x)
def toRat? (x : BF16) : Option Rat := toRatU consts (word x)
@[inline] def neg (x : BF16) : BF16 := ⟨x.bits ^^^ 0x8000⟩
@[inline] def abs (x : BF16) : BF16 := ⟨x.bits &&& 0x7FFF⟩

end Fast

open IEEEFloat.Fast in
@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x
  have h := clsU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (clsU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.isNaN := by
  funext x
  have h := isNaNU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.isSNaN := by
  funext x
  have h := isSNaNU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isSNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isQNaN_eq_fast : @isQNaN = @Fast.isQNaN := by
  funext x
  have h := isQNaNU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isQNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.isInf := by
  funext x
  have h := isInfU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isInfU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.isZero := by
  funext x
  have h := isZeroU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isZeroU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.isFinite := by
  funext x
  have h := isFiniteU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isFiniteU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.isSubnormal := by
  funext x
  have h := isSubU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (isSubU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNormal_eq_fast : @isNormal = @Fast.isNormal := by
  funext x
  have h := clsU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact (congrArg (· == FpClass.normal) h.symm).trans
    (congrArg (fun u => clsU Fast.consts u == FpClass.normal) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by
  funext x
  have h := signU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (signU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.toRat? := by
  funext x
  have h := toRatU_eq good_bfloat16 (f := Format.bfloat16) x.toBits
  exact h.symm.trans (congrArg (toRatU Fast.consts) (Fast.word_eq x))
@[csimp] theorem neg_eq_fast : @neg = @Fast.neg := by
  funext x; ext1; rw [toBits_neg]; show _ = x.toBits ^^^ _; rfl
@[csimp] theorem abs_eq_fast : @abs = @Fast.abs := by
  funext x; ext1; rw [toBits_abs]; show _ = x.toBits &&& _; rfl

/-- A bfloat16 specification result on bit patterns, as a value. -/
@[inline] def lift (r : BitVec 16 × Flags) : BF16 × Flags := (ofBits r.1, r.2)

@[simp] theorem lift_fst (r : BitVec 16 × Flags) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd (r : BitVec 16 × Flags) : (lift r).2 = r.2 := rfl

end BF16

/-! ## `F32`: binary32 -/

/-- A binary32 value, as its bit pattern (`bits`). -/
structure F32 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt32
deriving DecidableEq

namespace F32

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F32) : BitVec 32 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 32) : F32 := ⟨UInt32.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 32) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F32) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt32) : (⟨u⟩ : F32).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 32) : (ofBits b).bits = UInt32.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F32) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F32} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt32.toBitVec_inj.1 h

theorem toBits_inj {x y : F32} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 32} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt32 (x : F32) : x.toBits.toNat.toUInt32 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F32) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F32 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F32 := ⟨⟨0⟩⟩
/-- `IEEEFloat.F32.ofBits 0x…#32`, the hex digits padded to the width. -/
instance : Repr F32 := ⟨fun x prec => Repr.addAppParen ("IEEEFloat.F32.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F32 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary32) x.toBits)⟩

theorem default_eq : (default : F32) = ofBits 0 := rfl
theorem toString_def (x : F32) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary32) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F32) : FpClass := Bits.cls (f := Format.binary32) x.toBits
def isNaN (x : F32) : Bool := Bits.isNaN (f := Format.binary32) x.toBits
def isSNaN (x : F32) : Bool := Bits.isSNaN (f := Format.binary32) x.toBits
def isQNaN (x : F32) : Bool := Bits.isQNaN (f := Format.binary32) x.toBits
def isInf (x : F32) : Bool := Bits.isInf (f := Format.binary32) x.toBits
def isZero (x : F32) : Bool := Bits.isZero (f := Format.binary32) x.toBits
def isFinite (x : F32) : Bool := Bits.isFinite (f := Format.binary32) x.toBits
def isSubnormal (x : F32) : Bool := Bits.isSubnormal (f := Format.binary32) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F32) : Bool := Bits.cls (f := Format.binary32) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F32) : Bool := Bits.sign (f := Format.binary32) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F32) : Option Rat := Bits.toRat? (f := Format.binary32) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F32) : F32 := ofBits (Spec.neg Format.binary32 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F32) : F32 := ofBits (Spec.abs Format.binary32 x.toBits)

theorem cls_def (x : F32) : x.cls = Bits.cls (f := Format.binary32) x.toBits := rfl
theorem isNaN_def (x : F32) : x.isNaN = Bits.isNaN (f := Format.binary32) x.toBits := rfl
theorem isSNaN_def (x : F32) : x.isSNaN = Bits.isSNaN (f := Format.binary32) x.toBits := rfl
theorem isQNaN_def (x : F32) : x.isQNaN = Bits.isQNaN (f := Format.binary32) x.toBits := rfl
theorem isInf_def (x : F32) : x.isInf = Bits.isInf (f := Format.binary32) x.toBits := rfl
theorem isZero_def (x : F32) : x.isZero = Bits.isZero (f := Format.binary32) x.toBits := rfl
theorem isFinite_def (x : F32) : x.isFinite = Bits.isFinite (f := Format.binary32) x.toBits := rfl
theorem isSubnormal_def (x : F32) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary32) x.toBits := rfl
theorem isNormal_def (x : F32) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F32) : x.sign = Bits.sign (f := Format.binary32) x.toBits := rfl
theorem toRat?_def (x : F32) : x.toRat? = Bits.toRat? (f := Format.binary32) x.toBits := rfl
@[simp] theorem toBits_neg (x : F32) : x.neg.toBits = Spec.neg Format.binary32 x.toBits := rfl
@[simp] theorem toBits_abs (x : F32) : x.abs.toBits = Spec.abs Format.binary32 x.toBits := rfl

/-! ### Compiled code on the field

The functions above run the generic decoder on a `Nat`; compiled code runs
these instead: the `UInt64` kernels of `IEEEFloat.Fast` on the field, and
the sign-bit operations as one `xor`/`and` of it. -/

namespace Fast
open IEEEFloat.Fast

/-- The binary32 constants of the kernels. -/
def consts : Consts := Consts.of Format.binary32
/-- The field, as the `UInt64` the kernels read. -/
@[inline] def word (x : F32) : UInt64 := x.bits.toUInt64

theorem word_eq (x : F32) : (x.toBits : Bits Format.binary32).toNat.toUInt64 = word x := by cases x; simp [word]

@[inline] def cls (x : F32) : FpClass := clsU consts (word x)
@[inline] def isNaN (x : F32) : Bool := isNaNU consts (word x)
@[inline] def isSNaN (x : F32) : Bool := isSNaNU consts (word x)
@[inline] def isQNaN (x : F32) : Bool := isQNaNU consts (word x)
@[inline] def isInf (x : F32) : Bool := isInfU consts (word x)
@[inline] def isZero (x : F32) : Bool := isZeroU consts (word x)
@[inline] def isFinite (x : F32) : Bool := isFiniteU consts (word x)
@[inline] def isSubnormal (x : F32) : Bool := isSubU consts (word x)
@[inline] def isNormal (x : F32) : Bool := clsU consts (word x) == .normal
@[inline] def sign (x : F32) : Bool := signU consts (word x)
def toRat? (x : F32) : Option Rat := toRatU consts (word x)
@[inline] def neg (x : F32) : F32 := ⟨x.bits ^^^ 0x80000000⟩
@[inline] def abs (x : F32) : F32 := ⟨x.bits &&& 0x7FFFFFFF⟩

end Fast

open IEEEFloat.Fast in
@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x
  have h := clsU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (clsU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.isNaN := by
  funext x
  have h := isNaNU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.isSNaN := by
  funext x
  have h := isSNaNU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isSNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isQNaN_eq_fast : @isQNaN = @Fast.isQNaN := by
  funext x
  have h := isQNaNU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isQNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.isInf := by
  funext x
  have h := isInfU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isInfU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.isZero := by
  funext x
  have h := isZeroU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isZeroU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.isFinite := by
  funext x
  have h := isFiniteU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isFiniteU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.isSubnormal := by
  funext x
  have h := isSubU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (isSubU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNormal_eq_fast : @isNormal = @Fast.isNormal := by
  funext x
  have h := clsU_eq good_binary32 (f := Format.binary32) x.toBits
  exact (congrArg (· == FpClass.normal) h.symm).trans
    (congrArg (fun u => clsU Fast.consts u == FpClass.normal) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by
  funext x
  have h := signU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (signU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.toRat? := by
  funext x
  have h := toRatU_eq good_binary32 (f := Format.binary32) x.toBits
  exact h.symm.trans (congrArg (toRatU Fast.consts) (Fast.word_eq x))
@[csimp] theorem neg_eq_fast : @neg = @Fast.neg := by
  funext x; ext1; rw [toBits_neg]; show _ = x.toBits ^^^ _; rfl
@[csimp] theorem abs_eq_fast : @abs = @Fast.abs := by
  funext x; ext1; rw [toBits_abs]; show _ = x.toBits &&& _; rfl

/-- A binary32 specification result on bit patterns, as a value. -/
@[inline] def lift (r : BitVec 32 × Flags) : F32 × Flags := (ofBits r.1, r.2)

@[simp] theorem lift_fst (r : BitVec 32 × Flags) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd (r : BitVec 32 × Flags) : (lift r).2 = r.2 := rfl

end F32

/-! ## `F64`: binary64 -/

/-- A binary64 value, as its bit pattern (`bits`). -/
structure F64 where
  /-- The bit pattern, as an unsigned integer. -/
  bits : UInt64
deriving DecidableEq

namespace F64

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F64) : BitVec 64 := x.bits.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 64) : F64 := ⟨UInt64.ofBitVec b⟩

@[simp] theorem toBits_ofBits (b : BitVec 64) : (ofBits b).toBits = b := rfl
@[simp] theorem ofBits_toBits (x : F64) : ofBits x.toBits = x := rfl
@[simp] theorem toBits_mk (u : UInt64) : (⟨u⟩ : F64).toBits = u.toBitVec := rfl
@[simp] theorem bits_ofBits (b : BitVec 64) : (ofBits b).bits = UInt64.ofBitVec b := rfl
@[simp] theorem toBitVec_bits (x : F64) : x.bits.toBitVec = x.toBits := rfl

@[ext] theorem ext {x y : F64} (h : x.toBits = y.toBits) : x = y := by
  cases x; cases y; congr; exact UInt64.toBitVec_inj.1 h

theorem toBits_inj {x y : F64} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 64} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- The field read back from the bit pattern. -/
@[simp] theorem toNat_toUInt64 (x : F64) : x.toBits.toNat.toUInt64 = x.bits := by
  cases x; simp
@[simp] theorem toNat_toBits (x : F64) : x.toBits.toNat = x.bits.toNat := rfl

instance : Hashable F64 := ⟨fun x => hash x.bits⟩
/-- `+0`. -/
instance : Inhabited F64 := ⟨⟨0⟩⟩
/-- `IEEEFloat.F64.ofBits 0x…#64`, the hex digits padded to the width. -/
instance : Repr F64 := ⟨fun x prec => Repr.addAppParen ("IEEEFloat.F64.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F64 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary64) x.toBits)⟩

theorem default_eq : (default : F64) = ofBits 0 := rfl
theorem toString_def (x : F64) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary64) x.toBits) := rfl

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F64) : FpClass := Bits.cls (f := Format.binary64) x.toBits
def isNaN (x : F64) : Bool := Bits.isNaN (f := Format.binary64) x.toBits
def isSNaN (x : F64) : Bool := Bits.isSNaN (f := Format.binary64) x.toBits
def isQNaN (x : F64) : Bool := Bits.isQNaN (f := Format.binary64) x.toBits
def isInf (x : F64) : Bool := Bits.isInf (f := Format.binary64) x.toBits
def isZero (x : F64) : Bool := Bits.isZero (f := Format.binary64) x.toBits
def isFinite (x : F64) : Bool := Bits.isFinite (f := Format.binary64) x.toBits
def isSubnormal (x : F64) : Bool := Bits.isSubnormal (f := Format.binary64) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F64) : Bool := Bits.cls (f := Format.binary64) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F64) : Bool := Bits.sign (f := Format.binary64) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F64) : Option Rat := Bits.toRat? (f := Format.binary64) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F64) : F64 := ofBits (Spec.neg Format.binary64 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F64) : F64 := ofBits (Spec.abs Format.binary64 x.toBits)

theorem cls_def (x : F64) : x.cls = Bits.cls (f := Format.binary64) x.toBits := rfl
theorem isNaN_def (x : F64) : x.isNaN = Bits.isNaN (f := Format.binary64) x.toBits := rfl
theorem isSNaN_def (x : F64) : x.isSNaN = Bits.isSNaN (f := Format.binary64) x.toBits := rfl
theorem isQNaN_def (x : F64) : x.isQNaN = Bits.isQNaN (f := Format.binary64) x.toBits := rfl
theorem isInf_def (x : F64) : x.isInf = Bits.isInf (f := Format.binary64) x.toBits := rfl
theorem isZero_def (x : F64) : x.isZero = Bits.isZero (f := Format.binary64) x.toBits := rfl
theorem isFinite_def (x : F64) : x.isFinite = Bits.isFinite (f := Format.binary64) x.toBits := rfl
theorem isSubnormal_def (x : F64) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary64) x.toBits := rfl
theorem isNormal_def (x : F64) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F64) : x.sign = Bits.sign (f := Format.binary64) x.toBits := rfl
theorem toRat?_def (x : F64) : x.toRat? = Bits.toRat? (f := Format.binary64) x.toBits := rfl
@[simp] theorem toBits_neg (x : F64) : x.neg.toBits = Spec.neg Format.binary64 x.toBits := rfl
@[simp] theorem toBits_abs (x : F64) : x.abs.toBits = Spec.abs Format.binary64 x.toBits := rfl

/-! ### Compiled code on the field

The functions above run the generic decoder on a `Nat`; compiled code runs
these instead: the `UInt64` kernels of `IEEEFloat.Fast` on the field, and
the sign-bit operations as one `xor`/`and` of it. -/

namespace Fast
open IEEEFloat.Fast

/-- The binary64 constants of the kernels. -/
def consts : Consts := Consts.of Format.binary64
/-- The field, as the `UInt64` the kernels read. -/
@[inline] def word (x : F64) : UInt64 := x.bits

theorem word_eq (x : F64) : (x.toBits : Bits Format.binary64).toNat.toUInt64 = word x := toNat_toUInt64 x

@[inline] def cls (x : F64) : FpClass := clsU consts (word x)
@[inline] def isNaN (x : F64) : Bool := isNaNU consts (word x)
@[inline] def isSNaN (x : F64) : Bool := isSNaNU consts (word x)
@[inline] def isQNaN (x : F64) : Bool := isQNaNU consts (word x)
@[inline] def isInf (x : F64) : Bool := isInfU consts (word x)
@[inline] def isZero (x : F64) : Bool := isZeroU consts (word x)
@[inline] def isFinite (x : F64) : Bool := isFiniteU consts (word x)
@[inline] def isSubnormal (x : F64) : Bool := isSubU consts (word x)
@[inline] def isNormal (x : F64) : Bool := clsU consts (word x) == .normal
@[inline] def sign (x : F64) : Bool := signU consts (word x)
def toRat? (x : F64) : Option Rat := toRatU consts (word x)
@[inline] def neg (x : F64) : F64 := ⟨x.bits ^^^ 0x8000000000000000⟩
@[inline] def abs (x : F64) : F64 := ⟨x.bits &&& 0x7FFFFFFFFFFFFFFF⟩

end Fast

open IEEEFloat.Fast in
@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by
  funext x
  have h := clsU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (clsU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.isNaN := by
  funext x
  have h := isNaNU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.isSNaN := by
  funext x
  have h := isSNaNU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isSNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isQNaN_eq_fast : @isQNaN = @Fast.isQNaN := by
  funext x
  have h := isQNaNU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isQNaNU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.isInf := by
  funext x
  have h := isInfU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isInfU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.isZero := by
  funext x
  have h := isZeroU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isZeroU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.isFinite := by
  funext x
  have h := isFiniteU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isFiniteU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.isSubnormal := by
  funext x
  have h := isSubU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (isSubU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem isNormal_eq_fast : @isNormal = @Fast.isNormal := by
  funext x
  have h := clsU_eq good_binary64 (f := Format.binary64) x.toBits
  exact (congrArg (· == FpClass.normal) h.symm).trans
    (congrArg (fun u => clsU Fast.consts u == FpClass.normal) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by
  funext x
  have h := signU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (signU Fast.consts) (Fast.word_eq x))
open IEEEFloat.Fast in
@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.toRat? := by
  funext x
  have h := toRatU_eq good_binary64 (f := Format.binary64) x.toBits
  exact h.symm.trans (congrArg (toRatU Fast.consts) (Fast.word_eq x))
@[csimp] theorem neg_eq_fast : @neg = @Fast.neg := by
  funext x; ext1; rw [toBits_neg]; show _ = x.toBits ^^^ _; rfl
@[csimp] theorem abs_eq_fast : @abs = @Fast.abs := by
  funext x; ext1; rw [toBits_abs]; show _ = x.toBits &&& _; rfl

/-- A binary64 specification result on bit patterns, as a value. -/
@[inline] def lift (r : BitVec 64 × Flags) : F64 × Flags := (ofBits r.1, r.2)

@[simp] theorem lift_fst (r : BitVec 64 × Flags) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd (r : BitVec 64 × Flags) : (lift r).2 = r.2 := rfl

end F64

/-! ## `F128`: binary128 -/

/-- A binary128 value, as its bit pattern in two words: `lo` holds bits
0–63 (the low fraction bits) and `hi` bits 64–127 (the sign, the biased
exponent and the high 48 fraction bits). -/
structure F128 where
  /-- Bits 0–63 of the bit pattern. -/
  lo : UInt64
  /-- Bits 64–127 of the bit pattern. -/
  hi : UInt64
deriving DecidableEq

namespace F128

/-- The bit pattern, as the specification reads it. -/
@[inline] def toBits (x : F128) : BitVec 128 := x.hi.toBitVec ++ x.lo.toBitVec
/-- The value with bit pattern `b`. -/
@[inline] def ofBits (b : BitVec 128) : F128 :=
  ⟨UInt64.ofBitVec (b.setWidth 64), UInt64.ofBitVec (b.extractLsb' 64 64)⟩

theorem toNat_toBits (x : F128) : x.toBits.toNat = x.hi.toNat * 2 ^ 64 + x.lo.toNat := by
  simp only [toBits, BitVec.toNat_append, UInt64.toNat_toBitVec]
  rw [Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt x.lo.toNat_lt]

@[simp] theorem toBits_ofBits (b : BitVec 128) : (ofBits b).toBits = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toBits]
  simp only [ofBits, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := b.isLt
  lia

@[simp] theorem ofBits_toBits (x : F128) : ofBits x.toBits = x := by
  have h := toNat_toBits x
  have := x.lo.toNat_lt
  have := x.hi.toNat_lt
  cases x with | mk lo hi =>
  simp only [ofBits, mk.injEq]
  constructor
  · apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, h]
    lia
  · apply UInt64.toNat_inj.1
    simp only [UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat, h, Nat.shiftRight_eq_div_pow]
    lia

theorem toBits_mk (lo hi : UInt64) : (⟨lo, hi⟩ : F128).toBits = hi.toBitVec ++ lo.toBitVec := rfl
@[simp] theorem lo_ofBits (b : BitVec 128) : (ofBits b).lo = UInt64.ofBitVec (b.setWidth 64) := rfl
@[simp] theorem hi_ofBits (b : BitVec 128) : (ofBits b).hi = UInt64.ofBitVec (b.extractLsb' 64 64) := rfl

@[ext] theorem ext {x y : F128} (h : x.toBits = y.toBits) : x = y := by
  rw [← ofBits_toBits x, h, ofBits_toBits]

theorem toBits_inj {x y : F128} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : BitVec 128} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

instance : Hashable F128 := ⟨fun x => mixHash (hash x.lo) (hash x.hi)⟩
/-- `+0`. -/
instance : Inhabited F128 := ⟨⟨0, 0⟩⟩
/-- `IEEEFloat.F128.ofBits 0x…#128`, the hex digits padded to the width. -/
instance : Repr F128 := ⟨fun x prec => Repr.addAppParen ("IEEEFloat.F128.ofBits " ++ repr x.toBits) prec⟩
instance : ToString F128 :=
  ⟨fun x => String.ofList (Literal.toValueChars (f := Format.binary128) x.toBits)⟩

theorem default_eq : (default : F128) = ofBits 0 := rfl
theorem toString_def (x : F128) :
    toString x = String.ofList (Literal.toValueChars (f := Format.binary128) x.toBits) := rfl

/-! ### The fields of the encoding in the words -/

/-- The biased exponent is bits 48–62 of `hi`. -/
theorem bexp_toBits (x : F128) :
    Bits.bexp (f := Format.binary128) x.toBits = ((x.hi >>> 48) &&& 0x7FFF).toNat := by
  have := x.lo.toNat_lt
  have := x.hi.toNat_lt
  show x.toBits.toNat / 2 ^ 112 % 2 ^ 15 = _
  rw [toNat_toBits]
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight]
  show _ = x.hi.toNat >>> 48 &&& (2 ^ 15 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  lia

/-- The fraction is bits 0–47 of `hi` above all of `lo`. -/
theorem frac_toBits (x : F128) :
    Bits.frac (f := Format.binary128) x.toBits =
      (x.hi &&& 0xFFFFFFFFFFFF).toNat * 2 ^ 64 + x.lo.toNat := by
  have := x.lo.toNat_lt
  show x.toBits.toNat % 2 ^ 112 = _
  rw [toNat_toBits]
  simp only [UInt64.toNat_and]
  show _ = (x.hi.toNat &&& (2 ^ 48 - 1)) * _ + _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  lia

/-- The sign is bit 63 of `hi`. -/
theorem sign_toBits (x : F128) : Bits.sign (f := Format.binary128) x.toBits = (x.hi >>> 63 == 1) := by
  have := x.lo.toNat_lt
  have := x.hi.toNat_lt
  show (x.toBits.toNat / 2 ^ 127 % 2 == 1) = _
  rw [toNat_toBits, Bool.eq_iff_iff]
  simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_shiftRight]
  show _ ↔ x.hi.toNat >>> 63 = 1
  rw [Nat.shiftRight_eq_div_pow]
  lia

theorem frac_toBits_eq_zero (x : F128) :
    Bits.frac (f := Format.binary128) x.toBits = 0 ↔
      ((x.hi &&& 0xFFFFFFFFFFFF) == 0 && x.lo == 0) = true := by
  rw [frac_toBits]
  simp only [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]
  lia

/-- The quiet bit is bit 47 of `hi`. -/
theorem quietBit_toBits (x : F128) :
    Bits.frac (f := Format.binary128) x.toBits / Value.quietBit Format.binary128 % 2 =
      ((x.hi >>> 47) &&& 1).toNat := by
  rw [frac_toBits]
  have := x.lo.toNat_lt
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight]
  show ((x.hi.toNat &&& (2 ^ 48 - 1)) * 2 ^ 64 + x.lo.toNat) / 2 ^ 111 % 2 =
    x.hi.toNat >>> 47 &&& (2 ^ 1 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  lia

/-! ### Architecture-neutral functions -/

/-- The IEEE 754 class (`FpClass`). -/
def cls (x : F128) : FpClass := Bits.cls (f := Format.binary128) x.toBits
def isNaN (x : F128) : Bool := Bits.isNaN (f := Format.binary128) x.toBits
def isSNaN (x : F128) : Bool := Bits.isSNaN (f := Format.binary128) x.toBits
def isQNaN (x : F128) : Bool := Bits.isQNaN (f := Format.binary128) x.toBits
def isInf (x : F128) : Bool := Bits.isInf (f := Format.binary128) x.toBits
def isZero (x : F128) : Bool := Bits.isZero (f := Format.binary128) x.toBits
def isFinite (x : F128) : Bool := Bits.isFinite (f := Format.binary128) x.toBits
def isSubnormal (x : F128) : Bool := Bits.isSubnormal (f := Format.binary128) x.toBits
/-- Normal: of class `normal` (finite, nonzero, not subnormal). -/
def isNormal (x : F128) : Bool := Bits.cls (f := Format.binary128) x.toBits == .normal
/-- The sign bit (also of zeros and NaNs). -/
def sign (x : F128) : Bool := Bits.sign (f := Format.binary128) x.toBits
/-- The rational value of a finite value (both zeros give `0`); `none`
for infinities and NaNs. -/
def toRat? (x : F128) : Option Rat := Bits.toRat? (f := Format.binary128) x.toBits
/-- Flip the sign bit, also of a NaN. -/
def neg (x : F128) : F128 := ofBits (Spec.neg Format.binary128 x.toBits)
/-- Clear the sign bit, also of a NaN. -/
def abs (x : F128) : F128 := ofBits (Spec.abs Format.binary128 x.toBits)

theorem cls_def (x : F128) : x.cls = Bits.cls (f := Format.binary128) x.toBits := rfl
theorem isNaN_def (x : F128) : x.isNaN = Bits.isNaN (f := Format.binary128) x.toBits := rfl
theorem isSNaN_def (x : F128) : x.isSNaN = Bits.isSNaN (f := Format.binary128) x.toBits := rfl
theorem isQNaN_def (x : F128) : x.isQNaN = Bits.isQNaN (f := Format.binary128) x.toBits := rfl
theorem isInf_def (x : F128) : x.isInf = Bits.isInf (f := Format.binary128) x.toBits := rfl
theorem isZero_def (x : F128) : x.isZero = Bits.isZero (f := Format.binary128) x.toBits := rfl
theorem isFinite_def (x : F128) : x.isFinite = Bits.isFinite (f := Format.binary128) x.toBits := rfl
theorem isSubnormal_def (x : F128) :
    x.isSubnormal = Bits.isSubnormal (f := Format.binary128) x.toBits := rfl
theorem isNormal_def (x : F128) : x.isNormal = (x.cls == .normal) := rfl
theorem sign_def (x : F128) : x.sign = Bits.sign (f := Format.binary128) x.toBits := rfl
theorem toRat?_def (x : F128) : x.toRat? = Bits.toRat? (f := Format.binary128) x.toBits := rfl
/-! The functions of a value built from a bit pattern read that pattern. -/

theorem cls_ofBits (b : BitVec 128) : (ofBits b).cls = Bits.cls (f := Format.binary128) b := by
  rw [cls_def, toBits_ofBits]
theorem isNaN_ofBits (b : BitVec 128) : (ofBits b).isNaN = Bits.isNaN (f := Format.binary128) b := by
  rw [isNaN_def, toBits_ofBits]
theorem isSNaN_ofBits (b : BitVec 128) : (ofBits b).isSNaN = Bits.isSNaN (f := Format.binary128) b := by
  rw [isSNaN_def, toBits_ofBits]
theorem isQNaN_ofBits (b : BitVec 128) : (ofBits b).isQNaN = Bits.isQNaN (f := Format.binary128) b := by
  rw [isQNaN_def, toBits_ofBits]
theorem isFinite_ofBits (b : BitVec 128) :
    (ofBits b).isFinite = Bits.isFinite (f := Format.binary128) b := by
  rw [isFinite_def, toBits_ofBits]
theorem toRat?_ofBits (b : BitVec 128) : (ofBits b).toRat? = Bits.toRat? (f := Format.binary128) b := by
  rw [toRat?_def, toBits_ofBits]

@[simp] theorem toBits_neg (x : F128) : x.neg.toBits = Spec.neg Format.binary128 x.toBits :=
  toBits_ofBits _
@[simp] theorem toBits_abs (x : F128) : x.abs.toBits = Spec.abs Format.binary128 x.toBits :=
  toBits_ofBits _

/-! ### Compiled code on the words

The functions above run the generic decoder on a `Nat`; compiled code runs
these instead, on the two words: the biased exponent and the sign from
`hi`, the fraction tested for zero on both, and the sign-bit operations as
one `xor`/`and` of `hi`; `toRat?` reads the significand from both words
into a `Nat`. -/

namespace Fast

/-- `ofBits` on the natural number of the pattern: the low word, and the
word above it. -/
@[inline] def ofBits (b : BitVec 128) : F128 := ⟨b.toNat.toUInt64, (b.toNat >>> 64).toUInt64⟩
/-- The biased exponent. -/
@[inline] def bexp (x : F128) : UInt64 := (x.hi >>> 48) &&& 0x7FFF
/-- The fraction is zero. -/
@[inline] def fracZero (x : F128) : Bool := (x.hi &&& 0xFFFFFFFFFFFF) == 0 && x.lo == 0

@[inline] def cls (x : F128) : FpClass :=
  if bexp x == 0x7FFF then
    (if fracZero x then .infinite else if (x.hi >>> 47) &&& 1 == 1 then .qnan else .snan)
  else if bexp x == 0 then (if fracZero x then .zero else .subnormal) else .normal
@[inline] def isNaN (x : F128) : Bool := bexp x == 0x7FFF && !fracZero x
@[inline] def isSNaN (x : F128) : Bool := cls x == .snan
@[inline] def isQNaN (x : F128) : Bool := cls x == .qnan
@[inline] def isInf (x : F128) : Bool := bexp x == 0x7FFF && fracZero x
@[inline] def isZero (x : F128) : Bool := cls x == .zero
@[inline] def isFinite (x : F128) : Bool := bexp x != 0x7FFF
@[inline] def isSubnormal (x : F128) : Bool := cls x == .subnormal
@[inline] def isNormal (x : F128) : Bool := cls x == .normal
@[inline] def sign (x : F128) : Bool := x.hi >>> 63 == 1
@[inline] def neg (x : F128) : F128 := ⟨x.lo, x.hi ^^^ 0x8000000000000000⟩
@[inline] def abs (x : F128) : F128 := ⟨x.lo, x.hi &&& 0x7FFFFFFFFFFFFFFF⟩
/-- The fraction field: the low 48 bits of `hi` above `lo`. -/
@[inline] def frac (x : F128) : Nat := (x.hi &&& 0xFFFFFFFFFFFF).toNat * 2 ^ 64 + x.lo.toNat
@[inline] def toRat? (x : F128) : Option Rat :=
  let be := (bexp x).toNat
  if be = 32767 then none else
  let s : Nat := if be = 0 then frac x else 2 ^ 112 + frac x
  let q : Int := ((max be 1 : Nat) : Int) - 16383 - 112
  let n : Int := if sign x then -(s : Int) else s
  some (if 0 ≤ q then ((n * 2 ^ q.toNat : Int) : Rat) else mkRat n (2 ^ (-q).toNat))

end Fast

theorem bexp_eq (x : F128) : Bits.bexp (f := Format.binary128) x.toBits = (Fast.bexp x).toNat :=
  bexp_toBits x
theorem sign_eq (x : F128) : Bits.sign (f := Format.binary128) x.toBits = Fast.sign x :=
  sign_toBits x
theorem frac_eq_zero (x : F128) : Bits.frac (f := Format.binary128) x.toBits = 0 ↔ Fast.fracZero x = true :=
  frac_toBits_eq_zero x
theorem bexp_max (x : F128) : (Fast.bexp x).toNat = Format.binary128.maxBExp ↔ Fast.bexp x = 0x7FFF := by
  rw [← UInt64.toNat_inj]; exact Iff.rfl
theorem bexp_zero (x : F128) : (Fast.bexp x).toNat = 0 ↔ Fast.bexp x = 0 := by
  rw [← UInt64.toNat_inj]; exact Iff.rfl
theorem quiet_eq (x : F128) :
    (Bits.frac (f := Format.binary128) x.toBits / Value.quietBit Format.binary128 % 2 = 1) ↔
      ((x.hi >>> 47) &&& 1 == 1) = true := by
  rw [quietBit_toBits, beq_iff_eq, ← UInt64.toNat_inj]; exact Iff.rfl

/-- The decoded value, from the words. -/
theorem decode_toBits (x : F128) :
    decode (f := Format.binary128) x.toBits =
      if Fast.bexp x = 0x7FFF then
        (if Fast.fracZero x then .inf (Fast.sign x)
         else .nan (Fast.sign x) (Bits.frac (f := Format.binary128) x.toBits))
      else .finite (Fast.sign x) (Fast.bexp x).toNat (Bits.frac (f := Format.binary128) x.toBits) := by
  rw [decode_eq_decodeFields]
  unfold decodeFields
  rw [bexp_eq, sign_eq]
  by_cases h1 : Fast.bexp x = 0x7FFF
  · rw [ite_eq_left ((bexp_max x).2 h1), ite_eq_left h1]
    by_cases h2 : Fast.fracZero x = true
    · rw [ite_eq_left ((frac_eq_zero x).2 h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h' => h2 ((frac_eq_zero x).1 h')), ite_eq_right h2]
  · rw [ite_eq_right (fun h => h1 ((bexp_max x).1 h)), ite_eq_right h1]

private theorem cls_fast (x : F128) : x.cls = Fast.cls x := by
  unfold cls Bits.cls Fast.cls
  rw [decode_toBits]
  by_cases h1 : Fast.bexp x = 0x7FFF
  · by_cases h2 : Fast.fracZero x = true
    · simp [h1, h2, Value.cls]
    · simp only [h1, h2, ite_true, ite_false, Value.cls, beq_self_eq_true, Bool.false_eq_true]
      by_cases h3 : ((x.hi >>> 47) &&& 1 == 1) = true
      · simp [(quiet_eq x).2 h3, h3]
      · have : ¬ (Bits.frac (f := Format.binary128) x.toBits / Value.quietBit Format.binary128 % 2 = 1) :=
          fun h => h3 ((quiet_eq x).1 h)
        simp only [this, ite_false, h3, Bool.false_eq_true]
  · have h1' : (Fast.bexp x == 0x7FFF) = false := by simp [h1]
    simp only [h1, ite_false, Value.cls, h1']
    by_cases h4 : Fast.bexp x = 0
    · have : (Fast.bexp x).toNat = 0 := (bexp_zero x).2 h4
      by_cases h2 : Fast.fracZero x = true
      · simp [h4, h2, (frac_eq_zero x).2 h2]
      · have : Bits.frac (f := Format.binary128) x.toBits ≠ 0 := fun h' => h2 ((frac_eq_zero x).1 h')
        simp [*]
    · have : ¬ (Fast.bexp x).toNat = 0 := fun h => h4 ((bexp_zero x).1 h)
      simp [this, h4]

@[csimp] theorem cls_eq_fast : @cls = @Fast.cls := by funext x; exact cls_fast x
@[csimp] theorem isSNaN_eq_fast : @isSNaN = @Fast.isSNaN := by
  funext x; show (Bits.cls (f := Format.binary128) x.toBits == .snan) = _; rw [← cls_def, cls_fast]; rfl
@[csimp] theorem isQNaN_eq_fast : @isQNaN = @Fast.isQNaN := by
  funext x; show (Bits.cls (f := Format.binary128) x.toBits == .qnan) = _; rw [← cls_def, cls_fast]; rfl
@[csimp] theorem isZero_eq_fast : @isZero = @Fast.isZero := by
  funext x; show (Bits.cls (f := Format.binary128) x.toBits == .zero) = _; rw [← cls_def, cls_fast]; rfl
@[csimp] theorem isSubnormal_eq_fast : @isSubnormal = @Fast.isSubnormal := by
  funext x; show (Bits.cls (f := Format.binary128) x.toBits == .subnormal) = _; rw [← cls_def, cls_fast]; rfl
@[csimp] theorem isNormal_eq_fast : @isNormal = @Fast.isNormal := by
  funext x; show (Bits.cls (f := Format.binary128) x.toBits == .normal) = _; rw [← cls_def, cls_fast]; rfl
@[csimp] theorem isNaN_eq_fast : @isNaN = @Fast.isNaN := by
  funext x
  unfold isNaN Bits.isNaN Fast.isNaN
  rw [decode_toBits]
  by_cases h1 : Fast.bexp x = 0x7FFF <;> by_cases h2 : Fast.fracZero x = true <;> simp [h1, h2, Value.isNaN]
@[csimp] theorem isInf_eq_fast : @isInf = @Fast.isInf := by
  funext x
  unfold isInf Bits.isInf Fast.isInf
  rw [decode_toBits]
  by_cases h1 : Fast.bexp x = 0x7FFF <;> by_cases h2 : Fast.fracZero x = true <;> simp [h1, h2, Value.isInf]
@[csimp] theorem isFinite_eq_fast : @isFinite = @Fast.isFinite := by
  funext x
  unfold isFinite Bits.isFinite Fast.isFinite
  rw [decode_toBits]
  by_cases h1 : Fast.bexp x = 0x7FFF <;> by_cases h2 : Fast.fracZero x = true <;> simp [h1, h2, Value.isFinite]
@[csimp] theorem sign_eq_fast : @sign = @Fast.sign := by funext x; exact sign_eq x

@[csimp] theorem ofBits_eq_fast : @ofBits = @Fast.ofBits := by
  funext b
  show F128.mk _ _ = F128.mk _ _
  congr 1 <;> apply UInt64.toNat_inj.1 <;>
    simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Fast.ofBits]

@[csimp] theorem toRat?_eq_fast : @toRat? = @Fast.toRat? := by
  funext x
  unfold toRat? Bits.toRat? Fast.toRat?
  rw [decode_toBits]
  dsimp only
  by_cases h1 : Fast.bexp x = 0x7FFF
  · by_cases h2 : Fast.fracZero x = true <;> simp [h1, h2, Value.toRat?]
  have h1' : ¬ (Fast.bexp x).toNat = 32767 := fun h => h1 ((bexp_max x).1 h)
  rw [ite_eq_right h1, ite_eq_right h1']
  simp only [Value.toRat?, Value.sig, Value.qexp, frac_toBits]
  rw [← sign_eq]
  generalize hS : (if (Fast.bexp x).toNat = 0 then Fast.frac x else 2 ^ 112 + Fast.frac x) = S
  have hS' : (if (Fast.bexp x).toNat = 0 then (x.hi &&& 0xFFFFFFFFFFFF).toNat * 2 ^ 64 + x.lo.toNat
      else 2 ^ Format.binary128.fracBits + ((x.hi &&& 0xFFFFFFFFFFFF).toNat * 2 ^ 64 + x.lo.toNat)) = S :=
    hS
  rw [hS']
  generalize hQ : ((max (Fast.bexp x).toNat 1 : Nat) : Int) - 16383 - 112 = Q
  have hQ' : ((max (Fast.bexp x).toNat 1 : Nat) : Int) - Format.binary128.bias -
      Format.binary128.fracBits = Q := hQ
  rw [hQ']
  generalize Bits.sign (f := Format.binary128) x.toBits = neg
  congr 1
  have hn : ((if neg then -(S : Int) else S : Int) : Rat) = Value.signRat neg * S := by
    cases neg <;> simp [Value.signRat, Rat.intCast_natCast, Rat.neg_mul, Rat.one_mul]
  by_cases hq : 0 ≤ Q
  · simp only [hq, ite_true]
    rw [Rat.intCast_mul, hn, Rat.intCast_pow, show ((2 : Int) : Rat) = 2 from rfl,
      ← Rat.zpow_natCast, Int.toNat_of_nonneg hq]
  · simp only [hq, ite_false]
    rw [Rat.mkRat_eq_div, hn, Rat.natCast_pow, show ((2 : Nat) : Rat) = 2 from rfl,
      ← Rat.zpow_natCast, Int.toNat_of_nonneg (by lia), Rat.div_def, ← Rat.zpow_neg, Int.neg_neg]

private theorem toBits_fast_neg (x : F128) : (Fast.neg x).toBits = Spec.neg Format.binary128 x.toBits := by
  show (x.hi ^^^ 0x8000000000000000).toBitVec ++ x.lo.toBitVec =
    (x.hi.toBitVec ++ x.lo.toBitVec) ^^^ BitVec.ofNat 128 (2 ^ 127)
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_xor, UInt64.toBitVec_xor]
  split
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _)]
    show _ = (_ ^^ Nat.testBit ((2 ^ 127) % 2 ^ 128) i)
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow]
    have : ¬ (127 = i) := by lia
    simp [this]
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _),
      BitVec.getElem_eq_testBit_toNat (UInt64.toBitVec _)]
    show (_ ^^ Nat.testBit (2 ^ 63) (i - 64)) = (_ ^^ Nat.testBit ((2 ^ 127) % 2 ^ 128) i)
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow, Nat.testBit_two_pow]
    congr 1; simp only [decide_eq_decide]; lia

private theorem toBits_fast_abs (x : F128) : (Fast.abs x).toBits = Spec.abs Format.binary128 x.toBits := by
  show (x.hi &&& 0x7FFFFFFFFFFFFFFF).toBitVec ++ x.lo.toBitVec =
    (x.hi.toBitVec ++ x.lo.toBitVec) &&& ~~~(BitVec.ofNat 128 (2 ^ 127))
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_and, BitVec.getElem_not, UInt64.toBitVec_and]
  split
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _)]
    show _ = (_ && !Nat.testBit ((2 ^ 127) % 2 ^ 128) i)
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow]
    have : ¬ (127 = i) := by lia
    simp [this]
  · rw [BitVec.getElem_eq_testBit_toNat (BitVec.ofNat 128 _),
      BitVec.getElem_eq_testBit_toNat (UInt64.toBitVec _)]
    show (_ && Nat.testBit (2 ^ 63 - 1) (i - 64)) = (_ && !Nat.testBit ((2 ^ 127) % 2 ^ 128) i)
    rw [Nat.mod_eq_of_lt (by decide), Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    congr 1
    by_cases h : i = 127
    · subst h; decide
    · have : i - 64 < 63 := by lia
      simp [this, Ne.symm h]

@[csimp] theorem neg_eq_fast : @neg = @Fast.neg := by
  funext x; ext1; rw [toBits_neg, toBits_fast_neg]
@[csimp] theorem abs_eq_fast : @abs = @Fast.abs := by
  funext x; ext1; rw [toBits_abs, toBits_fast_abs]

/-- A binary128 specification result on bit patterns, as a value. -/
@[inline] def lift (r : BitVec 128 × Flags) : F128 × Flags := (ofBits r.1, r.2)

@[simp] theorem lift_fst (r : BitVec 128 × Flags) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd (r : BitVec 128 × Flags) : (lift r).2 = r.2 := rfl

end F128

end IEEEFloat

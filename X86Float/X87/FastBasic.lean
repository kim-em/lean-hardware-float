/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Ref
public import IEEEFloat.Fast.Basic

open IEEEFloat

@[expose] public section

/-!
# Fast x87: the 80-bit encoding as two machine words

The fast x87 operations read an 80-bit encoding as its upper 16 bits
(`hiOf`: the sign and the biased exponent) and its lower 64 bits (`loOf`:
the significand, integer bit `J` included), and build their results with
`mk`.  This module relates those words to the fields of the specification
(`XBits.jbit`, `XBits.dropJ` and its sign, biased exponent and fraction) and
to the operand an instruction sees (`XBits.operand`): an unsupported
encoding has a nonzero biased exponent and `J = 0`; every other finite
encoding, canonical or pseudo-denormal, has the value
`(-1)^s · lo · 2^(max be 1 - 16446)` (`opBits`, `decode_opBits_finite`).

It also gives the fast classification (`cls`, `fxamClass`, `fxam`) and the
sign-bit operations (`fchs`, `fabs`), each proved equal to its reference.
-/

namespace X86Float
namespace X87
namespace Fast

/-! ## The two words -/

/-- The upper 16 bits: the sign and the biased exponent. -/
@[inline] def hiOf (x : F80) : UInt16 := (x.toNat >>> 64).toUInt16

/-- `n mod 2^64`.  On a 64-bit platform `Nat.toUSize` reads the low limb of a
big number directly, where `Nat.toUInt64` computes the remainder in a fresh
number. -/
@[inline] def u64Of (n : Nat) : UInt64 :=
  if System.Platform.numBits = 64 then n.toUSize.toUInt64 else n.toUInt64

theorem u64Of_toNat (n : Nat) : (u64Of n).toNat = n % 2 ^ 64 := by
  unfold u64Of
  split
  · rename_i h
    rw [USize.toNat_toUInt64, Nat.toUSize]
    simp [h]
  · simp

theorem u64Of_eq (n : Nat) : u64Of n = n.toUInt64 := by
  apply UInt64.toNat_inj.1
  rw [u64Of_toNat]; simp

/-- The lower 64 bits: the significand, with the integer bit. -/
@[inline] def loOf (x : F80) : UInt64 := u64Of x.toNat

theorem mk_lt (hi : UInt16) (lo : UInt64) : hi.toNat * 2 ^ 64 + lo.toNat < 2 ^ (fmt.width + 1) := by
  have h1 := hi.toNat_lt
  have h2 := lo.toNat_lt
  have : hi.toNat * 2 ^ 64 ≤ (2 ^ 16 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by lia)
  show _ < 2 ^ 80
  lia

/-- `i · 2^64 + 2^63` for every upper word `i`, built by the compiler on first
use (a closed term of a function that is not inlined, so it is built once).
Its entries are computed from small numbers only: a big literal there would
be a lazily initialised constant inside the table's own lazy
initialisation. -/
@[noinline] def hiTable (_ : Unit) : Array Nat := Array.ofFn (n := 65536) fun i => (i.val * 2 + 1) <<< 63

theorem hiTable_size : (hiTable ()).size = 65536 := by simp [hiTable]

/-- `hi · 2^64 + lo`.  With `J` set (every normal result) it is one
addition of a small number to the table entry of `hi`: a single big-number
allocation per result, where the sum `hi · 2^64 + lo` makes three. -/
@[inline] def mkNat (hi : UInt16) (lo : UInt64) : Nat :=
  if h : 0x8000000000000000 ≤ lo then
    (hiTable ())[hi.toNat]'(by rw [hiTable_size]; exact hi.toNat_lt) +
      (lo &&& 0x7FFFFFFFFFFFFFFF).toNat
  else hi.toNat * 2 ^ 64 + lo.toNat

theorem mkNat_eq (hi : UInt16) (lo : UInt64) : mkNat hi lo = hi.toNat * 2 ^ 64 + lo.toNat := by
  unfold mkNat
  split
  · rename_i h
    simp only [hiTable]
    rw [Array.getElem_ofFn, UInt64.toNat_and, Nat.shiftLeft_eq]
    have h1 : 2 ^ 63 ≤ lo.toNat := by simpa [UInt64.le_iff_toNat_le] using h
    have h2 := lo.toNat_lt
    have e : lo.toNat &&& (0x7FFFFFFFFFFFFFFF : UInt64).toNat = lo.toNat % 2 ^ 63 := by
      rw [show (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [e, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by lia)]
    lia
  · rfl

/-- The encoding with upper word `hi` and lower word `lo`. -/
@[inline] def mk (hi : UInt16) (lo : UInt64) : F80 :=
  BitVec.ofNatLT (mkNat hi lo) (mkNat_eq hi lo ▸ mk_lt hi lo)

theorem toNat_lt (x : F80) : x.toNat < 2 ^ 80 := x.isLt

theorem hiOf_toNat (x : F80) : (hiOf x).toNat = x.toNat / 2 ^ 64 := by
  unfold hiOf
  rw [Nat.shiftRight_eq_div_pow]
  have : x.toNat / 2 ^ 64 < 2 ^ 16 := by
    have := toNat_lt x
    rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
  simp only [Nat.toUInt16]
  exact Nat.mod_eq_of_lt this

theorem loOf_toNat (x : F80) : (loOf x).toNat = x.toNat % 2 ^ 64 := u64Of_toNat _

theorem mk_toNat (hi : UInt16) (lo : UInt64) : (mk hi lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat :=
  mkNat_eq hi lo

theorem hiOf_lt (x : F80) : (hiOf x).toNat < 2 ^ 16 := (hiOf x).toNat_lt
theorem loOf_lt (x : F80) : (loOf x).toNat < 2 ^ 64 := (loOf x).toNat_lt

theorem toNat_eq_hi_lo (x : F80) : x.toNat = (hiOf x).toNat * 2 ^ 64 + (loOf x).toNat := by
  rw [hiOf_toNat, loOf_toNat]
  have := Nat.div_add_mod x.toNat (2 ^ 64)
  lia

theorem eq_of_hi_lo {x y : F80} (hh : (hiOf x).toNat = (hiOf y).toNat)
    (hl : (loOf x).toNat = (loOf y).toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_eq_hi_lo x, toNat_eq_hi_lo y, hh, hl]

/-! ## The fields -/

theorem fracBits_eq : fmt.fracBits = 63 := rfl
theorem e_eq : fmt.e = 15 := rfl
theorem maxBExp_eq : fmt.maxBExp = 32767 := rfl
theorem bias_eq : fmt.bias = 16383 := rfl

theorem jbit_eq (x : F80) : x.jbit = decide (2 ^ 63 ≤ (loOf x).toNat) := by
  unfold XBits.jbit
  rw [fracBits_eq, toNat_eq_hi_lo x]
  have hl := loOf_lt x
  have e1 : ((hiOf x).toNat * 2 ^ 64 + (loOf x).toNat) / 2 ^ 63
      = (hiOf x).toNat * 2 + (loOf x).toNat / 2 ^ 63 := by
    rw [show (hiOf x).toNat * 2 ^ 64 = ((hiOf x).toNat * 2) * 2 ^ 63 by
      rw [Nat.mul_assoc], Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  rw [e1]
  have : (loOf x).toNat / 2 ^ 63 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
  by_cases h : 2 ^ 63 ≤ (loOf x).toNat
  · have h1 : (loOf x).toNat / 2 ^ 63 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 63 by decide)).2 (by lia : 1 * 2 ^ 63 ≤ (loOf x).toNat)
      lia
    simp [h, h1, Nat.add_mod]
  · have h1 : (loOf x).toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by lia)
    simp [h, h1]

theorem dropJ_toNat (x : F80) :
    x.dropJ.toNat = (hiOf x).toNat * 2 ^ 63 + (loOf x).toNat % 2 ^ 63 := by
  rw [Explicit.toNat_dropJ, fracBits_eq, hiOf_toNat, loOf_toNat]
  congr 1
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem bexp_dropJ (x : F80) : x.dropJ.bexp = (hiOf x).toNat % 2 ^ 15 := by
  unfold Bits.bexp
  rw [dropJ_toNat, fracBits_eq, e_eq]
  have : (loOf x).toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]

theorem frac_dropJ (x : F80) : x.dropJ.frac = (loOf x).toNat % 2 ^ 63 := by
  unfold Bits.frac
  rw [dropJ_toNat, fracBits_eq, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

theorem sign_dropJ (x : F80) : x.dropJ.sign = decide (2 ^ 15 ≤ (hiOf x).toNat) := by
  unfold Bits.sign
  rw [dropJ_toNat, fracBits_eq, e_eq]
  have hh := hiOf_lt x
  have : (loOf x).toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have e1 : ((hiOf x).toNat * 2 ^ 63 + (loOf x).toNat % 2 ^ 63) / 2 ^ (15 + 63)
      = (hiOf x).toNat / 2 ^ 15 := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ 15), ← Nat.div_div_eq_div_mul, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]
  rw [e1]
  have : (hiOf x).toNat / 2 ^ 15 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
  by_cases h : 2 ^ 15 ≤ (hiOf x).toNat
  · have h1 : (hiOf x).toNat / 2 ^ 15 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 15 by decide)).2 (by lia : 1 * 2 ^ 15 ≤ (hiOf x).toNat)
      lia
    simp [h, h1]
  · have h1 : (hiOf x).toNat / 2 ^ 15 = 0 := Nat.div_eq_of_lt (by lia)
    simp [h, h1]

/-- The significand word is `J` and the fraction. -/
theorem loOf_eq (x : F80) :
    (loOf x).toNat = (if x.jbit then 2 ^ 63 else 0) + x.dropJ.frac := by
  rw [jbit_eq, frac_dropJ]
  have hl := loOf_lt x
  by_cases h : 2 ^ 63 ≤ (loOf x).toNat
  · simp only [h, decide_true, ite_true]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by lia)]; lia
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by lia)]

/-! ### The fields as machine-word operations -/

/-- The biased exponent. -/
@[inline] def beU (hi : UInt16) : UInt16 := hi &&& 0x7FFF
/-- The sign. -/
@[inline] def sgnU (hi : UInt16) : Bool := 0x8000 ≤ hi
/-- The integer bit. -/
@[inline] def jU (lo : UInt64) : Bool := 0x8000000000000000 ≤ lo
/-- The fraction. -/
@[inline] def frU (lo : UInt64) : UInt64 := lo &&& 0x7FFFFFFFFFFFFFFF

theorem beU_toNat (x : F80) : (beU (hiOf x)).toNat = x.dropJ.bexp := by
  rw [bexp_dropJ]; unfold beU
  rw [UInt16.toNat_and, show (0x7FFF : UInt16).toNat = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem sgnU_eq (x : F80) : sgnU (hiOf x) = x.dropJ.sign := by
  rw [sign_dropJ]; unfold sgnU
  rw [decide_eq_decide, UInt16.le_iff_toNat_le]; rfl

theorem jU_eq (x : F80) : jU (loOf x) = x.jbit := by
  rw [jbit_eq]; unfold jU
  rw [decide_eq_decide, UInt64.le_iff_toNat_le]; rfl

theorem frU_toNat (x : F80) : (frU (loOf x)).toNat = x.dropJ.frac := by
  rw [frac_dropJ]; unfold frU
  rw [UInt64.toNat_and, show (0x7FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem beU_beq (x : F80) (k : UInt16) : (beU (hiOf x) == k) = (x.dropJ.bexp == k.toNat) := by
  rw [← beU_toNat]
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq, UInt16.toNat_inj]

theorem frU_beq_zero (x : F80) : (frU (loOf x) == 0) = (x.dropJ.frac == 0) := by
  rw [← frU_toNat, IEEEFloat.Fast.beq_zero]

/-! ## The operand an instruction sees -/

/-- Is the encoding unsupported (unnormal, pseudo-infinity, pseudo-NaN): a
nonzero biased exponent with `J = 0`. -/
def unsupported (x : F80) : Prop := x.dropJ.bexp ≠ 0 ∧ x.jbit = false

/-- The `J`-dropped bits of the operand of a supported encoding: the
pseudo-denormals as the normal of biased exponent 1. -/
def opBits (x : F80) : Bits fmt :=
  if x.dropJ.bexp = 0 ∧ x.jbit = true then Bits.ofFields x.dropJ.sign 1 x.dropJ.frac else x.dropJ

/- The kernel cannot unfold `XBits.operand` at the concrete format `fmt`
(it evaluates the field arithmetic on a symbolic `x`), so the two facts
are proved for every format and then specialized. -/
theorem operand_none_gen {f : Format} (x : XBits f) (h0 : x.dropJ.bexp ≠ 0)
    (hj : x.jbit = false) : x.operand = none := by
  unfold XBits.operand xdecode XValue.operand XBits.impliedJ
  have hj' : x.jbit ≠ (x.dropJ.bexp != 0) := by rw [hj]; simp [h0]
  rw [ite_eq_right hj']
  simp [h0]

theorem operand_some_gen {f : Format} (x : XBits f) (h : ¬ (x.dropJ.bexp ≠ 0 ∧ x.jbit = false)) :
    x.operand = some (if x.dropJ.bexp = 0 ∧ x.jbit = true then
        Bits.ofFields x.dropJ.sign 1 x.dropJ.frac else x.dropJ,
      decide (x.dropJ.bexp = 0 ∧ x.jbit = true)) := by
  unfold XBits.operand xdecode XValue.operand XBits.impliedJ
  by_cases h0 : x.dropJ.bexp = 0
  · cases hj : x.jbit
    · simp [h0]
    · simp [h0]
  · have hj : x.jbit = true := by
      cases hj : x.jbit
      · exact absurd ⟨h0, hj⟩ h
      · rfl
    simp [h0, hj]

theorem operand_none (x : F80) (h : unsupported x) : x.operand = none :=
  operand_none_gen x h.1 h.2

theorem operand_some (x : F80) (h : ¬ unsupported x) :
    x.operand = some (opBits x, decide (x.dropJ.bexp = 0 ∧ x.jbit = true)) :=
  operand_some_gen x h

theorem frac_lt63 (x : F80) : x.dropJ.frac < 2 ^ 63 := by
  rw [frac_dropJ]; exact Nat.mod_lt _ (by decide)

theorem decode_dropJ (x : F80) :
    decode x.dropJ = if x.dropJ.bexp = 32767 then
      (if x.dropJ.frac = 0 then .inf x.dropJ.sign else .nan x.dropJ.sign x.dropJ.frac)
    else .finite x.dropJ.sign x.dropJ.bexp x.dropJ.frac := by
  rw [decode_eq_decodeFields]; rfl

theorem decode_ofFields1 (s : Bool) (m : Nat) (hm : m < 2 ^ 63) :
    decode (Bits.ofFields s 1 m : Bits fmt) = .finite s 1 m := by
  rw [decode_eq_decodeFields]
  unfold decodeFields
  rw [Bits.bexp_ofFields (by decide) hm, Bits.frac_ofFields (by decide) hm,
    Bits.sign_ofFields (by decide) hm]
  rfl

/-- The biased exponent of the operand's value: the pseudo-denormals have 1. -/
def opBExp (x : F80) : Nat := if x.jbit then max x.dropJ.bexp 1 else 0

/-- **A supported finite encoding** is the finite operand
`(-1)^s · lo · 2^(max be 1 - 16446)`. -/
theorem decode_opBits_finite (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    decode (opBits x) = .finite x.dropJ.sign (opBExp x) x.dropJ.frac := by
  unfold unsupported at h
  unfold opBits opBExp
  by_cases h0 : x.dropJ.bexp = 0
  · cases hj : x.jbit
    · simp only [h0, Bool.false_eq_true, and_false, ite_false, decode_dropJ]
      simp
    · simp only [h0, and_self, ite_true]
      rw [decode_ofFields1 _ _ (frac_lt63 x)]
      rfl
  · have hj : x.jbit = true := by
      cases hj : x.jbit
      · exact absurd ⟨h0, hj⟩ h
      · rfl
    simp only [h0, hj, false_and, ite_false, ite_true, decode_dropJ, hf]
    congr 1; lia

theorem sig_opBits (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    (decode (opBits x)).sig = (loOf x).toNat := by
  rw [decode_opBits_finite x h hf, loOf_eq]
  unfold opBExp Value.sig
  rw [fracBits_eq]
  cases x.jbit <;> simp

theorem qexp_opBits (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    (decode (opBits x)).qexp = ((max x.dropJ.bexp 1 : Nat) : Int) - 16446 := by
  rw [decode_opBits_finite x h hf]
  unfold unsupported at h
  simp only [opBExp, Value.qexp, fracBits_eq, bias_eq]
  cases hj : x.jbit
  · have : x.dropJ.bexp = 0 := by
      false_or_by_contra; exact h ⟨by assumption, hj⟩
    simp [this]
  · simp; lia

theorem sign_opBits (x : F80) (h : ¬ unsupported x) (hf : x.dropJ.bexp ≠ 32767) :
    (decode (opBits x)).sign = x.dropJ.sign := by
  rw [decode_opBits_finite x h hf, Value.sign]

/-- A supported encoding with the all-ones biased exponent is canonical. -/
theorem opBits_max (x : F80) (hf : x.dropJ.bexp = 32767) : opBits x = x.dropJ := by
  unfold opBits; simp [hf]

/-- The supported/unsupported test on the words. -/
theorem unsupported_iff (x : F80) :
    (beU (hiOf x) != 0 && !jU (loOf x)) = true ↔ unsupported x := by
  unfold unsupported
  rw [bne, beU_beq, jU_eq]
  simp

/-! ## Two facts about rationals -/

open RatPow in
theorem mul_zpow_lt_iff (x y : Rat) (z : Int) : x * 2 ^ z < y * 2 ^ z ↔ x < y := by
  have h := two_zpow_pos z
  constructor
  · intro hl; false_or_by_contra; rename_i hn
    have : y * 2 ^ z ≤ x * 2 ^ z := Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt h)
    grind
  · intro hl; exact Rat.mul_lt_mul_of_pos_right hl h

open RatPow in
theorem abs_signRat (s : Bool) (x : Rat) (hx : 0 ≤ x) :
    (if Value.signRat s * x < 0 then -(Value.signRat s * x) else Value.signRat s * x) = x := by
  cases s <;> simp only [Value.signRat, Bool.false_eq_true, ite_true, ite_false] <;> grind

/-! ## Classification -/

/-- The class of an encoding, on the two words. -/
@[inline] def clsW (hi : UInt16) (lo : UInt64) : XClass :=
  let be := beU hi
  let fr := frU lo
  if be == 0 then
    if jU lo then .pseudoDenormal else if fr == 0 then .canonical .zero else .canonical .subnormal
  else if !jU lo then
    if be == 0x7FFF then (if fr == 0 then .pseudoInfinity else .pseudoNaN) else .unnormal
  else if be == 0x7FFF then
    if fr == 0 then .canonical .infinite
    else if 0x4000000000000000 ≤ fr then .canonical .qnan else .canonical .snan
  else .canonical .normal

/-- The class of an encoding. -/
@[inline] def cls (x : F80) : XClass := clsW (hiOf x) (loOf x)

/-- The class of an explicit-bit encoding of any format, by its fields. -/
theorem xcls_eq {f : Format} (hm : f.maxBExp ≠ 0) (x : XBits f) : x.cls =
    if x.dropJ.bexp = 0 then
      (if x.jbit then .pseudoDenormal
       else if x.dropJ.frac = 0 then .canonical .zero else .canonical .subnormal)
    else if x.jbit = false then
      (if x.dropJ.bexp = f.maxBExp then (if x.dropJ.frac = 0 then .pseudoInfinity else .pseudoNaN)
       else .unnormal)
    else if x.dropJ.bexp = f.maxBExp then
      (if x.dropJ.frac = 0 then .canonical .infinite
       else if x.dropJ.frac / Value.quietBit f % 2 = 1 then .canonical .qnan else .canonical .snan)
    else .canonical .normal := by
  unfold XBits.cls xdecode XBits.impliedJ
  by_cases h0 : x.dropJ.bexp = 0
  · have h0m : x.dropJ.bexp ≠ f.maxBExp := by rw [h0]; exact Ne.symm hm
    cases hj : x.jbit <;> simp [h0, Ne.symm hm, XValue.cls, Bits.cls, decode_eq_decodeFields, decodeFields, Value.cls, apply_ite XClass.canonical]
  · cases hj : x.jbit <;> by_cases hmx : x.dropJ.bexp = f.maxBExp <;>
      by_cases hz : x.dropJ.frac = 0 <;>
      simp [h0, hmx, hz, hm, XValue.cls, Bits.cls, decode_eq_decodeFields, decodeFields, Value.cls, apply_ite XClass.canonical]

theorem quiet_iff (x : F80) :
    (0x4000000000000000 ≤ frU (loOf x)) ↔ x.dropJ.frac / Value.quietBit fmt % 2 = 1 := by
  rw [UInt64.le_iff_toNat_le, frU_toNat, show Value.quietBit fmt = 2 ^ 62 from rfl]
  have := frac_lt63 x
  show 2 ^ 62 ≤ _ ↔ _
  constructor
  · intro h
    have : x.dropJ.frac / 2 ^ 62 = 1 := by
      have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 62 by decide)).2 (by lia : 1 * 2 ^ 62 ≤ x.dropJ.frac)
      have : x.dropJ.frac / 2 ^ 62 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
      lia
    rw [this]
  · intro h
    false_or_by_contra
    have : x.dropJ.frac / 2 ^ 62 = 0 := Nat.div_eq_of_lt (by lia)
    rw [this] at h; simp at h

theorem cls_eq (x : F80) : cls x = Ref.cls x := by
  unfold cls clsW Ref.cls
  rw [xcls_eq (by decide) x]
  simp only [beU_beq, jU_eq, frU_beq_zero, maxBExp_eq]
  have hq := quiet_iff x
  cases hj : x.jbit <;> by_cases h0 : x.dropJ.bexp = 0 <;>
    by_cases hm : x.dropJ.bexp = 32767 <;> by_cases hz : x.dropJ.frac = 0 <;>
    by_cases hqq : x.dropJ.frac / Value.quietBit fmt % 2 = 1 <;>
    simp_all

/-- The `fxam` class, on the words. -/
@[inline] def fxamClass (x : F80) : FxamClass := Ref.fxamOf (cls x)

theorem fxamClass_eq (x : F80) : fxamClass x = Ref.fxamClass x := by
  unfold fxamClass
  rw [cls_eq]
  unfold Ref.fxamClass Ref.cls
  rfl

/-- `fxam`, on the words. -/
@[inline] def fxam (x : F80) : FxamClass × Bool := (fxamClass x, sgnU (hiOf x))

theorem fxam_eq (x : F80) : fxam x = Ref.fxam x := by
  unfold fxam Ref.fxam
  rw [fxamClass_eq, sgnU_eq]; rfl

/-! ## The sign-bit operations -/

/-- `fchs`: the sign bit flipped by one exclusive or with a constant;
`C1` cleared. -/
@[inline] def fchs (x : F80) : F80 × Status := (x ^^^ (0x80000000000000000000 : F80), {})

/-- `fabs`: the sign bit cleared by one conjunction with a constant; `C1`
cleared. -/
@[inline] def fabs (x : F80) : F80 × Status := (x &&& (0x7FFFFFFFFFFFFFFFFFFF : F80), {})

theorem fchs_eq (x : F80) : fchs x = Ref.fchs x := by
  unfold fchs Ref.fchs XBits.neg
  congr 2

theorem fabs_eq (x : F80) : fabs x = Ref.fabs x := by
  unfold fabs Ref.fabs XBits.abs
  congr 2

end Fast
end X87
end X86Float

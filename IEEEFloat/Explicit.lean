/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Bijection

@[expose] public section

/-!
# Encodings with an explicit integer bit

The x87 double extended-precision format (Intel SDM Vol. 1 §4.2.2,
§8.2.2) stores the integer bit `J` of its significand explicitly, between
the biased exponent and the fraction.  Its *canonical* encodings are those
of the generic format `⟨15, 64⟩` with `J` inserted, where `J` is the bit
the format implies: 1 for a nonzero biased exponent (normals, infinities,
NaNs), 0 for biased exponent 0 (zeros, denormals).  The other encodings,
with the opposite `J`, are the *non-canonical* ones:

* biased exponent 0, `J = 1`: a *pseudo-denormal*, whose value is that of
  the normal with biased exponent 1 and the same fraction;
* biased exponent all ones, `J = 0`: a *pseudo-infinity* (fraction 0) or a
  *pseudo-NaN* (fraction nonzero);
* any other biased exponent, `J = 0`: an *unnormal*.

This module is generic in the format: `XBits f` has `f.width + 1` bits,
with `J` at bit `p - 1`.  `xdecode` reads an encoding as `J`-dropped bits
of `f` tagged canonical or not, and `xencode` inverts it on every input
(`xencode_xdecode`, `xdecode_xencode`): there is no validity side
condition, since the tag fixes `J`.  The x87 layer
(`X86Float.X87`) is the instance at `Format.x87`.
-/

namespace IEEEFloat

/-- Encodings of `f` with an explicit integer bit: `f.width + 1` bits. -/
abbrev XBits (f : Format) := BitVec (f.width + 1)

namespace XBits

variable {f : Format}

/-- The explicit integer bit `J` (bit `p - 1`). -/
def jbit (x : XBits f) : Bool := x.toNat / 2 ^ f.fracBits % 2 == 1

/-- The encoding with `J` removed: the bits above `J` move down one place. -/
def dropJ (x : XBits f) : Bits f :=
  BitVec.ofNat f.width
    (x.toNat / (2 * 2 ^ f.fracBits) * 2 ^ f.fracBits + x.toNat % 2 ^ f.fracBits)

/-- Insert `j` as the integer bit of `b`. -/
def insertJ (j : Bool) (b : Bits f) : XBits f :=
  BitVec.ofNat (f.width + 1)
    (b.toNat / 2 ^ f.fracBits * (2 * 2 ^ f.fracBits) + (if j then 1 else 0) * 2 ^ f.fracBits
      + b.toNat % 2 ^ f.fracBits)

/-- The integer bit a canonical encoding has: 1 unless the biased exponent is 0. -/
def impliedJ (b : Bits f) : Bool := b.bexp != 0

/-- The canonical explicit-bit encoding of `b`. -/
def ofCanon (b : Bits f) : XBits f := insertJ (impliedJ b) b

/-- The sign bit. -/
def sign (x : XBits f) : Bool := x.dropJ.sign

/-- The biased exponent field. -/
def bexp (x : XBits f) : Nat := x.dropJ.bexp

/-- The fraction field (the significand without `J`). -/
def frac (x : XBits f) : Nat := x.dropJ.frac

/-- The sign-bit mask. -/
def signMask (f : Format) : XBits f := BitVec.ofNat (f.width + 1) (2 ^ f.width)

/-- Change the sign bit only (x87 `fchs`). -/
def neg (x : XBits f) : XBits f := x ^^^ signMask f

/-- Clear the sign bit only (x87 `fabs`). -/
def abs (x : XBits f) : XBits f := x &&& ~~~(signMask f)

end XBits

/-- A decoded explicit-bit encoding: the encoding with `J` dropped, tagged
canonical (`J` is the implied bit) or non-canonical (it is not). -/
inductive XValue (f : Format) where
  | canonical (b : Bits f)
  | noncanonical (b : Bits f)
deriving DecidableEq, Repr, Inhabited

/-- The classes of explicit-bit encodings: the six IEEE classes of the
canonical ones, and the four non-canonical classes. -/
inductive XClass where
  | canonical (c : FpClass)
  | pseudoDenormal
  | unnormal
  | pseudoInfinity
  | pseudoNaN
deriving DecidableEq, Repr, Inhabited

namespace XClass

/-- The classes an arithmetic instruction rejects as unsupported. -/
def isUnsupported : XClass → Bool
  | unnormal | pseudoInfinity | pseudoNaN => true
  | _ => false

end XClass

/-- Decode an explicit-bit encoding. -/
def xdecode {f : Format} (x : XBits f) : XValue f :=
  if x.jbit = XBits.impliedJ x.dropJ then .canonical x.dropJ else .noncanonical x.dropJ

/-- Encode a decoded explicit-bit value. -/
def xencode {f : Format} : XValue f → XBits f
  | .canonical b => XBits.ofCanon b
  | .noncanonical b => XBits.insertJ (!XBits.impliedJ b) b

namespace XValue

variable {f : Format}

/-- The class of a decoded value. -/
def cls : XValue f → XClass
  | canonical b => .canonical b.cls
  | noncanonical b =>
    if b.bexp = 0 then .pseudoDenormal
    else if b.bexp = f.maxBExp then (if b.frac = 0 then .pseudoInfinity else .pseudoNaN)
    else .unnormal

/-- The operand an arithmetic instruction sees.  A canonical encoding is
itself.  A pseudo-denormal is the normal with biased exponent 1 and the same
sign and fraction, which has its value (SDM Vol. 1 §8.2.2), flagged `true`
because it is a denormal operand.  An unsupported encoding is `none`. -/
def operand : XValue f → Option (Bits f × Bool)
  | canonical b => some (b, false)
  | noncanonical b => if b.bexp = 0 then some (Bits.ofFields b.sign 1 b.frac, true) else none

end XValue

namespace XBits

variable {f : Format}

/-- The class of an explicit-bit encoding. -/
def cls (x : XBits f) : XClass := (xdecode x).cls

/-- Is the encoding canonical? -/
def isCanonical (x : XBits f) : Bool := x.jbit == impliedJ x.dropJ

/-- The operand an arithmetic instruction sees (`XValue.operand`). -/
def operand (x : XBits f) : Option (Bits f × Bool) := (xdecode x).operand

/-- The value of a canonical or pseudo-denormal encoding; `none` for
infinities, NaNs and unsupported encodings. -/
def toRat? (x : XBits f) : Option Rat :=
  match x.operand with
  | some (b, _) => b.toRat?
  | none => none

end XBits

/-! ## The bit layout -/

namespace Explicit

open Bijection

variable {f : Format}

/-- Every number splits at bit `F` into the part above, one bit, and the
part below. -/
theorem split (N F : Nat) : N = N / (2 * F) * (2 * F) + N / F % 2 * F + N % F := by
  have h1 := Nat.div_add_mod N F
  have h2 := Nat.div_add_mod (N / F) 2
  have h3 : N / (2 * F) = N / F / 2 := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm F 2]
  rw [h3]
  have : N = F * (2 * (N / F / 2) + N / F % 2) + N % F := by rw [h2]; exact h1.symm
  conv => lhs; rw [this]
  rw [Nat.mul_add, Nat.mul_comm F (2 * _), Nat.mul_assoc, Nat.mul_comm F (N / F % 2),
    Nat.mul_left_comm]

/-- `2^(width + 1)` in terms of the fields. -/
theorem two_pow_width_succ (f : Format) :
    2 ^ (f.width + 1) = 2 * (2 * 2 ^ f.e) * 2 ^ f.fracBits := by
  rw [Nat.pow_succ, two_pow_width, Nat.mul_comm _ 2]
  simp only [Nat.mul_assoc]

theorem toNat_insertJ (j : Bool) (b : Bits f) :
    (XBits.insertJ j b).toNat = b.toNat / 2 ^ f.fracBits * (2 * 2 ^ f.fracBits)
      + (if j then 1 else 0) * 2 ^ f.fracBits + b.toNat % 2 ^ f.fracBits := by
  unfold XBits.insertJ
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hb := b.isLt
  rw [two_pow_width] at hb
  rw [two_pow_width_succ]
  have hF := Nat.two_pow_pos f.fracBits
  have hq : b.toNat / 2 ^ f.fracBits < 2 * 2 ^ f.e := by
    rw [Nat.div_lt_iff_lt_mul hF]; rw [← Nat.mul_assoc] at hb; exact hb
  have hr : b.toNat % 2 ^ f.fracBits < 2 ^ f.fracBits := Nat.mod_lt _ hF
  have hj : (if j then 1 else 0) ≤ 1 := by cases j <;> decide
  generalize b.toNat / 2 ^ f.fracBits = q at hq
  generalize b.toNat % 2 ^ f.fracBits = r at hr
  generalize 2 ^ f.fracBits = F at hF hr
  generalize 2 * 2 ^ f.e = E at hq
  generalize (if j then 1 else 0) = J at hj
  -- q * 2F + J F + r < 2 E F, with q + 1 ≤ E
  have : (q + 1) * (2 * F) ≤ E * (2 * F) := Nat.mul_le_mul_right _ hq
  have h2 : J * F ≤ F := by
    have := Nat.mul_le_mul_right F hj; rwa [Nat.one_mul] at this
  calc q * (2 * F) + J * F + r < q * (2 * F) + 2 * F := by lia
    _ = (q + 1) * (2 * F) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ E * (2 * F) := this
    _ = 2 * E * F := by rw [Nat.mul_comm 2 E, Nat.mul_assoc]

theorem toNat_dropJ (x : XBits f) :
    (XBits.dropJ x).toNat = x.toNat / (2 * 2 ^ f.fracBits) * 2 ^ f.fracBits
      + x.toNat % 2 ^ f.fracBits := by
  unfold XBits.dropJ
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hx := x.isLt
  rw [two_pow_width_succ] at hx
  rw [two_pow_width]
  have hF := Nat.two_pow_pos f.fracBits
  have hq : x.toNat / (2 * 2 ^ f.fracBits) < 2 * 2 ^ f.e := by
    rw [Nat.div_lt_iff_lt_mul (by lia)]
    calc x.toNat < 2 * (2 * 2 ^ f.e) * 2 ^ f.fracBits := hx
      _ = 2 * 2 ^ f.e * (2 * 2 ^ f.fracBits) := by
        rw [Nat.mul_comm 2 (2 * 2 ^ f.e), Nat.mul_assoc]
  have hr : x.toNat % 2 ^ f.fracBits < 2 ^ f.fracBits := Nat.mod_lt _ hF
  generalize x.toNat / (2 * 2 ^ f.fracBits) = q at hq
  generalize x.toNat % 2 ^ f.fracBits = r at hr
  generalize 2 ^ f.fracBits = F at hF hr
  generalize 2 ^ f.e = E at hq
  have : (q + 1) * F ≤ 2 * E * F := Nat.mul_le_mul_right _ hq
  calc q * F + r < (q + 1) * F := by rw [Nat.add_mul, Nat.one_mul]; lia
    _ ≤ 2 * E * F := this
    _ = 2 * (E * F) := by rw [Nat.mul_assoc]

end Explicit

open Explicit

namespace XBits

variable {f : Format}

private theorem layout3 (H J L F : Nat) (hJ : J < 2) (hL : L < F) :
    (H * (2 * F) + J * F + L) % F = L ∧
    (H * (2 * F) + J * F + L) / F % 2 = J ∧
    (H * (2 * F) + J * F + L) / (2 * F) = H :=
  Bijection.div_mod_layout H J L 2 F hJ hL

private theorem ite_lt (j : Bool) : (if j then 1 else 0) < 2 := by cases j <;> decide

theorem jbit_insertJ (j : Bool) (b : Bits f) : (insertJ j b).jbit = j := by
  unfold jbit
  rw [toNat_insertJ, (layout3 _ _ _ _ (ite_lt j) (Nat.mod_lt _ (Nat.two_pow_pos _))).2.1]
  cases j <;> rfl

theorem dropJ_insertJ (j : Bool) (b : Bits f) : (insertJ j b).dropJ = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_dropJ, toNat_insertJ]
  have h := layout3 (b.toNat / 2 ^ f.fracBits) _ _ _ (ite_lt j)
    (Nat.mod_lt b.toNat (Nat.two_pow_pos f.fracBits))
  rw [h.1, h.2.2, Nat.mul_comm]
  exact Nat.div_add_mod b.toNat _

theorem insertJ_dropJ (x : XBits f) : insertJ x.jbit x.dropJ = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_insertJ, toNat_dropJ]
  have hF := Nat.two_pow_pos f.fracBits
  have hr : x.toNat % 2 ^ f.fracBits < 2 ^ f.fracBits := Nat.mod_lt _ hF
  have hd : (x.toNat / (2 * 2 ^ f.fracBits) * 2 ^ f.fracBits + x.toNat % 2 ^ f.fracBits)
      / 2 ^ f.fracBits = x.toNat / (2 * 2 ^ f.fracBits) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hF, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : (x.toNat / (2 * 2 ^ f.fracBits) * 2 ^ f.fracBits + x.toNat % 2 ^ f.fracBits)
      % 2 ^ f.fracBits = x.toNat % 2 ^ f.fracBits := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hd, hm]
  have hj : (if x.jbit then 1 else 0) = x.toNat / 2 ^ f.fracBits % 2 := by
    unfold jbit
    have := Nat.mod_lt (x.toNat / 2 ^ f.fracBits) (show 0 < 2 by decide)
    generalize x.toNat / 2 ^ f.fracBits % 2 = k at this ⊢
    rcases (show k = 0 ∨ k = 1 by lia) with rfl | rfl <;> rfl
  rw [hj]
  exact (split x.toNat (2 ^ f.fracBits)).symm

/-- Two explicit-bit encodings with the same integer bit and the same
`J`-dropped bits are equal. -/
theorem ext_jbit_dropJ {x y : XBits f} (hj : x.jbit = y.jbit) (hd : x.dropJ = y.dropJ) :
    x = y := by
  rw [← insertJ_dropJ x, ← insertJ_dropJ y, hj, hd]

theorem ofCanon_dropJ (b : Bits f) : (ofCanon b).dropJ = b := dropJ_insertJ _ b

theorem jbit_ofCanon (b : Bits f) : (ofCanon b).jbit = impliedJ b := jbit_insertJ _ b

/-- `ofCanon` is injective. -/
theorem ofCanon_injective {a b : Bits f} (h : ofCanon a = ofCanon b) : a = b := by
  rw [← ofCanon_dropJ a, ← ofCanon_dropJ b, h]

end XBits

/-! ## The round trips -/

/-- Decoding then encoding is the identity on every explicit-bit encoding,
canonical or not. -/
theorem xencode_xdecode {f : Format} (x : XBits f) : xencode (xdecode x) = x := by
  unfold xdecode
  by_cases h : x.jbit = XBits.impliedJ x.dropJ
  · rw [ite_eq_left h]; show XBits.insertJ _ _ = x; rw [← h]; exact XBits.insertJ_dropJ x
  · rw [ite_eq_right h]; show XBits.insertJ _ _ = x
    have : (!XBits.impliedJ x.dropJ) = x.jbit := by
      cases hj : x.jbit <;> cases hi : XBits.impliedJ x.dropJ <;> simp_all
    rw [this]; exact XBits.insertJ_dropJ x

/-- Encoding then decoding is the identity on every decoded value. -/
theorem xdecode_xencode {f : Format} (v : XValue f) : xdecode (xencode v) = v := by
  cases v with
  | canonical b =>
    unfold xdecode xencode
    rw [XBits.ofCanon_dropJ, XBits.jbit_ofCanon, ite_eq_left rfl]
  | noncanonical b =>
    unfold xdecode xencode
    rw [XBits.dropJ_insertJ, XBits.jbit_insertJ]
    rw [ite_eq_right (by cases XBits.impliedJ b <;> decide)]

theorem xdecode_injective {f : Format} {x y : XBits f} (h : xdecode x = xdecode y) : x = y := by
  rw [← xencode_xdecode x, ← xencode_xdecode y, h]

theorem xencode_injective {f : Format} {v w : XValue f} (h : xencode v = xencode w) : v = w := by
  rw [← xdecode_xencode v, ← xdecode_xencode w, h]

/-- The canonical encodings are exactly the images of `ofCanon`. -/
theorem xdecode_ofCanon {f : Format} (b : Bits f) : xdecode (XBits.ofCanon b) = .canonical b :=
  xdecode_xencode (.canonical b)

theorem isCanonical_iff {f : Format} (x : XBits f) :
    x.isCanonical = true ↔ ∃ b, x = XBits.ofCanon b := by
  constructor
  · intro h
    refine ⟨x.dropJ, ?_⟩
    unfold XBits.isCanonical at h
    have h' : x.jbit = XBits.impliedJ x.dropJ := by simpa using h
    rw [XBits.ofCanon, ← h']; exact (XBits.insertJ_dropJ x).symm
  · rintro ⟨b, rfl⟩
    unfold XBits.isCanonical
    rw [XBits.jbit_ofCanon, XBits.ofCanon_dropJ]; simp

theorem isCanonical_ofCanon {f : Format} (b : Bits f) : (XBits.ofCanon b).isCanonical = true :=
  (isCanonical_iff _).2 ⟨b, rfl⟩

/-- Canonical explicit-bit encodings correspond to the encodings of `f`. -/
theorem xdecode_canonical_iff {f : Format} (x : XBits f) (b : Bits f) :
    xdecode x = .canonical b ↔ x = XBits.ofCanon b := by
  constructor
  · intro h; rw [← xencode_xdecode x, h]; rfl
  · rintro rfl; exact xdecode_ofCanon b

end IEEEFloat

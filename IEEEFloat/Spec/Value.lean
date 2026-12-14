/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Format
meta import Lean.AddDecl
meta import Lean.Meta.Basic
meta import Lean.Meta.RecExt

@[expose] public section

/-!
# Encodings and decoded values

An encoding of format `f` is a `BitVec f.width`, laid out as IEEE 754-2019
§3.4: the sign bit (most significant), then `e` bits of biased exponent,
then `p - 1` bits of trailing significand ("fraction").

`Value f` is the decoded view.  It keeps every bit: finite values keep the
biased exponent and fraction, NaNs keep their sign and fraction (whose top
bit is the quiet bit, the rest is the payload).  `decode` and `encode` form a
bijection between encodings and valid values (`IEEEFloat.Spec.Bijection`).
-/

namespace IEEEFloat

/-- Bit patterns of format `f`. -/
abbrev Bits (f : Format) := BitVec f.width

namespace Bits

variable {f : Format}

/-- The sign bit. -/
def sign (b : Bits f) : Bool := b.toNat / 2 ^ (f.e + f.fracBits) % 2 == 1

/-- The biased exponent field. -/
def bexp (b : Bits f) : Nat := b.toNat / 2 ^ f.fracBits % 2 ^ f.e

/-- The trailing significand field. -/
def frac (b : Bits f) : Nat := b.toNat % 2 ^ f.fracBits

/-- Assemble an encoding from its fields.  Fields are not reduced; callers
pass in-range values (`be < 2^e`, `m < 2^(p-1)`). -/
def ofFields (s : Bool) (be m : Nat) : Bits f :=
  BitVec.ofNat f.width ((if s then 2 ^ (f.e + f.fracBits) else 0) + be * 2 ^ f.fracBits + m)

end Bits

/-- A decoded value.  `finite s be m` has biased exponent `be < 2^e - 1`
(zero and subnormals have `be = 0`) and fraction `m < 2^(p-1)`; `inf s` is
a signed infinity; `nan s m` is a NaN with fraction `0 < m < 2^(p-1)`. -/
inductive Value (f : Format) where
  | finite (s : Bool) (be : Nat) (m : Nat)
  | inf (s : Bool)
  | nan (s : Bool) (m : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The six classes of IEEE 754 (with the sign kept separately). -/
inductive FpClass where
  | zero | subnormal | normal | infinite | qnan | snan
deriving DecidableEq, Repr, Inhabited

namespace Value

variable {f : Format}

/-- Field ranges of a value. -/
def Valid : Value f → Prop
  | finite _ be m => be < f.maxBExp ∧ m < 2 ^ f.fracBits
  | inf _ => True
  | nan _ m => 0 < m ∧ m < 2 ^ f.fracBits

instance : (v : Value f) → Decidable v.Valid
  | finite _ _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | inf _ => inferInstanceAs (Decidable True)
  | nan _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The sign bit of a value (also for NaNs and zeros). -/
def sign : Value f → Bool
  | finite s _ _ => s
  | inf s => s
  | nan s _ => s

/-- The fraction bit that distinguishes quiet from signalling NaNs. -/
def quietBit (f : Format) : Nat := 2 ^ (f.fracBits - 1)

def cls : Value f → FpClass
  | finite _ be m => if be = 0 then (if m = 0 then .zero else .subnormal) else .normal
  | inf _ => .infinite
  | nan _ m => if m / quietBit f % 2 = 1 then .qnan else .snan

def isNaN (v : Value f) : Bool := match v with | nan _ _ => true | _ => false
def isSNaN (v : Value f) : Bool := v.cls == .snan
def isQNaN (v : Value f) : Bool := v.cls == .qnan
def isInf (v : Value f) : Bool := match v with | inf _ => true | _ => false
def isFinite (v : Value f) : Bool := match v with | finite _ _ _ => true | _ => false
def isZero (v : Value f) : Bool := v.cls == .zero
def isSubnormal (v : Value f) : Bool := v.cls == .subnormal

/-- The integer significand of a finite value: the fraction, with the
hidden bit added for normal values. -/
def sig : Value f → Nat
  | finite _ be m => if be = 0 then m else 2 ^ f.fracBits + m
  | _ => 0

/-- The exponent of the least significant significand bit:
a finite value is `± sig * 2^qexp`. -/
def qexp : Value f → Int
  | finite _ be _ => ((max be 1 : Nat) : Int) - f.bias - f.fracBits
  | _ => 0

/-- `(-1)^s` as a rational. -/
def signRat (s : Bool) : Rat := if s then -1 else 1

/-- The rational value of a finite value; `none` for infinities and NaNs.
Both zeros map to `0`. -/
def toRat? (v : Value f) : Option Rat :=
  match v with
  | finite s _ _ => some (signRat s * v.sig * (2 : Rat) ^ v.qexp)
  | _ => none

/-- Positive and negative zero. -/
def zero (s : Bool) : Value f := finite s 0 0

/-- The largest finite value of the given sign. -/
def maxFinite (f : Format) (s : Bool) : Value f := finite s (f.maxBExp - 1) (2 ^ f.fracBits - 1)


end Value

namespace Core

open Float.Model.UnpackedFloat (Sign)

/-- The core sign of a sign bit. -/
def sgn (s : Bool) : Sign := if s then .negative else .positive

/-- The sign bit of a core sign. -/
def sgnBit : Sign → Bool
  | .negative => true
  | .positive => false

end Core

open Float.Model in
/-- An unpacked core value of `f.toCore`, read as the fields of a `Value f`.
`unpack` gives the canonical form: a finite value with significand below
`2^(p-1)` is subnormal (biased exponent 0), any other has the hidden bit set
and biased exponent `e + bias + (p - 1)`.  Core's payload-free NaN reads as
the quiet NaN of sign 0 and payload 0 (`decode` never asks: it reads NaNs
from the raw bits). -/
def Value.ofUnpacked (f : Format) : UnpackedFloat → Value f
  | .infinity s => .inf (Core.sgnBit s)
  | .zero s => .finite (Core.sgnBit s) 0 0
  | .notANumber => .nan false (Value.quietBit f)
  | .finite s m e _ =>
    if m < 2 ^ f.fracBits then .finite (Core.sgnBit s) 0 m
    else .finite (Core.sgnBit s) (e + f.bias + f.fracBits).toNat (m - 2 ^ f.fracBits)

/-- Decode an encoding (milestone 19: on Lean core's model).  A NaN keeps
its sign and its trailing significand field (quiet bit and payload), read
from the raw bits, since core's `UnpackedFloat` has a single payload-free NaN.
Every other encoding of a well-formed format is core's
`Float.Model.UnpackedFloat.unpack f.toCore`, read as fields
(`Value.ofUnpacked`).  A format that is not well-formed has no core
counterpart and is read field by field.  On every encoding the result is
the field reading `decode_def`: the biased exponent selects infinities and
NaNs (all ones) and finite values, and the fields are kept. -/
def decode {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp ∧ b.frac ≠ 0 then .nan b.sign b.frac
  else if h : f.WF then
    haveI : f.IsWF := ⟨h⟩
    Value.ofUnpacked f (Float.Model.UnpackedFloat.unpack f.toCore b)
  else if b.bexp = f.maxBExp then .inf b.sign
  else .finite b.sign b.bexp b.frac

/-- Encode a value. -/
def encode {f : Format} : Value f → Bits f
  | .finite s be m => Bits.ofFields s be m
  | .inf s => Bits.ofFields s f.maxBExp 0
  | .nan s m => Bits.ofFields s f.maxBExp m


namespace Core

open Float.Model UnpackedFloat

variable {f : Format}

/-- The projection of a decoded value to Lean core's canonical model: every
NaN is core's payload-free `notANumber`, a zero keeps its sign, and a nonzero
finite value is `±sig · 2^qexp`.  `ofValue (decode b)` is core's `unpack` of
`b` (`Core.unpack_eq`). -/
def ofValue : Value f → UnpackedFloat
  | .nan _ _ => .notANumber
  | .inf s => .infinity (sgn s)
  | .finite s be m =>
    if h : (Value.finite s be m : Value f).sig = 0 then .zero (sgn s)
    else .finite (sgn s) (Value.finite s be m : Value f).sig (Value.finite s be m : Value f).qexp
      (Nat.pos_of_ne_zero h)

/-! ### `decode` is the field reading -/

private theorem frac_lt' (b : Bits f) : b.frac < 2 ^ f.fracBits := Nat.mod_lt _ (Nat.two_pow_pos _)

variable [hf : f.IsWF]

theorem numBits_toCore : f.toCore.numBits = f.width := rfl
theorem toCore_fracBits : f.toCore.mantissaBitsWithoutImplicit = f.fracBits := rfl
theorem toCore_e : f.toCore.exponentBits = f.e := rfl

theorem toNat_unpackExponent (b : Bits f) :
    (unpackExponent (spec := f.toCore) b).toNat = b.bexp := by
  show (b.toNat >>> f.fracBits) % 2 ^ f.e = _
  rw [Nat.shiftRight_eq_div_pow]; rfl

theorem toNat_unpackMantissa (b : Bits f) :
    (unpackMantissa (spec := f.toCore) b).toNat = b.frac := by
  show (b.toNat >>> 0) % 2 ^ f.fracBits = _
  rw [Nat.shiftRight_zero]; rfl

theorem ofBitVec_unpackSign (b : Bits f) :
    Sign.ofBitVec (unpackSign (spec := f.toCore) b) = sgn b.sign := by
  have h : (unpackSign (spec := f.toCore) b).toNat = b.toNat / 2 ^ (f.e + f.fracBits) % 2 := by
    show (b.toNat >>> (f.fracBits + f.e)) % 2 ^ 1 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]
  unfold Sign.ofBitVec sgn Bits.sign
  have h2 := Nat.mod_lt (b.toNat / 2 ^ (f.e + f.fracBits)) (show 0 < 2 by decide)
  have e0 : (unpackSign (spec := f.toCore) b = 0#1) ↔ b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0 := by
    rw [← BitVec.toNat_inj, h]; simp
  by_cases hz : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 0
  · rw [ite_eq_left (e0.2 hz), hz]; rfl
  · rw [ite_eq_right (fun h' => hz (e0.1 h'))]
    have : b.toNat / 2 ^ (f.e + f.fracBits) % 2 = 1 := by lia
    rw [this]; rfl

theorem sgnBit_sgn (s : Bool) : sgnBit (sgn s) = s := by cases s <;> rfl

/-- Core's `unpack` of an encoding that is not a NaN, read as fields, is the
field reading. -/
theorem ofUnpacked_unpack (b : Bits f) (hn : ¬ (b.bexp = f.maxBExp ∧ b.frac ≠ 0)) :
    Value.ofUnpacked f (unpack f.toCore b) =
      if b.bexp = f.maxBExp then .inf b.sign else .finite b.sign b.bexp b.frac := by
  have hE := toNat_unpackExponent b
  have hM := toNat_unpackMantissa b
  have hS := ofBitVec_unpackSign b
  have hfl := frac_lt' b
  have eE : (unpackExponent (spec := f.toCore) b = -1#_) ↔ b.bexp = f.maxBExp := by
    rw [← BitVec.toNat_inj, hE, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]; rfl
  have eZ : (unpackExponent (spec := f.toCore) b = 0#_) ↔ b.bexp = 0 := by
    rw [← BitVec.toNat_inj, hE]; simp
  have eM : (unpackMantissa (spec := f.toCore) b = 0#_) ↔ b.frac = 0 := by
    rw [← BitVec.toNat_inj, hM]; simp
  unfold UnpackedFloat.unpack
  simp only [hS]
  by_cases h1 : b.bexp = f.maxBExp
  · have h2 : b.frac = 0 := Classical.byContradiction fun h => hn ⟨h1, h⟩
    rw [ite_eq_left (eE.2 h1), ite_eq_left h1, ite_eq_left (eM.2 h2)]
    simp only [Value.ofUnpacked, sgnBit_sgn]
  · rw [ite_eq_right (fun h => h1 (eE.1 h)), ite_eq_right h1]
    by_cases h3 : b.bexp = 0
    · rw [ite_eq_left (eZ.2 h3)]
      by_cases h4 : b.frac = 0
      · rw [dite_eq_left (eM.2 h4)]
        simp only [Value.ofUnpacked, sgnBit_sgn, h3, h4]
      · rw [dite_eq_right (fun h => h4 (eM.1 h))]
        simp only [Value.ofUnpacked, sgnBit_sgn, hM, h3, hfl, ite_true]
    · rw [ite_eq_right (fun h => h3 (eZ.1 h))]
      have hA : (1#1 ++ unpackMantissa (spec := f.toCore) b).toNat = 2 ^ f.fracBits + b.frac := by
        rw [BitVec.toNat_append_eq_mul_add, hM]; simp [toCore_fracBits]
      simp only [Value.ofUnpacked, sgnBit_sgn, hA]
      rw [ite_eq_right (by lia)]
      congr 1
      · simp only [Format.exponentBias, toCore_e, toCore_fracBits]
        erw [hE]; unfold Format.bias; lia
      · lia

end Core

/-- `decode` is the field reading of an encoding: the biased exponent
selects infinities and NaNs (all ones) and finite values, and the fields are
kept.  This is `decode`'s definition before milestone 19 (`decode` itself
goes through Lean core's `unpack`), and the form proofs unfold. -/
theorem decode_def {f : Format} (b : Bits f) : decode b =
    if b.bexp = f.maxBExp then
      (if b.frac = 0 then .inf b.sign else .nan b.sign b.frac)
    else .finite b.sign b.bexp b.frac := by
  delta decode
  by_cases hn : b.bexp = f.maxBExp ∧ b.frac ≠ 0
  · rw [ite_eq_left hn, ite_eq_left hn.1, ite_eq_right hn.2]
  · rw [ite_eq_right hn]
    have hn' : b.bexp = f.maxBExp → b.frac = 0 := fun h1 => Classical.byContradiction fun h => hn ⟨h1, h⟩
    split
    · rename_i h
      haveI : f.IsWF := ⟨h⟩
      rw [Core.ofUnpacked_unpack b hn]
      by_cases h1 : b.bexp = f.maxBExp
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (hn' h1)]
      · rw [ite_eq_right h1, ite_eq_right h1]
    · by_cases h1 : b.bexp = f.maxBExp
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (hn' h1)]
      · rw [ite_eq_right h1, ite_eq_right h1]

/-! The equation lemmas of `decode`.  `decode.eq_1` and `decode.eq_def` are
the field reading `decode_def`, as before milestone 19, so that `unfold decode`,
`rw [decode]` and `simp [decode]` give the field reading.  Lean generates
equation lemmas on demand and uses the ones already in the environment, so
adding them here, before anything asks for them, keeps the old statements.
They are proved by `decode_def`.  Tagging `decode` as recursive makes `simp`
rewrite with `decode.eq_1` instead of unfolding the definition.  The kernel and
compiled code are unaffected. -/
open Lean Meta in
run_meta do
  let info ← getConstInfo ``decode_def
  for s in ["eq_1", "eq_def"] do
    addDecl <| .thmDecl { name := Name.str ``decode s, levelParams := info.levelParams,
                          type := info.type, value := mkConst ``decode_def }
  markAsRecursive ``decode

/-- The field reading of an encoding (`decode_def`), which compiled code runs
in place of `decode` (`decode_eq_decodeFields`): the same value, without the
round trip through core's unpacked mantissa and exponent. -/
def decodeFields {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp then
    (if b.frac = 0 then .inf b.sign else .nan b.sign b.frac)
  else .finite b.sign b.bexp b.frac

@[csimp] theorem decode_eq_decodeFields : @decode = @decodeFields := by
  funext f b; exact decode_def b

/-! ## Predicates on encodings

After `decode_eq_decodeFields`, so that their compiled code runs the field
reading. -/

namespace Bits

variable {f : Format}

def cls (b : Bits f) : FpClass := (decode b).cls
def isNaN (b : Bits f) : Bool := (decode b).isNaN
def isSNaN (b : Bits f) : Bool := (decode b).isSNaN
def isQNaN (b : Bits f) : Bool := (decode b).isQNaN
def isInf (b : Bits f) : Bool := (decode b).isInf
def isZero (b : Bits f) : Bool := (decode b).isZero
def isSubnormal (b : Bits f) : Bool := (decode b).isSubnormal
def isFinite (b : Bits f) : Bool := (decode b).isFinite
def toRat? (b : Bits f) : Option Rat := (decode b).toRat?

/-- The quiet-bit mask. -/
def quietMask (f : Format) : Bits f := BitVec.ofNat f.width (Value.quietBit f)

/-- The sign-bit mask. -/
def signMask (f : Format) : Bits f := BitVec.ofNat f.width (2 ^ (f.e + f.fracBits))

/-- Set the quiet bit (used when an SNaN is propagated). -/
def quiet (b : Bits f) : Bits f := b ||| quietMask f

end Bits

namespace Core

variable {f : Format}

/-- Core's canonical NaN for every NaN encoding, every other encoding unchanged. -/
def canon (b : Bits f) : Bits f :=
  if b.isNaN then encode (Value.nan false (Value.quietBit f)) else b

end Core

end IEEEFloat

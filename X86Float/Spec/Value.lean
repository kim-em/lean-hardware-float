/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Format

@[expose] public section

/-!
# Encodings and decoded values

An encoding of format `f` is a `BitVec f.width`, laid out as IEEE 754-2019
§3.4: the sign bit (most significant), then `e` bits of biased exponent,
then `p - 1` bits of trailing significand ("fraction").

`Value f` is the decoded view.  It keeps every bit: finite values keep the
biased exponent and fraction, NaNs keep their sign and fraction (whose top
bit is the quiet bit, the rest is the payload).  `decode` and `encode` form a
bijection between encodings and valid values (`X86Float.Spec.Bijection`).
-/

namespace X86Float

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

/-- QNaN floating-point indefinite: sign 1, quiet bit set, payload 0. -/
def defaultNaN (f : Format) : Value f := nan true (quietBit f)

end Value

/-- Decode an encoding. -/
def decode {f : Format} (b : Bits f) : Value f :=
  if b.bexp = f.maxBExp then
    (if b.frac = 0 then .inf b.sign else .nan b.sign b.frac)
  else .finite b.sign b.bexp b.frac

/-- Encode a value. -/
def encode {f : Format} : Value f → Bits f
  | .finite s be m => Bits.ofFields s be m
  | .inf s => Bits.ofFields s f.maxBExp 0
  | .nan s m => Bits.ofFields s f.maxBExp m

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

def defaultNaN (f : Format) : Bits f := encode (Value.defaultNaN f)

end Bits

end X86Float

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import IEEEFloat.Literal.Spec

@[expose] public section

/-!
# Values of literals

The exact rational denoted by a decimal or hexadecimal significand and
exponent, and the reading of a signed literal: C applies a leading minus
sign separately, so `-x` reads as the negation (sign-bit flip, `Spec.neg`)
of the correctly rounded (nearest-even) value of `x`.  This is what makes
`-0e0` read as `-0`.
-/

namespace IEEEFloat
namespace Literal

/-- `m · 10^e`. -/
def decimalValue (m : Nat) (e : Int) : Rat := (m : Rat) * (10 : Rat) ^ e

/-- `m · 2^e`. -/
def hexValue (m : Nat) (e : Int) : Rat := (m : Rat) * (2 : Rat) ^ e

/-- Read a literal with sign `neg` and nonnegative exact magnitude `q`:
round `q` to nearest-even, then apply the sign with `Spec.neg`. -/
def readSigned (f : Format) (neg : Bool) (q : Rat) : Bits f :=
  let r := (roundBits f .nearestEven q).1
  if neg then Spec.neg f r else r

/-- An unsigned reading is `ofDecimal` in round-to-nearest-even. -/
theorem readSigned_false_decimal (f : Format) (m : Nat) (e : Int) :
    readSigned f false (decimalValue m e) = (ofDecimal f .nearestEven m e).1 := rfl

/-- An unsigned reading of `m · 2^e` is `ofHex` in round-to-nearest-even. -/
theorem readSigned_false_hex (f : Format) (m : Nat) (e : Int) :
    readSigned f false (hexValue m e) = (ofHex f .nearestEven m e).1 := rfl

end Literal
end IEEEFloat

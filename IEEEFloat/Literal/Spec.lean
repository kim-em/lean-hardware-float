/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Round

@[expose] public section

/-!
# Literal conversion: specification

A decimal constant with significand digits `m` and (adjusted) exponent `e`
denotes the exact rational `m · 10^e`; a hexadecimal constant denotes
`m · 2^e`.  Conversion is a single correct rounding of that exact value
(IEEE 754-2019 §5.12.2), with the flags rounding raises.  Zero gives `+0`
(a C constant has no sign; unary minus is applied separately).
-/

namespace IEEEFloat

/-- Correctly rounded conversion of the decimal value `m · 10^e`. -/
def ofDecimal (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  roundBits f rm ((m : Rat) * (10 : Rat) ^ e)

/-- Correctly rounded conversion of the binary value `m · 2^e`. -/
def ofHex (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  roundBits f rm ((m : Rat) * (2 : Rat) ^ e)

end IEEEFloat

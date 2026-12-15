/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic

@[expose] public section

/-!
# C sign-bit and minimum/maximum operations, for any target

The C operations of Annex F that are defined on the encodings rather than
through an IEEE arithmetic operation: `copysign` (F.10.8.1), and `fmin`/
`fmax` (F.10.9.2–3), which C defines differently from the IEEE 754-2008
`minNum`/`maxNum` instructions some targets provide (a single NaN argument
loses).  They are target-independent: the core C contract
(`IEEEFloat/C/Permitted.lean`) uses them as the expected results.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-- `copysign(x, y)`: `x` with the sign bit of `y`.  A pure bit operation
(no quieting, no flags), as Annex F requires (F.10.8.1; IEEE 754-2019
§5.5.1 `copySign`), NaNs included. -/
def copysign (x y : Bits f) : Bits f :=
  (x &&& ~~~(Bits.signMask f)) ||| (y &&& Bits.signMask f)

/-- `fmin(a, b)` (Annex F.10.9.3), with this library's choices where C
leaves one:
* if exactly one argument is a NaN (quiet or signalling), the result is the
  other argument, unchanged (a NaN argument "loses");
* if both are NaNs, the result is the *first* argument quieted (quiet bit
  set, sign and payload kept); C permits any quiet NaN;
* if both are zeros, the result is `−0` if either is `−0` (the bitwise OR),
  so `fmin(−0, +0) = fmin(+0, −0) = −0`; C permits either zero;
* otherwise the numerically smaller argument.

Signalling NaNs are treated as quiet NaNs. -/
def fmin (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a ||| b
  else if Spec.cmp f a b == .gt then b else a

/-- `fmax(a, b)`: as `fmin`, but for two zeros the result is `+0` if either
is `+0` (the bitwise AND), and otherwise the numerically larger. -/
def fmax (a b : Bits f) : Bits f :=
  if a.isNaN && b.isNaN then Bits.quiet a
  else if a.isNaN then b
  else if b.isNaN then a
  else if a.isZero && b.isZero then a &&& b
  else if Spec.cmp f a b == .lt then b else a

/-! ## `unsigned __int128` to `float`: the range in C11 6.3.1.4p2

C11 6.3.1.4p2 makes an integer-to-floating conversion undefined when "the
value being converted is outside the range of values that can be
represented".  The C views treat every `__int128` and `unsigned __int128`
value as in range, so the conversion is always defined.  C11 5.2.4.2.2p5
extends a type's range to all positive (negative) reals when positive
(negative) infinity is representable, and F.1 says that with IEC 60559
formats "all real numbers lie within the range of representable values".
There is no `ofUInt128Defined`.

Two stricter readings are given as predicates for consumers that adopt one:
the range as `[-FLT_MAX, FLT_MAX]` (`toFloatInRange`) and as the values that
round to a finite `float` (`toFloatRoundsFinite`).  For binary32 and
`unsigned __int128` they differ on `(FLT_MAX, 2^128 - 2^103)`, whose
integers round to `FLT_MAX`.  The other 128-bit conversions (signed to
`float`, either to `double`) are finite for every operand. -/

namespace Int128

/-- `FLT_MAX = (2 - 2^-23) · 2^127 = 2^128 - 2^104`, as an integer. -/
def fltMax : Nat := 2 ^ 128 - 2 ^ 104

/-- The bound below which `(float) n` is finite under round to nearest even:
`2^128 - 2^103`, the midpoint between `FLT_MAX` and `2^128`. -/
def floatFiniteBound : Nat := 2 ^ 128 - 2 ^ 103

/-- The range read as `[-FLT_MAX, FLT_MAX]`: `(float) n` of an `unsigned
__int128` is defined exactly for `n ≤ FLT_MAX`.  `FLT_MAX + 1` is then
undefined, although it rounds to `FLT_MAX`. -/
def toFloatInRange (n : BitVec 128) : Bool := n.toNat ≤ fltMax

/-- The range read as the values that round to a finite `float`: defined
exactly for `n < 2^128 - 2^103`. -/
def toFloatRoundsFinite (n : BitVec 128) : Bool := n.toNat < floatFiniteBound

end Int128

end C
end IEEEFloat

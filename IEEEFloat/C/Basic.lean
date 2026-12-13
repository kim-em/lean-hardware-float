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

end C
end IEEEFloat

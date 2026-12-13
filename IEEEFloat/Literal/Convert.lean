/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Spec
public import IEEEFloat.Literal.RoundNat
public import IEEEFloat.Literal.Parse

@[expose] public section

/-!
# Literal conversion: implementation

`ofDecimalImpl` and `ofHexImpl` compute `ofDecimal` / `ofHex` in exact
natural-number arithmetic with bounded resources.  `ofDecimalImpl` is the
exact big-integer fallback; the Clinger fast path in front of it (for
binary64 and binary32) is in `IEEEFloat/Literal/Clinger.lean`, and the
bounded digit scanning that feeds both is in
`IEEEFloat/Literal/Bounded.lean`.

* **small inputs**: a significand below `2^64` with a written exponent of
  at most 27 in magnitude goes straight to the exact quotient rounder
  (`10^e = 5^e · 2^e`, so the divisor is `5^|e| < 2^64`), skipping the
  magnitude estimates below (this is not a separate algorithm: it is the
  same exact quotient);
* **short cuts**: a value whose magnitude estimate (from `⌊log₂ m⌋` and the
  written exponent, using `8^e ≤ 10^e` and `10^t ≥ 8^t`) is at least
  `2^(emax+1)` rounds as an overflow, and one below `2^(emin-p)` (half the
  smallest subnormal) rounds to zero or the smallest subnormal by
  direction, with underflow and precision.  Neither builds `10^e`.  When
  the cheap estimate is inconclusive the remaining exponent is bounded by
  the size of `m`, so `10^|e|` can be built; a second, tight tininess test
  then uses it, and a value whose lower bound `2^Elow` is at least
  `2^(emax+1)` overflows;
* **sticky folding**: once the value is known to be at least `2^Elow`, every
  rounding decision (midpoints and representable values in any mode, and
  the tininess test) lies on the grid `2^(E-p)·ℤ`, `E ≥ Elow` the binade.
  Every point of that grid is a multiple of `10^s` for any `s ≤ min 0
  (Elow - p)`, so the digits of `m` below position `s` can be replaced by
  one nonzero sticky digit without changing the result
  (`IEEEFloat.round_eq_of_cell`).  The bound: after the short cuts the value
  lies in `(2^(emin-p-1), 2^(emax+1))` and `Elow ≥ E - 2` for its binade
  `E`, so the folded significand has about `0.301·E - s ≤ p + 2 - 0.699·E`
  digits, largest at the bottom of the range: at most about 806 significant
  digits for binary64 (805 observed in an exhaustive exponent scan) and 131
  for binary32.

All three are covered by the proof `ofDecimalImpl_eq` (in
`IEEEFloat/Literal/ConvertCorrect.lean`).
-/

namespace IEEEFloat
namespace LitConv

/-- `p - emin` as a natural number: `2^(emin - p) = 2^(-tinyShift f)`. -/
def tinyShift (f : Format) : Nat := ((f.p : Int) - f.emin).toNat

/-- Encoding and flags of an overflow of a positive value. -/
def overflowBits (f : Format) (rm : RoundingMode) : Bits f × Flags :=
  (encode (overflowValue f rm false), { overflow := true, precision := true })

/-- The significand a positive value below half the smallest subnormal
rounds to: the smallest subnormal when rounding up (or to odd), else zero. -/
def tinyMant (rm : RoundingMode) : Nat :=
  match rm with
  | .up | .odd => 1
  | _ => 0

/-- Encoding and flags of a positive value below half the smallest subnormal. -/
def tinyBits (f : Format) (rm : RoundingMode) : Bits f × Flags :=
  (encode (Value.finite (f := f) false 0 (tinyMant rm)), { underflow := true, precision := true })

/-- The exact quotient: `m · 10^e` as `m·5^e · 2^e` or `m / 5^t · 2^(-t)`. -/
def exactDec (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  if 0 ≤ e then roundQBits f rm false (m * 5 ^ e.toNat) 1 e
  else roundQBits f rm false m (5 ^ (-e).toNat) e

/-- Correctly rounded `m · 10^e` with bounded resources (see the module
documentation). -/
def ofDecimalImpl (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  -- degenerate formats (not `Format.WF`): no short cuts, round the exact rational
  if ¬ f.WF then roundBits f rm ((m : Rat) * (10 : Rat) ^ e) else
  if m = 0 then (encode (Value.zero (f := f) false), {}) else
  -- small significand and exponent: the exact quotient directly
  if m < 2 ^ 64 ∧ e.natAbs ≤ 27 then exactDec f rm m e else
  let lm := Nat.log2 m
  if 0 ≤ e then
    -- `m · 10^e ≥ 2^lm · 8^e`
    if f.emax + 1 ≤ (lm : Int) + 3 * e then overflowBits f rm
    else exactDec f rm m e
  else
    let t := (-e).toNat
    -- `m / 10^t < 2^(lm+1) / 10^t`, below `2^(emin-p)` iff `2^sh ≤ 10^t`
    let sh := lm + 1 + tinyShift f
    if sh ≤ 3 * t then tinyBits f rm else
    -- here `t < sh / 3`: `10^t` is no larger than `m` times a constant
    let P := 10 ^ t
    if 2 ^ sh ≤ P then tinyBits f rm else
    -- `m / 10^t > 2^Elow`; fold digits below `10^s` into a sticky digit
    let Elow : Int := (lm : Int) - ((Nat.log2 P : Int) + 1)
    if f.emax + 1 ≤ Elow then overflowBits f rm else
    let s : Int := min 0 (Elow - f.p)
    let r : Int := s + t
    if r ≤ 0 then exactDec f rm m e else
    let R := 10 ^ r.toNat
    let hi := m / R
    if m % R = 0 then exactDec f rm hi s else exactDec f rm (10 * hi + 1) (s - 1)

/-- Correctly rounded `m · 2^e`, short-cutting written exponents far outside
the format's range. -/
def ofHexImpl (f : Format) (rm : RoundingMode) (m : Nat) (e : Int) : Bits f × Flags :=
  if ¬ f.WF then roundBits f rm ((m : Rat) * (2 : Rat) ^ e) else
  if m = 0 then (encode (Value.zero (f := f) false), {}) else
  let lm := Nat.log2 m
  -- `2^(lm+e) ≤ m · 2^e < 2^(lm+1+e)`
  if f.emax + 1 ≤ (lm : Int) + e then overflowBits f rm
  else if (lm : Int) + 1 + e ≤ f.emin - f.p then tinyBits f rm
  else roundQBits f rm false m 1 e

end LitConv

/-- Round a literal's exact value to format `f`. -/
def Literal.toBits (f : Format) (rm : RoundingMode) (l : Literal) : Bits f × Flags :=
  match l.kind with
  | .decimal => ofDecimal f rm l.mant l.exp
  | .hex => ofHex f rm l.mant l.exp

end IEEEFloat

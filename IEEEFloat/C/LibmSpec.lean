/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Basic
public import IEEEFloat.Policy

@[expose] public section

/-!
# The exactly specified C library functions: the specification

C11 (cited by the final draft N1570) specifies a group of `<math.h>`
functions exactly in Annex F: `fmod`, `remainder` and `remquo` (7.12.10,
F.10.7), `frexp`, `ldexp`, `scalbn`, `scalbln`, `ilogb` and `logb` (7.12.6,
F.10.3), `nextafter` and `nexttoward` (7.12.11.3–4, F.10.8.3–4) and `fdim`
(7.12.12.1, F.10.9.1).  On x86-64 and AArch64 they are C library functions,
not instructions, so they are specified here once, for every format and
every architecture policy `P`.

* **NaN arguments.**  F.10 ¶11: a function with a NaN argument returns a NaN
  and raises no exception, except where stated.  Annex F fixes no payload,
  and F.2.1 leaves signalling NaNs to the implementation.  This library's
  rule is the architecture's arithmetic NaN rule for the same number of
  operands (`P.nan.nan1`, `P.nan.nan2`): a signalling NaN is quieted and
  raises invalid; a quiet NaN raises nothing.  An invalid operation gives
  `P.invalid`, the default NaN with invalid.
* **Exact results** are written as the policy's rounding `P.finite` of the
  exact rational value, with the sign of a zero result given separately;
  `IEEEFloat/C/LibmTheory.lean` proves that `fmod`, `remainder`, `remquo`
  and `frexp` raise no flag, and that their values are exact.
* **Rounded results** (`scalbn` and `ldexp`, `fdim`) are rounded in the
  mode `rm` the caller passes, the current rounding direction.

The integer implementations proved equal to these are in
`IEEEFloat/Fast/Libm.lean`.
-/

namespace IEEEFloat

namespace Bits

variable {f : Format}

/-! ## Steps between neighbouring encodings (7.12.11.3)

These are operations on encodings, used by the specification and the
implementations alike. -/

/-- The encoding adjacent to `a` (not a NaN) in the direction `up` (toward
`+∞`) or down: from a zero, the smallest subnormal of the direction's sign;
otherwise the next encoding of larger magnitude when `a`'s sign is the
direction's (`a` positive and `up`, or negative and down), the next of
smaller magnitude otherwise.  Encodings of one sign are ordered as their
magnitudes, so this is the neighbour of `a` on the number line
(`IEEEFloat/C/LibmTheory.lean`). -/
def next (up : Bool) (a : Bits f) : Bits f :=
  if a.isZero then encode (Value.finite (!up) 0 1)
  else if a.sign != up then BitVec.ofNat f.width (a.toNat + 1)
  else BitVec.ofNat f.width (a.toNat - 1)

/-- The flags of a step from `a` to `r` (F.10.8.3): overflow and inexact
for a finite `a` and an infinite `r`; underflow and inexact for a
subnormal or zero `r`. -/
def stepFlags (a r : Bits f) : Flags :=
  if a.isFinite && r.isInf then { overflow := true, precision := true }
  else if r.isSubnormal || r.isZero then { underflow := true, precision := true }
  else {}

end Bits

namespace Format

/-- A scale beyond which `scalbn` no longer changes: every finite nonzero
`x` has `|x| ≥ 2^(emin − p + 1)` and `|x| < 2^(emax + 1)`, so `x · 2^n`
overflows for `n ≥ scaleBound f` and is below `2^(emin − p)` for
`n ≤ −scaleBound f` (`IEEEFloat/C/LibmTheory.lean`, `scalbn_clamp`). -/
def scaleBound (f : Format) : Int := f.emax - f.emin + f.p + 1

/-- `n` clamped to `[−scaleBound f, scaleBound f]`. -/
def clampScale (f : Format) (n : Int) : Int := max (-f.scaleBound) (min n f.scaleBound)

end Format

/-- The values `ilogb` returns for a zero and a NaN: C11 7.12.6.5 lets
`FP_ILOGB0` be `INT_MIN` or `-INT_MAX`, and `FP_ILOGBNAN` be `INT_MAX` or
`INT_MIN`.  Each target uses the values of its C library's `<math.h>`. -/
structure ILogbConsts where
  ilogb0 : Int
  ilogbNaN : Int

namespace C

variable (P : Policy) {f : Format}

/-! ## Remainders (7.12.10, F.10.7; IEEE 754-2019 §5.3.1) -/

/-- The integral quotient of the rational `q`: its magnitude truncated
(`near = false`, `fmod`) or rounded to the nearest integer with ties to
even (`near = true`, `remainder`), with the sign of `q`. -/
def remQuot (near : Bool) (q : Rat) : Int :=
  let a := if q < 0 then -q else q
  let t := a.floor
  let r := a - t
  let n : Int := if near then
      (if r < 1/2 then t else if 1/2 < r then t + 1 else if t % 2 = 0 then t else t + 1)
    else t
  if q < 0 then -n else n

/-- The remainder of `x / y`: `x - n·y` with `n = remQuot near (x / y)`;
`fmod` (`near = false`) and `remainder` (`near = true`).  An infinite `x` or
a zero `y` is invalid (F.10.7.1); `x` is returned for a finite `x` and an
infinite `y` (F.10.7.1, IEEE 754-2019 §5.3.1); a zero result has the sign of
`x`.  The exact result is representable, so `P.finite` returns it exactly. -/
def remGen (near : Bool) (a b : Bits f) : Bits f × Flags :=
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf _, _ => P.invalid f
    | _, .inf _ => (a, {})
    | x, y =>
      if y.isZero then P.invalid f
      else P.finite f .nearestEven (x.rat - (remQuot near (x.rat / y.rat) : Rat) * y.rat) x.sign

/-- `fmod(x, y)` (7.12.10.1, F.10.7.1). -/
def fmod (a b : Bits f) : Bits f × Flags := remGen P false a b

/-- `remainder(x, y)` (7.12.10.2, F.10.7.2). -/
def remainder (a b : Bits f) : Bits f × Flags := remGen P true a b

/-- The quotient stored by `remquo`: the integral quotient `n` of
`remainder`, reduced to its low `k` bits, with the sign of `x / y`
(7.12.10.3; C11 requires `k ≥ 3` and leaves it to the implementation).
It is `0` where the result is a NaN (C leaves the quotient unspecified
there) or `x / y` is not finite. -/
def remquoQuot (k : Nat) (a b : Bits f) : Int :=
  match decode a, decode b with
  | .finite .., .finite .. =>
    let y := decode b
    if y.isZero then 0 else
    let n := remQuot true ((decode a).rat / y.rat)
    if n < 0 then -((n.natAbs % 2 ^ k : Nat) : Int) else ((n.natAbs % 2 ^ k : Nat) : Int)
  | _, _ => 0

/-- `remquo(x, y, &quo)` (7.12.10.3, F.10.7.3): `remainder` and the quotient
bits. -/
def remquo (k : Nat) (a b : Bits f) : (Bits f × Flags) × Int :=
  (remainder P a b, remquoQuot k a b)

/-! ## Exponents (7.12.6, F.10.3; IEEE 754-2019 §5.3.3) -/

/-- `frexp(x, &e)` (7.12.6.4, F.10.3.4): the fraction `x / 2^e` with
`|x / 2^e|` in `[1/2, 1)` and `e = ⌊log₂ |x|⌋ + 1`, exactly; `±0` gives `±0`
and `e = 0`.  For an infinity (returned unchanged) and a NaN C leaves `e`
unspecified; this library stores `0`. -/
def frexp (a : Bits f) : (Bits f × Flags) × Int :=
  match P.nan.nan1 a with
  | some r => (r, 0)
  | none =>
    match decode a with
    | x@(.finite ..) =>
      if x.isZero then ((a, {}), 0)
      else
        let q := x.rat
        let e := floorLog2 (if q < 0 then -q else q) + 1
        (P.finite f .nearestEven (q / (2 : Rat) ^ e) x.sign, e)
    | _ => ((a, {}), 0)

/-- `scalbn(x, n)`, `scalbln(x, n)` and `ldexp(x, n)` (7.12.6.13, 7.12.6.6,
F.10.3.13, F.10.3.6; IEEE 754-2019 `scaleB`, §5.3.3): `x · 2^n` rounded in
mode `rm`; `±0` and `±∞` are returned unchanged.  Overflow, underflow and
inexact are those of the policy's rounding. -/
def scalbn (rm : RoundingMode) (a : Bits f) (n : Int) : Bits f × Flags :=
  match P.nan.nan1 a with
  | some r => r
  | none =>
    match decode a with
    | x@(.finite ..) => if x.isZero then (a, {}) else P.finite f rm (x.rat * (2 : Rat) ^ n) x.sign
    | _ => (a, {})

/-- The exponent `⌊log₂ |x|⌋` of a finite nonzero value, as for a
normalised value also for subnormals (7.12.6.11). -/
def logbInt (x : Value f) : Int :=
  let q := x.rat
  floorLog2 (if q < 0 then -q else q)

/-- `logb(x)` (7.12.6.11, F.10.3.11; IEEE 754-2019 `logB`): the exponent as a
floating-point value, exactly; `logb(±0) = −∞` with divide-by-zero,
`logb(±∞) = +∞`. -/
def logb (a : Bits f) : Bits f × Flags :=
  match P.nan.nan1 a with
  | some r => r
  | none =>
    match decode a with
    | x@(.finite ..) =>
      if x.isZero then (Spec.inf f true, { divByZero := true })
      else P.finite f .nearestEven (logbInt x : Rat) false
    | _ => (Spec.inf f false, {})

/-- `ilogb(x)` (7.12.6.5, F.10.3.5): `logb` as a 32-bit integer.  A zero, an
infinity and a NaN give `FP_ILOGB0`, `INT_MAX` and `FP_ILOGBNAN` and raise
invalid (F.10.3.5 ¶3).  The exponent of a finite nonzero value of every
format of this library is in the range of `int`. -/
def ilogb (K : ILogbConsts) (a : Bits f) : Int × Flags :=
  match decode a with
  | x@(.finite ..) => if x.isZero then (K.ilogb0, { invalid := true }) else (logbInt x, {})
  | .inf _ => (2 ^ 31 - 1, { invalid := true })
  | .nan .. => (K.ilogbNaN, { invalid := true })

/-! ## `nextafter` and `nexttoward` (7.12.11.3–4, F.10.8.3–4) -/

/-- `nextafter(x, y)` (7.12.11.3, F.10.8.3): a NaN if either argument is one;
`y` if `x = y` (so `nextafter(+0, -0)` is `-0`); otherwise the neighbour of
`x` toward `y`, with the flags of `Bits.stepFlags`.  The direction comes from the
comparison of `x` and `y`. -/
def nextafter (a b : Bits f) : Bits f × Flags :=
  match P.nan.nan2 a b with
  | some r => r
  | none =>
    match Spec.cmp f a b with
    | .eq => (b, {})
    | c =>
      let r := Bits.next (c == .lt) a
      (r, Bits.stepFlags a r)

/-- The comparison of values of two formats, as `Spec.cmp`: infinities
outside the finite values, finite values by their rationals, NaNs
unordered. -/
def cmpAcross {g : Format} (a : Bits f) (b : Bits g) : Spec.Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let kx : Int × Rat := match x with | .inf s => (if s then -1 else 1, 0) | v => (0, v.rat)
  let ky : Int × Rat := match y with | .inf s => (if s then -1 else 1, 0) | v => (0, v.rat)
  if kx.1 < ky.1 then .lt else if ky.1 < kx.1 then .gt
  else if kx.2 < ky.2 then .lt else if ky.2 < kx.2 then .gt else .eq

/-- `nexttoward(x, y)` (7.12.11.4, F.10.8.4): `y` has the format `g` of
`long double`.  The direction comes from comparing `x` with `y` in value;
`x = y` gives `y` converted to the format of `x`, which is `x` except that
a zero takes the sign of `y`.  A NaN `y` is converted to the format of `x`
by the NaN conversion `conv` (which quiets a signalling NaN and raises
invalid), and the NaN rule of two operands is applied to `x` and it. -/
def nexttoward {g : Format} (conv : Bits g → Bits f × Flags) (a : Bits f) (b : Bits g) :
    Bits f × Flags :=
  if b.isNaN then
    let n := conv b
    match P.nan.nan2 a n.1 with
    | some r => (r.1, n.2 ||| r.2)
    | none => n
  else
  match P.nan.nan1 a with
  | some r => r
  | none =>
    match cmpAcross a b with
    | .eq => (if a.isZero then encode (Value.zero b.sign) else a, {})
    | c =>
      let r := Bits.next (c == .lt) a
      (r, Bits.stepFlags a r)

/-! ## `fdim` (7.12.12.1, F.10.9.1) -/

/-- `fdim(x, y)` (7.12.12.1): `x − y` when `x > y`, rounded in mode `rm` with
the flags of the subtraction `sub`; `+0` when `x ≤ y`; a NaN if either is a
NaN (F.10 ¶11).  `sub` is the architecture's subtraction. -/
def fdim (sub : Bits f → Bits f → Bits f × Flags) (a b : Bits f) : Bits f × Flags :=
  match P.nan.nan2 a b with
  | some r => r
  | none => if Spec.cmp f a b == .gt then sub a b else (Spec.zero f false, {})

end C
end IEEEFloat

/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Spec.NaN

/-!
# Specification of the operations

Each operation is an explicit case split on the classes of its operands,
then `round` of the exact rational result.  Results are bits; every
operation also returns the flags it raises with all exceptions masked and
neither DAZ nor FTZ (the environment layer adds those).

Exception priority (Intel SDM Vol. 1 §4.9.2), highest first:
1. invalid caused by a signalling NaN operand;
2. a quiet NaN operand (not an exception, but it suppresses the rest);
3. any other invalid operation, or divide-by-zero;
4. denormal operand;
5. overflow and underflow (with precision);
6. precision.
Only the denormal-operand condition lets lower-priority conditions be
reported as well, so the denormal flag is raised exactly when no condition
of priority 1–3 applies and some operand is subnormal.

Operand order: `add a b` is `addsd` with `a` in the destination register
(the first source) and `b` the second source; similarly for the others.
-/

namespace X86Float

/-- The rational value of a value, `0` for non-finite values. -/
def Value.rat {f : Format} (v : Value f) : Rat := (v.toRat?).getD 0

/-- The processor vendor, used *only* where hardware is observed to differ
from the Intel SDM (decision 1 of the project's ledger).  The default is
`intel`, the SDM's behaviour; `amd` is AMD Zen 4 as observed.  The single
known difference is the invalid flag of FMA `0 × ∞ + qNaN`
(`Vendor.fmaZeroInfQNaNInvalid`). -/
inductive Vendor where
  | intel
  | amd
  deriving DecidableEq, Repr, Inhabited

/-- Whether `0 × ∞ + qNaN` raises invalid in `fma`: yes per the Intel SDM
(FMA3), no on AMD Zen 4. -/
def Vendor.fmaZeroInfQNaNInvalid : Vendor → Bool
  | .intel => true
  | .amd => false

namespace Spec

variable (f : Format) (rm : RoundingMode)

/-- The sign of an exact zero sum `x + y` (IEEE 754-2019 §6.3): if both
terms are zeros of the same sign, that sign; otherwise `+0`, except in
round-toward-negative where it is `-0`. -/
def sumZeroSign (x y : Value f) : Bool :=
  if x.isZero && y.isZero && x.sign == y.sign then x.sign else rm == .down

/-- A finite result: the exact rational `q`, with sign `zs` if it is zero. -/
def finite (q : Rat) (zs : Bool) : Bits f × Flags :=
  if q = 0 then (encode (Value.zero zs), {}) else roundBits f rm q

/-- The denormal-operand flag for a list of operands. -/
def denormalFlag (ops : List (Bits f)) : Flags := { denormal := ops.any Bits.isSubnormal }

def inf (s : Bool) : Bits f := encode (Value.inf s)
def zero (s : Bool) : Bits f := encode (Value.zero s)

/-! ## Arithmetic -/

/-- Addition (`addss`/`addsd`). -/
def add (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s == t then (inf f s, {}) else NaN.invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f t, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat + y.rat) (sumZeroSign f rm x y)
      (r, fl ||| denormalFlag f [a, b])

/-- Subtraction (`subss`/`subsd`): `a - b`. -/
def sub (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    match decode a, decode b with
    | .inf s, .inf t => if s != t then (inf f s, {}) else NaN.invalid f
    | .inf s, _ => (inf f s, denormalFlag f [b])
    | _, .inf t => (inf f (!t), denormalFlag f [a])
    | x, y =>
      let y' : Value f := match y with | .finite s be m => .finite (!s) be m | v => v
      let (r, fl) := finite f rm (x.rat - y.rat) (sumZeroSign f rm x y')
      (r, fl ||| denormalFlag f [a, b])

/-- Multiplication (`mulss`/`mulsd`). -/
def mul (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, y => if y.isZero then NaN.invalid f else (inf f s, denormalFlag f [b])
    | x, .inf _ => if x.isZero then NaN.invalid f else (inf f s, denormalFlag f [a])
    | x, y =>
      let (r, fl) := finite f rm (x.rat * y.rat) s
      (r, fl ||| denormalFlag f [a, b])

/-- Division (`divss`/`divsd`): `a / b`. -/
def div (a b : Bits f) : Bits f × Flags :=
  match NaN.propagate [a, b] with
  | some r => r
  | none =>
    let s := a.sign != b.sign
    match decode a, decode b with
    | .inf _, .inf _ => NaN.invalid f
    | .inf _, _ => (inf f s, denormalFlag f [b])
    | _, .inf _ => (zero f s, denormalFlag f [a])
    | x, y =>
      if y.isZero then
        if x.isZero then NaN.invalid f else (inf f s, { divByZero := true })
      else
        let (r, fl) := finite f rm (x.rat / y.rat) s
        (r, fl ||| denormalFlag f [a, b])

/-- The square-root candidates of a finite positive rational `x` at
quantum `2^Q`: `lo = m · 2^Q` and `hi = (m+1) · 2^Q` with `lo² ≤ x < hi²`,
where `m = ⌊√x / 2^Q⌋ = isqrt ⌊x / 4^Q⌋`. -/
def sqrtCandidates (x : Rat) (Q : Int) : Rat × Rat × Nat :=
  let m := Nat.sqrt (x / (2 : Rat) ^ (2 * Q)).floor.toNat
  (m * (2 : Rat) ^ Q, (m + 1) * (2 : Rat) ^ Q, m)

/-- Choose between the candidates at quantum `2^Q` by direction; nearest
compares `x` with the square of the midpoint (an exact tie cannot occur for
a representable `x`).  Returns the chosen multiple of `2^Q` and whether it
is exact. -/
def sqrtChoose (x : Rat) (Q : Int) : Rat × Bool :=
  let (lo, hi, m) := sqrtCandidates x Q
  let exact := lo * lo = x
  let r := if exact then lo else
    match rm with
    | .nearestEven | .nearestAway => if x < ((lo + hi) / 2) * ((lo + hi) / 2) then lo else hi
    | .towardZero | .down => lo
    | .up => hi
    | .odd => if m % 2 = 1 then lo else hi
  (r, exact)

/-- Square root of `x`, which must be **the value of a representable
positive finite number of `f`** (as in `sqrt`, its only caller).
`E = ⌊log₂ √x⌋ = ⌊⌊log₂ x⌋ / 2⌋`; the result is chosen at the quantum
`Q = max(E, emin) − (p − 1)` of its binade (fixed in the subnormal range),
so it is representable and is the correctly rounded square root.

The precondition is used twice.  The square root of a representable value
is never exactly a midpoint between two representable numbers, so the nearest
modes need no tie rule; and it is below the largest finite value, so
overflow cannot occur.  For other rationals neither holds, and the result
is not specified: on `tiny33`, `sqrtPos .nearestEven (81/64)` gives `1.25`
rather than the even neighbour `1` of the midpoint `9/8`, and
`sqrtPos .nearestEven 256` gives infinity without overflow or precision.

Tininess is after rounding: the root is chosen again at the
unbounded quantum `E − (p − 1)`, and the result is tiny when that is below
`2^emin`; underflow is raised when tiny and inexact.  (For binary16,
bfloat16, binary32 and binary64 the root is always normal.) -/
def sqrtPos (x : Rat) : Bits f × Flags :=
  let E := Int.fdiv (Rat'.log2 x) 2
  let (r, exact) := sqrtChoose rm x (f.quantumExp E)
  let tiny := decide ((sqrtChoose rm x (E - f.fracBits)).1 < (2 : Rat) ^ f.emin)
  ((roundBits f rm r).1, { precision := !exact, underflow := !exact && tiny })

/-- Square root (`sqrtss`/`sqrtsd`). -/
def sqrt (a : Bits f) : Bits f × Flags :=
  match NaN.propagate [a] with
  | some r => r
  | none =>
    match decode a with
    | .inf false => (inf f false, {})
    | .inf true => NaN.invalid f
    | x =>
      if x.isZero then (a, {})            -- √(±0) = ±0
      else if x.sign then NaN.invalid f   -- negative nonzero
      else let (r, fl) := sqrtPos f rm x.rat; (r, fl ||| denormalFlag f [a])

/-- Whether `0 × ∞ + qNaN` raises invalid in `fma` (the SDM, default
vendor): `Vendor.intel.fmaZeroInfQNaNInvalid`.  See `fmaVendor` for AMD. -/
def fmaZeroInfQNaNInvalid : Bool := true

/-- Fused multiply-add `x * y + z` with a single rounding.  NaN priority is
`x`, then `y`, then `z`.  `0 × ∞` is invalid even when `z` is a quiet NaN
(see `fmaZeroInfQNaNInvalid`); the result is then `z` quieted. -/
def fma (x y z : Bits f) : Bits f × Flags :=
  let vx := decode x
  let vy := decode y
  let vz := decode z
  let zeroInf := (vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)
  match NaN.propagate [x, y, z] with
  | some (r, fl) =>
    if zeroInf && vz.isQNaN && fmaZeroInfQNaNInvalid then (r, { fl with invalid := true })
    else (r, fl)
  | none =>
    if zeroInf then NaN.invalid f else
    let ps := vx.sign != vy.sign
    if vx.isInf || vy.isInf then
      -- the product is an infinity of sign ps
      if vz.isInf && vz.sign != ps then NaN.invalid f
      else (inf f ps, denormalFlag f [x, y, z])
    else if vz.isInf then (inf f vz.sign, denormalFlag f [x, y, z])
    else
      let p := vx.rat * vy.rat
      -- the sign of an exact zero: as for a sum of the (signed) product and z
      let zs := if p = 0 && vz.isZero && ps == vz.sign then ps else rm == .down
      let (r, fl) := finite f rm (p + vz.rat) zs
      (r, fl ||| denormalFlag f [x, y, z])

/-- `vfmadd132`: `dest = dest * src3 + src2`; Intel operands `(a, b, c)`
are the destination, second and third source. -/
def fmadd132 (a b c : Bits f) : Bits f × Flags := fma f rm a c b
/-- `vfmadd213`: `dest = src2 * dest + src3`. -/
def fmadd213 (a b c : Bits f) : Bits f × Flags := fma f rm b a c
/-- `vfmadd231`: `dest = src2 * src3 + dest`. -/
def fmadd231 (a b c : Bits f) : Bits f × Flags := fma f rm b c a

/-- The vendor-dependent case of `fma`: one product operand is a zero and
the other an infinity, and the addend is a quiet NaN. -/
def fmaZeroInfQNaN (x y z : Bits f) : Bool :=
  let vx := decode x
  let vy := decode y
  ((vx.isZero && vy.isInf) || (vx.isInf && vy.isZero)) && (decode z).isQNaN

/-- `fma` as executed by a given vendor.  `fmaVendor .intel = fma`
(`fmaVendor_intel`); on AMD the invalid flag of `0 × ∞ + qNaN` is not
raised, and nothing else changes. -/
def fmaVendor (v : Vendor) (x y z : Bits f) : Bits f × Flags :=
  let r := fma f rm x y z
  if fmaZeroInfQNaN f x y z && !v.fmaZeroInfQNaNInvalid then
    (r.1, { r.2 with invalid := false })
  else r

/-- `vfmadd132` for a given vendor. -/
def fmadd132Vendor (v : Vendor) (a b c : Bits f) : Bits f × Flags := fmaVendor f rm v a c b
/-- `vfmadd213` for a given vendor. -/
def fmadd213Vendor (v : Vendor) (a b c : Bits f) : Bits f × Flags := fmaVendor f rm v b a c
/-- `vfmadd231` for a given vendor. -/
def fmadd231Vendor (v : Vendor) (a b c : Bits f) : Bits f × Flags := fmaVendor f rm v b c a

theorem fmaVendor_intel : fmaVendor f rm .intel = fma f rm := by
  funext x y z; simp [fmaVendor, Vendor.fmaZeroInfQNaNInvalid]

/-- The AMD result differs from the SDM's only by the invalid flag, and
only in the case `fmaZeroInfQNaN`. -/
theorem fmaVendor_amd (x y z : Bits f) :
    fmaVendor f rm .amd x y z =
      if fmaZeroInfQNaN f x y z then ((fma f rm x y z).1, { (fma f rm x y z).2 with invalid := false })
      else fma f rm x y z := by
  simp [fmaVendor, Vendor.fmaZeroInfQNaNInvalid]

/-! ## Sign-bit operations -/

/-- Negation (`xorps` with the sign mask): flips the sign bit only. -/
def neg (a : Bits f) : Bits f := a ^^^ Bits.signMask f

/-- Absolute value (`andps` with the complement of the sign mask). -/
def abs (a : Bits f) : Bits f := a &&& ~~~(Bits.signMask f)

/-! ## Comparisons -/

/-- The four-way IEEE comparison. -/
inductive Cmp where
  | lt | eq | gt | unordered
deriving DecidableEq, Repr, Inhabited

/-- Compare two encodings numerically (`-0 = +0`; a NaN is unordered). -/
def cmp (a b : Bits f) : Cmp :=
  let x := decode a
  let y := decode b
  if x.isNaN || y.isNaN then .unordered else
  let key (v : Value f) : Int × Rat :=
    match v with
    | .inf s => (if s then -1 else 1, 0)
    | v => (0, v.rat)
  let (kx, rx) := key x
  let (ky, ry) := key y
  if kx < ky then .lt else if ky < kx then .gt
  else if rx < ry then .lt else if ry < rx then .gt else .eq

/-- The RFLAGS bits set by `ucomis*`/`comis*`: ZF (`0x40`), PF (`0x04`),
CF (`0x01`); OF, SF and AF are cleared. -/
def Cmp.rflags : Cmp → Nat
  | .unordered => 0x45
  | .gt => 0x00
  | .lt => 0x01
  | .eq => 0x40

/-- The denormal flag of a comparison: no NaN operand and some subnormal. -/
def cmpDenormal (a b : Bits f) : Bool :=
  !(a.isNaN || b.isNaN) && (a.isSubnormal || b.isSubnormal)

/-- `ucomiss`/`ucomisd`: invalid only for a signalling NaN. -/
def ucomi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-- `comiss`/`comisd`: invalid for any NaN. -/
def comi (a b : Bits f) : Cmp × Flags :=
  (cmp f a b, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- IEEE `compareQuietEqual`. -/
def eq (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .eq, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLess`. -/
def lt (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareSignalingLessEqual`. -/
def le (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .lt || cmp f a b == .eq,
    { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })
/-- IEEE `compareQuietUnordered`. -/
def unordered (a b : Bits f) : Bool × Flags :=
  (cmp f a b == .unordered, { invalid := a.isSNaN || b.isSNaN, denormal := cmpDenormal f a b })

/-! ## min and max -/

/-- `minss`/`minsd`: `a < b ? a : b`.  When either operand is a NaN, or
both are zeros, the second operand is returned unchanged.  Invalid for any
NaN operand. -/
def min (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .lt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-- `maxss`/`maxsd`: `a > b ? a : b`, otherwise the second operand. -/
def max (a b : Bits f) : Bits f × Flags :=
  let r := if cmp f a b == .gt then a else b
  (r, { invalid := a.isNaN || b.isNaN, denormal := cmpDenormal f a b })

/-! ## Conversions -/

/-- Conversion between formats (`cvtss2sd`, `cvtsd2ss`, and generically):
NaNs by `NaN.convert`, infinities and zeros keep their sign, finite values
are rounded. -/
def convert (src dst : Format) (rm : RoundingMode) (a : Bits src) : Bits dst × Flags :=
  match decode a with
  | .nan _ _ => NaN.convert src dst a
  | .inf s => (encode (Value.inf s), {})
  | x =>
    let (r, fl) := finite dst rm x.rat x.sign
    (r, fl ||| { denormal := x.isSubnormal })

/-- Integer to float (`cvtsi2ss`/`cvtsi2sd` and the unsigned sequences):
round the integer; zero gives `+0`. -/
def ofInt (n : Int) : Bits f × Flags := finite f rm n false

/-- Truncation toward zero of a finite value. -/
def truncate (v : Value f) : Int := if v.sign then -((-v.rat).floor) else v.rat.floor

/-- Float to integer, specification form: truncate toward zero; `none`
when the input is a NaN or infinite, or the truncated value is outside
`[lo, hi]`. -/
def toInt? (lo hi : Int) (a : Bits f) : Option Int :=
  match decode a with
  | .finite .. => let t := truncate f (decode a); if lo ≤ t ∧ t ≤ hi then some t else none
  | _ => none

/-- The `w`-bit integer indefinite value `0x80…0`. -/
def intIndefinite (w : Nat) : BitVec w := BitVec.ofNat w (2 ^ (w - 1))

/-- `cvttss2si`/`cvttsd2si` at width `w`: truncate; a NaN, an infinity or an
out-of-range input gives the integer indefinite value and raises invalid.
Inexact truncation raises precision.  (No denormal flag.) -/
def cvtt (w : Nat) (a : Bits f) : BitVec w × Flags :=
  match toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (intIndefinite w, { invalid := true })
  | some t => (BitVec.ofInt w t, { precision := ((t : Rat) != (decode a).rat) })

end Spec

end X86Float

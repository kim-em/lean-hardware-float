/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.Model

/-!
# Constructed rounding-boundary cases

Deterministic hardware inputs whose exact results are rounding midpoints,
or lie just beside a midpoint or a representable value, in the normal
range, the subnormal range, at the underflow threshold (around `2^emin`)
and at the overflow threshold (around the largest finite value), for
add, sub, mul, div, sqrt, the FMA3 forms and `cvtsd2ss`.  They are part of
the hardware corpus (`corpusCmds`), so these checks do not depend on the
random seed.

Writing `u = 2^(1-p)` for the ulp of `1`:

* add/sub: `r ± ulp(r)/2` (an exact midpoint) and `r ±` the neighbours of
  `ulp(r)/2`, for `r` at `1`, `1.5`, `2^emin`, the largest finite value
  and a power of two near it; and `2^emin ±` the smallest subnormal.
* mul: `2^emin × (1 − u/2)` (the midpoint between the largest subnormal
  and `2^emin`; on binary32 `mulss(0x00800000, 0x3f7fffff)`) and its
  neighbours; products equal to `(2^p + 1)·2^s` (a midpoint, for an odd
  factorisation of `2^p + 1` into two `p`-bit integers) at `1`, just above
  `2^emin` and in the top binade; `(2^(p+1) − 1)·2^(emax−p)` (the
  midpoint between the largest finite value and `2^(emax+1)`); and
  subnormal midpoints `(2k+1)·2^(emin−p)` as products of normal numbers;
  each with the neighbours of the second factor.
* div: an exact quotient is never a midpoint, so quotients just beside
  one: `x / (1 − u/2) = x·(1 + u/2 + u²/4 + …)` lies just above the
  midpoint above `x`, for `x` near `1`, `2^emin` and `2^emax`, the largest
  finite value (just below `2^(emax+1)`), and with a scaled divisor in the
  subnormal range; `(2^emin − ulp) / (1 − u/2)` just below the midpoint
  under `2^emin`.
* sqrt: `√(4^k·(1 + (2j+1)u))` lies just below the midpoint
  `2^k·(1 + (2j+1)u/2)`; `√(4^k·(1 + (2j+2)u))` just above it.
* fma: the add cases as `r × 1 + h`; `(1+u)·(1+u) + (u/2)(1 − 2u) =
  1 + 2.5u` (a midpoint with a product that is not representable) and its
  neighbours, scaled; the mul underflow-threshold cases with addends `0`
  and `±` the smallest subnormal.
* cvtsd2ss: binary64 values at binary32 midpoints (normal, subnormal, at
  the underflow and overflow thresholds) and their binary64 neighbours.

Both signs are used throughout.
-/
namespace X86FloatTest

/-- `2^k` as a rational. -/
def pow2Q (k : Int) : Rat :=
  if 0 ≤ k then ((2 ^ k.toNat : Nat) : Rat) else 1 / ((2 ^ (-k).toNat : Nat) : Rat)

/-- `⌊log₂ |q|⌋` for `q ≠ 0`. -/
def log2Q (q : Rat) : Int := Id.run do
  let a := if q < 0 then -q else q
  let mut k : Int := 0
  while pow2Q (k + 1) ≤ a do k := k + 1
  while a < pow2Q k do k := k - 1
  return k

/-- Build a raw encoding from sign, biased exponent and fraction. -/
def RawFmt.enc (f : RawFmt) (s : Bool) (be frac : Nat) : UInt64 :=
  ((if s then 1 else 0) * 2 ^ (f.width - 1) + be * 2 ^ (f.p - 1) + frac % 2 ^ (f.p - 1)).toUInt64

namespace RawFmt

variable (f : RawFmt)

def bias : Nat := 2 ^ (f.e - 1) - 1
def emin : Int := 1 - (f.bias : Int)
def emax : Int := f.bias
/-- The ulp of `1`. -/
def u : Rat := pow2Q (1 - (f.p : Int))
def minNormal : Rat := pow2Q f.emin
def minSub : Rat := pow2Q (f.emin + 1 - f.p)
def maxFinite : Rat := pow2Q f.emax * (2 - f.u)

/-- The spacing of the representable numbers at `|q|` (subnormal spacing
below `2^emin`). -/
def ulpQ (q : Rat) : Rat := pow2Q (max (log2Q q) f.emin + 1 - f.p)

/-- The encoding of `q` if it is exactly representable and finite. -/
def encQ? (q : Rat) : Option UInt64 :=
  let s := q < 0
  let a := if s then -q else q
  if a == 0 then some (f.enc s 0 0) else
  let k := log2Q a
  if f.emax < k then none
  else if k < f.emin then
    let m := a / f.minSub
    if m.den == 1 then some (f.enc s 0 m.num.toNat) else none
  else
    let m := a / pow2Q (k + 1 - f.p)
    if m.den == 1 then some (f.enc s (k + f.bias).toNat (m.num.toNat - 2 ^ (f.p - 1))) else none

/-- The encodings of `q` and of its two neighbours (for `q > 0` finite,
not the largest finite value). -/
def nbrsQ (q : Rat) : List UInt64 :=
  match f.encQ? q with
  | some x => if x == 0 then [x, x + 1] else [x - 1, x, x + 1]
  | none => []

/-- Flip the sign of an encoding. -/
def negBits (x : UInt64) : UInt64 := x ^^^ f.signBit

end RawFmt

/-- The smallest odd `d > 1` with `d < 2^p` and `n / d < 2^p` dividing `n`. -/
def oddSplit? (n p : Nat) : Option (Nat × Nat) := Id.run do
  let mut d := 3
  while d * d ≤ n do
    if n % d == 0 && d < 2 ^ p && n / d < 2 ^ p then return some (d, n / d)
    d := d + 2
  return none

/-- Operand pairs `(a, b)` with `a · b = n · 2^s` for an odd split of `n`. -/
def splitPairs (f : RawFmt) (n : Nat) (s : Int) : List (UInt64 × List UInt64) :=
  match oddSplit? n f.p with
  | none => []
  | some (d, e) =>
    (([s / 2, s / 2 - 1, s - (f.emin + 2 * f.p : Int)] : List Int).filterMap fun i =>
      match f.encQ? ((d : Rat) * pow2Q i) with
      | some a => some (a, f.nbrsQ ((e : Rat) * pow2Q (s - i)))
      | none => none).take 1

/-- Constructed boundary operands `(a, b, c)` (`c` the addend for fma,
`x * y + z` with `(x, y, z) = (a, b, c)`), as driver operands for a
binary op, a unary op (`a`) or fma.  `kind`: `add sub mul div sqrt fma`. -/
def boundaryOps (f : RawFmt) (kind : String) : List (UInt64 × UInt64 × UInt64) :=
  let u := f.u
  let enc (q : Rat) : List UInt64 := (f.encQ? q).toList
  let predOne := 1 - u / 2
  let regions : List Rat :=
    [1, 3 / 2, f.minNormal, f.minNormal * (1 + u), f.maxFinite, pow2Q f.emax]
  -- `(r, h)`: `r + h` at or beside a midpoint above or below `r`
  let addPairs : List (UInt64 × UInt64) := regions.flatMap fun r =>
    let h := f.ulpQ r / 2
    (enc r).flatMap fun a => (f.nbrsQ h).flatMap fun b => [(a, b), (a, f.negBits b)]
  let addPairs := addPairs ++ (enc f.minNormal).flatMap fun a =>
    (f.nbrsQ f.minSub).flatMap fun b => [(a, b), (a, f.negBits b)]
  let mulPairs : List (UInt64 × UInt64) :=
    -- the midpoint between the largest subnormal and 2^emin
    ((enc f.minNormal).flatMap fun a => (f.nbrsQ predOne).map (a, ·)) ++
    ((f.nbrsQ f.minNormal).flatMap fun a => (enc predOne).map (a, ·)) ++
    -- (2^p + 1)·2^s: at 1, just above 2^emin, in the top binade
    ((([-(f.p : Int), f.emin - f.p, f.emax - f.p] : List Int).flatMap fun s =>
      splitPairs f (2 ^ f.p + 1) s) ++
     -- (2^(p+1) - 1)·2^(emax-p): the overflow threshold midpoint
     splitPairs f (2 ^ (f.p + 1) - 1) (f.emax - f.p)).flatMap
      (fun (a, bs) => bs.map (a, ·)) ++
    -- subnormal midpoints (2k+1)·2^(emin-p) from normal factors
    (([1, 3, 2 ^ (f.p - 1) + 1, 2 ^ f.p - 1] : List Nat).flatMap fun (m : Nat) =>
      let s : Int := f.emin - f.p
      (enc ((m : Rat) * pow2Q (s / 2))).flatMap fun a => (f.nbrsQ (pow2Q (s - s / 2))).map (a, ·))
  let divPairs : List (UInt64 × UInt64) :=
    let xs : List Rat := ([0, 1, f.emin, f.emin + 1, f.emax - 1, f.emax] : List Int).flatMap fun k =>
      ([0, 1, 2, 3] : List Nat).map fun (j : Nat) => pow2Q k * (1 + (j : Rat) * u)
    let xs := xs ++ [f.maxFinite, f.minNormal - f.minSub, f.minNormal]
    let ds : List Rat := [predOne, predOne - u / 2, 1 + u]
    (xs.flatMap fun x => (enc x).flatMap fun a => ds.flatMap fun d => (enc d).map (a, ·)) ++
    -- quotients in the subnormal range
    ((([1, 2, f.p / 2, f.p - 1, f.p] : List Nat).flatMap fun (t : Nat) =>
      ([0, 1, 3] : List Nat).flatMap fun (j : Nat) =>
        (enc (f.minNormal * (1 + (j : Rat) * u))).flatMap fun a =>
          (f.nbrsQ (predOne * pow2Q (t : Int))).map (a, ·)))
  let sqrtArgs : List UInt64 :=
    let ks : List Int := [0, f.emin / 2 + 1, f.emax / 2 - 1]
    let js : List Nat := [0, 1, 2 ^ (f.p - 3)]
    (ks.flatMap fun k => js.flatMap fun (j : Nat) =>
      (enc (pow2Q (2 * k) * (1 + ((2 * j + 1 : Nat) : Rat) * u))) ++
        enc (pow2Q (2 * k) * (1 + ((2 * j + 2 : Nat) : Rat) * u))) ++
    enc f.maxFinite ++ enc f.minNormal ++ enc (f.minNormal - f.minSub) ++ enc f.minSub
  let fmaTriples : List (UInt64 × UInt64 × UInt64) :=
    let one := enc 1
    (addPairs.flatMap fun (r, h) => one.flatMap fun o => [(r, o, h), (o, r, h)]) ++
    ((([0, f.emin + f.p + 2, f.emax - 1] : List Int).flatMap fun s =>
      let s1 := s / 2
      (enc ((1 + u) * pow2Q s1)).flatMap fun x => (enc ((1 + u) * pow2Q (s - s1))).flatMap fun y =>
        (f.nbrsQ (u / 2 * (1 - 2 * u) * pow2Q s)).map fun z => (x, y, z))) ++
    ((f.nbrsQ f.minNormal).flatMap fun x => (enc predOne).flatMap fun y =>
      (enc 0 ++ enc f.minSub ++ enc (-f.minSub)).map fun z => (x, y, z))
  let withSigns2 (ps : List (UInt64 × UInt64)) : List (UInt64 × UInt64 × UInt64) :=
    ps.flatMap fun (a, b) => [(a, b, 0), (f.negBits a, f.negBits b, 0), (f.negBits a, b, 0)]
  match kind with
  | "add" => withSigns2 addPairs
  | "sub" => withSigns2 (addPairs.map fun (a, b) => (a, f.negBits b))
  | "mul" => withSigns2 mulPairs
  | "div" => withSigns2 divPairs
  | "sqrt" => sqrtArgs.map (·, 0, 0)
  | "fma" => fmaTriples.flatMap fun (x, y, z) =>
      [(x, y, z), (f.negBits x, y, f.negBits z), (f.negBits x, y, z)]
  | _ => []

/-- `cvtsd2ss` sources: binary64 values at binary32 midpoints and their
binary64 neighbours, both signs. -/
def cvtBoundaryArgs : List UInt64 :=
  let g : RawFmt := ⟨8, 24⟩
  let d : RawFmt := ⟨11, 53⟩
  let u := g.u
  let qs : List Rat := [1 + u / 2, 1 + 3 * u / 2, g.minNormal * (1 - u / 2),
    g.minNormal * (1 + u / 2), g.minSub / 2, 3 * g.minSub / 2, 11 * g.minSub / 2,
    g.maxFinite + g.ulpQ g.maxFinite / 2, pow2Q (g.emax + 1), g.minNormal - g.minSub]
  qs.flatMap fun q => (d.nbrsQ q).flatMap fun x => [x, d.negBits x]

/-- The boundary commands of an op in one MXCSR setting (empty for ops
without constructed cases).  For FMA3 forms the triples `x * y + z` are
placed in the driver operands by the form's operand roles. -/
def boundaryCmds (op : OpInfo) (mx : UInt32) : Array HwCmd :=
  let prior := 0x5555555555555555 &&& widthMask op.dst
  match RawFmt.ofKind op.src with
  | none => #[]
  | some f =>
    let pre := (op.name.take 3).toString
    if op.name == "cvtsd2ss" then
      (cvtBoundaryArgs.map fun a => (⟨op.name, mx, a, prior, 0⟩ : HwCmd)).toArray
    else if op.fma then
      let form := ((op.name.drop 6).take 3).toString
      ((boundaryOps f "fma").map fun (x, y, z) =>
        let (a, b, c) := match form with
          | "132" => (x, z, y)   -- a * c + b
          | "213" => (y, x, z)   -- b * a + c
          | _ => (z, x, y)       -- b * c + a
        (⟨op.name, mx, a, b, c⟩ : HwCmd)).toArray
    else
      let kind := match pre with
        | "add" => "add" | "sub" => "sub" | "mul" => "mul" | "div" => "div" | "sqr" => "sqrt"
        | _ => ""
      ((boundaryOps f kind).map fun (a, b, c) =>
        (⟨op.name, mx, a, if kind == "sqrt" then prior else b, c⟩ : HwCmd)).toArray

end X86FloatTest

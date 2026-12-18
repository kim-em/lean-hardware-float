/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.F128Model
import HardwareFloatTest.Rng

/-!
# binary128 test inputs: the edge corpus, structured hard cases, random operands

The operands `f128diff` runs through the oracle, built from fields and
integer arithmetic only (never from the model under test):

* `corpus op`: the edge corpus of an operation: signed zeros, the smallest
  and largest subnormals, the smallest normal, the largest finite,
  infinities, quiet and signalling NaNs with distinct payloads and signs in
  every operand position, values whose sums and products are ties and
  near-ties, the overflow threshold, products and conversions just below
  `2^emin` (tininess), and the integer boundaries of every width;
* `hard seed op n`: operands whose exact result lies within an ulp of a
  rounding boundary (a tie, or just either side of a tie or of a
  representable value), at exponents in the normal range and near the
  subnormal and overflow boundaries;
* `random seed op n`: operands with random signs, exponents biased towards
  the extremes and towards each other, fractions made of random runs of
  ones and zeros, a few NaNs and specials, and uniform bit patterns.
-/

namespace HardwareFloatTest.F128

/-! ## Building encodings -/

def SGN : Nat := 2 ^ 127
def BIAS : Int := 16383
def QBIT : Nat := 2 ^ 111

/-- `(sign, biased exponent, fraction)`. -/
def mk (s : Bool) (be frac : Nat) : Nat := (if s then SGN else 0) + be * 2 ^ 112 + frac % 2 ^ 112

def bitLen (n : Nat) : Nat := Nat.log2 n + 1

/-- The binary128 encoding of `±m · 2^e`, truncated toward zero to 113
significant bits (and to the subnormal grid); `±∞` beyond the largest
finite.  Used to construct operands, never to predict results. -/
def fin (s : Bool) (m : Nat) (e : Int) : Nat :=
  if m = 0 then mk s 0 0 else
  let L := Nat.log2 m
  -- the significand on 113 bits, truncated
  let M := if L ≤ 112 then m * 2 ^ (112 - L) else m / 2 ^ (L - 112)
  let be : Int := e + L + BIAS
  if be ≥ 0x7FFF then mk s 0x7FFF 0
  else if be ≥ 1 then mk s be.toNat (M - 2 ^ 112)
  else
    let sh := (1 - be).toNat
    mk s 0 (if sh ≥ 114 then 0 else M / 2 ^ sh)

/-- The biased exponent field. -/
def beOf (x : Nat) : Nat := (x / 2 ^ 112) % 2 ^ 15

def neg (x : Nat) : Nat := x ^^^ SGN

def ZERO : Nat := 0
def ONE : Nat := mk false 0x3FFF 0
def TWO : Nat := mk false 0x4000 0
def INF : Nat := mk false 0x7FFF 0
def MINSUB : Nat := 1
def MAXSUB : Nat := 2 ^ 112 - 1
def MINNORM : Nat := mk false 1 0
def MAXFIN : Nat := mk false 0x7FFE (2 ^ 112 - 1)
/-- A quiet NaN with payload `p` (the fraction below the quiet bit). -/
def qnan (s : Bool) (p : Nat) : Nat := mk s 0x7FFF (QBIT + p % QBIT)
/-- A signalling NaN with payload `p` (1 if `p` is 0 modulo the quiet bit). -/
def snan (s : Bool) (p : Nat) : Nat := mk s 0x7FFF (if p % QBIT = 0 then 1 else p % QBIT)

/-- NaNs with distinct payloads, signs and kinds. -/
def nans : List Nat :=
  [qnan false 0xA, qnan true (0xB * 2 ^ 100), snan false 0xC, snan true (0xD * 2 ^ 96),
   qnan false (QBIT - 1), snan false (QBIT - 1), qnan true 0, snan false 1]

/-- The values every binary128 corpus starts from. -/
def specials : List Nat :=
  let pos := [ZERO, MINSUB, MAXSUB, MINNORM, MINNORM + 1, MAXFIN, INF, ONE, ONE + 1, TWO,
    mk false 0x3FFE (2 ^ 112 - 1),           -- 1 - 2^-113
    mk false 0x4000 (2 ^ 111),               -- 3
    mk false 0x3FFD 0x5555555555555555555555555555, -- about 1/3
    fin false 1 (-113), fin false 3 (-114),  -- half and three quarters of an ulp of 1
    mk false 0x7FFE 0,                       -- 2^16383
    mk false 0x3FFF (2 ^ 112 - 1),           -- 2 - 2^-112
    mk false 0x2000 0x6A09E667F3BCC908B2FB1366EA95, -- about sqrt(2) · 2^-8191
    mk false 0x5FFE 0x6A09E667F3BCC908B2FB1366EA95] -- about sqrt(2) · 2^8191
  pos ++ pos.map neg ++ nans

/-- Values at the integer boundaries of every width: `±2^k`, its
neighbouring encodings, `±(2^k - 1/2)` and `±(2^k ± 1)` where
representable, and small values around ±1/2 and ±1. -/
def intBoundaries : List Nat :=
  let ks : List Nat := [31, 32, 63, 64, 127, 128]
  let pos := ks.flatMap fun (k : Nat) =>
    let p := fin false 1 (Int.ofNat k)
    [p, p - 1, p + 1, fin false (2 ^ (k + 1) - 1) (-1), fin false (2 ^ k - 1) 0,
     fin false (2 ^ k + 1) 0]
  let small := [fin false 1 (-1), fin false 3 (-1), fin false 1 0, fin false 3 (-2),
    mk false 0x3FFE (2 ^ 112 - 1)]
  (pos ++ small) ++ (pos ++ small).map neg

/-! ## Narrower floats and integers -/

/-- The edge corpus of a narrower float format of `w` bits (`fields w`):
zeros, subnormals, normals, the largest finite, infinity, quiet and
signalling NaNs, both signs. -/
def narrowCorpus (w : Nat) : List Nat :=
  let (eb, fb) := fields w
  let emax := 2 ^ eb - 1
  let pos := [0, 1, 2 ^ fb - 1, 2 ^ fb, (emax - 1) * 2 ^ fb + 2 ^ fb - 1, emax * 2 ^ fb,
    (2 ^ (eb - 1) - 1) * 2 ^ fb, (2 ^ (eb - 1) - 1) * 2 ^ fb + 1,
    emax * 2 ^ fb + 2 ^ (fb - 1) + 5, emax * 2 ^ fb + 3, emax * 2 ^ fb + 2 ^ fb - 1]
  pos ++ pos.map (· + 2 ^ (w - 1))

/-- Integer boundaries at width `w` (two's complement bit patterns). -/
def intCorpus (w : Nat) : List Nat :=
  let m := 2 ^ w
  let vals : List Nat := [0, 1, 2, 3, m - 1, m - 2, 2 ^ (w - 1), 2 ^ (w - 1) - 1, 2 ^ (w - 1) + 1,
    2 ^ 24 + 1, 2 ^ 53 + 1, 2 ^ 113 - 1, 2 ^ 113 + 1, 2 ^ 114 - 1, 2 ^ 114 + 2, 2 ^ 114 + 3,
    2 ^ 115 + 4, 2 ^ 115 + 12, 2 ^ 113 * 3 + 1, 2 ^ 127 + 2 ^ 14, 2 ^ 128 - 2 ^ 14]
  (vals.map (· % m)).eraseDups

/-! ## The edge corpus of each operation -/

/-- Operand triples. -/
abbrev Cases := Array (Nat × Nat × Nat)

/-- Triples in which each NaN of `nans` appears in every position, among
`others`, and every ordered pair of NaNs in every pair of positions. -/
def nanTriples (others : List Nat) : List (Nat × Nat × Nat) :=
  (nans.flatMap fun n => others.flatMap fun o => [(n, o, o), (o, n, o), (o, o, n)]) ++
  (nans.flatMap fun n => nans.flatMap fun m => [(n, m, ONE), (ONE, n, m), (n, ONE, m)])

/-- Tininess: exact products just below `2^emin` that round to it in some
modes, exact tiny products, and their neighbours. -/
def tinyPairs : List (Nat × Nat) :=
  -- (1 + 2^-112) · 2^-8000  ×  (2 - 2^-111) · 2^-8384  =  2^-16382 · (1 - 2^-224)
  let a := mk false 0x20BF 1
  let b := mk false 0x1F40 (2 ^ 112 - 2)
  [(a, b), (neg a, b), (MINNORM, mk false 0x3FFE (2 ^ 112 - 1)), (MINNORM, fin false 1 (-1)),
   (MAXSUB, mk false 0x3FFF 1), (mk false 0x20BF 0, mk false 0x1F40 (2 ^ 112 - 1)),
   (mk false 0x2000 0, mk false 0x2000 1), (MINSUB, fin false 3 (-1))]

/-- Binary128 values near the rounding boundaries of the narrower format of
`w` bits: ties and near-ties, the overflow threshold, the tininess
threshold and the subnormal range. -/
def narrowBoundaries (w : Nat) : List Nat :=
  let (eb, fb) := fields w
  let bias : Int := 2 ^ (eb - 1) - 1
  let emin : Int := 1 - bias
  let sh := 112 - fb
  let half := 2 ^ (sh - 1)
  let around (e : Int) (f : Nat) : List Nat :=
    let be := (e + BIAS).toNat
    [mk false be (f * 2 ^ sh + half), mk false be (f * 2 ^ sh + half - 1),
     mk false be (f * 2 ^ sh + half + 1), mk false be (f * 2 ^ sh + 1)]
  let pos := around 0 0 ++ around 0 1 ++ around 0 (2 ^ fb - 1) ++
    around bias (2 ^ fb - 1) ++ around (bias + 1) 0 ++
    [mk false (emin - 1 + BIAS).toNat (2 ^ 112 - 1), mk false (emin + BIAS).toNat 0,
     mk false (emin - 1 + BIAS).toNat 0, mk false (emin - fb - 1 + BIAS).toNat 0,
     mk false (emin - fb - 1 + BIAS).toNat 1, mk false (emin - fb - 2 + BIAS).toNat 0] ++
    around (emin - 1) 0 ++ around (emin - 3) 5
  pos ++ pos.map neg

def corpus (op : Op) : Cases :=
  let sp := specials
  let r : List (Nat × Nat × Nat) := match op.name, op.src with
    | "fma", _ =>
      let small := [ZERO, neg ZERO, MINSUB, MINNORM, MAXFIN, INF, neg INF, ONE, neg ONE,
        ONE + 1, fin false 1 (-113), neg (fin false 1 (-113))]
      (small.flatMap fun x => small.flatMap fun y => small.map fun z => (x, y, z)) ++
      nanTriples [ZERO, INF, ONE] ++
      (tinyPairs.flatMap fun (a, b) => [(a, b, ZERO), (a, b, neg ZERO), (a, b, MINSUB)])
    | "sqrt", _ =>
      (sp ++ [MINSUB * 4, MINSUB * 2, mk false 0x3FFF 3, mk false 0x4000 1]).map (·, 0, 0)
    | _, .float 128 =>
      if op.arity == 2 then
        (sp.flatMap fun x => sp.map fun y => (x, y, 0)) ++
        tinyPairs.map (fun (a, b) => (a, b, 0)) ++
        (intBoundaries.map fun x => (x, ONE, 0))
      else
        match op.dst with
        | .int .. => (sp ++ intBoundaries).map (·, 0, 0)
        | .float w => (sp ++ narrowBoundaries w).map (·, 0, 0)
        | _ => sp.map (·, 0, 0)
    | _, .float w => (narrowCorpus w).map (·, 0, 0)
    | _, .int _ w => (intCorpus w).map (·, 0, 0)
    | _, _ => []
  r.toArray

/-! ## Random operands -/

/-- A field of `n` bits made of random runs of ones and zeros. -/
def runs (g : Rng) (n : Nat) : Nat × Rng := Id.run do
  let mut g := g
  let mut x := 0
  let mut i := 0
  let mut bit := 0
  while i < n do
    let (len, g') := g.below 24
    g := g'
    let len := min (len + 1) (n - i)
    x := x * 2 ^ len + (if bit = 1 then 2 ^ len - 1 else 0)
    i := i + len
    bit := 1 - bit
  let (s, g') := g.below 2
  return (if s = 0 then x else (2 ^ n - 1) - x, g')

/-- A uniform field of `bits` bits. -/
def uniform (g : Rng) (bits : Nat) : Nat × Rng := Id.run do
  let mut g := g
  let mut x := 0
  let mut i := 0
  while i < bits do
    let (v, g') := g.next
    g := g'
    x := x * 2 ^ 64 + v.toNat
    i := i + 64
  return (x % 2 ^ bits, g)

/-- A biased exponent: near the extremes, near 1, near `near` (another
operand's), or uniform. -/
def randExp (g : Rng) (near : Option Nat) : Nat × Rng :=
  let (k, g) := g.below 8
  let (d, g) := g.below 240
  match k, near with
  | 0, _ => (d % 120, g)
  | 1, _ => (0x7FFF - 1 - d % 120, g)
  | 2, _ | 3, _ => ((0x3FFF + (d : Int) - 120).toNat, g)
  | 4, some e | 5, some e => ((((e : Int) + (d : Int) / 2 - 60).toNat) % 0x7FFF, g)
  | _, _ => g.below 0x7FFF

/-- A random binary128 operand (`near`: another operand's biased exponent). -/
def randF128 (g : Rng) (near : Option Nat := none) : Nat × Rng :=
  let (k, g) := g.below 32
  if k == 0 then
    let (p, g) := uniform g 111
    let (s, g) := g.below 4
    ((if s % 2 = 0 then qnan else snan) (s ≥ 2) p, g)
  else if k == 1 then uniform g 128
  else if k == 2 then
    let (i, g) := g.below specials.length
    (specials[i]!, g)
  else
    let (s, g) := g.below 2
    let (e, g) := randExp g near
    let (f, g) := runs g 112
    let (u, g) := uniform g 112
    let (pick, g) := g.below 4
    (mk (s = 1) e (if pick = 0 then u else f), g)

/-- A random integer bit pattern of width `w`: small, near a power of two,
runs of ones and zeros, or uniform, and often negated. -/
def randInt (g : Rng) (w : Nat) : Nat × Rng :=
  let (k, g) := g.below 4
  let (n, g) := g.below (w + 1)
  let (u, g) := uniform g w
  let (r, g) := runs g w
  let (s, g) := g.below 2
  let v := match k with
    | 0 => u % 2 ^ (n % 20)
    | 1 => (2 ^ n + u % 2 ^ (n % 8)) % 2 ^ w
    | 2 => r
    | _ => u
  ((if s = 0 then v else 2 ^ w - v) % 2 ^ w, g)

/-- A random narrower float of `w` bits. -/
def randNarrow (g : Rng) (w : Nat) : Nat × Rng :=
  let (k, g) := g.below 4
  let (u, g) := uniform g w
  if k == 0 then
    let (i, g) := g.below (narrowCorpus w).length
    ((narrowCorpus w)[i]!, g)
  else (u, g)

/-- One random operand triple for `op`. -/
def random1 (g : Rng) (op : Op) : (Nat × Nat × Nat) × Rng :=
  match op.src with
  | .float 128 =>
    let (a, g) := randF128 g
    let (b, g) := randF128 g (some (beOf a))
    let (c, g) := if op.name == "fma" then
        let (sel, g) := g.below 4
        -- the addend near the product's exponent, for cancellation
        let pe := (beOf a + beOf b : Int) - BIAS
        if sel = 0 then randF128 g (some (max 0 (min 0x7FFE pe)).toNat) else randF128 g
      else (0, g)
    -- conversions to integer: values near the integer range, often
    let (a, g) := match op.dst with
      | .int _ w =>
        let (k, g) := g.below 2
        if k = 0 then
          let (e, g) := g.below (w + 4)
          let (f, g) := uniform g 112
          let (s, g) := g.below 2
          (mk (s = 1) ((e : Int) + BIAS - 2).toNat f, g)
        else (a, g)
      | _ => (a, g)
    ((a, b, c), g)
  | .float w => let (a, g) := randNarrow g w; ((a, 0, 0), g)
  | .int _ w => let (a, g) := randInt g w; ((a, 0, 0), g)
  | _ => ((0, 0, 0), g)

/-- `n` random operand triples for `op`, from `seed`. -/
def random (seed : Nat) (op : Op) (n : Nat) : Cases := Id.run do
  let mut g := Rng.ofSeed (Rng.deriveSeed seed.toUInt64 s!"f128 random {op.name}")
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    let (t, g') := random1 g op
    g := g'
    out := out.push t
  return out

/-! ## Structured hard cases -/

/-- The inverse of an odd `a` modulo `2^k` (Newton iteration). -/
def invPow2 (a k : Nat) : Nat := Id.run do
  let m := 2 ^ k
  let mut x := a % m
  for _ in [0:8] do
    x := (x * ((2 + m - a * x % m) % m)) % m
  return x

/-- A random exponent `e` for a hard case (the result is near `2^(e+112)`):
the normal range around 1, the subnormal boundary or the overflow boundary. -/
def hardExp (g : Rng) : Int × Rng :=
  let (k, g) := g.below 4
  let (d, g) := g.below 64
  match k with
  | 0 => (1 - BIAS - 112 + d - 40, g)
  | 1 => (0x7FFE - BIAS - 112 - d + 2, g)
  | _ => (-112 + (d : Int) - 32, g)

/-- The low `k` bits of an exact result below its rounding point: a tie,
either side of a tie, just above a representable value, just below one. -/
def hardTail (g : Rng) (k : Nat) : Nat × Rng :=
  let (i, g) := g.below 5
  ((match i with
    | 0 => 2 ^ (k - 1) | 1 => 2 ^ (k - 1) - 1 | 2 => 2 ^ (k - 1) + 1 | 3 => 1 | _ => 2 ^ k - 1), g)

/-- One hard case for `op`. -/
def hard1 (g : Rng) (op : Op) : (Nat × Nat × Nat) × Rng :=
  let (s1, g) := g.below 2
  let (s2, g) := g.below 2
  let (e, g) := hardExp g
  let (f, g) := uniform g 112
  let (t, g) := hardTail g 112
  match op.name, op.src with
  | "add", _ | "sub", _ =>
    -- a = ±M · 2^e; |b| about t/2^112 of an ulp of a, so a ± b is a
    -- near-tie or near a representable value
    let (d, g) := g.below 3
    let a := fin (s1 = 1) (2 ^ 112 + f) e
    let b := fin (s2 = 1) (t * 2 + d) (e - 113)
    let b := if op.name == "sub" then neg b else b
    ((a, b, 0), g)
  | "mul", _ =>
    -- A odd, B ≡ t · A⁻¹ (mod 2^112): the low 112 bits of A · B are t
    let A := (2 ^ 112 + f) ||| 1
    let B := 2 ^ 112 + t * invPow2 A 112 % 2 ^ 112
    let (ea, g) := g.below 200
    let ea : Int := e / 2 + ea - 100
    ((fin (s1 = 1) A ea, fin (s2 = 1) B (e - ea - 112), 0), g)
  | "div", _ =>
    -- a = Q · B truncated, b = B: the quotient is within about an ulp of
    -- 2^-114 of Q, a tie (Q odd, 114 bits) or a representable value
    let (bf, g) := uniform g 112
    let B := 2 ^ 112 + bf
    let Q := 2 ^ 113 + f * 2 + t % 2
    let (eb, g) := g.below 200
    let eb : Int := eb - 100
    ((fin (s1 = 1) (Q * B) (e + eb - 1), fin (s2 = 1) B eb, 0), g)
  | "sqrt", _ =>
    -- a = R² truncated: the root is within a tiny fraction of an ulp of R,
    -- a tie (R odd, 114 bits) or a representable value
    let R := 2 ^ 113 + f * 2 + t % 2
    let k : Int := (e + 112) / 2 - 114
    ((fin false (R * R) (2 * k), 0, 0), g)
  | "fma", _ =>
    -- z cancels the product's top bits (x·y + z is the low part), or z is
    -- about t/2^112 of an ulp of the product (a near-tie)
    let (yf, g) := uniform g 112
    let (k, g) := g.below 2
    let (d, g) := g.below 3
    let X := 2 ^ 112 + f
    let Y := 2 ^ 112 + yf
    let ex : Int := e / 2
    let ey : Int := e - ex
    let P := X * Y
    let pe : Int := ex + ey - 224
    let ps := s1 != s2
    let z := if k = 0 then fin (!ps) P pe
      else fin (ps != (d = 0)) (t * 2 + d) (pe + (bitLen P : Int) - 226)
    ((fin (s1 = 1) X (ex - 112), fin (s2 = 1) Y (ey - 112), z), g)
  | _, .float 128 =>
    match op.dst with
    | .float w =>
      -- the bits below the destination's precision a tie or near one, at
      -- an exponent in the destination's normal, subnormal or overflow range
      let (eb, fb) := fields w
      let bias : Int := 2 ^ (eb - 1) - 1
      let sh := 112 - fb
      let (tt, g) := hardTail g sh
      let (k, g) := g.below 3
      let (d, g) := g.below (fb + 2)
      let ue : Int := match k with
        | 0 => 1 - bias - d | 1 => bias - d % 3 | _ => (d : Int) - fb / 2
      let hi := f / 2 ^ sh
      ((mk (s1 = 1) (ue + BIAS).toNat (hi * 2 ^ sh + tt), 0, 0), g)
    | .int _ w =>
      -- just below, at and just above the integer range bounds, with a
      -- fraction that is zero, a tie or just either side of one
      let (d, g) := g.below 4
      let ue : Int := (w : Int) - 2 + d
      let (tt, g) := hardTail g 112
      ((mk (s1 = 1) (ue + BIAS).toNat (if d = 3 then 0 else tt), 0, 0), g)
    | _ =>
      -- comparisons: neighbouring values of either sign
      ((fin (s1 = 1) (2 ^ 112 + f) e, fin (s2 = 1) (2 ^ 112 + f + t % 3 - 1) e, 0), g)
  | _, .int _ w =>
    -- integers with more than 113 significant bits whose tail is a tie or
    -- near one (narrower integers convert exactly: random ones)
    if w < 114 then let (v, g) := randInt g w; ((v, 0, 0), g) else
    let (n, g) := g.below (w - 114)
    let (tt, g) := hardTail g (n + 1)
    let v := (2 ^ 112 + f) * 2 ^ (n + 1) + tt
    let v := if s1 = 1 then 2 ^ w - v else v
    ((v % 2 ^ w, 0, 0), g)
  | _, _ => random1 g op

/-- `n` hard cases for `op`, from `seed`. -/
def hard (seed : Nat) (op : Op) (n : Nat) : Cases := Id.run do
  let mut g := Rng.ofSeed (Rng.deriveSeed seed.toUInt64 s!"f128 hard {op.name}")
  let mut out := Array.mkEmpty n
  for _ in [0:n] do
    let (t, g') := hard1 g op
    g := g'
    out := out.push t
  return out

end HardwareFloatTest.F128

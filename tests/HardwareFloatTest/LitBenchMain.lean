/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.LitTest
import HardwareFloatTest.LitTestX87
import HardwareFloatTest.PrintTest
import HardwareFloatTest.PrintTestX87
import HardwareFloatTest.LitTestF128
import HardwareFloatTest.PrintTestF128

open IEEEFloat

/-!
# Timing of literal conversion and printing

`lake -d tests exe litbench [--n N] [--reps R] [--seed S] [--slack K]
[--check FILE | --record FILE]` times the public entry points
`F64.ofCLiteral?`, `F32.ofCLiteral?`, `X87.Ext.ofCLiteral?` (the x87
`long double` constants), `Literal.toShortestDecimal` and
`Literal.toHexString` (binary64 and binary32), and the x87 printers
`X87.Ext.toShortestDecimal` and `X87.Ext.toHexString` (with the `L`
suffix), and the binary128 entry points `F128.ofCLiteral?`,
`F128.toShortestDecimal` and `F128.toHexString`, per call, against PLAN.md's limit
(*Implementation*: literal conversion of any C constant under 1000
characters, and shortest printing of any value, each under 1 ms).

Each category is a set of inputs: boundary cases (≈1000-character
decimals at and beside midpoints, the exact decimal expansions of the
subnormal and overflow boundaries, up to 767 significant digits, huge and
tiny written exponents, ≈1000-character hex constants, every power of two,
the extreme values) and seeded random inputs (`--n` per random category).
At the x87 format the exact expansions of the boundaries have up to 11 500
significant digits, so its boundary category takes their first 990 digits
(and the neighbours of that), and its midpoint category truncates in the
same way; binary128 likewise.
The time of an input is the best of `--reps` calls; the category's result
is its worst input.

* Every category's worst case must be under its limit times `--slack`
  (default 1): the limit of its line in the `--check` file, else 1 ms.
* `--check FILE`: lines `<name>|<limit ns>|<recorded worst ns>`
  (`tests/lit-bench-baseline.txt`, the convention of
  `tests/bench-baseline.txt` with times instead of rates).  A worst case
  above twice the recorded one prints a warning; a listed category that
  was not measured fails.
* `--record FILE`: rewrite FILE with this run's worst cases (the limits are
  PLAN.md's 1 ms).  Re-record with
  `lake -d tests exe litbench --record tests/lit-bench-baseline.txt`.

Prints `TOTAL checked=<categories> failures=<over the limit or missing>`;
exit status 0 (pass), 1 (a limit exceeded), 2 (usage), 3 (unreadable
baseline file).
-/

open X86Float IEEEFloat.Literal HardwareFloatTest

namespace HardwareFloatTest.LitBench

open LitTest

/-- The PLAN.md limit, in nanoseconds per call. -/
def limitNs : Nat := 1000000

/-- A timing category: `size` inputs; `run i salt` evaluates the API on
input `i` (on a dummy input when `salt = 0`, which never happens, so the
call cannot be hoisted out of the timed region) and digests the result. -/
structure Cat where
  name : String
  size : Nat
  describe : Nat → String
  run : Nat → UInt64 → UInt64

/-- A digest of a parse result. -/
@[noinline] def digestParse {w : Nat} (r : Except ParseError (BitVec w × Flags)) : UInt64 :=
  match r with
  | .ok (b, fl) => b.toNat.toUInt64 ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .error _ => 1

/-- Show an input, shortened. -/
def showInput (s : String) : String :=
  if s.length ≤ 60 then s.quote
  else s!"{(s.take 30).toString.quote}…{(s.takeEnd 20).toString.quote} ({s.length} chars)"

/-- A digest of an x87 parse result. -/
@[noinline] def digestParse80 (r : Except ParseError (X87.Ext × Flags)) : UInt64 :=
  match r with
  | .ok (b, fl) => b.sig ^^^ b.se.toUInt64 ^^^ ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .error _ => 1

/-- `X87.Ext.ofCLiteral?` on each input. -/
def parseCat80 (name : String) (xs : Array String) : Cat where
  name := name
  size := xs.size
  describe i := showInput xs[i]!
  run i salt :=
    let s := if salt == 0 then "" else xs[i]!
    digestParse80 (X87.Ext.ofCLiteral? s)

def parseCat (name : String) (f32 : Bool) (xs : Array String) : Cat where
  name := name
  size := xs.size
  describe i := showInput xs[i]!
  run i salt :=
    let s := if salt == 0 then "" else xs[i]!
    if f32 then digestParse ((F32.ofCLiteral? s).map fun r => (r.1.toBits, r.2))
    else digestParse ((F64.ofCLiteral? s).map fun r => (r.1.toBits, r.2))

def printCat (name : String) (F : PrintTest.Fmt) (hex : Bool) (xs : Array Nat) : Cat where
  name := name
  size := xs.size
  describe i := s!"0x{PrintTest.hexOf xs[i]!}"
  run i salt :=
    let b := F.bits (if salt == 0 then 0 else xs[i]!)
    let s := if hex then toHexString F.f b else toShortestDecimal F.f b F.suffix
    s.utf8ByteSize.toUInt64

def printCatX87 (name : String) (hex : Bool) (xs : Array Nat) : Cat where
  name := name
  size := xs.size
  describe i := s!"0x{PrintTestX87.hex20 xs[i]!}"
  run i salt :=
    let x := PrintTestX87.ext80 (if salt == 0 then 0 else xs[i]!)
    let s := if hex then x.toHexString true else x.toShortestDecimal true
    s.utf8ByteSize.toUInt64

/-- x87 printing boundary values: powers of two and binade edges at every
13th and 61st exponent (and the ends), the class corpus (pseudo-denormals
and unsupported encodings included), and structured edge values. -/
def printBoundaryX87 (seed : UInt64) (n : Nat) : Array Nat :=
  PrintTestX87.powersOfTwo 13 ++ PrintTestX87.binadeEdges 61 ++ X87Hw.classCorpus80.toArray ++
    PrintTestX87.structured (Rng.deriveSeed seed "bench-x87s") n

/-- `d.ddd…e±x` for `d · 10^x`. -/
def sci (d : Nat) (x : Int) (sfx : String) : String :=
  let cs := (toString d).toList
  s!"{String.ofList (cs.take 1)}.{String.ofList (cs.drop 1)}e{x + cs.length - 1}{sfx}"

/-- About-1000-character decimals at and beside the midpoints of random
patterns (biased to the edges). -/
def nearMidpoints (f : LitTest.Fmt) (n : Nat) (sfx : String) : Gen (Array String) := do
  let mut a := #[]
  for _ in [0:n] do
    let b ← f.randPattern
    let (m, k) := midpoint f b
    let (d, x) := toDec m k
    let L := LitTest.numDigits d
    let pad := if L < 990 then 990 - L else 0
    let d' := d * 10 ^ pad
    a := a.push (sci (d' + (← rand 3) - 1) (x - pad) sfx)
  return a

/-- The exact decimal expansions of the boundary values and midpoints (the
largest subnormal has 767 significant digits in binary64), and their
neighbours padded to about 1000 characters. -/
def exactBoundary (f : LitTest.Fmt) (sfx : String) : Array String := Id.run do
  let maxSub := 2 ^ f.fb - 1
  let vals : List (Nat × Int) :=
    [1, maxSub, maxSub + 1, f.maxFinite].map f.val ++
    [0, 1, maxSub, f.maxFinite, f.maxFinite - 1].map (midpoint f)
  let mut out := #[]
  for (m, k) in vals do
    let (d, x) := toDec m k
    out := out.push (sci d x sfx)
    let L := LitTest.numDigits d
    let pad := if L < 990 then 990 - L else 0
    out := out.push (sci (d * 10 ^ pad + 1) (x - pad) sfx)
    out := out.push (sci (d * 10 ^ pad - 1) (x - pad) sfx)
  return out

/-- Huge and tiny written exponents, with short and long mantissas. -/
def hugeExponents (n : Nat) (sfx : String) : Gen (Array String) := do
  let mut bb := #[]
  for _ in [0:n] do
    let nd := 1 + (← rand 980)
    let ds ← randDigits false nd
    let ds := if ds.startsWith "0" then "1" ++ ds else ds
    let ex ← LitTest.pick #[-99999, 99999, -999999999999, 999999999999, -1000000, 400000]
    let ex := ex + (← LitTest.randInt (-50) 50)
    bb := bb.push s!"{ds}e{ex}{sfx}"
  return bb ++ #["1e-99999", "1e99999", "1e999999999999999999", "1e-999999999999999999",
    "0." ++ zeros 990 ++ "1e-99999", "1" ++ zeros 990 ++ "e-99999", "1" ++ zeros 990 ++ "e99999",
    "0x1p99999999999", "0x1p-99999999999", "0x1." ++ String.ofList (List.replicate 980 'f') ++ "p-99999",
    "0." ++ zeros 990 ++ "1e1300", "1" ++ zeros 980 ++ "e-1300"].map (· ++ sfx)

/-- About-1000-character hex constants. -/
def longHex (f : LitTest.Fmt) (n : Nat) (sfx : String) : Gen (Array String) := do
  let (lo, hi) : Int × Int := if f.ebits == 11 then (-1100, 1030) else (-160, 135)
  let mut c := #[]
  for _ in [0:n] do
    let hs ← randDigits true 990
    let ex ← LitTest.randInt lo hi
    c := c.push s!"0x1.{hs}p{ex}{sfx}"
  let (minE, maxE) : Int × Int := if f.ebits == 11 then (-1074, 1023) else (-149, 127)
  return c ++ #["0x0." ++ zeros 990 ++ "1p" ++ toString (minE + 3964),
    "0x1." ++ String.ofList (List.replicate 990 'f') ++ "p" ++ toString maxE,
    "0x1." ++ zeros 989 ++ "1p" ++ toString (minE - 1),
    "0x" ++ String.ofList (List.replicate 990 'f') ++ ".p-3000"].map (· ++ sfx)

/-- Random grammar-valid constants of the type, and typical short literals. -/
def randomValid (f32 : Bool) (n : Nat) : Gen (Array String) := do
  let mut out := #[]
  let mut tries := 0
  while out.size < n && tries < 20 * n do
    tries := tries + 1
    let (s, c) ← LitTest.genValid
    if (c == .flt && f32) || (c == .dbl && !f32) then out := out.push s
  let short := #["0.1", "3.14159", "1e10", "1.7976931348623157e308", "4.9e-324", "123.456e-7",
    "0x1.8p3", "6.02214076e23", "1.0", "1e-5", "2.718281828459045", "100.0", "0x1p-3",
    "2.2250738585072014e-308", "1.401298464324817e-45", "3.4028234663852886e38"]
  return out ++ short.map (· ++ if f32 then "f" else "")

/-! ### x87 `long double` constants -/

/-- `d · 10^x` with at most 990 significant digits: `d` itself, or its first
990 digits (`trunc`), the next value up and the one down (`delta`). -/
def first990 (d : Nat) (x : Int) (delta : Int) : Nat × Int :=
  let L := LitTest.numDigits d
  let (d, x) := if L > 990 then (d / 10 ^ (L - 990), x + (L - 990 : Nat)) else (d, x)
  ((d + delta).toNat, x)

/-- About-1000-character decimals at and beside x87 midpoints: padded to 990
digits below that, truncated to 990 digits above. -/
def nearMidpoints80 (n : Nat) : Gen (Array String) := do
  let mut a := #[]
  for _ in [0:n] do
    let b ← LitTestX87.randPattern80
    let (m, k) := midpoint LitTestX87.F80f b
    let (d, x) := toDec m k
    let L := LitTest.numDigits d
    let pad := if L < 990 then 990 - L else 0
    let (d, x) := first990 (d * 10 ^ pad) (x - pad) ((← rand 3 : Nat) - 1 : Int)
    a := a.push (sci d x "L")
  return a

/-- The boundary values and midpoints of the x87 format (the smallest
subnormal and normal, the largest subnormal, the largest finite, the
overflow threshold), each by its first 990 significant digits and their
neighbours, and the exact expansion where it is shorter. -/
def exactBoundary80 : Array String := Id.run do
  let f := LitTestX87.F80f
  let maxSub := 2 ^ f.fb - 1
  let vals : List (Nat × Int) :=
    [1, maxSub, maxSub + 1, f.maxFinite].map f.val ++
    [0, 1, maxSub, f.maxFinite, f.maxFinite - 1].map (midpoint f)
  let mut out := #[]
  for (m, k) in vals do
    let (d, x) := toDec m k
    for delta in [-1, 0, 1] do
      let (d', x') := first990 d x delta
      out := out.push (sci d' x' "L")
  return out

/-- About-1000-character decimals within a relative 10^-30 of the smallest
normal 2^-16382, on both sides: its first 990 significant digits moved by a
random amount below `10^(990 - keep)` for `keep` from 31 to 90.  Every one
rounds to 2^-16382 or a neighbour, inexactly, so the conversion runs the
before-rounding tininess comparison at the normal boundary. -/
def nearMinNormal128 (n : Nat) : Gen (Array String) := do
  let f := LitTestF128.F128f
  let (m, k) := f.val (2 ^ f.fb)
  let (d, x) := toDec m k
  let (D, X) := first990 d x 0
  let mut out := #[]
  for i in [0:n] do
    let keep := 31 + (← rand 60)
    let r := (← randDigits false (990 - keep)).toNat!
    let D' := if i % 2 == 0 then D + r else D - r
    out := out.push (sci D' X "L")
  return out

/-- Huge and tiny written exponents, and long mantissas around the overflow
threshold (1e4932) and the subnormal range (1e-4951). -/
def hugeExponents80 (n : Nat) : Gen (Array String) := do
  let base ← hugeExponents n "L"
  let mut out := base
  for _ in [0:n] do
    let ds ← randDigits false (1 + (← rand 980))
    let ds := if ds.startsWith "0" then "1" ++ ds else ds
    let ex ← LitTest.pick #[4932, 4931, -4951, -4950, -4932, -4952]
    out := out.push s!"{ds.take 1}.{ds.drop 1}e{ex}L"
  return out ++ #["1e4932L", "1.18973149535723176502e4932L", "1.18973149535723176506e4932L",
    "3.6e-4951L", "1e-4952L", "0x1p16384L", "0x1p-16446L", "1e99999999999999L", "1e-99999999999999L"]

/-- About-1000-character hex constants at the x87 ranges. -/
def longHex80 (n : Nat) : Gen (Array String) := do
  let mut c := #[]
  for _ in [0:n] do
    let hs ← randDigits true 990
    let ex ← LitTest.randInt (-16470) 16390
    c := c.push s!"0x1.{hs}p{ex}L"
  return c ++ #["0x0." ++ zeros 990 ++ "1p" ++ toString (-16445 + 3964) ++ "L",
    "0x1." ++ String.ofList (List.replicate 990 'f') ++ "p16383L",
    "0x1." ++ zeros 989 ++ "1p-16446L",
    "0x" ++ String.ofList (List.replicate 988 'f') ++ ".p-20000L"]

/-- Random grammar-valid `l`/`L` constants, and typical short ones. -/
def randomValid80 (n : Nat) : Gen (Array String) := do
  let mut out := #[]
  let mut tries := 0
  while out.size < n && tries < 20 * n do
    tries := tries + 1
    let (s, c) ← LitTestX87.genValid
    if c == .long && s.length < 1000 then out := out.push s
  let short := #["0.1L", "3.14159265358979323846L", "1e10L", "1.18973149535723176502e4932L",
    "3.64519953188247460253e-4951L", "123.456e-7L", "0x1.8p3L", "6.02214076e23L", "1.0L", "1e-5L",
    "2.71828182845904523536L", "100.0L", "0x1p-3L", "3.36210314311209350626e-4932L",
    "1.7976931348623157e308L", "0xc.90fdaa22168c235p-2L"]
  return out ++ short

/-! ### binary128 `long double` constants -/

/-- A digest of a binary128 parse result. -/
@[noinline] def digestParse128 (r : Except ParseError (IEEEFloat.F128 × Flags)) : UInt64 :=
  match r with
  | .ok (b, fl) => b.lo ^^^ b.hi ^^^
      ((IEEEFloat.Flags.toNat fl).toUInt64 <<< 1)
  | .error _ => 1

/-- `F128.ofCLiteral?` on each input. -/
def parseCat128 (name : String) (xs : Array String) : Cat where
  name := name
  size := xs.size
  describe i := showInput xs[i]!
  run i salt :=
    let s := if salt == 0 then "" else xs[i]!
    digestParse128 (AArch64Float.F128.ofCLiteral? s)

def printCatF128 (name : String) (hex : Bool) (xs : Array Nat) : Cat where
  name := name
  size := xs.size
  describe i := s!"0x{PrintTestF128.hex32 xs[i]!}"
  run i salt :=
    let x := PrintTestF128.q128 (if salt == 0 then 0 else xs[i]!)
    let s := if hex then AArch64Float.F128.toHexString x true
      else AArch64Float.F128.toShortestDecimal x true
    s.utf8ByteSize.toUInt64

/-- About-1000-character decimals at and beside binary128 midpoints: padded
to 990 digits below that, truncated to 990 digits above. -/
def nearMidpoints128 (n : Nat) : Gen (Array String) := do
  let mut a := #[]
  for _ in [0:n] do
    let b ← LitTestF128.randPattern128
    let (m, k) := midpoint LitTestF128.F128f b
    let (d, x) := toDec m k
    let L := LitTest.numDigits d
    let pad := if L < 990 then 990 - L else 0
    let (d, x) := first990 (d * 10 ^ pad) (x - pad) ((← rand 3 : Nat) - 1 : Int)
    a := a.push (sci d x "L")
  return a

/-- The boundary values and midpoints of binary128 (the smallest
subnormal and normal, the largest subnormal, the largest finite, the
overflow threshold), each by its first 990 significant digits and their
neighbours. -/
def exactBoundary128 : Array String := Id.run do
  let f := LitTestF128.F128f
  let maxSub := 2 ^ f.fb - 1
  let vals : List (Nat × Int) :=
    [1, maxSub, maxSub + 1, f.maxFinite].map f.val ++
    [0, 1, maxSub, f.maxFinite, f.maxFinite - 1].map (midpoint f)
  let mut out := #[]
  for (m, k) in vals do
    let (d, x) := toDec m k
    for delta in [-1, 0, 1] do
      let (d', x') := first990 d x delta
      out := out.push (sci d' x' "L")
  return out

/-- Huge and tiny written exponents, and long mantissas around the overflow
threshold (1e4932), the smallest normal (3.4e-4932) and the subnormal range
(6.5e-4966). -/
def hugeExponents128 (n : Nat) : Gen (Array String) := do
  let base ← hugeExponents n "L"
  let mut out := base
  for _ in [0:n] do
    let ds ← randDigits false (1 + (← rand 980))
    let ds := if ds.startsWith "0" then "1" ++ ds else ds
    let ex ← LitTest.pick #[4932, 4931, -4932, -4933, -4966, -4965, -4967]
    out := out.push s!"{ds.take 1}.{ds.drop 1}e{ex}L"
  return out ++ #["1e4932L", "1.189731495357231765085759326628007e4932L",
    "1.18973149535723176508575932662800708e4932L", "6.5e-4966L", "1e-4967L", "0x1p16384L",
    "0x1p-16495L", "3.3621031431120935062626778173217526e-4932L", "1e99999999999999L",
    "1e-99999999999999L"]

/-- About-1000-character hex constants at the binary128 ranges. -/
def longHex128 (n : Nat) : Gen (Array String) := do
  let mut c := #[]
  for _ in [0:n] do
    let hs ← randDigits true 990
    let ex ← LitTest.randInt (-16500) 16390
    c := c.push s!"0x1.{hs}p{ex}L"
  return c ++ #["0x0." ++ zeros 990 ++ "1p" ++ toString (-16494 + 3964) ++ "L",
    "0x1." ++ String.ofList (List.replicate 990 'f') ++ "p16383L",
    "0x1." ++ String.ofList (List.replicate 990 'f') ++ "p-16383L",
    "0x1." ++ zeros 989 ++ "1p-16495L",
    "0x" ++ String.ofList (List.replicate 988 'f') ++ ".p-20000L"]

/-- Random grammar-valid `l`/`L` constants, and typical short ones. -/
def randomValid128 (n : Nat) : Gen (Array String) := do
  let mut out := #[]
  let mut tries := 0
  while out.size < n && tries < 20 * n do
    tries := tries + 1
    let (s, c) ← LitTestF128.genValid
    if c == .long && s.length < 1000 then out := out.push s
  let short := #["0.1L", "3.14159265358979323846264338327950288L", "1e10L",
    "1.189731495357231765085759326628007e4932L", "6.475175119438025110924438958227646e-4966L",
    "123.456e-7L", "0x1.8p3L", "6.02214076e23L", "1.0L", "1e-5L",
    "2.71828182845904523536028747135266250L", "100.0L", "0x1p-3L",
    "3.3621031431120935062626778173217526e-4932L", "1.7976931348623157e308L"]
  return out ++ short

/-- binary128 printing boundary values: powers of two and binade edges at
every 13th and 61st exponent (and the ends), the class corpus, and
structured edge values. -/
def printBoundaryF128 (seed : UInt64) (n : Nat) : Array Nat :=
  PrintTestF128.powersOfTwo 13 ++ PrintTestF128.binadeEdges 61 ++ PrintTestF128.classCorpus ++
    PrintTestF128.structured (Rng.deriveSeed seed "bench-f128s") n

/-- Values of the printing boundary categories: every power of two, the
extremes of each binade's fraction around zero, the subnormal boundary,
the top binade, the specials, and structured edge values. -/
def printBoundary (F : PrintTest.Fmt) (seed : UInt64) (n : Nat) : Array Nat := Id.run do
  let fb := F.f.fracBits
  let sign := 2 ^ (F.width - 1)
  let maxB := F.f.maxBExp
  let mut out := PrintTest.powersOfTwo F
  for be in [0:maxB] do
    for fr in [1, 2 ^ fb - 1] do out := out.push (be * 2 ^ fb + fr)
  out := out ++ #[0, sign, maxB * 2 ^ fb, maxB * 2 ^ fb + 1, maxB * 2 ^ fb + 2 ^ (fb - 1),
    sign + maxB * 2 ^ fb - 1]
  return out ++ PrintTest.structured F (Rng.deriveSeed seed s!"bench-{F.ty}s") n

/-- Every category. -/
def categories (seed : UInt64) (n : Nat) : Array Cat := Id.run do
  let gen {α : Type} (label : String) (g : Gen α) : α :=
    (g.run (Rng.ofSeed (Rng.deriveSeed seed s!"bench-{label}"))).1
  let mut cs : Array Cat := #[]
  for (f, f32, nm, sfx) in [(LitTest.F64f, false, "f64", ""), (LitTest.F32f, true, "f32", "f")] do
    cs := cs.push (parseCat s!"parse {nm} 1000-digit decimal near midpoint" f32
      (gen s!"mid{nm}" (nearMidpoints f n sfx)))
    cs := cs.push (parseCat s!"parse {nm} exact boundary expansion" f32 (exactBoundary f sfx))
    cs := cs.push (parseCat s!"parse {nm} huge or tiny exponent" f32
      (gen s!"huge{nm}" (hugeExponents n sfx)))
    cs := cs.push (parseCat s!"parse {nm} 1000-digit hex" f32 (gen s!"hex{nm}" (longHex f n sfx)))
    cs := cs.push (parseCat s!"parse {nm} random" f32 (gen s!"rand{nm}" (randomValid f32 (4 * n))))
  cs := cs.push (parseCat80 "parse x87 1000-digit decimal near midpoint" (gen "mid80" (nearMidpoints80 n)))
  cs := cs.push (parseCat80 "parse x87 boundary expansion (990 digits)" exactBoundary80)
  cs := cs.push (parseCat80 "parse x87 huge or tiny exponent" (gen "huge80" (hugeExponents80 n)))
  cs := cs.push (parseCat80 "parse x87 1000-digit hex" (gen "hex80" (longHex80 n)))
  cs := cs.push (parseCat80 "parse x87 random" (gen "rand80" (randomValid80 (4 * n))))
  cs := cs.push (parseCat128 "parse f128 1000-digit decimal near midpoint"
    (gen "mid128" (nearMidpoints128 n)))
  cs := cs.push (parseCat128 "parse f128 boundary expansion (990 digits)" exactBoundary128)
  cs := cs.push (parseCat128 "parse f128 1000-digit decimal near 2^-16382"
    (gen "minnorm128" (nearMinNormal128 n)))
  cs := cs.push (parseCat128 "parse f128 huge or tiny exponent" (gen "huge128" (hugeExponents128 n)))
  cs := cs.push (parseCat128 "parse f128 1000-digit hex" (gen "hex128" (longHex128 n)))
  cs := cs.push (parseCat128 "parse f128 random" (gen "rand128" (randomValid128 (4 * n))))
  for (F, nm) in [(PrintTest.F64f, "f64"), (PrintTest.F32f, "f32")] do
    let bnd := printBoundary F seed n
    let rnd := PrintTest.randomBits F (Rng.deriveSeed seed s!"bench-{nm}r") (4 * n)
    let rndFin := rnd.filter (PrintTest.isFiniteBits F)
    cs := cs.push (printCat s!"print {nm} shortest boundary" F false
      (bnd.filter (PrintTest.isFiniteBits F)))
    cs := cs.push (printCat s!"print {nm} shortest random" F false rndFin)
    cs := cs.push (printCat s!"print {nm} hex boundary" F true bnd)
    cs := cs.push (printCat s!"print {nm} hex random" F true rnd)
  let bnd := printBoundaryX87 seed n
  let rnd := PrintTestX87.randomBits (Rng.deriveSeed seed "bench-x87r") (4 * n) true
  let rndC := PrintTestX87.randomBits (Rng.deriveSeed seed "bench-x87c") (4 * n) false
  cs := cs.push (printCatX87 "print x87 shortest boundary" false (bnd.filter PrintTestX87.isFin))
  cs := cs.push (printCatX87 "print x87 shortest random" false (rndC.filter PrintTestX87.isFin))
  cs := cs.push (printCatX87 "print x87 hex boundary" true bnd)
  cs := cs.push (printCatX87 "print x87 hex random" true rnd)
  let bnd := printBoundaryF128 seed n
  let rnd := PrintTestF128.randomBits (Rng.deriveSeed seed "bench-f128r") (4 * n)
  let isFin := fun x => PrintTestF128.cls128 x == .finite
  cs := cs.push (printCatF128 "print f128 shortest boundary" false (bnd.filter isFin))
  cs := cs.push (printCatF128 "print f128 shortest random" false (rnd.filter isFin))
  cs := cs.push (printCatF128 "print f128 hex boundary" true bnd)
  cs := cs.push (printCatF128 "print f128 hex random" true rnd)
  return cs

/-- Time a category: per input the best of `reps` calls; returns the
worst input's time, its index, and the mean (ns). -/
def timeCat (acc : IO.Ref UInt64) (c : Cat) (reps : Nat) : IO (Nat × Nat × Nat) := do
  let mut worst := 0
  let mut arg := 0
  let mut tot := 0
  for i in [0:c.size] do
    let mut best := 0
    for r in [0:max 1 reps] do
      let t0 ← IO.monoNanosNow
      let d := c.run i (t0.toUInt64 ||| 1)
      acc.modify (· ^^^ d)
      let t1 ← IO.monoNanosNow
      if r == 0 || t1 - t0 < best then best := t1 - t0
    tot := tot + best
    if best > worst then worst := best; arg := i
  return (worst, arg, if c.size == 0 then 0 else tot / c.size)

def us (ns : Nat) : String := s!"{ns / 1000}.{(ns % 1000) / 100} µs"

/-- A baseline line: name, limit and recorded worst (ns). -/
def parseBaseline (txt : String) : Except String (Array (String × Nat × Nat)) := do
  let mut out := #[]
  for line in txt.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "|" with
    | [nm, tgt, rec] =>
      let some t := tgt.trimAscii.toString.toNat? | throw s!"bad baseline line {line}"
      let some r := rec.trimAscii.toString.toNat? | throw s!"bad baseline line {line}"
      out := out.push (nm.trimAscii.toString, t, r)
    | _ => throw s!"bad baseline line {line}"
  return out

def cpuName : IO String := do
  try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    match (txt.splitOn "\n").find? (·.startsWith "model name") with
    | some l => return ((l.splitOn ":").drop 1 |> String.intercalate ":").trimAscii.toString
    | none => return "unknown CPU"
  catch _ => return "unknown CPU"

def today : IO String := do
  try
    let r ← IO.Process.output { cmd := "date", args := #["-u", "+%Y-%m-%d"] }
    return r.stdout.trimAscii.toString
  catch _ => return "unknown date"

structure Opts where
  n : Nat := 200
  reps : Nat := 5
  seed : UInt64 := 20262
  /-- Multiplier of the limits (in tenths, so `--slack 1.5` is 15). -/
  slack10 : Nat := 10
  check : Option System.FilePath := none
  record : Option System.FilePath := none

/-- `K` or `K.D` (tenths). -/
def parseTenths (s : String) : Option Nat :=
  match s.splitOn "." with
  | [a] => a.toNat?.map (· * 10)
  | [a, b] => do
    let a ← a.toNat?
    let b ← b.toNat?
    if b < 10 && (s.splitOn ".")[1]!.length == 1 then some (10 * a + b) else none
  | _ => none

def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--n" :: v :: r, o => match v.toNat? with
    | some k => parseOpts r { o with n := k } | none => .error s!"bad --n {v}"
  | "--reps" :: v :: r, o => match v.toNat? with
    | some k => parseOpts r { o with reps := k } | none => .error s!"bad --reps {v}"
  | "--seed" :: v :: r, o => match v.toNat? with
    | some k => parseOpts r { o with seed := k.toUInt64 } | none => .error s!"bad --seed {v}"
  | "--slack" :: v :: r, o => match parseTenths v with
    | some k => if k ≥ 10 then parseOpts r { o with slack10 := k } else .error "--slack must be ≥ 1"
    | none => .error s!"bad --slack {v}"
  | "--check" :: v :: r, o => parseOpts r { o with check := some v }
  | "--record" :: v :: r, o => parseOpts r { o with record := some v }
  | a :: _, _ => .error s!"unknown argument {a}"

def usage : String :=
  "usage: litbench [--n N] [--reps R] [--seed S] [--slack K] [--check FILE | --record FILE]"

def run (o : Opts) : IO UInt32 := do
  let base ← match o.check with
    | none => pure #[]
    | some p =>
      let txt ← try IO.FS.readFile p catch e => do
        IO.eprintln s!"cannot read {p}: {e}"; return 3
      match parseBaseline txt with
      | .ok b => pure b
      | .error e => IO.eprintln e; return 3
  IO.println s!"litbench: n={o.n} reps={o.reps} seed={o.seed} slack={o.slack10 / 10}.{o.slack10 % 10} cpu: {← cpuName}"
  let acc ← IO.mkRef (0 : UInt64)
  let mut bad := 0
  let mut results : Array (String × Nat) := #[]
  for c in categories o.seed o.n do
    let (worst, arg, mean) ← timeCat acc c o.reps
    results := results.push (c.name, worst)
    let (lim, recd) := match base.find? (·.1 == c.name) with
      | some (_, t, r) => (t, some r)
      | none => (limitNs, none)
    let limS := lim * o.slack10 / 10
    let info := s!"{c.name}: {c.size} inputs, mean {us mean}, worst {us worst} at {c.describe arg}"
    if worst > limS then
      IO.println s!"OVER LIMIT {info} (limit {us limS})"
      bad := bad + 1
    else
      match recd with
      | some r =>
        if worst > 2 * r then
          IO.println s!"::warning::{c.name}: worst {us worst}, over twice the recorded baseline {us r} (input {c.describe arg})"
        else IO.println s!"ok {info} (limit {us limS}, baseline {us r})"
      | none => IO.println s!"ok {info} (limit {us limS}{if o.check.isSome then ", not in the baseline" else ""})"
  for (nm, _, _) in base do
    unless results.any (·.1 == nm) do
      IO.println s!"MISSING {nm}: in the baseline but not measured"; bad := bad + 1
  IO.println s!"  (digest {toHex (← acc.get).toNat})"
  if let some p := o.record then
    let hdr := s!"# Literal conversion and printing time per call (PLAN.md, Implementation:\n\
      # under 1 ms for any C constant under 1000 characters and for shortest\n\
      # printing of any value), and the recorded baseline.  Each category's\n\
      # result is its worst input (best of the repetitions); see\n\
      # tests/HardwareFloatTest/LitBenchMain.lean for the inputs.\n\
      # <category>|<limit ns: a worst case above it (times --slack) fails CI>|<recorded worst ns: above twice warns>\n\
      # Recorded on {← cpuName}, `lake -d tests exe litbench --record {p}` (n={o.n} reps={o.reps}), {← today}.\n\
      # Re-record with that command after changing the converter or the printers.\n"
    let body := String.join (results.toList.map fun (nm, w) => s!"{nm}|{limitNs}|{w}\n")
    IO.FS.writeFile p (hdr ++ body)
    IO.println s!"recorded {results.size} categories in {p}"
  IO.println s!"TOTAL checked={results.size} failures={bad} errors=0"
  return if results.isEmpty then 4 else if bad == 0 then 0 else 1

end HardwareFloatTest.LitBench

def main (args : List String) : IO UInt32 := do
  match HardwareFloatTest.LitBench.parseOpts args {} with
  | .error e => IO.eprintln s!"{e}\n{HardwareFloatTest.LitBench.usage}"; return 2
  | .ok o =>
    if o.check.isSome && o.record.isSome then
      IO.eprintln HardwareFloatTest.LitBench.usage; return 2
    HardwareFloatTest.LitBench.run o

/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64Hw
import HardwareFloatTest.Gen

/-!
# Inputs for the A64 hardware harness: corpus and random operands

The edge-case corpus and the random generator of the x86 harness
(`HardwareFloatTest.Gen`, `HardwareFloatTest.Boundary`), at the A64 formats (half
included) and register widths:

* every pair of the floating-point corpus (`floatCorpus`: zeros, subnormal
  boundaries, normal boundaries, `1` and its neighbours, the integer
  conversion boundaries, the largest finite values, infinities, quiet and
  signalling NaNs with distinct payloads, both signs) for two-operand
  instructions; a structured subset of the triples and the NaN triples of
  `fmaNaNCorpus` (a number, a quiet NaN or a signalling NaN in each of the
  three positions, with distinct payloads) for the fused forms;
* the constructed rounding-boundary cases (`boundaryOps`): midpoints and
  their neighbours for `fadd fsub fmul fnmul fdiv fsqrt` and the fused
  forms, at `1`, at the underflow threshold and at the overflow threshold;
  for the narrowing `fcvt`, source values at the destination's midpoints
  (normal, subnormal, underflow and overflow thresholds) and their
  neighbours (`cvtBoundaryArgsFor`); for the float-to-integer conversions,
  halfway values and the values around each integer bound
  (`toIntBoundaryArgs`);
* `intCorpus` for `scvtf`/`ucvtf`, with random upper halves for the `W`
  forms (which read only bits 31:0);
* seeded random operands biased towards interesting exponents, few
  significant bits (exact and halfway results), and second operands near
  the first (cancellation, rounding boundaries).

A fraction of the commands start from a nonzero FPSR (a random subset of
`IOC DZC OFC UFC IXC IDC`), so that accumulation is checked.
-/
namespace HardwareFloatTest.A64

open HardwareFloatTest

/-- The width mask of a kind. -/
def AKind.mask (k : AKind) : Nat := 2 ^ k.width - 1

/-- A random floating-point operand of layout `f`, at its width. -/
def randFloatA (f : RawFmt) (g : Rng) : Nat × Rng :=
  let (x, g) := randFloat f g
  (x.toNat % 2 ^ f.width, g)

/-- A random operand of kind `k`.  `W` operands get random upper halves
half of the time (the instruction reads only bits 31:0). -/
def randOperandA (k : AKind) (g : Rng) : Nat × Rng :=
  match k.raw? with
  | some f => randFloatA f g
  | none =>
    match k with
    | .w =>
      let (v, g) := randInt 32 g
      let (hi, g) := g.next
      let (sel, g) := g.below 2
      (v.toNat + (if sel == 0 then (hi.toNat % 2 ^ 32) * 2 ^ 32 else 0), g)
    | .x => let (v, g) := randInt 64 g; (v.toNat, g)
    | _ => (0, g)

/-- Random operands for an op; for two- and three-operand ops the second
operand is sometimes derived from the first (cancellation, nearby values). -/
def randOperandsA (op : AOp) (g : Rng) : (Nat × Nat × Nat) × Rng :=
  let (a, g) := randOperandA op.src g
  let (b, g) := randOperandA op.src g
  let (c, g) := randOperandA op.src g
  let (sel, g) := g.below 4
  let (d, g) := g.below 8
  if op.arity < 2 then ((a, 0, 0), g) else
  let w := op.src.width
  let sign := 2 ^ (w - 1)
  let b := if sel == 0 then (a ^^^ (d ||| sign)) % 2 ^ w     -- near -a
    else if sel == 1 then (a + d + 2 ^ w - 4) % 2 ^ w          -- near a
    else b
  ((a, b, if op.arity ≥ 3 then c else 0), g)

/-- A random starting FPSR: zero three times in four, otherwise a random
subset of the cumulative flags `IOC DZC OFC UFC IXC IDC`. -/
def randFpsr (g : Rng) : Nat × Rng :=
  let (sel, g) := g.below 4
  let (bits, g) := g.next
  (if sel == 0 then bits.toNat &&& 0x9F else 0, g)

/-- Narrowing `fcvt` sources: values of the source layout `s` at the
destination layout `t`'s midpoints and thresholds, and their neighbours,
both signs (the generalisation of `cvtBoundaryArgs`). -/
def cvtBoundaryArgsFor (t s : RawFmt) : List Nat :=
  let u := t.u
  let qs : List Rat := [1 + u / 2, 1 + 3 * u / 2, t.minNormal * (1 - u / 2),
    t.minNormal * (1 + u / 2), t.minSub / 2, 3 * t.minSub / 2, 11 * t.minSub / 2,
    t.maxFinite + t.ulpQ t.maxFinite / 2, pow2Q (t.emax + 1), t.minNormal - t.minSub,
    t.minNormal, t.maxFinite]
  qs.flatMap fun q => (s.nbrsQ q).flatMap fun x => [x.toNat, (s.negBits x).toNat]

/-- Narrowing `fcvt` sources for the alternative half format (`AHP`, the
binade `[2^16, 2^17)` is normal): the source layout `s`'s values at the
IEEE half overflow threshold `2^16 (1 - 2^-12)`, at `2^16`, at the first
midpoint above it, at the AHP largest magnitude `2^17 (1 - 2^-10)`, at the
AHP overflow threshold `2^17 (1 - 2^-11)` and at `2^17`, and their
neighbours, both signs. -/
def ahpBoundaryArgs (s : RawFmt) : List Nat :=
  let u : Rat := pow2Q (-10)
  let qs : List Rat := [pow2Q 16 * (1 - u / 4), pow2Q 16, pow2Q 16 * (1 + u / 2),
    pow2Q 17 * (1 - u), pow2Q 17 * (1 - u / 2), pow2Q 17]
  qs.flatMap fun q => (s.nbrsQ q).flatMap fun x => [x.toNat, (s.negBits x).toNat]

/-- Float-to-integer sources: halfway and quarter values, and the values
around `2^31`, `2^32`, `2^63` and `2^64` (each bound, `± 1/2`, and the
neighbours of each), both signs. -/
def toIntBoundaryArgs (f : RawFmt) : List Nat :=
  let base : List Rat := [1 / 4, 1 / 2, 3 / 4, 1, 3 / 2, 5 / 2, 7 / 2]
  let bounds : List Rat := ([31, 32, 63, 64] : List Int).flatMap fun k =>
    let b := pow2Q k
    [b - 1, b - 1 / 2, b, b + 1 / 2, b + 1]
  ((base ++ bounds).flatMap fun q => f.nbrsQ q).flatMap fun x => [x.toNat, (f.negBits x).toNat]

/-- Round-to-integral sources: the float-to-integer boundaries
(`toIntBoundaryArgs`), and the values around `2^(p-1)` and `2^p` (the
binades where the spacing reaches 1 and 2), both signs. -/
def frintBoundaryArgs (f : RawFmt) : List Nat :=
  toIntBoundaryArgs f ++
    ([pow2Q (f.p - 1 : Nat), pow2Q f.p] : List Rat).flatMap fun q =>
      (f.nbrsQ q).flatMap fun x => [x.toNat, (f.negBits x).toNat]

/-- The corpus of a kind. -/
def corpusA (k : AKind) : List Nat :=
  match k.raw? with
  | some f => (floatCorpus f).map (·.toNat)
  | none => match k with
    | .w => (intCorpus 32).map (·.toNat) ++ [0xFFFFFFFF80000000, 0x123456789ABCDEF0]
    | .x => (intCorpus 64).map (·.toNat)
    | _ => []

/-- The boundary kind of an arithmetic mnemonic (`boundaryOps`). -/
def boundaryKind (mn : String) : String :=
  match mn with
  | "fadd" => "add" | "fsub" => "sub" | "fmul" | "fnmul" => "mul" | "fdiv" => "div"
  | "fsqrt" => "sqrt" | "fmadd" | "fmsub" | "fnmadd" | "fnmsub" => "fma"
  | _ => ""

/-- All corpus commands of an op under FPCR `fpcr`. -/
def corpusCmdsA (op : AOp) (fpcr : Nat) : Array Cmd := Id.run do
  let cs := corpusA op.src
  let mut out : Array Cmd := #[]
  match op.arity with
  | 1 => for a in cs do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
  | 2 => for a in cs do for b in cs do out := out.push ⟨op.name, fpcr, a, b, 0, 0⟩
  | _ =>
    let small := cs.filter (fun x => (cs.idxOf x) % 3 == 0)
    for a in small do for b in small do for c in small do
      out := out.push ⟨op.name, fpcr, a, b, c, 0⟩
    if let some f := op.src.raw? then
      for (a, b, c) in fmaNaNCorpus f do out := out.push ⟨op.name, fpcr, a.toNat, b.toNat, c.toNat, 0⟩
  -- constructed boundary cases
  if let some f := op.src.raw? then
    let kind := boundaryKind op.mn
    if kind != "" then
      for (a, b, c) in boundaryOps f kind do
        out := out.push ⟨op.name, fpcr, a.toNat, if op.arity ≥ 2 then b.toNat else 0,
          if op.arity ≥ 3 then c.toNat else 0, 0⟩
    if op.mn == "fcvt" then
      if let some t := op.dst.raw? then
        if t.width < f.width then
          for a in cvtBoundaryArgsFor t f do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
          if op.dst == .h then
            for a in ahpBoundaryArgs f do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
    if op.dst == .w || op.dst == .x then
      for a in toIntBoundaryArgs f do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
    if op.mn.startsWith "frint" then
      for a in frintBoundaryArgs f do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
  if op.mn == "bfcvt" then
    for a in cvtBoundaryArgsFor ⟨8, 8⟩ ⟨8, 24⟩ do out := out.push ⟨op.name, fpcr, a, 0, 0, 0⟩
  return out

end HardwareFloatTest.A64

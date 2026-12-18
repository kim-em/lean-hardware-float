/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# The wide division and square-root kernels (block `f128-divsqrt`)

`IEEEFloat.Fast.N.divCompress` and `IEEEFloat.Fast.N.sqrtPosN`
(`IEEEFloat/Fast/NatDiv.lean`, `IEEEFloat/Fast/NatSqrt.lean`), compiled,
against the reference rounding `Ref.roundBitsP` of the exact quotient and
the reference square root `Ref.sqrtPosP`, bits and flags, in all six
rounding modes and under four policies (x86: tininess after rounding;
binary128 `f128Policy`: before rounding; before rounding with exact-tiny
underflow; after rounding with output flushing):

* exhaustively on small formats: every pair of significands (zero
  included for the dividend) at every exponent from below the subnormal
  range to above overflow, and every positive finite encoding (the square
  root), plus a format (`⟨2, 5⟩`, `emin = 0`) where the square-root
  kernel's fast path does not apply and it falls back to the reference;
* on random binary128 operands from a fixed seed: significands of random
  length (normal and subnormal), exponents across the whole range for the
  quotient, random encodings, exact squares and the extremes for the square
  root, where the fast path must always be taken (`sqrtOk_of`).

`bench` (run by `lake -d tests exe bench <n> f128-kernels`) measures both kernels on
random binary128 operands.
-/

namespace HardwareFloatTest.F128DivSqrt

open IEEEFloat.Fast.N

def modes : List RoundingMode := [.nearestEven, .nearestAway, .towardZero, .up, .down, .odd]

def policies : List (String × Policy) :=
  [("x86", X86Float.x86Policy), ("f128", AArch64Float.F128.f128Policy),
   ("before+exactTiny", { X86Float.x86Policy with tininess := .beforeRounding, exactTinyUnderflow := true }),
   ("flushOutput", { X86Float.x86Policy with flushOutput := fun _ => some { underflow := true, precision := true } })]

def showR {f : Format} (r : Bits f × Flags) : String := s!"{r.1.toHex} {IEEEFloat.Flags.toNat r.2}"

/-- A random number of `len` bits at most. -/
def randBits (g : Rng) (len : Nat) : Nat × Rng :=
  let (hi, g) := g.next
  let (lo, g) := g.next
  ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ len, g)

/-- Returns (checks, failures). -/
def check (maxReport : Nat := 20) : IO (Nat × Nat) := do
  IO.println "wide division and square-root kernels against Ref"
  let checked ← IO.mkRef 0
  let bad ← IO.mkRef 0
  let report (msg : String) : IO Unit := do
    bad.modify (· + 1)
    if (← bad.get) ≤ maxReport then IO.println s!"  MISMATCH {msg}"
  -- the quotient on small formats, exhaustively
  for f in [Format.tiny33, (⟨3, 5⟩ : Format), (⟨2, 4⟩ : Format)] do
    let kLo : Int := f.emin - f.fracBits - f.p - 3
    let kHi : Int := f.emax + 3
    for (pn, P) in policies do
      for rm in modes do
        for neg in [false, true] do
          for mx in [0:2 ^ f.p] do
            for my in [1:2 ^ f.p] do
              for i in [0:(kHi - kLo).toNat + 1] do
                let k := kLo + i
                for pp in [f.p, f.p + 3] do
                  let c := divCompress pp mx my k
                  let a := Ref.roundBitsP P f rm neg mx my k
                  let b := Ref.roundBitsP P f rm neg c.1 1 c.2
                  checked.modify (· + 1)
                  if a != b then
                    report s!"div {repr f} {pn} {repr rm} {neg} {mx}/{my}*2^{k} p={pp}: {showR a} vs {showR b}"
  -- the square root on small formats, every positive finite encoding, and
  -- arbitrary significands
  for f in [Format.tiny33, (⟨3, 5⟩ : Format), (⟨4, 3⟩ : Format), (⟨2, 5⟩ : Format)] do
    for (pn, P) in policies do
      for rm in modes do
        for be in [0:f.maxBExp] do
          for m in [0:2 ^ f.fracBits] do
            if be == 0 && m == 0 then continue
            let v : Value f := .finite false be m
            let a := sqrtPosN P f rm v.sig v.qexp
            let b := Ref.sqrtPosP P f rm v.sig v.qexp
            checked.modify (· + 1)
            if a != b then report s!"sqrt {repr f} {pn} {repr rm} be={be} m={m}: {showR a} vs {showR b}"
        for sig in [0:3 * 2 ^ f.p] do
          for i in [0:24] do
            let qexp : Int := (i : Int) - 16
            let a := sqrtPosN P f rm sig qexp
            let b := Ref.sqrtPosP P f rm sig qexp
            checked.modify (· + 1)
            if a != b then report s!"sqrt {repr f} {pn} {repr rm} {sig}*2^{qexp}: {showR a} vs {showR b}"
  -- binary128, random
  let f := Format.binary128
  let mut g := Rng.ofSeed (Rng.deriveSeed 2026 "f128-divsqrt")
  let mut fastMiss := 0
  for (pn, P) in policies do
    for rm in modes do
      for _ in [0:300] do
        let (lx, g1) := g.below 114
        let (ly, g2) := g1.below 114
        let (mx, g3) := randBits g2 lx
        let (my, g4) := randBits g3 ly
        let (kk, g5) := g4.below (f.emax - f.emin + 2 * f.p + 260).toNat
        let (sg, g6) := g5.below 2
        g := g6
        let my := my + 1
        -- exponents from far below the subnormal range to far above overflow
        let k : Int := f.emin - 2 * f.p - 130 + kk
        let neg := sg == 1
        let c := divCompress f.p mx my k
        let a := Ref.roundBitsP P f rm neg mx my k
        let b := Ref.roundBitsP P f rm neg c.1 1 c.2
        checked.modify (· + 1)
        if a != b then report s!"div binary128 {pn} {repr rm} {mx}/{my}*2^{k}: {showR a} vs {showR b}"
      for i in [0:300] do
        let (be, g1) := g.below f.maxBExp
        let (m, g2) := randBits g1 f.fracBits
        let (mm, g3) := randBits g2 56
        let (qe, g4) := g3.below 32000
        g := g4
        -- random encodings (every fourth one subnormal), the extremes, exact squares
        let (be, m) := if i % 4 == 1 then (0, m) else if i == 0 then (0, 1)
          else if i == 2 then (f.maxBExp - 1, 2 ^ f.fracBits - 1) else if i == 4 then (0, 2 ^ f.fracBits - 1)
          else (be, m)
        let (sig, qexp) : Nat × Int :=
          if i % 4 == 3 then ((mm + 1) * (mm + 1), 2 * ((qe : Int) - 16000))
          else
            let v : Value f := .finite false be m
            (v.sig, v.qexp)
        if be == 0 && m == 0 && i % 4 != 3 then continue
        if i % 4 != 3 then
          if !sqrtOk f sig qexp then fastMiss := fastMiss + 1
        let a := sqrtPosN P f rm sig qexp
        let b := Ref.sqrtPosP P f rm sig qexp
        checked.modify (· + 1)
        if a != b then report s!"sqrt binary128 {pn} {repr rm} {sig}*2^{qexp}: {showR a} vs {showR b}"
  if fastMiss != 0 then report s!"sqrt binary128: {fastMiss} finite operands missed the fast path"
  let n ← checked.get
  let k ← bad.get
  IO.println s!"  {n} checks, {k} mismatches"
  return (n, k)

/-- Throughput of the kernels on random binary128 operands, `n` calls each:
`divCompress` alone, `divCompress` followed by the reference rounding
`Ref.roundBitsP` of `c · 2^j` (no fast rounding core here), the reference
rounding of the exact quotient (for comparison), `Nat.sqrt` of a radicand
of 225 or 226 bits, and `sqrtPosN` (root, remainder, direction and
encoding) against `Ref.sqrtPosP`.  Returns `(name, ops/s)`. -/
def bench (n : Nat) : IO (Array (String × Float)) := do
  let f := Format.binary128
  let P := AArch64Float.F128.f128SqrtPolicy
  let mut g := Rng.ofSeed (Rng.deriveSeed 7 "f128-bench")
  let mut ops : Array (Nat × Nat × Int) := #[]
  for _ in [0:4096] do
    let (a, g1) := randBits g 112
    let (b, g2) := randBits g1 112
    let (e, g3) := g2.below 2000
    g := g3
    ops := ops.push (2 ^ 112 + a, 2 ^ 112 + b, (e : Int) - 1000 - 112)
  let time (name : String) (op : Nat × Nat × Int → UInt64) : IO (String × Float) := do
    let t0 ← IO.monoNanosNow
    let mut acc : UInt64 := 0
    for i in [0:n] do
      acc := acc ^^^ op ops[i % ops.size]!
    let t1 ← IO.monoNanosNow
    let rate := n.toFloat / ((t1 - t0).toFloat / 1e9)
    IO.println s!"{name}: {rate.round} ops/s (checksum {acc})"
    return (name, rate)
  let h (r : Bits f × Flags) : UInt64 := r.1.toNat.toUInt64 ^^^ (IEEEFloat.Flags.toNat r.2).toUInt64
  let rm := RoundingMode.nearestEven
  let r1 ← time "f128 divCompress" fun (a, b, k) => (divCompress f.p a b k).1.toUInt64
  let r2 ← time "f128 divCompress + Ref.roundBitsP" fun (a, b, k) =>
    let c := divCompress f.p a b k
    h (Ref.roundBitsP P f rm false c.1 1 c.2)
  let r3 ← time "f128 Ref.roundBitsP of the quotient" fun (a, b, k) => h (Ref.roundBitsP P f rm false a b k)
  let r4 ← time "f128 Nat.sqrt (225/226-bit)" fun (a, _, k) =>
    (Nat.sqrt (a <<< (112 + (k % 2).toNat))).toUInt64
  let r5 ← time "f128 sqrtPosN" fun (a, _, k) => h (sqrtPosN P f rm a k)
  let r6 ← time "f128 Ref.sqrtPosP" fun (a, _, k) => h (Ref.sqrtPosP P f rm a k)
  return #[r1, r2, r3, r4, r5, r6]

end HardwareFloatTest.F128DivSqrt

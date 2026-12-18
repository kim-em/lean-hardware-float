/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import AArch64Float
import HardwareFloatTest.Rng

open IEEEFloat

/-!
# 128-bit integer to float conversions (block `int128`)

`F32`/`F64` `ofInt128`/`ofUInt128` (x86 and AArch64, with the `…With` forms)
and the C views' wrappers, compiled (so through their `@[csimp]` hooks, the
fast kernel `IEEEFloat.Fast.ofNatMagW`), against

* the reference implementation (`Ref.ofInt`, exact `Nat` arithmetic and no
  shared code with the kernel's sticky compression), in all six rounding
  modes (x86) and the four FPCR modes (AArch64), bits and flags;
* the specification (`Spec.ofInt`, rational arithmetic), round to nearest
  even, on the boundary corpus;
* the binary32 overflow boundary stated by
  `X86Float.C.Single.ofUInt128_finite_iff` and its neighbours, as explicit
  bits and flags, and the two candidate domain predicates on it.

The operands are a boundary corpus (powers of two and their neighbours, the
round-to-nearest ties of both formats at every width, `FLT_MAX`, the
overflow threshold `2^128 - 2^103` and their neighbours, the signed extremes)
and random operands of random bit length from a fixed seed.  Part of
`lake -d tests test`.  `tests/int128` holds a C oracle (the compiler's own
`__int128` conversions) run by `lake -d tests exe int128oracle` (CI).
-/

namespace HardwareFloatTest.Int128Test

def two128 : Nat := 2 ^ 128
def fltMax : Nat := 2 ^ 128 - 2 ^ 104
def bound : Nat := 2 ^ 128 - 2 ^ 103

/-- The boundary corpus, as 128-bit patterns. -/
def corpus : List Nat := Id.run do
  let mut xs : List Nat := [0, 1, 2, 3, fltMax - 1, fltMax, fltMax + 1, fltMax + 2 ^ 102,
    bound - 2, bound - 1, bound, bound + 1, two128 - 1, two128 - 2, 2 ^ 127 - 1, 2 ^ 127,
    2 ^ 127 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 63, 2 ^ 63 - 1, 2 ^ 63 + 1]
  for k in [0:128] do
    let p := 2 ^ k
    xs := xs ++ [p, p - 1, p + 1, two128 - p, (two128 - p) - 1]
    -- ties and their neighbours at 24 and 53 bits of precision: `2^k + 2^(k-p)`
    for prec in [24, 53] do
      if k ≥ prec then
        let half := 2 ^ (k - prec)
        for base in [p, p + 2 * half, two128 - p - half] do
          xs := xs ++ [base + half, base + half - 1, base + half + 1]
  return xs.filter (· < two128)

def randoms (seed : UInt64) (n : Nat) : List Nat := Id.run do
  let mut g := Rng.ofSeed (Rng.deriveSeed seed "int128")
  let mut xs : List Nat := []
  for _ in [0:n] do
    let (len, g1) := g.below 129
    let (hi, g2) := g1.next
    let (lo, g3) := g2.next
    g := g3
    xs := ((hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ len) :: xs
  return xs

def bv (n : Nat) : BitVec 128 := BitVec.ofNat 128 n

def showR {w : Nat} (r : BitVec w × Flags) : String := s!"{r.1.toHex} {IEEEFloat.Flags.toNat r.2}"
def showR32 (r : F32 × Flags) : String := showR (r.1.toBits, r.2)
def showR64 (r : F64 × Flags) : String := showR (r.1.toBits, r.2)

def x86Modes : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]
def a64Modes : List AArch64Float.RMode := [.rn, .rp, .rm, .rz]

/-- Returns (checks, failures). -/
def check : IO (Nat × Nat) := do
  IO.println "128-bit integer conversions against Ref, Spec and the overflow boundary"
  let mut checked := 0
  let mut bad := 0
  let fail := fun (msg : String) (bad : Nat) => do
    if bad < 10 then IO.println s!"FAIL {msg}"
  let xs := corpus ++ randoms 1 3000
  -- compiled API against the reference, every mode
  for n in xs do
    let x := bv n
    for rm in x86Modes do
      let cases : List (String × String × String) :=
        [("x86 F32.ofUInt128With", showR32 (X86Float.F32.ofUInt128With rm x),
            showR (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary32 rm (x.toNat : Int))),
         ("x86 F32.ofInt128With", showR32 (X86Float.F32.ofInt128With rm x),
            showR (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary32 rm x.toInt)),
         ("x86 F64.ofUInt128With", showR64 (X86Float.F64.ofUInt128With rm x),
            showR (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary64 rm (x.toNat : Int))),
         ("x86 F64.ofInt128With", showR64 (X86Float.F64.ofInt128With rm x),
            showR (IEEEFloat.Ref.ofInt X86Float.x86Policy Format.binary64 rm x.toInt))]
      for (name, got, want) in cases do
        checked := checked + 1
        if got != want then fail s!"{name} {repr rm} {x.toHex}: {got}, expected {want}" bad; bad := bad + 1
    for rmode in a64Modes do
      let env : AArch64Float.Env := { rmode }
      let P := AArch64Float.aarch64Policy env
      let cases : List (String × String × String) :=
        [("a64 F32.ofUInt128With", showR32 (AArch64Float.F32.ofUInt128With env.mode x),
            showR (IEEEFloat.Ref.ofInt P Format.binary32 env.mode (x.toNat : Int))),
         ("a64 F32.ofInt128With", showR32 (AArch64Float.F32.ofInt128With env.mode x),
            showR (IEEEFloat.Ref.ofInt P Format.binary32 env.mode x.toInt)),
         ("a64 F64.ofUInt128With", showR64 (AArch64Float.F64.ofUInt128With env.mode x),
            showR (IEEEFloat.Ref.ofInt P Format.binary64 env.mode (x.toNat : Int))),
         ("a64 F64.ofInt128With", showR64 (AArch64Float.F64.ofInt128With env.mode x),
            showR (IEEEFloat.Ref.ofInt P Format.binary64 env.mode x.toInt))]
      for (name, got, want) in cases do
        checked := checked + 1
        if got != want then fail s!"{name} {repr rmode} {x.toHex}: {got}, expected {want}" bad; bad := bad + 1
    -- the default projections and the C views are the nearest-even results
    let projs : List (String × Nat × Nat) :=
      [("x86 F32.ofUInt128", (X86Float.F32.ofUInt128 x).toBits.toNat, (X86Float.F32.ofUInt128With .nearestEven x).1.toBits.toNat),
       ("x86 F32.ofInt128", (X86Float.F32.ofInt128 x).toBits.toNat, (X86Float.F32.ofInt128With .nearestEven x).1.toBits.toNat),
       ("x86 F64.ofUInt128", (X86Float.F64.ofUInt128 x).toBits.toNat, (X86Float.F64.ofUInt128With .nearestEven x).1.toBits.toNat),
       ("x86 F64.ofInt128", (X86Float.F64.ofInt128 x).toBits.toNat, (X86Float.F64.ofInt128With .nearestEven x).1.toBits.toNat),
       ("x86 C.Single.ofUInt128", (X86Float.C.Single.ofUInt128 x).toBits.toNat, (X86Float.F32.ofUInt128 x).toBits.toNat),
       ("x86 C.Single.ofInt128", (X86Float.C.Single.ofInt128 x).toBits.toNat, (X86Float.F32.ofInt128 x).toBits.toNat),
       ("x86 C.Double.ofUInt128", (X86Float.C.Double.ofUInt128 x).toBits.toNat, (X86Float.F64.ofUInt128 x).toBits.toNat),
       ("x86 C.Double.ofInt128", (X86Float.C.Double.ofInt128 x).toBits.toNat, (X86Float.F64.ofInt128 x).toBits.toNat),
       ("a64 C.Single.ofUInt128", (AArch64Float.C.Single.ofUInt128 x).toBits.toNat, (X86Float.F32.ofUInt128 x).toBits.toNat),
       ("a64 C.Single.ofInt128", (AArch64Float.C.Single.ofInt128 x).toBits.toNat, (X86Float.F32.ofInt128 x).toBits.toNat),
       ("a64 C.Double.ofUInt128", (AArch64Float.C.Double.ofUInt128 x).toBits.toNat, (X86Float.F64.ofUInt128 x).toBits.toNat),
       ("a64 C.Double.ofInt128", (AArch64Float.C.Double.ofInt128 x).toBits.toNat, (X86Float.F64.ofInt128 x).toBits.toNat),
       ("a64 F32.ofUInt128", (AArch64Float.F32.ofUInt128 x).toBits.toNat, (X86Float.F32.ofUInt128 x).toBits.toNat),
       ("a64 F64.ofInt128", (AArch64Float.F64.ofInt128 x).toBits.toNat, (X86Float.F64.ofInt128 x).toBits.toNat)]
    for (name, got, want) in projs do
      checked := checked + 1
      if got != want then fail s!"{name} {x.toHex}: {got}, expected {want}" bad; bad := bad + 1
  -- the specification (rational arithmetic), nearest even, on the corpus
  for n in corpus do
    let x := bv n
    let cases : List (String × String × String) :=
      [("spec F32 unsigned", showR32 (X86Float.F32.ofUInt128With .nearestEven x),
          showR (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven (x.toNat : Int))),
       ("spec F32 signed", showR32 (X86Float.F32.ofInt128With .nearestEven x),
          showR (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary32 .nearestEven x.toInt)),
       ("spec F64 unsigned", showR64 (X86Float.F64.ofUInt128With .nearestEven x),
          showR (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven (x.toNat : Int))),
       ("spec F64 signed", showR64 (X86Float.F64.ofInt128With .nearestEven x),
          showR (IEEEFloat.Spec.ofInt X86Float.x86Policy Format.binary64 .nearestEven x.toInt))]
    for (name, got, want) in cases do
      checked := checked + 1
      if got != want then fail s!"{name} {x.toHex}: {got}, expected {want}" bad; bad := bad + 1
  -- the binary32 overflow boundary of `unsigned __int128`: bits, flags, and
  -- the two candidate domain predicates (in range, rounds finite)
  let pe : Nat := 32
  let oepe : Nat := 8 + 32
  let boundary : List (String × Nat × Nat × Nat × Bool × Bool) :=
    [("FLT_MAX", fltMax, 0x7F7FFFFF, 0, true, true),
     ("FLT_MAX + 1", fltMax + 1, 0x7F7FFFFF, pe, false, true),
     ("FLT_MAX + 2^102", fltMax + 2 ^ 102, 0x7F7FFFFF, pe, false, true),
     ("2^128 - 2^103 - 1", bound - 1, 0x7F7FFFFF, pe, false, true),
     ("2^128 - 2^103", bound, 0x7F800000, oepe, false, false),
     ("2^128 - 2^103 + 1", bound + 1, 0x7F800000, oepe, false, false),
     ("2^128 - 1", two128 - 1, 0x7F800000, oepe, false, false),
     ("FLT_MAX - 1", fltMax - 1, 0x7F7FFFFF, pe, true, true),
     ("2^127", 2 ^ 127, 0x7F000000, 0, true, true)]
  for (name, n, bits, fl, inRange, finite) in boundary do
    let x := bv n
    let r := X86Float.F32.ofUInt128With .nearestEven x
    let ra := AArch64Float.F32.ofUInt128With .nearestEven x
    let got := (r.1.toBits.toNat, IEEEFloat.Flags.toNat r.2, ra.1.toBits.toNat, IEEEFloat.Flags.toNat ra.2,
      IEEEFloat.C.Single.ofUInt128InRange x, IEEEFloat.C.Single.ofUInt128RoundsFinite x,
      IEEEFloat.C.Single.ofUInt128InRange x, IEEEFloat.C.Single.ofUInt128RoundsFinite x,
      IEEEFloat.C.Single.isfinite (X86Float.C.Single.ofUInt128 x))
    checked := checked + 1
    if got != (bits, fl, bits, fl, inRange, finite, inRange, finite, finite) then
      fail s!"boundary {name}: {repr got}" bad; bad := bad + 1
  -- signed extremes are finite in both formats
  for n in [2 ^ 127, two128 - 1, 2 ^ 127 - 1] do
    let x := bv n
    checked := checked + 1
    if !(IEEEFloat.C.Single.isfinite (X86Float.C.Single.ofInt128 x) &&
        IEEEFloat.C.Double.isfinite (X86Float.C.Double.ofInt128 x) &&
        IEEEFloat.C.Double.isfinite (X86Float.C.Double.ofUInt128 x)) then
      fail s!"signed or double {x.toHex} not finite" bad; bad := bad + 1
  -- `(float) -2^127` is `-2^127`, `(double) (2^128 - 1)` is `2^128`
  checked := checked + 1
  if (X86Float.C.Single.ofInt128 (bv (2 ^ 127))).toBits.toNat != 0xFF000000 ||
      (X86Float.C.Double.ofUInt128 (bv (two128 - 1))).toBits.toNat != 0x47F0000000000000 then
    fail "-2^127 or 2^128 - 1" bad; bad := bad + 1
  IO.println s!"  {checked} checked, {bad} failures"
  return (checked, bad)

end HardwareFloatTest.Int128Test

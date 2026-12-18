/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.Gen
import HardwareFloatTest.Bench
import HardwareFloatTest.Fault

/-!
# Ordinary-C float to integer at the integer boundaries

The compiled `toInt32?`, `toInt64?`, `toUInt32?`, `toUInt64?` of the x86 API
(`X86Float.F32`/`F64`) and of the C view (`IEEEFloat.C.Double`/`Single`, which
both architectures export), all of which run
`IEEEFloat.Fast.toIntOptU` through `@[csimp]` hooks, against the
specification `IEEEFloat.Spec.toInt?` (which has no hook), on:

* `±0`, the smallest and largest subnormals, the smallest normal, `±0.5`,
  `±1`, quiet and signalling NaNs of both signs, `±∞`;
* for every bound `N` of the four ranges (`-2^31`, `2^31`, `2^32`, `-2^63`,
  `2^63`, `2^64`), the encodings of `±N`, `±(N - 1)` and `±(N + 1)` (where
  representable, else the nearest value), and the encodings next to each
  (one ulp below and above): the values just inside and just outside each
  range;
* the edge-case corpus and random operands.

The Annex F unsigned conversions `C.Double`/`C.Single.toUInt32AnnexF` and
`toUInt64AnnexF` are checked on the same operands against the generic
`X86Float.C.toUIntAnnexF` (which has no hook), with known answers
(`knownAnnexF`).

Known answers pin a few of these (`known`), and `#guard`s check them at
build time.  `--fault ulp` adds one to every defined result of the compiled
functions (not of the specification), which the block must detect.  Part of `lake -d tests test` (block `toint`).
-/

namespace HardwareFloatTest.ToIntEdge

open IEEEFloat

/-- The specification forms, rendered. -/
def specStr (f : Format) (a : Bits f) : String :=
  s!"{(Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt |>.map (·.toInt)} \
    {(Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt |>.map (·.toInt)} \
    {(Spec.toInt? f 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat) |>.map (·.toNat)} \
    {(Spec.toInt? f 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat) |>.map (·.toNat)}"

/-- The four results, rendered; `ulp` (fault injection, `--fault ulp`) adds one
to each defined result first. -/
def render (a : Option Int32) (b : Option Int64) (c : Option UInt32) (d : Option UInt64)
    (ulp : Bool := false) : String :=
  let (a, b, c, d) := if ulp then (a.map (· + 1), b.map (· + 1), c.map (· + 1), d.map (· + 1))
    else (a, b, c, d)
  s!"{a.map (·.toInt)} {b.map (·.toInt)} {c.map (·.toNat)} {d.map (·.toNat)}"

def x86F64 (a' : BitVec 64) (ulp : Bool := false) : String :=
  let a := IEEEFloat.F64.ofBits a'
  render (X86Float.F64.toInt32? a) (X86Float.F64.toInt64? a) (X86Float.F64.toUInt32? a) (X86Float.F64.toUInt64? a) ulp
def x86F32 (a' : BitVec 32) (ulp : Bool := false) : String :=
  let a := IEEEFloat.F32.ofBits a'
  render (X86Float.F32.toInt32? a) (X86Float.F32.toInt64? a) (X86Float.F32.toUInt32? a) (X86Float.F32.toUInt64? a) ulp
def cD (a' : BitVec 64) (ulp : Bool := false) : String :=
  let a := IEEEFloat.F64.ofBits a'
  render (IEEEFloat.C.Double.toInt32? a) (IEEEFloat.C.Double.toInt64? a) (IEEEFloat.C.Double.toUInt32? a)
    (IEEEFloat.C.Double.toUInt64? a) ulp
def cS (a' : BitVec 32) (ulp : Bool := false) : String :=
  let a := IEEEFloat.F32.ofBits a'
  render (IEEEFloat.C.Single.toInt32? a) (IEEEFloat.C.Single.toInt64? a) (IEEEFloat.C.Single.toUInt32? a)
    (IEEEFloat.C.Single.toUInt64? a) ulp

/-- The encoding of `±2^k` (`k` within the normal range). -/
def pow2 (e fb : Nat) (neg : Bool) (k : Nat) : UInt64 :=
  let bias := 2 ^ (e - 1) - 1
  ((if neg then 1 else 0) <<< (e + fb).toUInt64) ||| ((bias + k).toUInt64 <<< fb.toUInt64)

/-- The boundary operands of a format with `e` exponent and `fb` fraction
bits: `±2^k` for `k` in `31, 32, 63, 64`, the encodings within two ulps of
each, the integers next to the bounds that the format represents (by
`ofInt64`), the small values, NaNs and infinities. -/
def boundary (e fb : Nat) (ofInt : Int64 → UInt64) : List UInt64 := Id.run do
  let sgn : UInt64 := 1 <<< (e + fb).toUInt64
  let inf : UInt64 := ((1 <<< e.toUInt64) - 1) <<< fb.toUInt64
  let one := pow2 e fb false 0
  let half := one - (1 <<< fb.toUInt64)
  let small : List UInt64 :=
    [0, 1, (1 <<< fb.toUInt64) - 1, 1 <<< fb.toUInt64, half, half - 1, one, one - 1, one + 1,
      inf, inf + 1, inf ||| (1 <<< (fb - 1).toUInt64), inf - 1]
  let mut out : List UInt64 := small ++ small.map (· ||| sgn)
  for k in [31, 32, 63, 64] do
    for neg in [false, true] do
      let p := pow2 e fb neg k
      out := out ++ [p - 2, p - 1, p, p + 1, p + 2]
  for n in [2147483647, 2147483646, 4294967295, 4294967294, 9223372036854775807] do
    for v in [(n : Int), -n, -n - 1] do
      if v ≥ -(2 ^ 63) && v < 2 ^ 63 then
        let b := ofInt (Int64.ofInt v)
        out := out ++ [b - 1, b, b + 1]
  return out

def ofInt64 (n : Int64) : UInt64 := (X86Float.F64.ofInt64 n).bits
def ofInt32F (n : Int64) : UInt64 := (X86Float.F32.ofInt64 n).bits.toUInt64

/-- Operands of binary64 and binary32. -/
def operands64 : List UInt64 :=
  boundary 11 52 ofInt64 ++ floatCorpus ⟨11, 53⟩ ++ (randInputs .f64 2000 37).toList.map (·.1)
def operands32 : List UInt64 :=
  (boundary 8 23 ofInt32F ++ floatCorpus ⟨8, 24⟩ ++ (randInputs .f32 2000 37).toList.map (·.1)).map
    (· &&& 0xFFFFFFFF)

/-- Known answers (binary64): operand, then `toInt32? toInt64? toUInt32? toUInt64?`. -/
def known64 : List (UInt64 × String) := [
  (0x0000000000000000, "(some 0) (some 0) (some 0) (some 0)"),
  (0x8000000000000000, "(some 0) (some 0) (some 0) (some 0)"),
  (0x0000000000000001, "(some 0) (some 0) (some 0) (some 0)"),
  (0x800FFFFFFFFFFFFF, "(some 0) (some 0) (some 0) (some 0)"),
  (0xBFEFFFFFFFFFFFFF, "(some 0) (some 0) (some 0) (some 0)"),   -- -0.99…: truncates to 0
  (0xBFF0000000000000, "(some -1) (some -1) none none"),
  (0x41DFFFFFFFC00000, "(some 2147483647) (some 2147483647) (some 2147483647) (some 2147483647)"),
  (0x41E0000000000000, "none (some 2147483648) (some 2147483648) (some 2147483648)"),
  (0xC1E0000000000000, "(some -2147483648) (some -2147483648) none none"),
  (0xC1E0000000200000, "none (some -2147483649) none none"),
  (0xC1E00000001FFFFF, "(some -2147483648) (some -2147483648) none none"),  -- -2147483648.99…
  (0x41EFFFFFFFE00000, "none (some 4294967295) (some 4294967295) (some 4294967295)"),
  (0x41F0000000000000, "none (some 4294967296) none (some 4294967296)"),
  (0x43DFFFFFFFFFFFFF, "none (some 9223372036854774784) none (some 9223372036854774784)"),
  (0x43E0000000000000, "none none none (some 9223372036854775808)"),
  (0xC3E0000000000000, "none (some -9223372036854775808) none none"),
  (0xC3E0000000000001, "none none none none"),
  (0x43EFFFFFFFFFFFFF, "none none none (some 18446744073709549568)"),
  (0x43F0000000000000, "none none none none"),
  (0x7FF0000000000000, "none none none none"),
  (0xFFF0000000000000, "none none none none"),
  (0x7FF8000000000000, "none none none none"),
  (0x7FF0000000000001, "none none none none"),
  (0xFFF8000000000000, "none none none none")]

/-- Known answers (binary32). -/
def known32 : List (UInt64 × String) := [
  (0x00000000, "(some 0) (some 0) (some 0) (some 0)"),
  (0x80000000, "(some 0) (some 0) (some 0) (some 0)"),
  (0x007FFFFF, "(some 0) (some 0) (some 0) (some 0)"),
  (0xBF000000, "(some 0) (some 0) (some 0) (some 0)"),            -- -0.5
  (0x4EFFFFFF, "(some 2147483520) (some 2147483520) (some 2147483520) (some 2147483520)"),
  (0x4F000000, "none (some 2147483648) (some 2147483648) (some 2147483648)"),
  (0xCF000000, "(some -2147483648) (some -2147483648) none none"),
  (0xCF000001, "none (some -2147483904) none none"),
  (0x4F7FFFFF, "none (some 4294967040) (some 4294967040) (some 4294967040)"),
  (0x4F800000, "none (some 4294967296) none (some 4294967296)"),
  (0x5EFFFFFF, "none (some 9223371487098961920) none (some 9223371487098961920)"),
  (0x5F000000, "none none none (some 9223372036854775808)"),
  (0xDF000000, "none (some -9223372036854775808) none none"),
  (0x5F7FFFFF, "none none none (some 18446742974197923840)"),
  (0x5F800000, "none none none none"),
  (0x7F800000, "none none none none"),
  (0x7FC00000, "none none none none"),
  (0xFF800001, "none none none none")]

/-- An Annex F unsigned result and its flags, rendered. -/
def annexF {α : Type} [ToString α] (r : α × Flags) : String := s!"{r.1} {IEEEFloat.Flags.toNat r.2}"

/-- `X86Float.C.toUIntAnnexF w a`, rendered. -/
def annexFSpec (f : Format) (w : Nat) (a : Bits f) : String :=
  let r := X86Float.C.toUIntAnnexF w a
  s!"{r.1.toNat} {IEEEFloat.Flags.toNat r.2}"

/-- Known answers of `(uint32_t) d` and `(uint64_t) d` under Annex F: invalid
(flag 1) with all ones outside the range, inexact (flag 32) for a fraction. -/
def knownAnnexF : List (UInt64 × Nat × String) := [
  (0x41EFFFFFFFE00000, 32, "4294967295 0"),          -- 2^32 - 1
  (0x41EFFFFFFFF00000, 32, "4294967295 32"),         -- 2^32 - 0.5
  (0x41F0000000000000, 32, "4294967295 1"),          -- 2^32
  (0x41F0000000000000, 64, "4294967296 0"),
  (0xBFE0000000000000, 32, "0 32"),                  -- -0.5 truncates to 0
  (0x8000000000000000, 64, "0 0"),                   -- -0
  (0xBFF0000000000000, 64, "18446744073709551615 1"),  -- -1
  (0x43F0000000000000, 64, "18446744073709551615 1"),  -- 2^64
  (0x43EFFFFFFFFFFFFF, 64, "18446744073709549568 0"),  -- largest double below 2^64
  (0x7FF8000000000000, 32, "4294967295 1"),          -- NaN
  (0x7FF0000000000001, 64, "18446744073709551615 1"),  -- signalling NaN
  (0xFFF0000000000000, 32, "4294967295 1")]          -- -∞

/-- Returns (checks, failures). -/
def check (fault : FaultKind := .none) : IO (Nat × Nat) := do
  let u := fault == .ulp
  let mut checked := 0
  let mut failures := 0
  let report (what : String) (x : UInt64) (got want : String) : IO Unit :=
    IO.println s!"FAIL {what} 0x{String.ofList (Nat.toDigits 16 x.toNat)}: {got}, expected {want}"
  for x in operands64 do
    let a : BitVec 64 := x.toBitVec
    let want := specStr Format.binary64 a
    for (nm, got) in [("x86 F64", x86F64 a u), ("C double", cD a u)] do
      checked := checked + 1
      if got != want then failures := failures + 1; report nm x got want
  for x in operands32 do
    let a : BitVec 32 := x.toUInt32.toBitVec
    let want := specStr Format.binary32 a
    for (nm, got) in [("x86 F32", x86F32 a u), ("C float", cS a u)] do
      checked := checked + 1
      if got != want then failures := failures + 1; report nm x got want
  for (x, want) in known64 do
    let a : BitVec 64 := x.toBitVec
    for (nm, got) in [("spec binary64", specStr Format.binary64 a), ("x86 F64", x86F64 a u),
        ("C double", cD a u)] do
      checked := checked + 1
      if got != want then failures := failures + 1; report s!"known {nm}" x got want
  for (x, want) in known32 do
    let a : BitVec 32 := x.toUInt32.toBitVec
    for (nm, got) in [("spec binary32", specStr Format.binary32 a), ("x86 F32", x86F32 a u),
        ("C float", cS a u)] do
      checked := checked + 1
      if got != want then failures := failures + 1; report s!"known {nm}" x got want
  -- Annex F unsigned: the generic specification `X86Float.C.toUIntAnnexF` (compiled,
  -- no hook) against the `C.Double`/`C.Single` forms
  for x in operands64 do
    let a : BitVec 64 := x.toBitVec
    let v := IEEEFloat.F64.ofBits a
    for (w, got) in [(32, annexF (X86Float.C.Double.toUInt32AnnexF v)),
        (64, annexF (X86Float.C.Double.toUInt64AnnexF v))] do
      checked := checked + 1
      let want := annexFSpec Format.binary64 w a
      if got != want then failures := failures + 1; report s!"C double (uint{w}_t)" x got want
  for x in operands32 do
    let a : BitVec 32 := x.toUInt32.toBitVec
    let v := IEEEFloat.F32.ofBits a
    for (w, got) in [(32, annexF (X86Float.C.Single.toUInt32AnnexF v)),
        (64, annexF (X86Float.C.Single.toUInt64AnnexF v))] do
      checked := checked + 1
      let want := annexFSpec Format.binary32 w a
      if got != want then failures := failures + 1; report s!"C float (uint{w}_t)" x got want
  for (x, w, want) in knownAnnexF do
    checked := checked + 1
    let got := annexFSpec Format.binary64 w x.toBitVec
    if got != want then failures := failures + 1; report s!"known (uint{w}_t)" x got want
  IO.println s!"toInt? at the integer boundaries: {checked} checks, {failures} failures"
  return (checked, failures)

#guard x86F64 0x41E0000000000000#64 == "none (some 2147483648) (some 2147483648) (some 2147483648)"
#guard cD 0xC3E0000000000000#64 == "none (some -9223372036854775808) none none"
#guard cS 0x4F7FFFFF#32 == "none (some 4294967040) (some 4294967040) (some 4294967040)"
#guard x86F32 0x7FC00000#32 == "none none none none"

end HardwareFloatTest.ToIntEdge

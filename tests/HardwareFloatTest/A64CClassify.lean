/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import AArch64Float
import HardwareFloatTest.Gen
import HardwareFloatTest.Bench

open IEEEFloat

/-!
# Compiled A64 C-view classification

`signbit`, `isnan`, `isinf`, `isfinite`, `isnormal` and `fpclassify` of
`C.Double` and `C.Single` (`IEEEFloat.C.Double`/`Single`, the part of the
C view the AArch64 view shares), compiled through the hooks of
`IEEEFloat/C/Types.lean`, against the generic definitions
`IEEEFloat.C.signbit` … `C.fpclassify` at the format (which have no hook
and run on the decoded value), on the special-value corpus (signed zeros,
the subnormal/normal boundary, infinities, quiet and signalling NaNs) and
random operands; and the shared `FpCategory.toInt` and decided `NaNRel`
(`checkShared`).  Part of `lake -d tests test` (block `a64-classify`).
-/

namespace HardwareFloatTest.A64CClassify

open IEEEFloat AArch64Float

def showAll (sb nan inf fin nor : Bool) (cat : C.FpCategory) : String :=
  s!"{sb} {nan} {inf} {fin} {nor} {reprStr cat}"

/-- glibc's `FP_*` value of an encoding class (`FP_NAN = 0`,
`FP_INFINITE = 1`, `FP_ZERO = 2`, `FP_SUBNORMAL = 3`, `FP_NORMAL = 4`). -/
def fpValue : FpClass → Int
  | .qnan | .snan => 0 | .infinite => 1 | .zero => 2 | .subnormal => 3 | .normal => 4

/-- The shared C helpers: `FpCategory.toInt` of the compiled `fpclassify`
against glibc's values of the class, and the decided payload-agnostic
`NaNRel` against bit equality or both NaNs, on every pair of the binary32
edge corpus.  Returns (checks, failures). -/
def checkShared : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let xs := (floatCorpus ⟨8, 24⟩).map fun x => (BitVec.ofNat 32 x.toNat : Bits Format.binary32)
  for a in xs do
    checked := checked + 1
    if (C.Single.fpclassify (F32.ofBits a)).toInt != fpValue (Bits.cls (f := Format.binary32) a) then
      bad := bad + 1; IO.println s!"FAIL FpCategory.toInt {a.toNat}"
    for b in xs do
      checked := checked + 1
      let want := a == b || (Bits.isNaN (f := Format.binary32) a && Bits.isNaN (f := Format.binary32) b)
      if @decide _ (IEEEFloat.C.instDecidableNaNRel (f := Format.binary32) a b) != want then
        bad := bad + 1; IO.println s!"FAIL NaNRel {a.toNat} {b.toNat}"
  checked := checked + 1
  if (default : C.FpCategory) != .nan then bad := bad + 1; IO.println "FAIL FpCategory default"
  IO.println s!"shared C helpers (FpCategory.toInt, NaNRel): {checked} checked, {bad} failures"
  return (checked, bad)

/-- Returns (checks, failures). -/
def check : IO (Nat × Nat) := do
  let mut checked := 0
  let mut bad := 0
  let xs64 := floatCorpus ⟨11, 53⟩ ++ (randInputs .f64 2000 41).toList.map (·.1)
  let xs32 := (floatCorpus ⟨8, 24⟩ ++ (randInputs .f32 2000 41).toList.map (·.1)).map (· &&& 0xFFFFFFFF)
  for x in xs64 do
    let a : BitVec 64 := x.toBitVec
    let v : F64 := .ofBits a
    let got := showAll (C.Double.signbit v) (C.Double.isnan v) (C.Double.isinf v)
      (C.Double.isfinite v) (C.Double.isnormal v) (C.Double.fpclassify v)
    let want := showAll (C.signbit (f := Format.binary64) a) (C.isnan (f := Format.binary64) a)
      (C.isinf (f := Format.binary64) a) (C.isfinite (f := Format.binary64) a)
      (C.isnormal (f := Format.binary64) a) (C.fpclassify (f := Format.binary64) a)
    checked := checked + 6
    if got != want then bad := bad + 1; IO.println s!"FAIL C.Double {x}: {got}, expected {want}"
  for x in xs32 do
    let a : BitVec 32 := x.toUInt32.toBitVec
    let v : F32 := .ofBits a
    let got := showAll (C.Single.signbit v) (C.Single.isnan v) (C.Single.isinf v)
      (C.Single.isfinite v) (C.Single.isnormal v) (C.Single.fpclassify v)
    let want := showAll (C.signbit (f := Format.binary32) a) (C.isnan (f := Format.binary32) a)
      (C.isinf (f := Format.binary32) a) (C.isfinite (f := Format.binary32) a)
      (C.isnormal (f := Format.binary32) a) (C.fpclassify (f := Format.binary32) a)
    checked := checked + 6
    if got != want then bad := bad + 1; IO.println s!"FAIL C.Single {x}: {got}, expected {want}"
  IO.println s!"A64 C-view classification against the generic definitions: {checked} checked, {bad} failures"
  let (c, b) ← checkShared
  return (checked + c, bad + b)

end HardwareFloatTest.A64CClassify

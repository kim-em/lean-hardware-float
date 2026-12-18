/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.F128Model

/-!
# The binary128 observation runs as tests (block `f128-obs`)

The calibration runs from which the binary128 policy was written
(`tests/f128/obs`, `AArch64Float/F128/Policy.lean`): the vectors
(`calibration.cmd`, `tininess.cmd`, in the oracle's line protocol), and the
oracle's replies recorded on a Graviton4 (`*.a64-graviton4-gcc11`) and on
x86-64 (`*.x86-64`).  The block checks:

* that the specification (`--model spec`: `IEEEFloat.Spec` under
  `f128Policy`, `f128SqrtPolicy` for `sqrt`, in the FPCR of the vector)
  reproduces every AArch64 reply exactly, result bits with NaN payloads
  and every flag;
* that the x86-64 recording differs from the AArch64 one only where
  `tests/ORACLES.md` says it does: a NaN result where both are NaNs (NaN
  choice by significand, the default NaN `0xFFFF_8000_…`), the underflow
  flag (tininess after rounding), `U no-f16` for the binary16 conversions,
  and `E bad-fpcr` for the vectors that set `FPCR.FZ`/`FPCR.DN`; and that
  each of these differences does occur (the recordings still show what the
  policy documents).

With `--fault`, the fault is applied to the specification's outcomes,
which must then fail to reproduce the AArch64 recording.
-/

namespace HardwareFloatTest.F128.Obs

def obsDir : System.FilePath := "tests/f128/obs"

/-- A parsed vector: operation, mode, operands and FPCR bits. -/
structure Vec where
  op : Op
  rm : String
  a : Nat
  b : Nat
  c : Nat
  fpcr : Nat

def parseVec? (line : String) : Option Vec := do
  let toks := line.splitOn " "
  let op ← Op.byName? toks[0]!
  match toks.drop 2 |>.mapM ofHex? with
  | some [a, b, c] => pure ⟨op, toks[1]!, a, b, c, 0⟩
  | some [a, b, c, f] => pure ⟨op, toks[1]!, a, b, c, f⟩
  | _ => none

def readLines (p : System.FilePath) : IO (Array String) := do
  return ((← IO.FS.readFile p).splitOn "\n" |>.filter (· != "")).toArray

structure Diffs where
  nan : Nat := 0
  underflow : Nat := 0
  noF16 : Nat := 0
  fpcr : Nat := 0

/-- Check one set of vectors (`name`: `calibration` or `tininess`). -/
def checkSet (fault : Fault) (name a64File : String) : IO (Nat × Nat × Diffs) := do
  let cmds ← readLines (obsDir / s!"{name}.cmd")
  let labels ← readLines (obsDir / s!"{name}.label")
  let a64 ← readLines (obsDir / a64File)
  let x86 ← readLines (obsDir / s!"{name}.x86-64")
  if cmds.size != a64.size || cmds.size != x86.size || cmds.size != labels.size then
    throw <| IO.userError s!"f128-obs {name}: {cmds.size} vectors, {labels.size} labels, \
      {a64.size} a64 and {x86.size} x86-64 replies"
  let mut checked := 0
  let mut bad := 0
  let mut d : Diffs := {}
  let fail (msg : String) (bad : Nat) : IO Unit := do if bad ≤ 10 then IO.println s!"FAIL f128-obs {msg}"
  for i in [0:cmds.size] do
    let some v := parseVec? cmds[i]!
      | throw <| IO.userError s!"f128-obs {name}: bad vector {cmds[i]!}"
    let some ra := Out.parse? a64[i]!
      | throw <| IO.userError s!"f128-obs {name}: bad a64 reply {a64[i]!}"
    let what := s!"{name}:{i + 1} ({labels[i]!}) {cmds[i]!}"
    -- the specification against the AArch64 recording
    checked := checked + 1
    match evalFault .spec fault v.op v.rm v.fpcr v.a v.b v.c with
    | none =>
      bad := bad + 1
      fail s!"{what}: the model does not cover {v.op.name}" bad
    | some m =>
      if m != ra then
        bad := bad + 1
        fail s!"{what}: AArch64 {ra.render v.op.dst}, spec {m.render v.op.dst}" bad
    -- the x86-64 recording against the AArch64 one: only the documented differences
    if fault == .none then
      checked := checked + 1
      let rx := x86[i]!
      let documented := match Out.parse? rx with
        | some _ => true
        | none =>
          (rx.startsWith "U no-f16 " && (v.op.name == "tof16" || v.op.name == "fromf16")) ||
          (rx == "E bad-fpcr" && v.fpcr != 0)
      if !documented then
        bad := bad + 1
        fail s!"{what}: x86-64 replied {rx}" bad
      if rx.startsWith "U no-f16 " then d := { d with noF16 := d.noF16 + 1 }
      if rx == "E bad-fpcr" then d := { d with fpcr := d.fpcr + 1 }
      if let some ox := Out.parse? rx then
        if !agrees .x86 v.op ra ox then
          bad := bad + 1
          fail s!"{what}: x86-64 {ox.render v.op.dst} differs from AArch64 {ra.render v.op.dst} \
            beyond NaN choice and tininess" bad
        else
          if ox.res != ra.res then d := { d with nan := d.nan + 1 }
          if ox.flags != ra.flags then d := { d with underflow := d.underflow + 1 }
  return (checked, bad, d)

def check (fault : Fault := .none) (quiet : Bool := false) : IO (Nat × Nat) := do
  let (c1, b1, d1) ← checkSet fault "calibration" "calibration.a64-graviton4-gcc11"
  let (c2, b2, d2) ← checkSet fault "tininess" "tininess.a64-graviton4-gcc11"
  let mut bad := b1 + b2
  if fault == .none then
    -- the documented differences must all still occur
    let nan := d1.nan + d2.nan
    let unf := d1.underflow + d2.underflow
    for (n, what) in [(nan, "NaN choice"), (unf, "tininess"), (d1.noF16 + d2.noF16, "no-f16"),
        (d1.fpcr + d2.fpcr, "bad-fpcr")] do
      if n == 0 then
        bad := bad + 1
        IO.println s!"FAIL f128-obs: the x86-64 recording shows no {what} difference"
  if !quiet || bad != 0 then
    IO.println s!"  binary128 observation runs: {c1 + c2} checked (spec against the Graviton4 \
      recording; x86-64 differences: NaN {d1.nan + d2.nan}, underflow {d1.underflow + d2.underflow}, \
      no-f16 {d1.noF16 + d2.noF16}, FPCR {d1.fpcr + d2.fpcr}), {bad} failures"
  return (c1 + c2, bad)

end HardwareFloatTest.F128.Obs

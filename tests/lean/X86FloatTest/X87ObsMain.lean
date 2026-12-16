/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86FloatTest.X87Obs

/-!
# `x87obs`: every case of the committed milestone 20d observation reports

`lake exe x87obs [--max N] [file …]`: check every line of the given
reports (default: `pc.txt`, `pcb.txt`, `unmasked.txt` and `c1.txt` of
both machines under `tests/hw/x87/observations/`) against the
specification, print the counts and the first mismatches with their raw
lines, and exit 1 on a mismatch.
-/

open X86FloatTest.X87Obs

def defaultFiles : List String :=
  ["AuthenticAMD-0x19-0x11", "GenuineIntel-0x6-0x8f"].flatMap fun m =>
    ["pc.txt", "pcb.txt", "unmasked.txt", "c1.txt"].map fun f => s!"tests/hw/x87/observations/{m}/{f}"

def main (args : List String) : IO UInt32 := do
  let (maxReport, files) := match args with
    | "--max" :: n :: rest => (n.toNat?.getD 10, rest)
    | rest => (10, rest)
  let files := if files.isEmpty then defaultFiles else files
  let mut bad := false
  for f in files do
    let lines ← IO.FS.lines f
    let mut t : Tally := {}
    let mut i := 0
    for l in lines do
      i := i + 1
      t := t.add maxReport s!"{f}:{i}" l
    IO.println s!"{f}: {t.total} cases, {t.ok} agree, {t.mismatch} disagree, {t.unspecified} unspecified, {t.skipped} skipped {t.skippedOps}"
    for m in t.firsts do IO.println s!"  {m}"
    if t.mismatch > 0 then bad := true
  return if bad then 1 else 0

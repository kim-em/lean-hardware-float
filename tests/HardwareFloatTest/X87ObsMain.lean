/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.X87Obs

/-!
# `x87obs`: every case of the committed observation reports

`lake -d tests exe x87obs [--max N] [file …]`: check every line of the given
reports (default: `pc.txt`, `pcb.txt`, `other.txt`, `unmasked.txt` and
`c1.txt` of both machines, and `cwseq.txt` where a machine has one, under
`tests/hw/x87/observations/`) against the specification, print the counts
and the first problems with their raw lines, and exit 1 when a report has a
mismatch, an unparsed data row, a skip of anything but `frndint` (out of
scope), an unspecified outcome, or no case checked.
-/

open HardwareFloatTest.X87Obs

def defaultFiles : IO (List String) := do
  let mut fs := []
  for m in ["AuthenticAMD-0x19-0x11", "GenuineIntel-0x6-0x8f"] do
    for f in ["pc.txt", "pcb.txt", "other.txt", "unmasked.txt", "c1.txt", "cwseq.txt"] do
      let p := s!"tests/hw/x87/observations/{m}/{f}"
      -- cwseq.txt is optional (not yet run on every machine); the others must exist
      if f != "cwseq.txt" || (← System.FilePath.pathExists p) then fs := fs ++ [p]
  return fs

def main (args : List String) : IO UInt32 := do
  let (maxReport, files) := match args with
    | "--max" :: n :: rest => (n.toNat?.getD 10, rest)
    | rest => (10, rest)
  let files ← if files.isEmpty then defaultFiles else pure files
  let mut bad := false
  for f in files do
    let lines ← try IO.FS.lines f catch e => do
      IO.println s!"{f}: cannot read: {e}"; bad := true; continue
    let mut t : Tally := {}
    let mut i := 0
    for l in lines do
      i := i + 1
      t := t.add maxReport s!"{f}:{i}" l
    IO.println s!"{f}: {t.total} cases, {t.ok} agree, {t.mismatch} disagree, {t.unspecified} unspecified, {t.skipped} skipped {t.skippedOps}, {t.unparsed} unparsed{if t.failed then " FAIL" else ""}"
    if t.ok == 0 then IO.println "  no case checked"
    for m in t.firsts do IO.println s!"  {m}"
    if t.failed then bad := true
  return if bad then 1 else 0

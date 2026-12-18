/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64BFCvt
import HardwareFloatTest.Sweep

open HardwareFloatTest HardwareFloatTest.A64 HardwareFloatTest.A64.BFCvt
open HardwareFloatTest.A64.BFOracle (Out)

/-!
`a64bfcvt`: exhaustive tests of A64 `bfcvt` (docs/SPEC.md §20, tests/ORACLES.md).

* `a64bfcvt spec [--model api|api-env|ref|spec] [--fpcr 0] [--inputs all|edge]
  [--start 0] [--count N] [--shards 16] [--fault F] [--max-report 5]`:
  the library model against the independent oracle
  (`HardwareFloatTest.A64.BFOracle`) on every index of the range (default: the
  whole input set), with `--shards` parallel tasks.  Any FPCR value is
  accepted, trap enables included.
* `a64bfcvt hw [--fpcr 0] [--inputs all|edge] [--start 0] [--count N]
  [--shards 8] [--lib-stride 0] [--model api] [--fault F] [--max-report 5]
  [--driver tests/.lake/hw/a64float-hw]`: the real `bfcvt` (the driver's binary
  `sweep` command, one driver process per shard) against the oracle on
  every record (the whole 64-bit destination, the FPSR cumulative flags and
  the trap status), and with `--lib-stride K > 0` also against the library
  model on every `K`-th index.  No trap enable may be set (the sweep
  starts with FPSR = 0 and treats a trap as a mismatch).

`--fault` applies a fault variant (`ulp nan flag zerosign`) to the library
model under test, in both modes.  In `hw` mode the oracle's predictions
stay unmodified, so a fault is detected only through the library
comparison on the stride, and `--fault` needs `--lib-stride K > 0`.

In `hw` mode a CPU without FEAT_BF16 (no `bf16=1` in the driver's `cpu`
reply) gives a `SKIP` line and exit status 77.

Every run ends with a line `TOTAL … checked=<n> failures=<n>`.  Exit
status: 0 pass, 1 mismatches, 2 usage, 3 infrastructure (driver missing,
short output, a `U`/`E` reply, fewer or more records than requested), 77
skipped (`hw` without FEAT_BF16).
-/

/-- One driver process: `sweep bfcvt <fpcr> <start> <count> <pre>`, every
record compared with the oracle (and on `stride` with the library). -/
def hwRange (driver : String) (fpcr : Nat) (fault : FaultKind) (lib : Option (Nat → Out))
    (stride : Nat) (start count maxReport : Nat) : IO BFCvt.Result := do
  let child ← IO.Process.spawn { cmd := driver, stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  let pre := 0xA5A5A5A5A5A5A5A5
  stdin.putStr s!"sweep bfcvt {toHex fpcr} {toHex start} {toHex count} {toHex pre}\n"
  stdin.flush
  let _ := stdin
  let mut header := ""
  let mut pending := ByteArray.empty
  let mut res : BFCvt.Result := {}
  repeat
    let chunk ← child.stdout.read 65536
    if chunk.isEmpty then break
    pending := pending ++ chunk
    match (List.range pending.size).find? (pending.get! · == 10) with
    | some nl =>
      header := String.fromUTF8! (pending.extract 0 nl)
      pending := pending.extract (nl + 1) pending.size
      break
    | none => pure ()
  if header != s!"S {toHex count}" then
    let _ ← child.wait
    return { res with log := #[s!"ERROR: driver replied {header.quote} to the sweep request"] }
  let mut i := 0
  while i < count do
    let nrec := pending.size / 16
    for k in [0:nrec] do
      let r := (readU64 pending (16 * k)).toNat
      let fpsr := (readU32 pending (16 * k + 8)).toNat
      let status := (readU32 pending (16 * k + 12)).toNat
      let a := start + i
      let e := BFOracle.eval fpcr a
      let hw : Out := if status != 0 then .trap 0 fpsr else .ok r (fpsr &&& 0x9F)
      let libBad : Option Out := match lib with
        | some g => if stride > 0 && a % stride == 0 then
            let l := faultOut fault fpcr (g a)
            if l != hw then some l else none
          else none
        | none => none
      if hw != e || libBad.isSome then
        res := { res with failures := res.failures + 1 }
        if res.log.size < maxReport then
          let libS := match libBad with | some l => s!", library {l.render}" | none => ""
          res := { res with log := res.log.push s!"MISMATCH [bfcvt {toHex fpcr} {toHex a} 0 0]: \
            hardware {if status != 0 then "TRAP " else ""}{toHex r} fpsr={toHex fpsr}, \
            oracle {e.render}{libS}" }
      i := i + 1
    res := { res with checked := res.checked + nrec }
    pending := pending.extract (16 * nrec) pending.size
    if i ≥ count then break
    let chunk ← child.stdout.read (16 * 65536)
    if chunk.isEmpty then break
    pending := pending ++ chunk
  -- exactly `count` records: nothing may follow them before EOF
  let mut extra := pending.size
  if i ≥ count then
    repeat
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then break
      extra := extra + chunk.size
  if extra > 0 then
    res := { res with log := res.log.push s!"ERROR: driver sent {extra} bytes after the {i} records" }
  let code ← child.wait
  if i < count || code != 0 then
    res := { res with log := res.log.push s!"ERROR: driver exited {code} after {i} of {count} records" }
    if code != 0 && i ≥ count then res := { res with checked := 0 }
  return res

def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e => IO.eprintln s!"a64bfcvt: infrastructure error: {e}"; return 3
where mainCore (args : List String) : IO UInt32 := do
  let usage := "usage: a64bfcvt spec|hw [--model M] [--fpcr X] [--inputs all|edge] [--start S] \
    [--count N] [--shards N] [--lib-stride K] [--fault F] [--max-report N] [--driver PATH]"
  let some mode := args.head? | IO.eprintln usage; return 2
  if mode != "spec" && mode != "hw" then IO.eprintln usage; return 2
  let keys := ["model", "fpcr", "inputs", "start", "count", "shards", "lib-stride", "fault",
    "max-report", "driver"]
  let rec go (as : List String) (kv : List (String × String)) : Except String (List (String × String)) :=
    match as with
    | [] => .ok kv
    | k :: v :: r =>
      let key := (k.drop 2).toString
      if k.startsWith "--" && keys.contains key && !(kv.lookup key).isSome then go r ((key, v) :: kv)
      else .error s!"unknown or repeated option {k}"
    | [k] => .error s!"option {k} needs a value"
  let kv ← match go args.tail [] with
    | .ok r => pure r
    | .error e => IO.eprintln s!"a64bfcvt: {e}"; return 2
  let get (k : String) (d : String) := (kv.lookup k).getD d
  let num (s : String) : Option Nat := if s.startsWith "0x" then ofHex? (s.drop 2).toString else s.toNat?
  let some fpcr := ofHex? (get "fpcr" "0") | IO.eprintln "a64bfcvt: bad --fpcr (hex)"; return 2
  if fpcr &&& 0x07C89F00 != fpcr then
    IO.eprintln "a64bfcvt: --fpcr sets a bit outside the modelled FPCR (AH, FIZ, NEP and the rest must be 0)"
    return 2
  let some inputs := Inputs.ofString? (get "inputs" "all") | IO.eprintln "a64bfcvt: bad --inputs"; return 2
  let some start := num (get "start" "0") | IO.eprintln "a64bfcvt: bad --start"; return 2
  let some count := num (get "count" (toString (inputs.size - min start inputs.size)))
    | IO.eprintln "a64bfcvt: bad --count"; return 2
  let some shards := num (get "shards" (if mode == "hw" then "8" else "16"))
    | IO.eprintln "a64bfcvt: bad --shards"; return 2
  let some maxReport := num (get "max-report" "5") | IO.eprintln "a64bfcvt: bad --max-report"; return 2
  let some stride := num (get "lib-stride" "0") | IO.eprintln "a64bfcvt: bad --lib-stride"; return 2
  let some fault := FaultKind.ofString? (get "fault" "none")
    | IO.eprintln s!"a64bfcvt: unknown fault {get "fault" "none"}"; return 2
  if fault == .swap then IO.eprintln "a64bfcvt: swap does not apply to bfcvt (one operand)"; return 2
  let modelName := get "model" "api"
  let some model := BFCvt.model? modelName
    | IO.eprintln s!"a64bfcvt: unknown model {modelName} (api, api-env, ref, spec)"; return 2
  if count == 0 then IO.eprintln "a64bfcvt: empty range (--count 0)"; return 2
  if start + count > inputs.size then
    IO.eprintln s!"a64bfcvt: range {toHex start} + {toHex count} exceeds the {inputs.name} set ({toHex inputs.size})"
    return 2
  if shards == 0 then IO.eprintln "a64bfcvt: --shards must be positive"; return 2
  let t0 ← IO.monoMsNow
  let mut res : BFCvt.Result := {}
  if mode == "spec" then
    if (kv.lookup "driver").isSome || stride != 0 then
      IO.eprintln "a64bfcvt: --driver and --lib-stride are for hw mode"; return 2
    res ← compareSharded modelName fpcr (faulted fault model fpcr) inputs start count shards maxReport
  else
    if fpcr &&& trapBits != 0 then
      IO.eprintln "a64bfcvt: hw: trap enables are not swept (the sweep treats a trap as a mismatch)"
      return 2
    if fault != .none && stride == 0 then
      IO.eprintln "a64bfcvt: hw: --fault applies to the library model, so it needs --lib-stride K > 0"
      return 2
    let driver := get "driver" "tests/.lake/hw/a64float-hw"
    let cpu ← IO.Process.output { cmd := driver } (some "cpu\n")
    if cpu.exitCode != 0 || !cpu.stdout.startsWith "C " then
      IO.eprintln s!"a64bfcvt: driver {driver} did not answer `cpu` (exit {cpu.exitCode}): {cpu.stderr}"
      return 3
    if !((cpu.stdout.trimAscii.toString ++ " ").splitOn " ").contains "bf16=1" then
      IO.println s!"SKIP a64bfcvt hw: no FEAT_BF16 on this CPU ({cpu.stdout.trimAscii})"
      return 77
    let lib := if stride > 0 then some (model fpcr) else none
    -- shard the index range, then split each shard into contiguous operand ranges
    let per := (count + shards - 1) / shards
    let mut tasks := #[]
    for k in [0:shards] do
      let lo := start + k * per
      if lo ≥ start + count then continue
      let n := min per (start + count - lo)
      for (a, c) in inputs.ranges lo n do
        tasks := tasks.push (← IO.asTask (prio := .dedicated)
          (hwRange driver fpcr fault lib stride a c maxReport))
    for t in tasks do
      res := res.merge (← IO.ofExcept t.get) (maxReport + 8)
  let mut errors := false
  for l in res.log do
    IO.println l
    if l.startsWith "ERROR" then errors := true
  let ms := (← IO.monoMsNow) - t0
  IO.println s!"TOTAL mode={mode} model={modelName} fault={fault.name} fpcr={toHex fpcr} \
    inputs={inputs.name} start={toHex start} count={count} checked={res.checked} \
    failures={res.failures} ms={ms}"
  if errors || res.checked != count then
    IO.println s!"ERROR: {res.checked} of {count} inputs checked"; return 3
  return if res.failures == 0 then 0 else 1

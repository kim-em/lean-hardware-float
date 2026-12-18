/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import HardwareFloatTest.A64Sweep
open HardwareFloatTest HardwareFloatTest.A64 HardwareFloatTest.A64.Sweep

/-- `a64sweep --op fsqrt_s [--model api|ref|spec] [--fpcr 0] [--pairs]
[--start 0] [--count N] [--shards N] [--fault swap|ulp|nan|flag|zerosign]
[--max-report 5] [--driver tests/.lake/hw/a64float-hw]`: compare every input of
the range against the model, splitting it into `N` shards run in
parallel, each with its own driver process.  `--pairs` sweeps half
operand pairs (`sweep2`: index `i` is `a = i & FFFF`, `b = i >> 16`;
default count 2^32); otherwise the index is the operand (default count:
2^width of the source).  Statuses: 0 pass, 1 mismatches, 2 usage error,
3 infrastructure error (driver missing, short or trailing output, `U`/`E`
reply), 77 skipped (a `SKIP` line: the CPU lacks the op's feature, as the
driver's `cpu` and `ops` replies advertise; nothing is checked). -/
def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e => IO.eprintln s!"a64sweep: infrastructure error: {e}"; return 3
where mainCore (args : List String) : IO UInt32 := do
  let keys := ["op", "model", "fpcr", "start", "count", "shards", "fault", "max-report", "driver"]
  let rec go (as : List String) (kv : List (String × String)) (pairs : Bool) :
      Except String (List (String × String) × Bool) :=
    match as with
    | [] => .ok (kv, pairs)
    | "--pairs" :: r => go r kv true
    | k :: v :: r =>
      let key := (k.drop 2).toString
      if k.startsWith "--" && keys.contains key then go r ((key, v) :: kv) pairs
      else .error s!"unknown option {k}"
    | [k] => .error s!"option {k} needs a value"
  let (kv, pairs) ← match go args [] false with
    | .ok r => pure r
    | .error e => IO.eprintln s!"a64sweep: {e}"; return 2
  let get (k : String) (d : String) := (kv.lookup k).getD d
  let num (s : String) : Option Nat := if s.startsWith "0x" then ofHex? (s.drop 2).toString else s.toNat?
  let opName := get "op" "fsqrt_s"
  let some op := A64.findOp? opName | IO.eprintln s!"a64sweep: unknown op {opName}"; return 2
  if pairs && !(op.arity == 2 && op.src == AKind.h) then
    IO.eprintln s!"a64sweep: --pairs needs a two-operand half-precision op, not {opName}"; return 2
  if !pairs && op.arity != 1 then
    IO.eprintln s!"a64sweep: {opName} has {op.arity} operands (use --pairs for half pairs)"; return 2
  let some fpcr := ofHex? (get "fpcr" "0") | IO.eprintln "a64sweep: bad --fpcr"; return 2
  if fpcr &&& 0x9F00 != 0 then IO.eprintln "a64sweep: trap enables are not swept"; return 2
  let modelName := get "model" "api"
  let some model := model? modelName opName fpcr
    | IO.eprintln s!"a64sweep: no {modelName} model of {opName} (models: api, ref, spec)"; return 2
  let some fault := FaultKind.ofString? (get "fault" "none")
    | IO.eprintln s!"a64sweep: unknown fault {get "fault" "none"}"; return 2
  let model := faulted fault opName fpcr model
  let width := if pairs then 32 else op.src.width
  let some start := num (get "start" "0") | IO.eprintln "a64sweep: bad --start"; return 2
  let some count := num (get "count" (toString (2 ^ width))) | IO.eprintln "a64sweep: bad --count"; return 2
  let some shards := num (get "shards" "16") | IO.eprintln "a64sweep: bad --shards"; return 2
  let some maxReport := num (get "max-report" "5") | IO.eprintln "a64sweep: bad --max-report"; return 2
  let driver : System.FilePath := get "driver" A64.defaultDriver.toString
  if count == 0 then IO.eprintln "a64sweep: empty range (--count 0)"; return 2
  if start + count > 2 ^ width then
    IO.eprintln s!"a64sweep: range {toHex start} + {toHex count} exceeds the {width}-bit index of {opName}"
    return 2
  if shards == 0 then IO.eprintln "a64sweep: --shards must be positive"; return 2
  -- the CPU and the ops it runs, as the driver advertises them: an op the
  -- CPU lacks (bfcvt without FEAT_BF16, the half ops without FEAT_FP16) or
  -- FZ16 without FEAT_FP16 is skipped (exit 77, a `SKIP` line, nothing
  -- checked); any `U` reply to an advertised sweep is still an error.
  let cpu ← A64.cpuInfo driver
  IO.println s!"CPU {cpu}"
  let avail ← A64.supportedOps driver
  let noFp16 := (cpu.splitOn " ").contains "fphp=0"
  let noBf16 := (cpu.splitOn " ").contains "bf16=0"
  if !avail.contains opName then
    let why := if opName == "bfcvt" && noBf16 then "FEAT_BF16 absent (bf16=0)"
      else if noFp16 then "FEAT_FP16 absent (fphp=0)" else "not advertised by the driver"
    IO.println s!"SKIP: {opName} not runnable on this CPU: {why}; 0 of {count} inputs checked"
    return 77
  if fpcr &&& 0x80000 != 0 && noFp16 then
    IO.println s!"SKIP: {opName} with FZ16 needs FEAT_FP16 (fphp=0); 0 of {count} inputs checked"
    return 77
  let per := (count + shards - 1) / shards
  let mut tasks := #[]
  for k in [0:shards] do
    let st := start + k * per
    if st ≥ start + count then continue
    let n := min per (start + count - st)
    tasks := tasks.push (← IO.asTask (sweepRange driver opName pairs fpcr model st n maxReport)
      (prio := .dedicated))
  let mut checked := 0
  let mut failures := 0
  let mut errors := false
  for t in tasks do
    let r ← IO.ofExcept t.get
    for l in r.log do
      IO.println l
      if l.startsWith "ERROR" then errors := true
    checked := checked + r.checked
    failures := failures + r.failures
  IO.println s!"TOTAL op={opName} model={modelName} fault={fault.name} fpcr={toHex fpcr} \
    pairs={pairs} start={toHex start} count={count} checked={checked} failures={failures}"
  if errors || checked != count then IO.println s!"ERROR: {checked} of {count} inputs checked"; return 3
  return if failures == 0 then 0 else 1

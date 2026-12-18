import HardwareFloatTest.Sweep

open IEEEFloat
open HardwareFloatTest X86Float

/-- `sweep --op sqrtss [--model api|fast|ref|spec] [--mxcsr 1f80] [--start 0]
[--count 2^32] [--shards N] [--fault ulp|nan|flag|zerosign]`: compare every
operand in the range against the model, splitting the range into `N` shards
run in parallel.  The default model is `api`, the compiled public API
(`HardwareFloatTest.apiUnaryModel`).  The range must be nonempty and lie inside
the operation's source width.  A usage error (unknown option, operation or
model; bad range) is status 2; any I/O error (driver missing or failing) is
an infrastructure error, status 3. -/
def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e => IO.eprintln s!"sweep: infrastructure error: {e}"; return 3
where mainCore (args : List String) : IO UInt32 := do
  let keys := ["op", "model", "mxcsr", "start", "count", "shards", "fault"]
  let rec go (as : List String) (kv : List (String × String)) : Except String (List (String × String)) :=
    match as with
    | [] => .ok kv
    | k :: v :: r =>
      let key := (k.drop 2).toString
      if k.startsWith "--" && keys.contains key then go r ((key, v) :: kv)
      else .error s!"unknown option {k}"
    | [k] => .error s!"option {k} needs a value"
  let kv ← match go args [] with
    | .ok kv => pure kv
    | .error e => IO.eprintln s!"sweep: {e}"; return 2
  let get (k : String) (d : String) := (kv.lookup k).getD d
  let opName := get "op" "sqrtss"
  let some op := findOp? opName | IO.eprintln s!"sweep: unknown op {opName}"; return 2
  let some mx := ofHex? (get "mxcsr" "1f80") | IO.eprintln "sweep: bad --mxcsr"; return 2
  let some rm := rmOfMxcsr? mx.toUInt32 | IO.eprintln "sweep: only the masked rounding-control settings"; return 2
  let modelName := get "model" "api"
  let some model? := sweepModel? modelName rm opName
    | IO.eprintln s!"sweep: unknown model {modelName} (api, fast, ref, spec)"; return 2
  let some model := model? | IO.eprintln s!"sweep: no unary model for {opName}"; return 2
  let some fault := FaultKind.ofString? (get "fault" "none")
    | IO.eprintln s!"sweep: unknown fault {get "fault" "none"}"; return 2
  let model := faultUnary fault op mx.toUInt32 model
  let num (s : String) : Option Nat :=
    if s.startsWith "0x" then ofHex? s else s.toNat?
  let some start := num (get "start" "0") | IO.eprintln "sweep: bad --start"; return 2
  let some count := num (get "count" (toString (2 ^ 32))) | IO.eprintln "sweep: bad --count"; return 2
  let some shards := num (get "shards" "16") | IO.eprintln "sweep: bad --shards"; return 2
  -- an empty or out-of-domain range would check nothing, or recheck
  -- truncated operands, yet could be counted towards exhaustive coverage
  let width := op.src.width
  if count == 0 then IO.eprintln "sweep: empty range (--count 0)"; return 2
  if start + count > 2 ^ width then
    IO.eprintln s!"sweep: range {toHex start} + {toHex count} exceeds the {width}-bit source of {opName}"
    return 2
  if shards == 0 then IO.eprintln "sweep: --shards must be positive"; return 2
  let per := (count + shards - 1) / shards
  let mut tasks := #[]
  for s in [0:shards] do
    let st := start + s * per
    let n := min per (start + count - st)
    if n == 0 then continue
    tasks := tasks.push (← IO.asTask (sweepRange defaultDriver op mx.toUInt32 model st n 5) (prio := .dedicated))
  let mut checked := 0
  let mut failures := 0
  for t in tasks do
    let r ← IO.ofExcept t.get
    for l in r.log do IO.println l
    checked := checked + r.checked
    failures := failures + r.failures
  IO.println s!"TOTAL op={opName} model={modelName} fault={fault.name} mxcsr={toHex mx} start={toHex start} count={count} checked={checked} failures={failures}"
  -- 0 pass, 1 mismatches only, 3 short output from the driver
  if checked != count then IO.println s!"ERROR: {checked} of {count} inputs checked"; return 3
  return if failures == 0 then 0 else 1

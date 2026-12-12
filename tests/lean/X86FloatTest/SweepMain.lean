import X86FloatTest.Sweep
open X86FloatTest X86Float

/-- `sweep --op sqrtss [--model ref|spec] [--mxcsr 1f80] [--start 0] [--count 2^32]
[--shards N]`: compare every operand in the range against the model,
splitting the range into `N` shards run in parallel.  Any I/O error (driver
missing or failing) is an infrastructure error, status 3. -/
def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e => IO.eprintln s!"sweep: infrastructure error: {e}"; return 3
where mainCore (args : List String) : IO UInt32 := do
  let rec go (as : List String) (kv : List (String × String)) : List (String × String) :=
    match as with
    | k :: v :: r => go r ((k.drop 2 |>.toString, v) :: kv)
    | _ => kv
  let kv := go args []
  let get (k : String) (d : String) := (kv.lookup k).getD d
  let opName := get "op" "sqrtss"
  let some op := findOp? opName | IO.eprintln s!"unknown op {opName}"; return 2
  let mx := (ofHex? (get "mxcsr" "1f80")).getD 0x1F80
  let some rm := rmOfMxcsr? mx.toUInt32 | IO.eprintln "only the masked rounding-control settings"; return 2
  let I := if get "model" "ref" == "spec" then specImpl else refImpl
  let some model := unaryModel I rm opName | IO.eprintln s!"no unary model for {opName}"; return 2
  let num (s : String) : Nat :=
    if s.startsWith "0x" then (ofHex? s).getD 0 else s.toNat!
  let start := num (get "start" "0")
  let count := num (get "count" (toString (2 ^ 32)))
  let shards := num (get "shards" "16")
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
  IO.println s!"TOTAL op={opName} mxcsr={toHex mx} start={toHex start} count={count} checked={checked} failures={failures}"
  -- 0 pass, 1 mismatches only, 3 short output from the driver
  if checked != count then IO.println s!"ERROR: {checked} of {count} inputs checked"; return 3
  return if failures == 0 then 0 else 1

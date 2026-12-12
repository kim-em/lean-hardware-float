import X86FloatTest.HwDiff
import X86FloatTest.HostModel
import X86FloatTest.SpecModel
import X86FloatTest.BitExamples
import X86FloatTest.KatModel

open X86FloatTest

/-- The vendor of the CPU running the tests, from `/proc/cpuinfo`
(`AuthenticAMD` → `amd`, anything else → `intel`, the SDM default). -/
def hostVendor : IO X86Float.Vendor := do
  let s ← try IO.FS.readFile "/proc/cpuinfo" catch _ => pure ""
  return if (s.splitOn "AuthenticAMD").length > 1 then .amd else .intel

/-- Models available to the hardware harness, for vendor `v`. -/
def models (v : X86Float.Vendor) : List (String × ModelEntry) :=
  [("host", { model := hostModel }), ("spec", { model := specModel v }),
   ("ref", { model := refModel v }), ("env", { model := envModel v }),
   ("api-fma", { model := apiFmaModel v }), ("generic-fma", { model := genericFmaModel v }),
   ("kat", katModel v)]

/-- Check the docs/SPEC.md bit examples directly against the hardware.
Returns the number of mismatches; driver error replies are thrown as
infrastructure errors. -/
def checkExamplesOnHw (driver : System.FilePath) : IO Nat := do
  let outs ← runBatch driver (bitExamples.map (·.cmd)).toArray
  let mut bad := 0
  for (e, o) in bitExamples.zip outs.toList do
    let some op := findOp? e.cmd.op
      | throw <| IO.userError s!"bit example {e.name}: unknown op {e.cmd.op}"
    if let .err msg := o then
      throw <| IO.userError s!"bit example {e.name} [{e.cmd.render}]: driver error {msg}"
    if !agrees op { result := some e.result, flags := some e.flags } o then
      IO.println s!"BIT EXAMPLE MISMATCH {e.name} [{e.cmd.render}]: hardware {o}"
      bad := bad + 1
  IO.println s!"bit examples on hardware: {bitExamples.length} checked, {bad} failures"
  return bad

/-- See `X86FloatTest.HwDiff` for the exit statuses.  Any uncaught I/O error
is an infrastructure error (status 3), never a detected mismatch. -/
def main (args : List String) : IO UInt32 := do
  match parseHwArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    try
      let exBad ← if cfg.fault == .none then checkExamplesOnHw cfg.driver else pure 0
      let v ← hostVendor
      IO.println s!"vendor model: {repr v}"
      let r ← runHw cfg (models v)
      return if exBad > 0 && r == 0 then 1 else r
    catch e =>
      IO.eprintln s!"hwdiff: infrastructure error: {e}"
      return 3

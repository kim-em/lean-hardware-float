import HardwareFloatTest.HwDiff
import HardwareFloatTest.HostModel
import HardwareFloatTest.SpecModel
import HardwareFloatTest.BitExamples
import HardwareFloatTest.KatModel
import HardwareFloatTest.NativeModel

open HardwareFloatTest

/-- Models available to the hardware harness. -/
def models : List (String × ModelEntry) :=
  [("host", { model := hostModel }), ("spec", { model := specModel }),
   ("ref", { model := refModel }), ("env", { model := envModel }),
   ("api-fma", { model := apiFmaModel }), ("generic-fma", { model := genericFmaModel }),
   ("apienv", { model := apiEnvModel }),
   ("api-round", { model := apiRoundModel }),
   ("fast", { model := fastModel }), ("native", { model := nativeModel }), ("kat", katModel)]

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

/-- See `HardwareFloatTest.HwDiff` for the exit statuses.  Any uncaught I/O error
is an infrastructure error (status 3), never a detected mismatch. -/
def main (args : List String) : IO UInt32 := do
  match parseHwArgs args with
  | .error e => IO.eprintln e; return 2
  | .ok cfg =>
    try
      let exBad ← if cfg.fault == .none then checkExamplesOnHw cfg.driver else pure 0
      let r ← runHw cfg models
      return if exBad > 0 && r == 0 then 1 else r
    catch e =>
      IO.eprintln s!"hwdiff: infrastructure error: {e}"
      return 3

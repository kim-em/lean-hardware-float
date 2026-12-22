import HardwareFloatTest.LitTest
import HardwareFloatTest.LitTestX87
import HardwareFloatTest.LitTestF128
import HardwareFloatTest.StrtodTest

open IEEEFloat

/-!
`lake -d tests exe littest [quick|full] [seed] [--fault ulp|flag|zerosign]`: literal
parsing against `strtod`/`strtof` (the oracle `tests/literals`, built with
`make -C tests/literals`), and the specification against the
implementation.  See tests/ORACLES.md.  Conversion timing is
`lake -d tests exe litbench`.

`lake -d tests exe littest x87 [quick|full] [seed] [--fault ulp|flag|zerosign]`: the
x87 `long double` entry points (`X87.Ext.ofCLiteralWith?`,
`X87.Ext.ofCLiteral?`, `X87.Ext.ofSignedLiteral?`) against `strtold`
(`HardwareFloatTest.LitTestX87`).

`lake -d tests exe littest f128 [quick|full] [seed] [--fault ulp|flag|zerosign]`: the
binary128 `long double` entry points (`F128.ofCLiteralWith?`,
`F128.ofCLiteral?`, `F128.ofSignedLiteral?`) against `strtold` where `long
double` is binary128 and `strtof128` elsewhere (`HardwareFloatTest.LitTestF128`).

`lake -d tests exe littest strtod [quick|full] [seed] [--fault ulp|flag|zerosign|nan|end|erange]`:
`strtod`, `strtof` and `strtold` (`X86Float.C.strtod…`, `AArch64Float.C.strtod…`)
against glibc on whole C strings: the value, the end pointer, the flags and
`ERANGE` (`HardwareFloatTest.StrtodTest`).

Prints `TOTAL checked=N failures=F errors=E`; exit status 0 (pass),
1 (mismatches), 2 (usage), 3 (infrastructure: missing or failing oracle),
4 (nothing checked), and for `x87` 77 with a `SKIP` line where `long
double` is not the x87 format (for `f128`, where no binary128 parser
exists).
-/

open X86Float HardwareFloatTest HardwareFloatTest.LitTest

structure Sizes where
  nearF64 : Nat
  nearF32 : Nat
  valid : Nat
  garbage : Nat
  spec : Nat

def quickSizes : Sizes := ⟨600, 300, 20000, 60000, 300⟩
def fullSizes : Sizes := ⟨15000, 8000, 400000, 2000000, 4000⟩

def genCases (seed : UInt64) (label : String) (g : Gen (Array Case)) : Array Case :=
  (g.run (Rng.ofSeed (Rng.deriveSeed seed label))).1

/-- Positional `[quick|full] [seed]`, and `--fault NAME`. -/
def parseArgs : List String → List String → Option FaultKind →
    Except String (List String × FaultKind)
  | [], pos, f => .ok (pos.reverse, f.getD .none)
  | "--fault" :: v :: r, pos, _ => match FaultKind.ofString? v with
    | some k => parseArgs r pos (some k)
    | none => .error s!"bad --fault {v}"
  | a :: r, pos, f =>
    if a.startsWith "-" then .error s!"unknown argument {a}" else parseArgs r (a :: pos) f

def run (full : Bool) (seed : UInt64) (fault : FaultKind) : IO UInt32 := do
  let sz := if full then fullSizes else quickSizes
  IO.println s!"littest {if full then "full" else "quick"} seed {seed} fault {fault.name}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 3
  let t0 ← IO.monoMsNow
  let mut r : Report := {}
  -- hand-written cases
  let hand : Array Case :=
    extremes.map (fun s => { s, modes := allModes, tag := "extreme" }) ++
    rejects.map (fun (s, c) => { s, modes := allModes, tag := "reject", expect := some c })
  r ← runCases r hand fault
  r ← runSigned r fault
  -- near-midpoint and near-representable cases
  r ← runCases r (genCases seed "near64" (genNearValues F64f sz.nearF64)) fault
  r ← runCases r (genCases seed "near32" (genNearValues F32f sz.nearF32)) fault
  -- grammar-valid random strings
  let valid := genCases seed "valid" do
    let mut out : Array Case := #[]
    for _ in [0:sz.valid] do
      let (s, c) ← genValid
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "random-valid", expect := some c }
    return out
  r ← runCases r valid fault
  -- garbage
  let garbage := genCases seed "garbage" do
    let mut out : Array Case := #[]
    for _ in [0:sz.garbage] do
      let s ← genGarbage
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "random-garbage" }
    return out
  r ← runCases r garbage fault
  -- the specification against the implementation
  r ← runSpecVsImpl r sz.spec seed fault
  let t1 ← IO.monoMsNow
  IO.println s!"  {r.checks} checks in {t1 - t0} ms"
  for (tag, n) in r.perTag.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {tag}: {n}"
  IO.println s!"  flag disagreements with glibc (bits equal): overflow {r.flagDiff[0]!}, underflow {r.flagDiff[1]!}, inexact {r.flagDiff[2]!} (all enforced)"
  for e in r.flagExamples do IO.println s!"    e.g. {e}"
  IO.println s!"TOTAL checked={r.checks} failures={r.failures} errors=0 fault={fault.name} seed={seed}"
  if r.checks == 0 then return 4
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    return 1
  IO.println "littest: all checks passed"
  return 0

def usage : String :=
  "usage: littest [x87|f128] [quick|full] [seed] [--fault ulp|flag|zerosign]\n" ++
  "       littest strtod [quick|full] [seed] [--fault ulp|flag|zerosign|nan|end|erange]"

/-- `littest strtod [quick|full] [seed] [--fault …]`, with its own faults. -/
def mainStrtod (args : List String) : IO UInt32 := do
  let rec go : List String → List String → StrtodTest.SFault → Except String (List String × StrtodTest.SFault)
    | [], pos, f => .ok (pos.reverse, f)
    | "--fault" :: v :: r, pos, _ => match StrtodTest.SFault.ofString? v with
      | some k => go r pos k
      | none => .error s!"bad --fault {v}"
    | a :: r, pos, f => if a.startsWith "-" then .error s!"unknown argument {a}" else go r (a :: pos) f
  match go args [] .none with
  | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | .ok (pos, fault) =>
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20260 |>.toUInt64
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) then
      IO.eprintln usage
      return 2
    try StrtodTest.run full seed fault
    catch e => IO.eprintln s!"littest strtod: infrastructure error: {e}"; return 3

def main (args : List String) : IO UInt32 := do
  if args.head? == some "strtod" then return ← mainStrtod args.tail
  match parseArgs args [] none with
  | .error e =>
    IO.eprintln s!"{e}\n{usage}"
    return 2
  | .ok ("x87" :: pos, fault) =>
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20260 |>.toUInt64
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) then
      IO.eprintln usage
      return 2
    try LitTestX87.run full seed fault
    catch e => IO.eprintln s!"littest x87: infrastructure error: {e}"; return 3
  | .ok ("f128" :: pos, fault) =>
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20260 |>.toUInt64
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) then
      IO.eprintln usage
      return 2
    try LitTestF128.run full seed fault
    catch e => IO.eprintln s!"littest f128: infrastructure error: {e}"; return 3
  | .ok (pos, fault) =>
    let full := pos.head? == some "full"
    let seed : UInt64 := ((pos.drop 1).head?.bind String.toNat?).getD 20260 |>.toUInt64
    if pos.length > 2 || !(pos.head?.all (· ∈ ["quick", "full"])) ||
        !((pos.drop 1).head?.all (·.toNat?.isSome)) then
      IO.eprintln usage
      return 2
    try run full seed fault
    catch e => IO.eprintln s!"littest: infrastructure error: {e}"; return 3

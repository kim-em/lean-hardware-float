import X86FloatTest.LitTest

/-!
`lake exe littest [quick|full] [seed]`: literal parsing against
`strtod`/`strtof` (the oracle `tests/literals`, built with
`make -C tests/literals`), the specification against the implementation,
and conversion timing.  See tests/ORACLES.md.
-/

open X86Float X86FloatTest X86FloatTest.LitTest

structure Sizes where
  nearF64 : Nat
  nearF32 : Nat
  valid : Nat
  garbage : Nat
  spec : Nat
  perf : Nat

def quickSizes : Sizes := ⟨600, 300, 20000, 60000, 300, 200⟩
def fullSizes : Sizes := ⟨15000, 8000, 400000, 2000000, 4000, 1000⟩

def genCases (seed : UInt64) (label : String) (g : Gen (Array Case)) : Array Case :=
  (g.run (Rng.ofSeed (Rng.deriveSeed seed label))).1

def main (args : List String) : IO UInt32 := do
  let full := args.head? == some "full"
  let seed : UInt64 := ((args.drop 1).head?.bind String.toNat?).getD 20260 |>.toUInt64
  let sz := if full then fullSizes else quickSizes
  IO.println s!"littest {if full then "full" else "quick"} seed {seed}"
  unless ← oraclePath.pathExists do
    IO.eprintln s!"oracle {oraclePath} not found: run `make -C tests/literals`"
    return 2
  let t0 ← IO.monoMsNow
  let mut r : Report := {}
  -- hand-written cases
  let hand : Array Case :=
    extremes.map (fun s => { s, modes := allModes, tag := "extreme" }) ++
    rejects.map (fun (s, c) => { s, modes := allModes, tag := "reject", expect := some c })
  r ← runCases r hand
  r ← runSigned r
  -- near-midpoint and near-representable cases
  r ← runCases r (genCases seed "near64" (genNearValues F64f sz.nearF64))
  r ← runCases r (genCases seed "near32" (genNearValues F32f sz.nearF32))
  -- grammar-valid random strings
  let valid := genCases seed "valid" do
    let mut out : Array Case := #[]
    for _ in [0:sz.valid] do
      let (s, c) ← genValid
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "random-valid", expect := some c }
    return out
  r ← runCases r valid
  -- garbage
  let garbage := genCases seed "garbage" do
    let mut out : Array Case := #[]
    for _ in [0:sz.garbage] do
      let s ← genGarbage
      let ms ← modesFor 8
      out := out.push { s, modes := ms, tag := "random-garbage" }
    return out
  r ← runCases r garbage
  -- the specification against the implementation
  r ← runSpecVsImpl r sz.spec seed
  let t1 ← IO.monoMsNow
  IO.println s!"  {r.checks} checks in {t1 - t0} ms"
  for (tag, n) in r.perTag.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"    {tag}: {n}"
  IO.println s!"  flag disagreements with glibc (bits equal): overflow {r.flagDiff[0]!}, underflow {r.flagDiff[1]!}, inexact {r.flagDiff[2]!} (all enforced)"
  for e in r.flagExamples do IO.println s!"    e.g. {e}"
  -- timing
  let worst ← runPerf seed sz.perf
  let mut code : UInt32 := 0
  if full && worst > 1000000 then
    IO.eprintln s!"FAIL: a conversion took {worst / 1000} µs (limit 1000 µs)"
    code := 1
  if r.failures > 0 then
    IO.eprintln s!"FAIL: {r.failures} mismatches (seed {seed})"
    code := 1
  else IO.println "littest: all checks passed"
  return code

import X86Float
import X86FloatTest.TinyTest
import X86FloatTest.BitExamples
import X86FloatTest.ApiCheck
import X86FloatTest.ParseUnit
import X86FloatTest.ModuleUse
import X86FloatTest.NarrowImport
import X86FloatTest.RuntimeCheck
import X86FloatTest.PolicyTest
import X86FloatTest.DotNotation
import X86FloatTest.A64TinyTest
import X86FloatTest.A64Kat
import X86FloatTest.A64Examples

/-! Unit and exhaustive tests that need no external tools: the exhaustive
tiny-format tests (`X86FloatTest.TinyTest`) and the worked bit examples of
docs/SPEC.md against the specification (block `examples`,
`X86FloatTest.checkBitExamples`), and the compiled public API against
`Ref` in all six rounding modes (block `api`, `X86FloatTest.ApiCheck`),
and the speed of compiled API calls from a downstream `module` (block
`runtime`, `X86FloatTest.RuntimeCheck`), and the generic operations under
policies other than x86's (block `policy`, `X86FloatTest.PolicyTest`); and
for AArch64, the exhaustive tiny-format tests of the A64 specification
against an independent oracle (block `a64-tiny`, `X86FloatTest.A64TinyTest`),
the A64 hardware driver's known answers (block `a64-kat`,
`X86FloatTest.A64Kat`) and the AArch64 bit examples of docs/SPEC.md (block
`a64-examples`, `X86FloatTest.A64Examples`).

Options:
* `--fault <name>`: apply a fault variant (`swap ulp nan flag zerosign`)
  to the specification's outputs; the run must then report failures;
* `--only <op,op,...>`: run only the named test blocks;
* `--max-report <n>`: print at most `n` mismatches (default 20);
* `--quiet`: print only failing blocks and the `TOTAL` line;
* `--no-a64-fused`: leave out the fused triples of block `a64-tiny`.

Exit status: 0 pass, 1 mismatches only, 2 usage, 3 infrastructure
(oracle self-test failure, I/O error), 4 nothing checked.
-/

open X86FloatTest

def parseArgs : List String → Tiny.Cfg → Except String Tiny.Cfg
  | [], c => .ok c
  | "--fault" :: n :: rest, c => match FaultKind.ofString? n with
    | some k => parseArgs rest { c with fault := k }
    | none => .error s!"unknown fault {n}"
  | "--only" :: l :: rest, c =>
    parseArgs rest { c with only := some ((l.splitOn ",").filter (· ≠ "")) }
  | "--max-report" :: n :: rest, c => match n.toNat? with
    | some k => parseArgs rest { c with maxReport := k }
    | none => .error s!"bad --max-report {n}"
  | "--quiet" :: rest, c => parseArgs rest { c with quiet := true }
  | "--no-a64-fused" :: rest, c => parseArgs rest { c with a64Fused := false }
  | a :: _, _ => .error s!"unknown argument {a}"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e => IO.eprintln s!"unittests: {e}"; return 2
  | .ok cfg =>
    try Tiny.run cfg [("examples", checkBitExamples cfg.fault cfg.quiet),
      ("api", ApiCheck.check (quiet := cfg.quiet) (maxReport := cfg.maxReport)),
      ("runtime", RuntimeCheck.check), ("policy", PolicyTest.check),
      ("a64-tiny", Tiny.A64Test.run cfg), ("a64-kat", A64.checkKat cfg.fault cfg.quiet),
      ("a64-examples", A64.checkExamples cfg.fault cfg.quiet)]
    catch e => IO.eprintln s!"unittests: infrastructure error: {e}"; return 3

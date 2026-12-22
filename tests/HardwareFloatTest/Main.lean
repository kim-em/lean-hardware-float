import X86Float
import HardwareFloatTest.TinyTest
import HardwareFloatTest.BitExamples
import HardwareFloatTest.HalfExamples
import HardwareFloatTest.X87Examples
import HardwareFloatTest.X87LitExamples
import HardwareFloatTest.X87PrintExamples
import HardwareFloatTest.F128LitExamples
import HardwareFloatTest.F128PrintExamples
import HardwareFloatTest.X87Fast
import HardwareFloatTest.X87ExecCheck
import HardwareFloatTest.F128Fast
import HardwareFloatTest.ApiCheck
import HardwareFloatTest.ParseUnit
import HardwareFloatTest.StrtodUnit
import HardwareFloatTest.PrintfUnit
import HardwareFloatTest.ModuleUse
import HardwareFloatTest.ReadmeExamples
import HardwareFloatTest.NarrowImport
import HardwareFloatTest.ValueTypes
import HardwareFloatTest.ValueTypesRepr
import HardwareFloatTest.RuntimeCheck
import HardwareFloatTest.PolicyTest
import HardwareFloatTest.A64TinyTest
import HardwareFloatTest.A64Kat
import HardwareFloatTest.A64Examples
import HardwareFloatTest.A64Traps
import HardwareFloatTest.A64RefCheck
import HardwareFloatTest.A64CView
import HardwareFloatTest.A64CModuleUse
import HardwareFloatTest.A64CNarrowImport
import HardwareFloatTest.A64BFCvt
import HardwareFloatTest.ToIntEdge
import HardwareFloatTest.A64CClassify
import HardwareFloatTest.A64CNarrowRuntime
import HardwareFloatTest.CmpPredTest
import HardwareFloatTest.CoreFloat
import HardwareFloatTest.NativeTest
import HardwareFloatTest.CoreTypes
import HardwareFloatTest.Int128Test
import HardwareFloatTest.F128CView
import HardwareFloatTest.X87Tiny
import HardwareFloatTest.F128Kat
import HardwareFloatTest.F128Obs
import HardwareFloatTest.F128Diff
import HardwareFloatTest.F128DivSqrt
import HardwareFloatTest.X87TinyArith
import HardwareFloatTest.LibmTiny
import HardwareFloatTest.X87ArithExamples
import HardwareFloatTest.X87ScaleExamples
import HardwareFloatTest.X87CView
import HardwareFloatTest.X87PathCount
import HardwareFloatTest.X87PathCountPC
import HardwareFloatTest.X87PcUnmaskedExamples

open IEEEFloat

/-! Unit and exhaustive tests that need no external tools: the exhaustive
tiny-format tests (`HardwareFloatTest.TinyTest`) and the worked bit examples of
docs/SPEC.md against the specification (block `examples`,
`HardwareFloatTest.checkBitExamples`), and the compiled public API against
`Ref` in all six rounding modes (block `api`, `HardwareFloatTest.ApiCheck`),
and the speed of compiled API calls from a downstream `module` (block
`runtime`, `HardwareFloatTest.RuntimeCheck`), and the generic operations under
policies other than x86's (block `policy`, `HardwareFloatTest.PolicyTest`); and
for AArch64, the exhaustive tiny-format tests of the A64 specification
against an independent oracle (block `a64-tiny`, `HardwareFloatTest.A64TinyTest`),
the A64 hardware driver's known answers (block `a64-kat`,
`HardwareFloatTest.A64Kat`) and the AArch64 bit examples of docs/SPEC.md (block
`a64-examples`, `HardwareFloatTest.A64Examples`), and the permitted trap
outcomes (block `a64-traps`, `HardwareFloatTest.A64Traps`), and the A64
reference implementation and the compiled A64 API (which runs it through
`@[csimp]`) against the A64 specification (block `a64-ref`,
`HardwareFloatTest.A64RefCheck`), and the AArch64 C view's compiled results
against the core C contract (block `a64-c`, `HardwareFloatTest.A64CView`), and
the same for the `long double` (binary128) view (block `f128-c`,
`HardwareFloatTest.F128CView`), and `bfcvt` against an independent oracle of `FPConvertBF` (block `a64-bfcvt`,
`HardwareFloatTest.A64BFCvt`), and the compiled ordinary-C float-to-integer
conversions at the integer boundaries against the specification (block
`toint`, `HardwareFloatTest.ToIntEdge`), and the compiled A64 C-view
classification against the generic definitions (block `a64-classify`,
`HardwareFloatTest.A64CClassify`), and the comparison with a predicate argument
against the specification (block `cmppred`, `HardwareFloatTest.CmpPredTest`), and
the format-generic literal parser and printers read back against the exact
parser and the public entry points (block `literals`,
`HardwareFloatTest.ParseUnit`), and `strtod`'s scanner against an independent
recogniser and its specification against its implementation, with known
answers (block `strtod`, `HardwareFloatTest.StrtodUnit`), and the `printf`
conversions' known answers, rounding and decimal exponent (block `printf`,
`HardwareFloatTest.PrintfUnit`), and
the statements of the core `Float`/`Float32` bridge theorems on compiled
code (block `core-float`, `HardwareFloatTest.CoreFloat`), and the native path
against the integer implementation (block `native`,
`HardwareFloatTest.NativeTest`), and `decode` on core's `unpack`
against the field reading, with the value types' instances and the
specification's helpers (block `core-types`, `HardwareFloatTest.CoreTypes`), and
the explicit-integer-bit encodings and x87-style conversions
on tiny formats against a field reading and a rational oracle (block
`x87-tiny`, `HardwareFloatTest.X87Tiny`), known answers of the x87 `long
double` literal entry points (block `x87-literals`,
`HardwareFloatTest.X87LitExamples`), and the x87 printers on one encoding
of each class (block `x87-print`, `HardwareFloatTest.X87PrintExamples`), the
x87 arithmetic and comparison bit examples (block
`x87-arith-examples`, `HardwareFloatTest.X87ArithExamples`), the x87
`fscale`, `fxtract`, `fprem` and `fprem1` known answers (block
`x87-scale-examples`, `HardwareFloatTest.X87ScaleExamples`), the x87
arithmetic, `fma` and comparisons on tiny explicit-bit formats against an
independent model (block `x87-tiny-arith`, `HardwareFloatTest.X87TinyArith`),
spot cases of the x87 hardware reports against the `exec…`
operations under the full control word (block `x87-pc-unmasked`,
`HardwareFloatTest.X87PcUnmaskedExamples`), which inputs reach the fallbacks
of the precision-control and `exec…` fast paths (block `x87-pc-paths`,
`HardwareFloatTest.X87PathCountPC`), the
binary128 known answers (block `f128-kat`,
`HardwareFloatTest.F128Kat`), `f128diff`'s rule for unavailable oracle replies
(block `f128diff-unavailable`, `HardwareFloatTest.F128Diff`), the binary128 observation runs of
`tests/f128/obs` against the specification (block `f128-obs`,
`HardwareFloatTest.F128Obs`; run from the repository root), the compiled
binary128 API and its generic kernels on tiny formats against the
specification (block `f128-fast`, `HardwareFloatTest.F128Fast`), the wide
division and square-root kernels against the reference (block
`f128-divsqrt`, `HardwareFloatTest.F128DivSqrt`), and known answers of the
binary128 `long double` literal entry points and printers (blocks
`f128-literals`, `f128-print`, `HardwareFloatTest.F128LitExamples`,
`HardwareFloatTest.F128PrintExamples`).  The
inner blocks of
`a64-tiny` can be selected one by one (`--only a64-fcmp,a64-fmadd`), the
conversions to integer by mnemonic (`--only a64-fcvtzs,a64-scvtf`).

Options:
* `--fault <name>`: apply a fault variant (`swap ulp nan flag zerosign`)
  to the specification's outputs, or (`native`, block `native`) to the
  native path's; the run must then report failures; `dropflag` (the
  lowest raised flag dropped) applies to the binary128 blocks only, and
  needs `--only` to select nothing else;
* `--only <op,op,...>`: run only the named test blocks;
* `--max-report <n>`: print at most `n` mismatches (default 20);
* `--quiet`: print only failing blocks and the `TOTAL` line;
* `--no-a64-fused`: leave out the fused triples of block `a64-tiny`.

Exit status: 0 pass, 1 mismatches only, 2 usage, 3 infrastructure
(oracle self-test failure, I/O error), 4 nothing checked.
-/

open HardwareFloatTest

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

/-- The binary128 blocks, which take their own fault kinds (`F128.Fault`,
with `dropflag`). -/
def f128Blocks : List String := ["f128-kat", "f128-obs"]

def main (args : List String) : IO UInt32 := do
  -- `--fault dropflag` exists for the binary128 blocks only
  let (args, f128Fault) := match args.idxOf? "--fault" with
    | some i => match args[i + 1]? with
      | some n => match F128.Fault.ofString? n with
        | some k => (if k == F128.Fault.dropflag then args.eraseIdx (i + 1) |>.eraseIdx i else args, k)
        | none => (args, .none)
      | none => (args, .none)
    | none => (args, .none)
  match parseArgs args {} with
  | .error e => IO.eprintln s!"unittests: {e}"; return 2
  | .ok cfg =>
    if f128Fault == F128.Fault.dropflag &&
        !(cfg.only.isSome && cfg.only.all (fun l => l.all f128Blocks.contains)) then
      IO.eprintln s!"unittests: --fault dropflag needs --only with blocks among {f128Blocks}"
      return 2
    -- an inner A64 tiny selector (`--only a64-fcmp`) selects block `a64-tiny`,
    -- which then runs only the selected inner blocks
    let outer := match cfg.only with
      | some l => if Tiny.A64Test.selected cfg.only then { cfg with only := some ("a64-tiny" :: l) } else cfg
      | none => cfg
    try Tiny.run outer [("examples", checkBitExamples cfg.fault cfg.quiet),
      ("api", ApiCheck.check (quiet := cfg.quiet) (maxReport := cfg.maxReport)),
      ("runtime", RuntimeCheck.check), ("policy", PolicyTest.check),
      ("a64-tiny", Tiny.A64Test.run cfg), ("a64-kat", A64.checkKat cfg.fault cfg.quiet),
      ("a64-examples", A64.checkExamples cfg.fault cfg.quiet),
      ("a64-traps", A64.checkTraps cfg.quiet),
      ("a64-ref", A64.checkRef cfg.fault cfg.quiet cfg.maxReport),
      ("a64-c", A64C.checkC cfg.fault cfg.quiet cfg.maxReport),
      ("f128-c", F128C.check cfg.fault cfg.quiet cfg.maxReport),
      ("a64-bfcvt", A64.BFCvt.checkBlock cfg.fault cfg.quiet cfg.maxReport),
      ("toint", ToIntEdge.check cfg.fault),
      ("a64-classify", A64CClassify.check),
      ("cmppred", CmpPredTest.check),
      ("literals", ParseUnit.check),
      ("strtod", StrtodUnit.check),
      ("printf", PrintfUnit.check),
      ("core-float", CoreFloat.check cfg.fault),
      ("native", NativeTest.check cfg.fault),
      ("core-types", CoreTypes.check cfg.fault),
      ("int128", Int128Test.check),
      ("x87-examples", X87Examples.check cfg.quiet),
      ("x87-literals", X87LitExamples.check cfg.quiet),
      ("x87-print", X87PrintExamples.check cfg.quiet),
      ("f128-literals", F128LitExamples.check cfg.quiet),
      ("f128-print", F128PrintExamples.check cfg.quiet),
      ("x87-tiny", X87Tiny.check cfg.fault cfg.maxReport),
      ("x87-arith-examples", X87ArithExamples.check cfg.quiet),
      ("x87-scale-examples", X87ScaleExamples.check cfg.quiet),
      ("x87-tiny-arith", X87TinyArith.check cfg.fault cfg.maxReport),
      ("libm-tiny", LibmTiny.check cfg.fault cfg.maxReport),
      ("libm-kat", LibmKat.check cfg.quiet),
      ("x87-fast", do
        let (c1, f1) ← X87Fast.check cfg.maxReport
        let (c2, f2) ← X87ExecCheck.check cfg.maxReport
        return (c1 + c2, f1 + f2)),
      ("x87-cview", X87CView.check cfg.quiet),
      ("x87-paths", X87PathCount.check),
      ("x87-pc-paths", X87PathCountPC.check),
      ("x87-pc-unmasked", X87PcUnmaskedExamples.check cfg.quiet),
      ("f128-kat", F128.Kat.check f128Fault cfg.quiet),
      ("f128diff-unavailable", F128.unavailableSelfTest cfg.quiet),
      ("f128-obs", F128.Obs.check f128Fault cfg.quiet),
      ("f128-fast", F128Fast.check cfg.fault cfg.maxReport),
      ("f128-divsqrt", F128DivSqrt.check cfg.maxReport)]
    catch e => IO.eprintln s!"unittests: infrastructure error: {e}"; return 3

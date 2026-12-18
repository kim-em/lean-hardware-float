import X86Float
import X86FloatTest.TinyTest
import X86FloatTest.BitExamples
import X86FloatTest.HalfExamples
import X86FloatTest.X87Examples
import X86FloatTest.X87LitExamples
import X86FloatTest.X87PrintExamples
import X86FloatTest.F128LitExamples
import X86FloatTest.F128PrintExamples
import X86FloatTest.X87Fast
import X86FloatTest.F128Fast
import X86FloatTest.ApiCheck
import X86FloatTest.ParseUnit
import X86FloatTest.ModuleUse
import X86FloatTest.NarrowImport
import X86FloatTest.ValueTypes
import X86FloatTest.ValueTypesRepr
import X86FloatTest.RuntimeCheck
import X86FloatTest.PolicyTest
import X86FloatTest.A64TinyTest
import X86FloatTest.A64Kat
import X86FloatTest.A64Examples
import X86FloatTest.A64Traps
import X86FloatTest.A64RefCheck
import X86FloatTest.A64CView
import X86FloatTest.A64CModuleUse
import X86FloatTest.A64CNarrowImport
import X86FloatTest.A64BFCvt
import X86FloatTest.ToIntEdge
import X86FloatTest.A64CClassify
import X86FloatTest.A64CNarrowRuntime
import X86FloatTest.CmpPredTest
import X86FloatTest.CoreFloat
import X86FloatTest.NativeTest
import X86FloatTest.CoreTypes
import X86FloatTest.Int128Test
import X86FloatTest.F128CView
import X86FloatTest.X87Tiny
import X86FloatTest.F128Kat
import X86FloatTest.F128Obs
import X86FloatTest.F128Diff
import X86FloatTest.F128DivSqrt
import X86FloatTest.X87TinyArith
import X86FloatTest.X87ArithExamples
import X86FloatTest.X87CView
import X86FloatTest.X87PathCount
import X86FloatTest.X87PathCountPC
import X86FloatTest.X87PcUnmaskedExamples

open IEEEFloat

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
`a64-examples`, `X86FloatTest.A64Examples`), and the permitted trap
outcomes (block `a64-traps`, `X86FloatTest.A64Traps`), and the A64
reference implementation and the compiled A64 API (which runs it through
`@[csimp]`) against the A64 specification (block `a64-ref`,
`X86FloatTest.A64RefCheck`), and the AArch64 C view's compiled results
against the core C contract (block `a64-c`, `X86FloatTest.A64CView`), and
the same for the `long double` (binary128) view (block `f128-c`,
`X86FloatTest.F128CView`), and `bfcvt` against an independent oracle of `FPConvertBF` (block `a64-bfcvt`,
`X86FloatTest.A64BFCvt`), and the compiled ordinary-C float-to-integer
conversions at the integer boundaries against the specification (block
`toint`, `X86FloatTest.ToIntEdge`), and the compiled A64 C-view
classification against the generic definitions (block `a64-classify`,
`X86FloatTest.A64CClassify`), and the comparison with a predicate argument
against the specification (block `cmppred`, `X86FloatTest.CmpPredTest`), and
the statements of the core `Float`/`Float32` bridge theorems on compiled
code (block `core-float`, `X86FloatTest.CoreFloat`), and the native path
(milestone 18) against the integer implementation (block `native`,
`X86FloatTest.NativeTest`), and `decode` on core's `unpack` (milestone 19)
against the field reading (block `core-types`, `X86FloatTest.CoreTypes`), and
the explicit-integer-bit encodings (milestone 20a) and x87-style conversions
on tiny formats against a field reading and a rational oracle (block
`x87-tiny`, `X86FloatTest.X87Tiny`), known answers of the x87 `long
double` literal entry points (milestone 20b; block `x87-literals`,
`X86FloatTest.X87LitExamples`), and the x87 printers on one encoding
of each class (block `x87-print`, `X86FloatTest.X87PrintExamples`), the
x87 arithmetic and comparison bit examples of milestone 20c (block
`x87-arith-examples`, `X86FloatTest.X87ArithExamples`), the x87
arithmetic, `fma` and comparisons on tiny explicit-bit formats against an
independent model (block `x87-tiny-arith`, `X86FloatTest.X87TinyArith`),
spot cases of the milestone 20d hardware reports against the `exec…`
operations under the full control word (block `x87-pc-unmasked`,
`X86FloatTest.X87PcUnmaskedExamples`), which inputs reach the fallbacks
of the precision-control and `exec…` fast paths (block `x87-pc-paths`,
`X86FloatTest.X87PathCountPC`), the
binary128 known answers (milestone 21; block `f128-kat`,
`X86FloatTest.F128Kat`), `f128diff`'s rule for unavailable oracle replies
(block `f128diff-unavailable`, `X86FloatTest.F128Diff`), the binary128 observation runs of
`tests/f128/obs` against the specification (block `f128-obs`,
`X86FloatTest.F128Obs`; run from the package root), the compiled
binary128 API and its generic kernels on tiny formats against the
specification (block `f128-fast`, `X86FloatTest.F128Fast`), the wide
division and square-root kernels against the reference (block
`f128-divsqrt`, `X86FloatTest.F128DivSqrt`), and known answers of the
binary128 `long double` literal entry points and printers (blocks
`f128-literals`, `f128-print`, `X86FloatTest.F128LitExamples`,
`X86FloatTest.F128PrintExamples`).  The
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
      ("x87-tiny-arith", X87TinyArith.check cfg.fault cfg.maxReport),
      ("x87-fast", X87Fast.check cfg.maxReport),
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

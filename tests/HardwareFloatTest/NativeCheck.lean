/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean
import HardwareFloatTest.AuditCore

/-!
# The compiled call graph reaches host floating point only through the native entry points

Run by `scripts/audit.sh` (`lake -d tests env lean --run`).  The kernel-term walk of
`HardwareFloatTest.Audit` does not see compiler substitutions; this check reads
the compiled IR, which has every `@[csimp]` hook applied.

* `nativeIRProblems` on the three libraries: from every compiled declaration
  (auxiliary ones included), the walk reaches no host float declaration
  except through a native entry point, and each entry point calls only the
  allowed core operations (`nativePrimitives`), directly.
* The native path is reached: every declaration of
  `HardwareFloatTest.NativeUse` (a downstream `module` calling the API and the C
  view) calls its native entry point directly, and so does the compiled AArch64
  C view's arithmetic.
* `nativeBoundaryProblems`: no excluded API function (`…With`, `…Env`,
  binary16, bfloat16) reaches a native entry point, through its compiled
  code or its active `@[csimp]` substitution.
* Narrow imports: the definitions of `HardwareFloatTest.NativeNarrowX86` (a
  `module` importing only `X86Float.C.Fast`) and
  `HardwareFloatTest.NativeNarrowA64` (only `AArch64Float.Fast.Csimp`), and of
  `HardwareFloatTest.NativeNarrowX86API` (only `X86Float.API` and
  `X86Float.APIEnv`), `HardwareFloatTest.NativeNarrowX86Half` (only
  `X86Float.APIHalf`) and `HardwareFloatTest.NativeNarrowA64API` (only
  `AArch64Float.API`) call the fast
  integer implementation directly, never the API function, which would run
  the rational specification.
* The compiled order (`nativeOrderProblems`): every entry point with a
  floating-point operand branches on its integer NaN test before its first
  host float operation, so a NaN operand never reaches the host FPU.
* Negative cases: on `HardwareFloatTest.NativeBoundaryFixture`, the boundary
  check must report the four probes listed there, `csimpProblems` the two
  substitutions whose compiled replacements run a native entry point, and
  the order check `late`, which tests its operand after the host operation.  On `HardwareFloatTest.NativeCheckFixture`, with its own entry
  points, the check must report exactly the leaks listed there, and must not
  report the caller of an entry point.
-/

open Lean

/-- `(caller, entry point it must call)`. -/
def mustCall : List (Name × Name) :=
  let u := `HardwareFloatTest.NativeUse
  [(u ++ `x64add, `X86Float.Native.F64.add), (u ++ `x64sub, `X86Float.Native.F64.sub),
   (u ++ `x64mul, `X86Float.Native.F64.mul), (u ++ `x64div, `X86Float.Native.F64.div),
   (u ++ `x64sqrt, `X86Float.Native.F64.sqrt), (u ++ `x64fma, `X86Float.Native.F64.fma),
   (u ++ `x64fmadd132, `X86Float.Native.F64.fmadd132),
   (u ++ `x64fmadd213, `X86Float.Native.F64.fmadd213),
   (u ++ `x64fmadd231, `X86Float.Native.F64.fmadd231),
   (u ++ `x32add, `X86Float.Native.F32.add), (u ++ `x32sqrt, `X86Float.Native.F32.sqrt),
   (u ++ `x32fma, `X86Float.Native.F32.fma), (u ++ `xCdiv, `X86Float.Native.F64.div),
   (u ++ `xCfma, `X86Float.Native.F32.fma),
   (u ++ `a64add, `AArch64Float.Native.F64.add), (u ++ `a64madd, `AArch64Float.Native.F64.madd),
   (u ++ `a32div, `AArch64Float.Native.F32.div), (u ++ `a32sqrt, `AArch64Float.Native.F32.sqrt),
   (u ++ `aCmul, `AArch64Float.Native.F64.mul), (u ++ `aCsub, `AArch64Float.Native.F32.sub),
   (u ++ `x64ofU32, `X86Float.Native.F64.ofUInt32), (u ++ `x32ofU64, `X86Float.Native.F32.ofUInt64),
   (u ++ `xCofU64, `X86Float.Native.F64.ofUInt64), (u ++ `a64ofU64, `AArch64Float.Native.F64.ofUInt64),
   (u ++ `a32ofU32, `AArch64Float.Native.F32.ofUInt32),
   (u ++ `x64ofI64, `X86Float.Native.F64.ofInt64), (u ++ `xCofI32, `X86Float.Native.F32.ofInt32),
   (u ++ `a64cvtzs32, `AArch64Float.Native.F64.cvtzs32),
   (u ++ `a32cvtzu64, `AArch64Float.Native.F32.cvtzu64),
   (u ++ `a32ofI32, `AArch64Float.Native.F32.ofInt32)] ++
  -- the A64 C view is compiled where the API's native hooks are visible
  (["add", "sub", "mul", "div", "sqrt", "ofUInt32", "ofUInt64", "ofInt32", "ofInt64"].flatMap fun o =>
    [(`AArch64Float.C.Double ++ o.toName, `AArch64Float.Native.F64 ++ o.toName),
     (`AArch64Float.C.Single ++ o.toName, `AArch64Float.Native.F32 ++ o.toName)]) ++
  [(`AArch64Float.C.Double.fma, `AArch64Float.Native.F64.madd),
   (`AArch64Float.C.Single.fma, `AArch64Float.Native.F32.madd)]

/-- The modules with downstream calls under a narrow import of the integer
hooks, the prefixes of the fast implementation each call must reach directly,
and the API namespaces it must not call outside them. -/
def narrow : List (Name × List Name × List Name) :=
  [(`HardwareFloatTest.NativeNarrowX86, [`X86Float.Fast, `X86Float.C.Fast],
     [`X86Float.F64, `X86Float.F32, `X86Float.C, `X86Float.Native]),
   (`HardwareFloatTest.NativeNarrowA64, [`AArch64Float.Fast, `AArch64Float.F128.Fast, `AArch64Float.C.LongDouble.Fast],
     [`AArch64Float.F64, `AArch64Float.F32, `AArch64Float.Native]),
   (`HardwareFloatTest.NativeNarrowX86API, [`X86Float.Fast, `X86Float.C.Fast],
     [`X86Float.F64, `X86Float.F32, `X86Float.Native]),
   (`HardwareFloatTest.NativeNarrowA64API, [`AArch64Float.Fast, `AArch64Float.F128.Fast, `AArch64Float.C.LongDouble.Fast],
     [`AArch64Float.F64, `AArch64Float.F32, `AArch64Float.Native]),
   (`HardwareFloatTest.NativeNarrowX86Half, [`X86Float.Fast, `X86Float.C.Fast],
     [`X86Float.F16, `X86Float.BF16, `X86Float.Native])]

/-- Negative cases (`fixture` argument; a second import needs a process of its own). -/
unsafe def fixture : IO UInt32 := do
  let envF ← importModules #[{ module := `HardwareFloatTest.NativeCheckFixture },
    { module := `HardwareFloatTest.NativeBoundaryFixture }] {} (loadExts := true) (level := .private)
  let fx := `HardwareFloatTest.NativeFixture
  let (_, fprobs) ← nativeIRProblems envF (· == `HardwareFloatTest.NativeCheckFixture)
    [fx ++ `entryOk, fx ++ `entryBad]
  let expected := [`leak, `helper, `leakConv, `entryBad].map (fx ++ ·)
  let wrong := [`entryOk, `viaEntry, `leakDeep].map (fx ++ ·)
  let missed := expected.filter (!fprobs.contains ·)
  let spurious := fprobs.toList.filter (wrong.contains ·)
  IO.println s!"native check fixture: {fprobs.size} problems reported, missed {missed}, spurious {spurious}"
  let bx := `HardwareFloatTest.NativeBoundary
  let (_, bprobs) ← nativeBoundaryProblems envF (· == `HardwareFloatTest.NativeBoundaryFixture)
  let bExpected := [`F64.addWith, `F64.mulWith, `F64.macroWith, `F32.toBF16].map (bx ++ ·)
  let bWrong := [`F64.subWith, `addOk].map (bx ++ ·)
  let bMissed := bExpected.filter (!bprobs.contains ·)
  let bSpurious := bprobs.toList.filter (bWrong.contains ·)
  IO.println s!"native boundary fixture: {bprobs.size} problems reported, missed {bMissed}, spurious {bSpurious}"
  -- an unapproved substitution whose replacement's compiled code runs a native entry point
  let (nC, pC) ← csimpProblems envF (· == `HardwareFloatTest.NativeBoundaryFixture)
  IO.println s!"native csimp fixture: {nC} registrations read, {pC} problems reported (2 expected)"
  -- the compiled order: each entry point with a floating-point operand branches
  -- on the operand test before any host float operation
  let (_, oprobs) ← nativeOrderProblems envF [`HardwareFloatTest.NativeBoundary.late]
  IO.println s!"native order fixture: {oprobs.size} problems reported (1 expected)"
  return if missed.isEmpty && spurious.isEmpty && bMissed.isEmpty && bSpurious.isEmpty &&
    nC == 2 && pC == 2 && oprobs.size == 1 then 0 else 1

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if args == ["fixture"] then return ← fixture
  let env ← importModules #[{ module := `IEEEFloat },
    { module := `X86Float }, { module := `AArch64Float }, { module := `HardwareFloatTest.NativeUse },
    { module := `HardwareFloatTest.NativeNarrowX86 }, { module := `HardwareFloatTest.NativeNarrowA64 },
    { module := `HardwareFloatTest.NativeNarrowX86API }, { module := `HardwareFloatTest.NativeNarrowA64API },
    { module := `HardwareFloatTest.NativeNarrowX86Half }]
    {} (loadExts := true) (level := .private)
  let ours := fun (m : Name) =>
    m.getRoot == `X86Float || m.getRoot == `IEEEFloat || m.getRoot == `AArch64Float
  let (nRoots, probs) ← nativeIRProblems env ours
  IO.println s!"native path, compiled call graph: {nRoots} compiled declarations of the libraries, \
    {nativeEntryPoints.length} entry points, {probs.size} problems"
  let mut bad := probs.size
  let (nO, oprobs) ← nativeOrderProblems env
  IO.println s!"native path, operand test first: {nO} entry points with float operands, {oprobs.size} problems"
  bad := bad + oprobs.size
  let (nB, bprobs) ← nativeBoundaryProblems env ours
  IO.println s!"native path, integer-only boundary: {nB} excluded API declarations, {bprobs.size} reach a native entry point"
  bad := bad + bprobs.size
  let decls := irDecls env
  for (caller, entry) in mustCall do
    match decls.get? caller with
    | none => IO.println s!"{caller}: no IR declaration"; bad := bad + 1
    | some (_, d) =>
      if !(irCallees env d).contains entry then
        IO.println s!"{caller} does not call the native entry point {entry}: calls {irCallees env d}"
        bad := bad + 1
  IO.println s!"native path reached: {mustCall.length} compiled callers checked"
  -- under a narrow import of the integer hooks, the calls run the fast
  -- implementation (the IR of the narrow modules was compiled under their own imports)
  let mut nNarrow := 0
  for (mod, fast, banned) in narrow do
    let callers := decls.toList.filterMap fun (n, (m, d)) =>
      if m == mod && (mod.isPrefixOf n) && !(n matches .str _ "_boxed") then some (n, d) else none
    if callers.isEmpty then IO.println s!"{mod}: no compiled declarations"; bad := bad + 1
    for (n, d) in callers do
      nNarrow := nNarrow + 1
      let cs := irCallees env d
      let isFast := fun c => fast.any (·.isPrefixOf c)
      if !cs.any isFast || cs.any (fun c => !isFast c && banned.any (·.isPrefixOf c)) then
        IO.println s!"{n} (narrow import) does not run the fast implementation {fast}: calls {cs}"
        bad := bad + 1
  IO.println s!"narrow imports of the integer hooks: {nNarrow} compiled callers run the fast implementation"
  return if bad == 0 then 0 else 1

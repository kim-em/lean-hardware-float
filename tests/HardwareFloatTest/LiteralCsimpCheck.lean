/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean
import HardwareFloatTest.DegenGuard

/-!
# Literal conversion is compiled through the Clinger fast path

Run by `scripts/audit.sh`.  Compiled code after `import X86Float` runs
`ofDecimal` and `CLiteral.toBits` through the Clinger fast path (`@[csimp]`
targets `ofDecimalFast`, `toBitsFast`) and `ofHex` as `ofHexImpl`; the core
digit-form conversion and string-to-bits entry (`LitConv.DLit.toBits`,
`Literal.parseToBits`) through the copies compiled after that hook, and the
x87 literal entry points `X87.ofCLiteralWith?` and `X87.ofSignedLiteral?`
as their bounded forms (`…Impl?`).  And the compiled code of the x86 (the
public x87 entry points `X87.Ext.ofCLiteralWith?`, `X87.Ext.ofCLiteral?`
and `X87.Ext.ofSignedLiteral?` included) and A64 string parsers actually calls
`ofDecimalFast` and never the core `ofDecimalImpl` except through it: a `@[csimp]` lemma does not
change code compiled before it, so a parser that called a core function
compiled with `ofDecimalImpl` would pass the routing check and still be slow
(found by walking the IR call graph).  The fixture
`HardwareFloatTest/LiteralRouteFixture.lean`, which converts with
`DLit.toBitsBefore`, must be reported.  Under the narrow
`import IEEEFloat.Literal.Bounded`, without the Clinger hooks, `parseToBits`
is compiled as the bounded `parseToBitsImpl`: the `@[csimp]` map says so, and
the compiled code of `HardwareFloatTest/ModuleRuntimeBounded.lean` calls it
and never the exact `parseToBits`.

The x87 shortest printer `X87.toShortestDecimal` is compiled as
`X87.toShortestDecimalImpl`, whose code calls the natural-number search
`shortestCoreFast`, compiled as `shortestCoreInc` (`@[csimp]`
`shortestCoreFast_eq_inc`), and never the rational `shortestCore`; so do the
compiled public printers `X87.Ext.toShortestDecimal` and
`X87.Ext.toValueString` (`ToString`).
The walk records that `shortestCoreInc` is reached and goes on into its
callees, so a fallback to `shortestCore` (or the rational `searchK` and
`candAt`) inside the fast search is caught as well.  The same for the
binary128 printer `AArch64Float.F128.toShortestDecimal`, and for the generic
printer `Literal.toShortestDecimal` (compiled as `toShortestDecimalInc`, also
from the downstream calls of `HardwareFloatTest/LiteralPrintProbe.lean` at
binary64, x87 and binary128), and
the binary128 literal entry points and the A64 binary64 and binary32 ones
(`AArch64Float.F64`/`F32.ofCLiteralWith?`, `ofSignedLiteral?`) are routed to their bounded forms
(`…Impl?`, through `LitConv.DLit.toBitsBefore` for binary128 and
`DLit.toBitsBeforeFast` for the A64 binary64 and binary32 ones), whose compiled code reaches
no `Rat` function and no rational rounding; nor does that of the x87
entry points on `X87.Ext`.  The degenerate-format workers of
the core conversions are left out only under the guard that
`HardwareFloatTest/DegenGuard.lean` finds on the IR; the fixtures of
`HardwareFloatTest/DegenGuardFixture.lean` (a rational call in the well-formed
branch, the branches swapped) must be reported.  Finally the compiled decimal
parsers (x86, x87, A64 and binary128) reach the compiled power-of-ten helpers
`twoPowLeTenPowFast` and `log2TenPowFast` (and, with tininess detected before
rounding, `DLit.tinyBeforeFast`) and never `twoPowLeTenPow`, `log2TenPow` or
`DLit.tinyBefore` as defined: a caller compiled before their hooks would
build the large powers again.
-/

open Lean

/-- Walk the compiled call graph from `root` for `Rat` functions and the
rational rounding; whether `root` has IR, and the rational functions reached.
A degenerate-format worker is followed unless its caller's compiled body
guards the call (`DegenGuard.followed`). -/
def ratWalk (env : Environment) (root : Name) : Bool × Array Name := Id.run do
  let isRat (n : Name) : Bool :=
    (`Rat).isPrefixOf n || n == `IEEEFloat.round || n == `IEEEFloat.roundBits
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut found := false
  let mut rats : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n == root then found := true
    if isRat n then
      rats := rats.push n; continue
    match IR.findEnvDecl env n with
    | some d =>
      let used := (IR.collectUsedDecls env [d]).toList.filter (· != n)
      todo := HardwareFloatTest.DegenGuard.followed env n used ++ todo
    | none => if n == root then found := false
  return (found, rats)

/-- Walk the compiled call graph from `root`, stopping at `ofDecimalFast`:
whether `root` has IR, whether `ofDecimalFast` is reached, and whether the
exact `ofDecimalImpl` is reached other than through it. -/
def clingerWalk (env : Environment) (root : Name) : Bool × Bool × Bool := Id.run do
  let fast := `IEEEFloat.LitConv.ofDecimalFast
  let slow := `IEEEFloat.LitConv.ofDecimalImpl
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut reachesFast := false
  let mut reachesSlow := false
  let mut found := true
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if fast.isPrefixOf n then reachesFast := true; continue
    if slow.isPrefixOf n then reachesSlow := true; continue
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
    | none => if n == root then found := false
  return (found, reachesFast, reachesSlow)

/-- Every declaration reachable in the compiled call graph from `root`, and
whether `root` has IR. -/
def reachAll (env : Environment) (root : Name) : Bool × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match IR.findEnvDecl env n with
    | some d => todo := (IR.collectUsedDecls env [d]).toList.filter (· != n) ++ todo
    | none => pure ()
  return ((IR.findEnvDecl env root).isSome, seen)

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }, { module := `AArch64Float }] {} (loadExts := true)
    (level := .exported)
  let cs := Compiler.CSimp.ext.getState env
  let mut csBad := 0
  for (src, dst) in [(`IEEEFloat.ofDecimal, `IEEEFloat.LitConv.ofDecimalFast),
      (`IEEEFloat.CLiteral.toBits, `IEEEFloat.LitConv.toBitsFast),
      (`IEEEFloat.ofHex, `IEEEFloat.LitConv.ofHexImpl),
      (`IEEEFloat.LitConv.DLit.toBits, `IEEEFloat.LitConv.DLit.toBitsFast),
      (`IEEEFloat.Literal.parseToBits, `IEEEFloat.LitConv.parseToBitsFast),
      (`IEEEFloat.Literal.toShortestDecimal, `IEEEFloat.Literal.toShortestDecimalInc),
      (`IEEEFloat.Literal.shortestCoreFast, `IEEEFloat.Literal.shortestCoreInc),
      (`IEEEFloat.LitConv.DLit.tinyBefore, `IEEEFloat.LitConv.DLit.tinyBeforeFast),
      (`IEEEFloat.LitConv.twoPowLeTenPow, `IEEEFloat.LitConv.twoPowLeTenPowFast),
      (`IEEEFloat.LitConv.log2TenPow, `IEEEFloat.LitConv.log2TenPowFast),
      (`X86Float.X87.toShortestDecimal, `X86Float.X87.toShortestDecimalImpl),
      (`X86Float.X87.ofCLiteralWith?, `X86Float.X87.ofCLiteralWithImpl?),
      (`X86Float.X87.ofSignedLiteral?, `X86Float.X87.ofSignedLiteralImpl?),
      (`AArch64Float.F128.toShortestDecimal, `AArch64Float.F128.toShortestDecimalImpl),
      (`AArch64Float.F128.ofCLiteralWith?, `AArch64Float.F128.ofCLiteralWithImpl?),
      (`AArch64Float.F128.ofSignedLiteral?, `AArch64Float.F128.ofSignedLiteralImpl?),
      (`AArch64Float.F64.ofCLiteralWith?, `AArch64Float.F64.ofCLiteralWithImpl?),
      (`AArch64Float.F64.ofSignedLiteral?, `AArch64Float.F64.ofSignedLiteralImpl?),
      (`AArch64Float.F32.ofCLiteralWith?, `AArch64Float.F32.ofCLiteralWithImpl?),
      (`AArch64Float.F32.ofSignedLiteral?, `AArch64Float.F32.ofSignedLiteralImpl?)] do
    let got := (cs.map.find? src).map (·.toDeclName)
    if got != some dst then
      csBad := csBad + 1
      IO.println s!"csimp: {src} is compiled as {got}, expected {dst}"
  IO.println s!"literal conversion csimp routing: {csBad} wrong"
  -- under the narrow `import IEEEFloat.Literal.Bounded` (no Clinger fast
  -- path) `parseToBits` is compiled as the bounded `parseToBitsImpl`, and
  -- the compiled code of a downstream module of that import calls it and
  -- never the exact `parseToBits`
  enableInitializersExecution
  let envB ← importModules #[{ module := `HardwareFloatTest.ModuleRuntimeBounded }] {}
    (loadExts := true) (level := .private)
  let gotB := ((Compiler.CSimp.ext.getState envB).map.find? `IEEEFloat.Literal.parseToBits).map (·.toDeclName)
  let mut boundedBad := 0
  if gotB != some `IEEEFloat.Literal.parseToBitsImpl then
    boundedBad := boundedBad + 1
    IO.println s!"csimp under import IEEEFloat.Literal.Bounded: parseToBits is compiled as {gotB}, expected IEEEFloat.Literal.parseToBitsImpl"
  let callsB := Id.run do
    let mut seen : NameSet := {}
    let mut todo := [`HardwareFloatTest.ModuleRuntimeBounded.parseToBits64]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      match IR.findEnvDecl envB n with
      | some d => todo := (IR.collectUsedDecls envB [d]).toList.filter (· != n) ++ todo
      | none => pure ()
    return seen
  let rootB := (IR.findEnvDecl envB `HardwareFloatTest.ModuleRuntimeBounded.parseToBits64).isSome
  let implB := callsB.contains `IEEEFloat.Literal.parseToBitsImpl
  let exactB := callsB.contains `IEEEFloat.Literal.parseToBits
  if !rootB || !implB || exactB then boundedBad := boundedBad + 1
  IO.println s!"ModuleRuntimeBounded.parseToBits64 (import IEEEFloat.Literal.Bounded): IR found {rootB}, calls parseToBitsImpl {implB}, calls the exact parseToBits {exactB}"
  -- the IR call graph of the x86 string parsers, stopping at the fast path
  -- (function bodies are in the private part of the imported modules)
  enableInitializersExecution
  let envIR ← importModules #[{ module := `X86Float }, { module := `AArch64Float },
    { module := `HardwareFloatTest.DegenGuardFixture }, { module := `HardwareFloatTest.LiteralRouteFixture },
    { module := `HardwareFloatTest.LiteralPrintProbe }] {}
    (loadExts := true) (level := .private)
  let mut irBad := 0
  let parsers := [`X86Float.ofCLiteralWithImpl, `X86Float.F64.ofCLiteralWithImpl?,
    `X86Float.F64.ofSignedLiteralImpl?, `X86Float.F32.ofCLiteralWithImpl?,
    `X86Float.F32.ofSignedLiteralImpl?, `IEEEFloat.LitConv.parseToBitsFast,
    `AArch64Float.F64.ofCLiteralWithImpl?, `AArch64Float.F64.ofSignedLiteralImpl?,
    `AArch64Float.F32.ofCLiteralWithImpl?, `AArch64Float.F32.ofSignedLiteralImpl?,
    `X86Float.X87.Ext.ofCLiteralWith?, `X86Float.X87.Ext.ofCLiteral?,
    `X86Float.X87.Ext.ofSignedLiteral?]
  for root in parsers do
    let (found, reachesFast, reachesSlow) := clingerWalk envIR root
    if !found || !reachesFast || reachesSlow then
      irBad := irBad + 1
      IO.println s!"compiled {root}: IR found {found}, calls ofDecimalFast {reachesFast}, calls ofDecimalImpl directly {reachesSlow}"
  -- bite test: a parser converting with `DLit.toBitsBefore` (compiled before
  -- the Clinger hook) must be reported
  let (bf, bFast, bSlow) := clingerWalk envIR `HardwareFloatTest.LiteralRouteFixture.slowBefore
  let routeBite := !bf || bFast || !bSlow
  if routeBite then
    IO.println s!"bite: the fixture slowBefore is not reported (IR found {bf}, calls ofDecimalFast {bFast}, calls ofDecimalImpl directly {bSlow})"
  IO.println s!"x86 and A64 string parsers compiled through ofDecimalFast: {parsers.length - irBad} of {parsers.length}, 1 bite test, {if routeBite then 1 else 0} failed"
  -- the x87 (also on `Ext`), binary128 and generic shortest printers: shortestCoreInc
  -- (the compiled shortestCoreFast), never shortestCore, also not below the search;
  -- the generic printer also from downstream calls at binary64, x87 and binary128
  let mut prBad := 0
  for (nm, root, search) in [
      ("generic", `IEEEFloat.Literal.toShortestDecimalInc, `IEEEFloat.Literal.shortestCoreInc),
      ("generic binary64 downstream", `HardwareFloatTest.LiteralPrintProbe.generic64,
        `IEEEFloat.Literal.shortestCoreInc),
      ("generic x87 downstream", `HardwareFloatTest.LiteralPrintProbe.genericX87,
        `IEEEFloat.Literal.shortestCoreInc),
      ("generic binary128 downstream", `HardwareFloatTest.LiteralPrintProbe.generic128,
        `IEEEFloat.Literal.shortestCoreInc),
      ("x87", `X86Float.X87.toShortestDecimalImpl, `IEEEFloat.Literal.shortestCoreInc),
      ("x87 Ext", `X86Float.X87.Ext.toShortestDecimal, `IEEEFloat.Literal.shortestCoreInc),
      ("x87 Ext value string", `X86Float.X87.Ext.toValueString, `IEEEFloat.Literal.shortestCoreInc),
      ("binary128", `AArch64Float.F128.toShortestDecimalImpl, `IEEEFloat.Literal.shortestCoreInc)] do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut fastX := false
    let mut slowX := false
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if search.isPrefixOf n then fastX := true
      -- the rational search and its auxiliaries; a closed term (a constant
      -- the compiler shared, such as the `Int` zero `shortestCore._closed_0`
      -- that `decExpChars` uses) is not a call, and its body is walked
      let closed := match n with
        | .str _ c => c.startsWith "_closed"
        | _ => false
      if !closed && [`IEEEFloat.Literal.shortestCore, `IEEEFloat.Literal.searchK,
          `IEEEFloat.Literal.candAt].any (·.isPrefixOf n) then
        slowX := true; continue
      match IR.findEnvDecl envIR n with
      | some d => todo := (IR.collectUsedDecls envIR [d]).toList.filter (· != n) ++ todo
      | none => pure ()
    if !(fastX && !slowX) then prBad := prBad + 1
    IO.println s!"{nm} shortest printer compiled through {search}: {fastX}, calls shortestCore: {slowX}"
  -- the binary128, A64 binary64/binary32 and x87 literal entry points: integer arithmetic only, no `Rat`
  -- function and no rational rounding (`IEEEFloat.round`) reachable.  The
  -- core conversions `ofDecimalImpl` and `ofHexImpl` round the exact
  -- rational only in their degenerate-format workers (`¬ f.WF`, false for
  -- binary128); a call of one is left out only where the compiled body
  -- guards it with `wfB` (`DegenGuard.lean`)
  let mut ratBad := 0
  for root in [`AArch64Float.F128.ofCLiteralWithImpl?, `AArch64Float.F128.ofSignedLiteralImpl?,
      `AArch64Float.F64.ofCLiteralWithImpl?, `AArch64Float.F64.ofSignedLiteralImpl?,
      `AArch64Float.F32.ofCLiteralWithImpl?, `AArch64Float.F32.ofSignedLiteralImpl?,
      `X86Float.X87.Ext.ofCLiteralWith?, `X86Float.X87.Ext.ofCLiteral?,
      `X86Float.X87.Ext.ofSignedLiteral?] do
    let (found, rats) := ratWalk envIR root
    if !found || !rats.isEmpty then ratBad := ratBad + 1
    IO.println s!"compiled {root}: IR found {found}, rational functions reached {rats.toList}"
  -- the guard of the core conversions is found on their compiled code
  for n in [`IEEEFloat.LitConv.ofDecimalImpl, `IEEEFloat.LitConv.ofHexImpl] do
    unless HardwareFloatTest.DegenGuard.guardedBody envIR n do
      ratBad := ratBad + 1
      IO.println s!"compiled {n}: the degenerate-format call is not under the wfB guard"
  -- bite tests: a rational call in the well-formed branch, and the
  -- degenerate worker in the well-formed branch, must be reported
  let mut bite := 0
  for fx in [`HardwareFloatTest.DegenGuardFixture.ratInWF, `HardwareFloatTest.DegenGuardFixture.swapped] do
    let (found, rats) := ratWalk envIR fx
    if !found || rats.isEmpty then
      bite := bite + 1
      IO.println s!"bite: the fixture {fx} is not reported (IR found {found})"
  IO.println s!"literal rational walk: 2 bite tests, {bite} failed"
  -- the decimal parsers reach the compiled power-of-ten helpers (`PowTen`) and,
  -- with tininess before rounding, the compiled boundary comparison, and never
  -- the helpers as defined (code compiled before their hooks)
  let lc := `IEEEFloat.LitConv
  let mut helperBad := 0
  for (root, before) in [(`X86Float.F64.ofCLiteralWithImpl?, false), (`X86Float.F32.ofCLiteralWithImpl?, false),
      (`X86Float.F64.ofSignedLiteralImpl?, false), (`X86Float.F32.ofSignedLiteralImpl?, false),
      (`IEEEFloat.LitConv.parseToBitsFast, false), (`X86Float.X87.Ext.ofCLiteralWith?, false),
      (`X86Float.X87.Ext.ofCLiteral?, false), (`X86Float.X87.Ext.ofSignedLiteral?, false),
      (`AArch64Float.F64.ofCLiteralWithImpl?, true), (`AArch64Float.F64.ofSignedLiteralImpl?, true),
      (`AArch64Float.F32.ofCLiteralWithImpl?, true), (`AArch64Float.F32.ofSignedLiteralImpl?, true),
      (`AArch64Float.F128.ofCLiteralWithImpl?, true), (`AArch64Float.F128.ofSignedLiteralImpl?, true)] do
    let (found, seen) := reachAll envIR root
    let need := [lc ++ `twoPowLeTenPowFast, lc ++ `log2TenPowFast] ++
      (if before then [lc ++ `DLit.tinyBeforeFast] else [])
    let missing := need.filter (!seen.contains ·)
    -- a closed term (a constant the compiler shared, such as an `Int` literal
    -- `DLit.tinyBefore._closed_0` that the fast form reuses) is not a call
    let closed (n : Name) : Bool := match n with
      | .str _ c => c.startsWith "_closed"
      | _ => false
    let slow := seen.toList.filter fun n => !closed n &&
      [lc ++ `twoPowLeTenPow, lc ++ `log2TenPow, lc ++ `DLit.tinyBefore].any (·.isPrefixOf n)
    if !found || !missing.isEmpty || !slow.isEmpty then
      helperBad := helperBad + 1
      IO.println s!"compiled {root}: IR found {found}, fast helpers not reached {missing}, original helpers called {slow}"
  IO.println s!"decimal parsers compiled through the fast power-of-ten helpers: {14 - helperBad} of 14"
  return if csBad == 0 && boundedBad == 0 && irBad == 0 && !routeBite && prBad == 0 && ratBad == 0 && bite == 0 &&
    helperBad == 0 then 0 else 1

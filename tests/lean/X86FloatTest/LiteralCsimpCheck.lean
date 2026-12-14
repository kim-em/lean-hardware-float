/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Literal conversion is compiled through the Clinger fast path

Run by `scripts/audit.sh`.  Compiled code after `import X86Float` runs
`ofDecimal` and `Literal.toBits` through the Clinger fast path (`@[csimp]`
targets `ofDecimalFast`, `toBitsFast`) and `ofHex` as `ofHexImpl`; the core
digit-form conversion and string-to-bits entry (`LitConv.DLit.toBits`,
`Literal.parseToBits`) through the copies compiled after that hook.  And the
compiled code of the x86 string parsers actually calls `ofDecimalFast` and
never the core `ofDecimalImpl` except through it: a `@[csimp]` lemma does not
change code compiled before it, so a parser that called a core function
compiled with `ofDecimalImpl` would pass the routing check and still be slow
(found by walking the IR call graph).
-/

open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true) (level := .exported)
  let cs := Compiler.CSimp.ext.getState env
  let mut csBad := 0
  for (src, dst) in [(`IEEEFloat.ofDecimal, `X86Float.LitConv.ofDecimalFast),
      (`IEEEFloat.Literal.toBits, `X86Float.LitConv.toBitsFast),
      (`IEEEFloat.ofHex, `IEEEFloat.LitConv.ofHexImpl),
      (`IEEEFloat.LitConv.DLit.toBits, `X86Float.LitConv.DLit.toBitsFast),
      (`IEEEFloat.Literal.parseToBits, `X86Float.LitConv.parseToBitsFast)] do
    let got := (cs.map.find? src).map (·.toDeclName)
    if got != some dst then
      csBad := csBad + 1
      IO.println s!"csimp: {src} is compiled as {got}, expected {dst}"
  IO.println s!"literal conversion csimp routing: {csBad} wrong"
  -- the IR call graph of the x86 string parsers, stopping at the fast path
  -- (function bodies are in the private part of the imported modules)
  enableInitializersExecution
  let envIR ← importModules #[{ module := `X86Float }] {} (loadExts := true) (level := .private)
  let fast := `X86Float.LitConv.ofDecimalFast
  let slow := `IEEEFloat.ofDecimalImpl
  let mut irBad := 0
  let parsers := [`X86Float.ofCLiteralWithImpl, `X86Float.F64.ofCLiteralWithImpl?,
    `X86Float.F64.ofSignedLiteralImpl?, `X86Float.F32.ofCLiteralWithImpl?,
    `X86Float.F32.ofSignedLiteralImpl?, `X86Float.LitConv.parseToBitsFast]
  for root in parsers do
    let mut seen : NameSet := {}
    let mut todo := [root]
    let mut reachesFast := false
    let mut reachesSlow := false
    let mut missing := false
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if fast.isPrefixOf n then reachesFast := true; continue
      if slow.isPrefixOf n then reachesSlow := true; continue
      match IR.findEnvDecl envIR n with
      | some d => todo := (IR.collectUsedDecls envIR [d]).toList.filter (· != n) ++ todo
      | none => if n == root then missing := true
    if missing || !reachesFast || reachesSlow then
      irBad := irBad + 1
      IO.println s!"compiled {root}: IR found {!missing}, calls ofDecimalFast {reachesFast}, calls ofDecimalImpl directly {reachesSlow}"
  IO.println s!"x86 string parsers compiled through ofDecimalFast: {parsers.length - irBad} of {parsers.length}"
  return if csBad == 0 && irBad == 0 then 0 else 1

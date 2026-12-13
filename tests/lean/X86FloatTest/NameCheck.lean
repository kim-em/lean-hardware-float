/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Every pre-split `X86Float` name still resolves

Reads `tests/x86-names-pre-split.txt` (every public name `import X86Float`
exposed before the core was split out into `IEEEFloat`) and imports
`X86Float`.  Each name, apart from compiler and equation-lemma auxiliaries,
must either still be a declaration or be an alias (from the generated
`export`s, `scripts/gen-aliases.sh`) of the `IEEEFloat` declaration with the
same suffix, and not both.  Run by `scripts/audit.sh`; prints the counts and every name
that fails, and exits nonzero if any does.
-/

open Lean

def isAux (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) || s == "eq_def"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let [namesFile] := args | throw <| IO.userError "usage: namecheck NAMES"
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true)
  let aliases := aliasExtension.getState env
  let mut direct := 0
  let mut aliased := 0
  let mut skipped := 0
  let mut missing := 0
  for line in ← IO.FS.lines namesFile do
    let [nm, _, _] := (line.splitOn "\t").take 3 | continue
    let n := nm.toName
    if isAux n then
      skipped := skipped + 1
      continue
    if env.contains n then
      if aliases.contains n then
        -- both a declaration and an alias: `X86Float.R` would be ambiguous
        missing := missing + 1
        IO.println s!"ambiguous (declaration and alias): {n}"
      else
        direct := direct + 1
    else
      let core := n.replacePrefix `X86Float `IEEEFloat
      let targets := (aliases.find? n).getD []
      if core != n && env.contains core && targets.contains core then
        aliased := aliased + 1
      else
        missing := missing + 1
        IO.println s!"missing: {n}"
  IO.println s!"pre-split names: {direct} declarations, {aliased} aliases, {skipped} auxiliaries skipped, {missing} missing or ambiguous"
  return if missing == 0 then 0 else 1

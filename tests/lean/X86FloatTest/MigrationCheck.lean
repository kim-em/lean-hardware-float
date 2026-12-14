/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The milestone 19 migration table resolves

Run by `scripts/check-migration-table.sh` as
`lake env lean --run MigrationCheck.lean MODE TABLE` against a built checkout.
`old` (on `main` before milestone 19, commit bf425c9): every name of the first column resolves after
`import IEEEFloat X86Float AArch64Float`, as `#check @n` would resolve it
(aliases and equation lemmas generated on demand included), and every removed
module exists.  `new` (on milestone 19 or later): every replacement name of the third
column resolves, and no removed name does unless the table says it was kept
with a changed statement.  Module replacements are checked by the shell
script, which compiles their imports.
-/

open Lean

/-- Resolve `n` as a global constant, generating reserved names (equation
lemmas) on demand.  `none` if it does not resolve to exactly one constant. -/
def resolve (n : Name) : CoreM (Option Name) := do
  try
    let r ← realizeGlobalConstNoOverloadCore n
    return some r
  catch _ => return none

unsafe def main (args : List String) : IO UInt32 := do
  let [mode, table] := args | throw <| IO.userError "usage: MigrationCheck (old|new) TABLE"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `IEEEFloat }, { module := `X86Float },
    { module := `AArch64Float }] {} (loadExts := true)
  let rows := (← IO.FS.lines table).toList.filter (fun l => !l.startsWith "#" && !l.isEmpty)
    |>.map (·.splitOn "\t")
  let ctx : Core.Context := { fileName := "<migration>", fileMap := default, maxHeartbeats := 0 }
  let act : CoreM Nat := do
    let mut bad := 0
    for r in rows do
      let name := r.getD 0 ""
      let kind := r.getD 1 ""
      let repl := (r.getD 2 "").splitOn " " |>.filter (!·.isEmpty)
      if name.startsWith "module " then
        let m := (name.replace "module " "").toName
        if mode == "old" && !(env.header.moduleNames.contains m) then
          IO.println s!"old: module {m} is not a module of origin/main"; bad := bad + 1
        continue
      if mode == "old" then
        if (← resolve name.toName).isNone then
          IO.println s!"old: {name} does not resolve on origin/main"; bad := bad + 1
      else
        let kept := kind == "statement changed"
        if !kept && (← resolve name.toName).isSome then
          IO.println s!"new: {name} ({kind}) still resolves"; bad := bad + 1
        for x in repl do
          if (← resolve x.toName).isNone then
            IO.println s!"new: replacement {x} of {name} does not resolve"; bad := bad + 1
    return bad
  let (bad, _) ← act.toIO ctx { env }
  IO.println s!"migration table ({mode}): {rows.length} rows, {bad} problems"
  return if bad == 0 then 0 else 1

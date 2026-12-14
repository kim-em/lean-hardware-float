import Lean
import X86FloatTest.AuditCore

/-!
# The audit's check of compiler substitutions rejects a scoped `@[csimp]`

Loads the negative fixture `X86FloatTest.AuditCsimpFixture` (a `scoped`
`@[csimp]` rule into a bridge definition, absent from the active `@[csimp]`
map) and requires `csimpProblems` to report it.  Run by `scripts/audit.sh`.
-/

open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86FloatTest.AuditCsimpFixture }] {} (loadExts := true)
  let fixture := `X86FloatTest.AuditFixture.slowCanon_eq_canon
  let inMap := (Compiler.CSimp.ext.getState env).map.toList.any (·.2.thmName == fixture)
  let (n, p) ← csimpProblems env (· == `X86FloatTest.AuditCsimpFixture)
  IO.println s!"csimp fixture: in the active map {inMap}, {n} registrations read, {p} problems reported"
  return if n ≥ 1 && p ≥ 2 then 0 else 1

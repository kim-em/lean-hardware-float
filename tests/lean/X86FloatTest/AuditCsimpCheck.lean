import Lean
import X86FloatTest.AuditCore

/-!
# The audit's check of compiler substitutions rejects a scoped `@[csimp]`

Loads the negative fixture `X86FloatTest.AuditCsimpFixture` (a `scoped`
`@[csimp]` rule into a bridge definition, absent from the active `@[csimp]`
map) and requires `csimpProblems` to report it; and a global `@[csimp]` onto
host float arithmetic, which must be reported unless its replacement is
given as a native entry point.  Run by `scripts/audit.sh`.
-/

open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86FloatTest.AuditCsimpFixture }] {} (loadExts := true)
  let fixture := `X86FloatTest.AuditFixture.slowCanon_eq_canon
  let inMap := (Compiler.CSimp.ext.getState env).map.toList.any (·.2.thmName == fixture)
  let ours := (· == `X86FloatTest.AuditCsimpFixture)
  let (n, p) ← csimpProblems env ours []
  IO.println s!"csimp fixture: in the active map {inMap}, {n} registrations read, {p} problems reported"
  -- with `hostAdd` as an entry point, only the scoped rule into the bridge is reported
  let (_, pE) ← csimpProblems env ours [`X86FloatTest.AuditFixture.hostAdd]
  IO.println s!"csimp fixture with hostAdd as an entry point: {pE} problems reported"
  return if n ≥ 2 && p ≥ 3 && pE == 2 then 0 else 1

import Lean
import X86FloatTest.AuditCore

/-!
# The audit's check of compiler substitutions rejects a scoped `@[csimp]`

Loads the negative fixture `X86FloatTest.AuditCsimpFixture` (a `scoped`
`@[csimp]` rule into a bridge definition, absent from the active `@[csimp]`
map) and requires `csimpProblems` to report it; and a global `@[csimp]` onto
host float arithmetic, which must be reported unless the substitution
(source and target) is given as an approved native one.  Run by `scripts/audit.sh`.
-/

open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86FloatTest.AuditCsimpFixture }] {} (loadExts := true)
  let fixture := `X86FloatTest.AuditFixture.slowToOrdering_eq_toOrdering
  let inMap := (Compiler.CSimp.ext.getState env).map.toList.any (·.2.thmName == fixture)
  let ours := (· == `X86FloatTest.AuditCsimpFixture)
  let (n, p) ← csimpProblems env ours []
  IO.println s!"csimp fixture: in the active map {inMap}, {n} registrations read, {p} problems reported"
  let fx := `X86FloatTest.AuditFixture
  -- with `slowAdd` to `hostAdd` approved, only the scoped rule into the bridge is reported
  let (_, pE) ← csimpProblems env ours [(fx ++ `slowAdd, fx ++ `hostAdd)]
  IO.println s!"csimp fixture with slowAdd to hostAdd approved: {pE} problems reported"
  -- approving `hostAdd` as the target of another source does not approve this one
  let (_, pW) ← csimpProblems env ours [(fx ++ `otherAdd, fx ++ `hostAdd)]
  IO.println s!"csimp fixture with only otherAdd to hostAdd approved: {pW} problems reported"
  return if n ≥ 2 && p ≥ 3 && pE == 2 && pW == 3 then 0 else 1

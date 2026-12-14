import Lean
import X86FloatTest.AuditCore
import IEEEFloat
import X86Float
import X86Float.Legacy
import AArch64Float
import IEEEFloat.Core.LeanFloatSInt
import X86Float.LeanFloatSInt
import AArch64Float.LeanFloatSInt

/-!
# Axiom and host-float audit

For every declaration in a module of the three libraries (`IEEEFloat.*`,
`X86Float.*`, including `X86Float.Legacy`, and `AArch64Float.*`):
* every declaration (theorem, definition or opaque) may depend only on
  `propext`, `Classical.choice` and `Quot.sound` (so in particular no
  `sorryAx`, which `sorry` and `admit` both elaborate to, and no new axioms);
* no declaration is an `axiom`, and none is `@[extern]` or
  `@[implemented_by]` (except the compiler-generated `T.ctorIdx._impl`
  that Lean core attaches to every inductive's `T.ctorIdx`);
* no declaration outside the core-float bridge modules (`IEEEFloat.Core.*`,
  `X86Float.LeanFloat`, `AArch64Float.LeanFloat` and the non-module
  `X86Float.LeanFloatSInt`, `AArch64Float.LeanFloatSInt`) transitively refers to
  host floating point (`Float`, `Float32`, their operations or their
  models `Float.Model`, `Float32.Model`), or to a definition of a bridge
  module.  The walk includes the bodies of opaque constants and theorems,
  not only of definitions;
* no `@[csimp]` lemma lives in a bridge module, none is `scoped`, and no
  `@[csimp]` replacement is, or reaches, a bridge definition or host float,
  since the walk above sees kernel terms only and not compiler substitutions
  (`X86FloatTest.AuditCore.csimpProblems`, which reads every module's own
  registrations, scoped ones included; `X86FloatTest.AuditCsimpFixture` is
  a negative case that it must reject, run by `scripts/audit.sh`);
* in the bridge modules, theorems may refer to anything; every other
  declaration (the pure adapters between core's model and this library's
  types) may refer to core's model (`Float.Model.*`, `Float32.Model.*`) but
  not to `Float`, `Float32` or their operations.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `IEEEFloat }, { module := `X86Float },
    { module := `X86Float.Legacy }, { module := `AArch64Float },
    -- the non-module glue, which the umbrella modules cannot import
    { module := `IEEEFloat.Core.LeanFloatSInt }, { module := `X86Float.LeanFloatSInt },
    { module := `AArch64Float.LeanFloatSInt }] {} (loadExts := true)
  let mut bad := 0
  let mut nThms := 0
  let mut nDefs := 0
  let mut nCsimp := 0
  let mut seenMods : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some mod := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[mod.toNat]!
    if !(modName.getRoot == `X86Float || modName.getRoot == `IEEEFloat ||
        modName.getRoot == `AArch64Float) then continue
    seenMods := seenMods.insert modName
    match ci with
    | .axiomInfo _ =>
      IO.println s!"FORBIDDEN axiom: {n}"; bad := bad + 1
    | _ =>
      if ci matches .thmInfo _ then nThms := nThms + 1 else nDefs := nDefs + 1
      let (axs, _) ← (Lean.collectAxioms n : CoreM _).toIO
        { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 } { env := env }
      for a in axs do
        if !allowedAxioms.contains a then
          IO.println s!"FORBIDDEN axiom {a} used by {n}"; bad := bad + 1
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        -- Lean core gives every inductive `T` a `T.ctorIdx` implemented by the
        -- compiler-generated `T.ctorIdx._impl`; that is not a user annotation.
        let coreCtorIdx := n.isStr && n.getString! == "ctorIdx" && impl == n.str "_impl"
        if !coreCtorIdx then
          IO.println s!"FORBIDDEN @[implemented_by]: {n}"; bad := bad + 1
      if Lean.isExtern env n then
        IO.println s!"FORBIDDEN @[extern]: {n}"; bad := bad + 1
      let inBridge := isBridgeModule modName
      -- a bridge definition; theorems are excluded, since Lean realises the
      -- equation lemmas of library definitions on demand in whichever module
      -- first uses them, bridge modules included
      let isBridgeConst := fun c => (moduleOf env c).any isBridgeModule &&
        !((env.find? c).any (· matches .thmInfo _))
      if !inBridge then
        if let some f := reaches env (fun c => isHostFloat c || isBridgeConst c) (fun _ => false) n then
          IO.println s!"FORBIDDEN host float or bridge declaration {f} reachable from {n}"; bad := bad + 1
      else if !(ci matches .thmInfo _) then
        if let some f := reaches env (fun c => isHostFloat c && !isCoreModel c) isCoreModel n then
          IO.println s!"FORBIDDEN host float {f} reachable from bridge definition {n}"; bad := bad + 1
  for m in [`IEEEFloat.Core.LeanFloatSInt, `X86Float.LeanFloatSInt, `AArch64Float.LeanFloatSInt] do
    if !seenMods.contains m then
      IO.println s!"audit did not load the declarations of {m}"; bad := bad + 1
  -- compiler substitutions (`X86FloatTest.AuditCore.csimpProblems`)
  let (n, p) ← csimpProblems env fun m =>
    m.getRoot == `X86Float || m.getRoot == `IEEEFloat || m.getRoot == `AArch64Float
  nCsimp := n
  bad := bad + p
  IO.println s!"audit: {nThms} theorems, {nDefs} other declarations, {nCsimp} csimp lemmas, {bad} problems (IEEEFloat, X86Float, AArch64Float)"
  return if bad == 0 then 0 else 1

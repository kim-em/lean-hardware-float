import Lean
import X86Float

/-!
# Axiom and host-float audit

For every declaration in a `X86Float.*` module:
* every declaration (theorem, definition or opaque) may depend only on
  `propext`, `Classical.choice` and `Quot.sound` (so in particular no
  `sorryAx`, which `sorry` and `admit` both elaborate to, and no new axioms);
* no declaration is an `axiom`, and none is `@[extern]` or
  `@[implemented_by]` (except the compiler-generated `T.ctorIdx._impl`
  that Lean core attaches to every inductive's `T.ctorIdx`);
* no declaration transitively refers to host floating point (`Float`,
  `Float32` or their operations).  The walk includes the bodies of opaque
  constants and theorems, not only of definitions.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isHostFloat (n : Name) : Bool :=
  n.getRoot == `Float || n.getRoot == `Float32

/-- Constants transitively used by `c`, stopping at constants outside the
library and the prelude (whose own uses are checked separately). -/
partial def usesHostFloat (env : Environment) (start : Name) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [start]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if isHostFloat n then return some n
    let some ci := env.find? n | continue
    let refs := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants)).getD #[]
    todo := refs.toList ++ todo
  return none

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true)
  let mut bad := 0
  let mut nThms := 0
  let mut nDefs := 0
  for (n, ci) in env.constants.toList do
    let some mod := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[mod.toNat]!
    if !(`X86Float).isPrefixOf modName then continue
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
      if let some f := usesHostFloat env n then
        IO.println s!"FORBIDDEN host float {f} reachable from {n}"; bad := bad + 1
  IO.println s!"audit: {nThms} theorems, {nDefs} other declarations, {bad} problems"
  return if bad == 0 then 0 else 1

import Lean

/-!
# Shared parts of the audit (`X86FloatTest.Audit`)

The bridge-module predicate, the kernel-term walk, and the check of compiler
substitutions, which `X86FloatTest.AuditCsimpCheck` also runs on a negative
fixture.
-/

open Lean

def isHostFloat (n : Name) : Bool :=
  n.getRoot == `Float || n.getRoot == `Float32

/-- Core's pure float model, which the bridge's adapter definitions may use. -/
def isCoreModel (n : Name) : Bool :=
  (`Float.Model).isPrefixOf n || (`Float32.Model).isPrefixOf n

/-- The modules of the bridge between core's `Float`/`Float32` and this library. -/
def isBridgeModule (m : Name) : Bool :=
  (`IEEEFloat.Core).isPrefixOf m || m == `X86Float.LeanFloat || m == `AArch64Float.LeanFloat ||
    m == `X86Float.LeanFloatSInt || m == `AArch64Float.LeanFloatSInt

/-- The first constant transitively used by `start` that `bad` rejects, not
walking into constants that `stop` accepts. -/
partial def reaches (env : Environment) (bad stop : Name → Bool) (start : Name) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [start]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if n != start && bad n then return some n
    if n != start && stop n then continue
    let some ci := env.find? n | continue
    let refs := ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true) |>.map (·.getUsedConstants)).getD #[]
    todo := refs.toList ++ todo
  return none

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!


/-- A bridge definition (theorems are excluded: Lean realises the equation
lemmas of library definitions on demand in whichever module first uses them). -/
def isBridgeDef (env : Environment) (c : Name) : Bool :=
  (moduleOf env c).any isBridgeModule && !((env.find? c).any (· matches .thmInfo _))

/-- Every `@[csimp]` registration of the modules that `ours` accepts, read from
each module's own entries (so `scoped` ones, which are not in the active map
unless their namespace is open, are included), with whether it is scoped. -/
def csimpEntries (env : Environment) (ours : Name → Bool) : Array (Compiler.CSimp.Entry × Bool) := Id.run do
  let mut out := #[]
  let mut seen : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !ours m then continue
    for level in [OLeanLevel.exported, .server] do
      for e in Compiler.CSimp.ext.ext.getModuleEntries env i level do
        let (e, isScoped) := match e with
          | .global e => (e, false)
          | .scoped _ e => (e, true)
        -- an entry may be stored at more than one level
        if seen.contains e.thmName then continue
        seen := seen.insert e.thmName
        out := out.push (e, isScoped)
  return out

/-- Compiler substitutions: the walk of the audit reads kernel terms only, so a
`@[csimp]` replacement could route compiled code into the bridge.  Until the
native path (milestone 18), no `@[csimp]` lemma of the modules `ours` accepts
may be `scoped` (it would rewrite only callers that open its namespace, out of
sight of the active map) or live in a bridge module, and no replacement may
be, or reach, a bridge definition or host float.  Returns the number of
registrations checked and of problems, printing each problem. -/
def csimpProblems (env : Environment) (ours : Name → Bool) : IO (Nat × Nat) := do
  let entries := csimpEntries env ours
  let mut bad := 0
  for (entry, isScoped) in entries do
    let thmBridge := (moduleOf env entry.thmName).any isBridgeModule
    let toBridge := (moduleOf env entry.toDeclName).any isBridgeModule
    if isScoped then
      IO.println s!"FORBIDDEN scoped @[csimp] {entry.thmName} ({entry.fromDeclName} to {entry.toDeclName})"
      bad := bad + 1
    if thmBridge || toBridge then
      IO.println s!"FORBIDDEN @[csimp] {entry.thmName} into the bridge ({entry.toDeclName})"; bad := bad + 1
    else if let some f := reaches env (fun c => isHostFloat c || isBridgeDef env c) (fun _ => false)
        entry.toDeclName then
      IO.println s!"FORBIDDEN @[csimp] {entry.thmName}: replacement {entry.toDeclName} reaches {f}"
      bad := bad + 1
  return (entries.size, bad)

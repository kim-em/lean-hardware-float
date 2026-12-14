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

/-! ## The native path (milestone 18)

PLAN.md, *Proofs*: the only host float operations allowed in compiled code are
the core `Float`/`Float32` operations that core defines through its logical
model, reached only from the native entry points through proved `@[csimp]`
lemmas.  The two lists below are that policy. -/

/-- The core operations the native entry points may run: bit casts in and out,
and the model-defined arithmetic. -/
def nativePrimitives : List Name :=
  [``Float.ofBits, ``Float.toBits, ``Float.add, ``Float.sub, ``Float.mul, ``Float.div,
   ``Float.sqrt, ``Float.fma,
   ``Float32.ofBits, ``Float32.toBits, ``Float32.add, ``Float32.sub, ``Float32.mul,
   ``Float32.div, ``Float32.sqrt, ``Float32.fma,
   ``UInt32.toFloat, ``UInt64.toFloat, ``UInt32.toFloat32, ``UInt64.toFloat32]

/-- The operations of each architecture's binary32 and binary64 API that
compile to the native path, with the entry point of each:
`X86Float.F64.add` is replaced by `X86Float.Native.F64.add`, and so on. -/
def nativeOps : List (Name × List String) :=
  [(`X86Float, ["add", "sub", "mul", "div", "sqrt", "fma", "fmadd132", "fmadd213", "fmadd231",
     "ofUInt32", "ofUInt64"]),
   (`AArch64Float, ["add", "sub", "mul", "div", "sqrt", "madd", "ofUInt32", "ofUInt64"])]

/-- `(API function, native entry point)` for every native operation. -/
def nativePairs : List (Name × Name) :=
  nativeOps.flatMap fun (arch, ops) => ["F64", "F32"].flatMap fun w =>
    ops.map fun o => (arch ++ w.toName ++ o.toName, arch ++ `Native ++ w.toName ++ o.toName)

/-- The native entry points. -/
def nativeEntryPoints : List Name := nativePairs.map (·.2)

/-- The modules that define the native entry points. -/
def isNativeModule (m : Name) : Bool :=
  m == `X86Float.Native || m == `AArch64Float.Native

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
`@[csimp]` replacement could route compiled code into the bridge or onto the
host FPU.  No `@[csimp]` lemma of the modules `ours` accepts may be `scoped`
(it would rewrite only callers that open its namespace, out of sight of the
active map) or live in a bridge module.  Its replacement must be a native entry
point (`nativeEntryPoints`, milestone 18), or else neither be nor reach a
bridge definition or host float.  Returns the number of registrations checked
and of problems, printing each problem. -/
def csimpProblems (env : Environment) (ours : Name → Bool)
    (entryPoints : List Name := nativeEntryPoints) : IO (Nat × Nat) := do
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
    else if entryPoints.contains entry.toDeclName then
      pure ()
    else if let some f := reaches env (fun c => isHostFloat c || isBridgeDef env c) (fun _ => false)
        entry.toDeclName then
      IO.println s!"FORBIDDEN @[csimp] {entry.thmName}: replacement {entry.toDeclName} reaches {f}"
      bad := bad + 1
  return (entries.size, bad)

/-! ## The compiled call graph -/

/-- Every IR declaration of every loaded module, by name.  Read from the
modules' own IR entries, so that the auxiliary declarations the compiler
generates (`_lam`, `_boxed`, `_redArg`, specialisations, closed terms) are
included; they have no kernel constant and `IR.findEnvDecl` cannot find them. -/
def irDecls (env : Environment) : Std.HashMap Name (Name × IR.Decl) := Id.run do
  let mut m : Std.HashMap Name (Name × IR.Decl) := {}
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    let idx : ModuleIdx := i
    for d in IR.declMapExt.getModuleEntries env idx ++ IR.declMapExt.getModuleIREntries env idx do
      -- the IR entries carry the bodies; the `.olean` entries of a module are
      -- bodiless externs
      match m.get? d.name, d with
      | some (_, .fdecl ..), .extern .. => pure ()
      | _, _ => m := m.insert d.name (mod, d)
  return m

def Lean.IR.IRType.isFloat : IR.IRType → Bool
  | .float | .float32 => true
  | _ => false

/-- Does the body compute with a host float: a variable, join-point parameter
or case scrutinee of type `float`/`float32`? -/
partial def bodyHasFloat : IR.FnBody → Bool
  | .vdecl _ ty _ b => ty.isFloat || bodyHasFloat b
  | .jdecl _ ps v b => ps.any (·.ty.isFloat) || bodyHasFloat v || bodyHasFloat b
  | .case _ _ ty alts => ty.isFloat || alts.any (bodyHasFloat ·.body)
  | e => if e.isTerminal then false else bodyHasFloat e.body

/-- Is the IR declaration host floating point: a constant of `Float` or
`Float32`, a declaration with a float parameter or result, or one whose body
computes with floats? -/
def irIsHostFloat (n : Name) (d : IR.Decl) : Bool :=
  isHostFloat n || d.params.any (·.ty.isFloat) || d.resultType.isFloat ||
    match d with
    | .fdecl (body := b) .. => bodyHasFloat b
    | .extern .. => false

/-- Direct callees of an IR declaration. -/
def irCallees (env : Environment) (d : IR.Decl) : Array Name :=
  (IR.collectUsedDecls env [d]).filter (· != d.name)

/-- The compiled call graph after `@[csimp]` substitution (the IR is compiled
with the hooks applied).  Every IR declaration of a module that `ours`
accepts is a root.  Walking from the roots, and not into the native entry
points (`entryPoints`), no host float declaration may be reached
(`irIsHostFloat`), the roots included.  Walking from each entry point, the host
float declarations reached must all be `nativePrimitives`, called directly
from the entry point.  Each entry point must have an IR declaration that
calls one of the operations.  Returns
the number of roots and the declarations at fault (the host float declaration
reached from a root, or the entry point), printing each problem. -/
def nativeIRProblems (env : Environment) (ours : Name → Bool)
    (entryPoints : List Name := nativeEntryPoints) (primitives : List Name := nativePrimitives) :
    IO (Nat × Array Name) := do
  let decls := irDecls env
  let isEntry := fun (n : Name) => entryPoints.contains n
  let mut bad : Array Name := #[]
  -- the roots: every compiled declaration of our modules except the entry points
  let roots := decls.toList.filterMap fun (n, (mod, _)) =>
    if ours mod && !isEntry n then some n else none
  let mut seen : NameSet := {}
  let mut parent : Std.HashMap Name Name := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some (_, d) := decls.get? n | continue
    if irIsHostFloat n d then
      let mut path := [n]
      let mut c := n
      while true do
        match parent.get? c with
        | some p => path := p :: path; c := p
        | none => break
      let via := " → ".intercalate (path.map toString)
      IO.println s!"FORBIDDEN host float {n} in the compiled call graph outside the native entry points: {via}"
      bad := bad.push n
      continue
    for c in irCallees env d do
      if !seen.contains c && !isEntry c then
        if !parent.contains c then parent := parent.insert c n
        todo := c :: todo
  -- the entry points: only the allowed primitives, and only directly
  for e in entryPoints do
    let some (_, d) := decls.get? e
      | IO.println s!"native entry point {e} has no IR declaration"; bad := bad.push e; continue
    -- the walk sees the body: the entry point runs a core operation
    if !(irCallees env d).any fun c => primitives.contains c && !(c matches .str _ "ofBits" | .str _ "toBits") then
      IO.println s!"native entry point {e} calls no core operation: {irCallees env d}"
      bad := bad.push e
    let mut seenE : NameSet := {}
    let mut todoE := (irCallees env d).toList.map (·, true)
    while !todoE.isEmpty do
      let (n, direct) := todoE.head!
      todoE := todoE.tail!
      if seenE.contains n then continue
      seenE := seenE.insert n
      let some (_, dn) := decls.get? n | continue
      if irIsHostFloat n dn then
        if !(direct && primitives.contains n) then
          IO.println s!"FORBIDDEN host float {n} reached from native entry point {e}{if direct then "" else " (indirectly)"}"
          bad := bad.push e
        continue
      todoE := (irCallees env dn).toList.map (·, false) ++ todoE
  return (roots.length, bad)

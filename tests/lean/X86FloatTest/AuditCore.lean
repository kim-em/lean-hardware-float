import Lean

/-!
# Shared parts of the audit (`X86FloatTest.Audit`)

The bridge-module predicate, the kernel-term walk, and the check of compiler
substitutions, which `X86FloatTest.AuditCsimpCheck` also runs on a negative
fixture.
-/

open Lean

/-- Core's pure model types, which every declaration may use from milestone 19
on (PLAN.md, *Proofs*): `Float.Model.Format` with its parameters, the sign
type `UnpackedFloat.Sign`, `UnpackedFloat` itself with its constructors and
eliminators, and the encoding functions `pack`, `unpack` and their field
parts.  They are ordinary Lean definitions over `Nat`, `Int` and `BitVec`,
grant no host execution, and do not include core's model operations
(`UnpackedFloat.add`, `round`, …), which stay in the bridge. -/
def isCoreModelType (n : Name) : Bool :=
  (`Float.Model.Format).isPrefixOf n || (`Float.Model.UnpackedFloat.Sign).isPrefixOf n ||
  n == `Float.Model.UnpackedFloat ||
  coreModelTypeParts.any fun c => (`Float.Model.UnpackedFloat ++ c).isPrefixOf n
where
  coreModelTypeParts : List Name :=
    [`infinity, `notANumber, `zero, `finite, `rec, `casesOn, `recOn, `noConfusion,
     `noConfusionType, `ctorIdx, `pack, `unpack, `packComponents, `packedNaN, `packedInfinity,
     `packedZero, `unpackMantissa, `unpackExponent, `unpackSign]

/-- Host floating point: `Float`, `Float32`, their operations and their models,
except core's pure model types (`isCoreModelType`). -/
def isHostFloat (n : Name) : Bool :=
  (n.getRoot == `Float || n.getRoot == `Float32) && !isCoreModelType n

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
the model-defined arithmetic, and the conversions between integers and floats. -/
def nativePrimitives : List Name :=
  [``Float.ofBits, ``Float.toBits, ``Float.add, ``Float.sub, ``Float.mul, ``Float.div,
   ``Float.sqrt, ``Float.fma,
   ``Float32.ofBits, ``Float32.toBits, ``Float32.add, ``Float32.sub, ``Float32.mul,
   ``Float32.div, ``Float32.sqrt, ``Float32.fma,
   ``UInt32.toFloat, ``UInt64.toFloat, ``UInt32.toFloat32, ``UInt64.toFloat32,
   ``Int32.toFloat, ``Int64.toFloat, ``Int32.toFloat32, ``Int64.toFloat32,
   ``Float.toInt32, ``Float.toInt64, ``Float.toUInt32, ``Float.toUInt64,
   ``Float32.toInt32, ``Float32.toInt64, ``Float32.toUInt32, ``Float32.toUInt64]

/-- The operations of each architecture's binary32 and binary64 API that
compile to the native path, with the entry point of each:
`X86Float.F64.add` is replaced by `X86Float.Native.F64.add`, and so on. -/
def nativeOps : List (Name × List String) :=
  [(`X86Float, ["add", "sub", "mul", "div", "sqrt", "fma", "fmadd132", "fmadd213", "fmadd231",
     "ofUInt32", "ofUInt64", "ofInt32", "ofInt64"]),
   (`AArch64Float, ["add", "sub", "mul", "div", "sqrt", "madd", "ofUInt32", "ofUInt64",
     "ofInt32", "ofInt64", "cvtzs32", "cvtzs64", "cvtzu32", "cvtzu64"])]

/-- `(API function, native entry point)` for every native operation. -/
def nativePairs : List (Name × Name) :=
  nativeOps.flatMap fun (arch, ops) => ["F64", "F32"].flatMap fun w =>
    ops.map fun o => (arch ++ w.toName ++ o.toName, arch ++ `Native ++ w.toName ++ o.toName)

/-- `(C-view function, native entry point)` for the x86 C view, whose hooks are
in `X86Float/Native.lean`.  (The AArch64 C view is compiled where the API's
hooks are visible and has none of its own.) -/
def nativeCViewPairs : List (Name × Name) :=
  ["add", "sub", "mul", "div", "sqrt", "fma", "ofUInt32", "ofUInt64", "ofInt32", "ofInt64"].flatMap
    fun o => [(`X86Float.C.Double ++ o.toName, `X86Float.Native.F64 ++ o.toName),
              (`X86Float.C.Single ++ o.toName, `X86Float.Native.F32 ++ o.toName)]

/-- The approved native `@[csimp]` substitutions, source to target.  No other
`@[csimp]` lemma may have a replacement that reaches a host float. -/
def nativeCsimpPairs : List (Name × Name) := nativePairs ++ nativeCViewPairs

/-- The native entry points. -/
def nativeEntryPoints : List Name := nativePairs.map (·.2)

/-- The API functions that must keep the integer path: any declaration with a
name component ending in `With` or `Env` (the flag-returning forms, the other
rounding modes, every FPCR setting with FZ, DN or AHP), and any with a name
component containing `F16`: everything in a binary16 or bfloat16 namespace,
and the conversions to and from the half formats (`F32.toF16`,
`F32.toBF16`, `F64.toF16`, …). -/
def isExcludedApi (n : Name) : Bool :=
  n.components.any fun c => match c with
    | .str _ s => s.endsWith "With" || s.endsWith "Env" || (s.splitOn "F16").length > 1
    | _ => false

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

/-- The active `@[csimp]` chain from `n`: `n`, its replacement, that one's, and so on. -/
def csimpChain (csimp : SMap Name Compiler.CSimp.Entry) (n : Name) : List Name := Id.run do
  let mut out := [n]
  let mut c := n
  for _ in [0:16] do
    match csimp.find? c with
    | some e => if out.contains e.toDeclName then break
                out := out ++ [e.toDeclName]; c := e.toDeclName
    | none => break
  return out

/-- Does the code a caller of `start` runs reach a native entry point (`entries`)
or a host float declaration: walking from the active `@[csimp]` chain of
`start` through compiled callees?  `clean` memoises the declarations known to
reach neither.  Returns the declaration reached with a path, and the updated
memo. -/
def csimpTargetReachesHost (env : Environment) (decls : Std.HashMap Name (Name × IR.Decl))
    (csimp : SMap Name Compiler.CSimp.Entry) (entries : NameSet) (clean : NameSet) (start : Name) :
    Option (Name × String) × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut parent : Std.HashMap Name Name := {}
  let chain := csimpChain csimp start
  for (x, y) in chain.zip chain.tail do parent := parent.insert y x
  let mut todo := chain
  let mut hit : Option Name := none
  while !todo.isEmpty && hit.isNone do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n || clean.contains n then continue
    seen := seen.insert n
    if entries.contains n then hit := some n; break
    let some (_, d) := decls.get? n | continue
    if irIsHostFloat n d then hit := some n; break
    for c in irCallees env d do
      if !seen.contains c && !clean.contains c then
        if !parent.contains c then parent := parent.insert c n
        todo := c :: todo
  match hit with
  | some h =>
    let mut path := [h]
    let mut c := h
    while true do
      match parent.get? c with
      | some p => if path.contains p then break
                  path := p :: path; c := p
      | none => break
    return (some (h, " → ".intercalate (path.map toString)), clean)
  | none => return (none, seen.foldl (·.insert ·) clean)

/-- Compiler substitutions: the walk of the audit reads kernel terms only, so a
`@[csimp]` replacement could route compiled code into the bridge or onto the
host FPU.  No `@[csimp]` lemma of the modules `ours` accepts may be `scoped`
(it would rewrite only callers that open its namespace, out of sight of the
active map) or live in a bridge module.  Its substitution must be one of the
approved native ones (`nativeCsimpPairs`, milestone 18: source and target both
listed), or else its replacement must neither be nor reach a bridge
definition or host float, so a native entry point is reached only from its own
API function.  Returns the number of registrations checked
and of problems, printing each problem. -/
def csimpProblems (env : Environment) (ours : Name → Bool)
    (approved : List (Name × Name) := nativeCsimpPairs) : IO (Nat × Nat) := do
  let entries := csimpEntries env ours
  let decls := irDecls env
  let csimp := (Compiler.CSimp.ext.getState env).map
  let entrySet : NameSet := (nativeEntryPoints ++ approved.map (·.2)).foldl (·.insert ·) {}
  let mut clean : NameSet := {}
  let mut bad := 0
  for (entry, isScoped) in entries do
    let thmBridge := (moduleOf env entry.thmName).any isBridgeModule
    let toBridge := (moduleOf env entry.toDeclName).any isBridgeModule
    if isScoped then
      IO.println s!"FORBIDDEN scoped @[csimp] {entry.thmName} ({entry.fromDeclName} to {entry.toDeclName})"
      bad := bad + 1
    if thmBridge || toBridge then
      IO.println s!"FORBIDDEN @[csimp] {entry.thmName} into the bridge ({entry.toDeclName})"; bad := bad + 1
    else if approved.contains (entry.fromDeclName, entry.toDeclName) then
      pure ()
    else if let some f := reaches env (fun c => isHostFloat c || isBridgeDef env c) (fun _ => false)
        entry.toDeclName then
      IO.println s!"FORBIDDEN @[csimp] {entry.thmName}: replacement {entry.toDeclName} reaches {f}"
      bad := bad + 1
    else
      let (hit, clean') := csimpTargetReachesHost env decls csimp entrySet clean entry.toDeclName
      clean := clean'
      if let some (f, via) := hit then
        IO.println s!"FORBIDDEN @[csimp] {entry.thmName}: replacement {entry.toDeclName} runs {f} \
          in its compiled code: {via}"
        bad := bad + 1
  return (entries.size, bad)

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

/-- The integer-only boundary (PLAN.md, milestone 18): no excluded API
function (`isExcludedApi`) of a module that `ours` accepts may reach a native
entry point, neither through its compiled code nor through its active
`@[csimp]` substitution, which is what a downstream caller runs, nor through
its body when a caller expands it (`@[macro_inline]`, `@[inline]`, or no
compiled code of its own).  The walk follows the compiled call graph from the
root, from its active substitution chain, and from the constants of an
expanded body, each under its own chain.
Returns the number of roots and the roots at fault, printing a path for
each. -/
def nativeBoundaryProblems (env : Environment) (ours : Name → Bool)
    (entryPoints : List Name := nativeEntryPoints) : IO (Nat × Array Name) := do
  let decls := irDecls env
  let csimp := (Compiler.CSimp.ext.getState env).map
  let isEntry := fun (n : Name) => entryPoints.contains n
  let roots := decls.toList.filterMap fun (n, (mod, _)) =>
    if ours mod && isExcludedApi n then some n else none
  -- kernel-level API functions without IR of their own still have a substitution
  let csimpRoots := csimp.toList.filterMap fun (n, e) =>
    if isExcludedApi n && ((env.getModuleIdxFor? e.thmName).map fun i =>
        ours env.header.moduleNames[i.toNat]!).getD false then some n else none
  -- definitions that a caller expands (`@[macro_inline]`, `@[inline]`, or with
  -- no compiled code of their own): the constants of the body, each under its
  -- active substitution, as the caller compiles them
  let inModule := fun (n : Name) => ((env.getModuleIdxFor? n).map fun i =>
    ours env.header.moduleNames[i.toNat]!).getD false
  let expanded : List (Name × List Name) := env.constants.toList.filterMap fun (n, ci) =>
    match ci with
    | .defnInfo v =>
      let expands := (match Compiler.getInlineAttribute? env n with
        | some .noinline => false
        | some _ => true
        | none => !decls.contains n)
      if isExcludedApi n && inModule n && expands && !n.isInternal then
        some (n, v.value.getUsedConstants.toList.flatMap fun c => csimpChain csimp c)
      else none
    | _ => none
  let expandedMap : Std.HashMap Name (List Name) := expanded.foldl (fun m (n, cs) => m.insert n cs) {}
  let mut bad : Array Name := #[]
  -- reached-from memo: a declaration already known not to reach an entry point
  let mut clean : NameSet := {}
  let allRoots := (roots ++ csimpRoots ++ expanded.map (·.1)).eraseDups
  for r in allRoots do
    let start := csimpChain csimp r ++ (expandedMap.getD r [])
    let mut seen : NameSet := {}
    let mut parent : Std.HashMap Name Name := {}
    let mut todo := start
    let mut hit : Option Name := none
    while !todo.isEmpty && hit.isNone do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n || clean.contains n then continue
      seen := seen.insert n
      if isEntry n then hit := some n; break
      let some (_, d) := decls.get? n | continue
      for c in irCallees env d do
        if !seen.contains c && !clean.contains c then
          if !parent.contains c then parent := parent.insert c n
          todo := c :: todo
    match hit with
    | some h =>
      let mut path := [h]
      let mut c := h
      while true do
        match parent.get? c with
        | some p => path := p :: path; c := p
        | none => break
      let via := " → ".intercalate (path.map toString)
      let how := if path.head? == some r then ""
        else if (path.head?.map fun h => (csimpChain csimp r).contains h).getD false then
          " through its @[csimp] substitution"
        else " through its body, expanded at call sites"
      IO.println s!"FORBIDDEN excluded API {r} reaches the native entry point {h}{how}: {via}"
      bad := bad.push r
    | none => clean := seen.foldl (·.insert ·) clean
  return (allRoots.length, bad)

/-- Does the compiled body branch, on a path free of host float values, before
its first host float value?  Some alternative of that first `case` must
compute no host float (the integer path for a NaN operand). -/
partial def branchesBeforeFloat : IR.FnBody → Bool
  | .vdecl _ ty _ b => !ty.isFloat && branchesBeforeFloat b
  | .jdecl _ _ _ b => branchesBeforeFloat b
  | .case _ _ ty alts => !ty.isFloat && alts.any (!bodyHasFloat ·.body)
  | e => if e.isTerminal then false else branchesBeforeFloat e.body

/-- The native entry points with a floating-point operand: all but the
conversions from integers. -/
def nativeFloatOperandEntryPoints : List Name :=
  nativeEntryPoints.filter fun n => match n with
    | .str _ s => !s.startsWith "of"
    | _ => true

/-- The operand test comes first (PLAN.md, milestone 18: a NaN operand takes
the integer path and never reaches the host): the compiled body of each entry
point with a floating-point operand branches before its first host float
value (`branchesBeforeFloat`).  Moving the test after the host operation
fails this.  Returns the number of entry points and those at fault. -/
def nativeOrderProblems (env : Environment)
    (entryPoints : List Name := nativeFloatOperandEntryPoints) : IO (Nat × Array Name) := do
  let decls := irDecls env
  let mut bad : Array Name := #[]
  for e in entryPoints do
    match decls.get? e with
    | some (_, .fdecl (body := b) ..) =>
      if !branchesBeforeFloat b then
        IO.println s!"FORBIDDEN native entry point {e}: a host float value is computed before the operand test"
        bad := bad.push e
    | _ => IO.println s!"native entry point {e} has no compiled body"; bad := bad.push e
  return (entryPoints.length, bad)

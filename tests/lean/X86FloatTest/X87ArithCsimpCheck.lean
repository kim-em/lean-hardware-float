/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Compiled callers of the x87 entry points run the fast kernels

DOC
-/

open Lean

def k (s : String) : Name := `X86Float.X87.Fast ++ s.toName
def x (s : String) : Name := `X86Float.X87 ++ s.toName
def ld (s : String) : Name := `X86Float.C.LongDouble ++ s.toName
def cn (s : String) : Name := `X86Float.Consumer ++ s.toName

/-! ## Entry points -/

/-- The definitions under the entry namespaces that run the specification by
design and are not entry points (exact names). -/
def specOnly : List Name :=
  -- the specification helpers of `X87/Spec/Basic.lean` and `X87/Arith/Basic.lean`
  -- that have no fast counterpart: the operations built on them are hooked
  (["roundedUp", "roundedUpInt", "fldFrom", "fstTo", "toInt?", "toIntRound?", "widenMem", "mem32",
    "mem64", "memInt", "arith2"].map x) ++
  -- the operation semantics of `X87/Theory.lean` and `X87/TheoryArith.lean`
  (["fistOp", "fstOp", "toIntOp", "toIntRoundOp", "ArithOp.exact", "ArithOp.spec", "arithOut",
    "intBits", "nanResult"].map x) ++
  -- the literal parser and the printer, routed and checked by `LiteralCsimpCheck.lean`
  (["ofCLiteral?", "ofCLiteralWith?", "ofCLiteralWithImpl?", "ofSignedLiteral?",
    "ofSignedLiteralImpl?", "decCharsOf", "decCharsOfFast", "toDecChars", "toShortestDecimal",
    "toShortestDecimalImpl"].map x) ++
  -- the C contract of `C.LongDouble`: the operator semantics the contract is stated over,
  -- and the decidability instances, which compare with the target-independent reference
  (["BinOp.eval87", "UnOp.eval87", "fmaOp", "storeOp", "toIntAnnexFOp", "toUIntAnnexFOp",
    "instDecidableBinPermitted", "instDecidableUnPermitted", "instDecidableFmaPermitted",
    "instDecidableToFloatPermitted", "instDecidableToDoublePermitted",
    "instDecidableOfFloatPermitted", "instDecidableOfDoublePermitted",
    "instDecidableToIntAnnexFPermitted"].map ld)

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- `n` is under an entry namespace: `X86Float.X87` without its `Fast` and
`Ref` implementation namespaces, `X86Float.C.LongDouble`, or defined in
`X86Float/Consumer/X87.lean`. -/
def inScope (env : Environment) (n : Name) : Bool :=
  ((`X86Float.X87).isPrefixOf n && !(`X86Float.X87.Fast).isPrefixOf n &&
    !(`X86Float.X87.Ref).isPrefixOf n) ||
  (`X86Float.C.LongDouble).isPrefixOf n || moduleOf env n == `X86Float.Consumer.X87

/-- The entry points: every public, non-internal `def` or `opaque` in scope
with compiled code or a `@[csimp]` hook, less `specOnly`. -/
def entryPoints (env : Environment) (extra : List Name := []) : Array Name := Id.run do
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut es : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless inScope env n || extra.contains n do continue
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if n.isInternal || isPrivateName n || specOnly.contains n then continue
    unless (IR.findEnvDecl env n).isSome || csimp.contains n do continue
    es := es.push n
  return es.qsort (·.toString < ·.toString)

/-- The probe modules and the one module each imports. -/
def probes : List (Name × Name) :=
  [(`X87ProbeFull, `X86Float), (`X87ProbeSpec, `X86Float.X87.Spec),
   (`X87ProbeArith, `X86Float.X87.Arith), (`X87ProbeEnv, `X86Float.X87.Env),
   (`X87ProbeLongDouble, `X86Float.C.LongDouble),
   (`X87ProbePermitted, `X86Float.C.LongDouble.Permitted),
   (`X87ProbeConsumer, `X86Float.Consumer.X87), (`X87ProbePolicy, `X86Float.X87.Policy),
   (`X87ProbeLiteral, `X86Float.X87.Literal), (`X87ProbePrint, `X86Float.X87.Print),
   (`X87ProbeTheory, `X86Float.X87.Theory), (`X87ProbeTheoryArith, `X86Float.X87.TheoryArith)]

def probeModule (p : Name) : Name := `X86FloatTest ++ p

/-- The modules that hold definitions without their hooks: the definitions
of `X87/Spec/Basic.lean` and `X87/Arith/Basic.lean`, and the reference and
fast implementation modules below the hook modules.  Every other module of
the library that imports an entry point's module also imports its hook. -/
def defsModules : List Name :=
  [`X86Float.X87.Spec.Basic, `X86Float.X87.Arith.Basic, `X86Float.X87.Ref,
   `X86Float.X87.FastBasic, `X86Float.X87.FastRound, `X86Float.X87.FastConv, `X86Float.X87.FastOfInt,
   `X86Float.X87.FastStore, `X86Float.X87.FastInt, `X86Float.X87.FastAdd, `X86Float.X87.FastMul,
   `X86Float.X87.FastDiv, `X86Float.X87.FastSqrt, `X86Float.X87.FastArith, `X86Float.X87.FastFma,
   `X86Float.X87.FastCmp, `X86Float.X87.CsimpArith]

/-- The modules imported by `m`, transitively, with `m`. -/
def importClosure (env : Environment) (m : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [m]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdx? n | continue
    for imp in env.header.moduleData[i.toNat]!.imports do todo := imp.module :: todo
  return seen

/-! ## Routes -/

/-- The exact first `@[csimp]` target of each hooked entry point. -/
def hooked : List (Name × Name) :=
  (["add", "arith", "arithInt", "arithM32", "arithM64", "arithReg", "cmpPred", "cmpPredWith",
    "compare", "div", "fcom", "fcomM32", "fcomM64", "fcomi", "fma", "fsqrt", "ftst", "fucom",
    "fucomi", "mul", "sqrt", "sub", "cls", "fabs", "fchs", "fild", "fist", "fisttp", "fld32",
    "fld64", "fst32", "fst64", "fxam", "fxamClass", "ofInt", "ofInt128", "ofInt64", "ofUInt128",
    "ofUInt64", "toInt128?", "toInt16?", "toInt32?", "toInt64?", "toUInt128?", "toUInt16?",
    "toUInt32?", "toUInt64?"].map fun o => (x o, k o)) ++
  (["add", "sub", "mul", "div", "sqrt", "fma", "toFloat", "toDouble", "toInt32AnnexF",
    "toInt64AnnexF", "toUInt32AnnexF", "toUInt64AnnexF", "fmin", "fmax"].map fun o =>
    (ld o, ld (o ++ "Fast")))

def arithFb : List Name := [k "rndSlow", k "arithRef"]
def sqrtFb : List Name := [k "sqrtRef"]
def fmaFb : List Name := [k "rndSlow", k "fmaSlow"]
def cmpFb : List Name := [x "compare"]
def m32Fb : List Name := [x "mem32"]
def m64Fb : List Name := [x "mem64"]
def intFb : List Name := [x "memInt", x "Ref.ofInt"]
def arithK : List Name := [k "addW", k "mulW", k "divW"]

/-- Each entry point with a kernel or a fallback: the kernels its compiled
code must reach and the fallbacks it may reach.  Any other entry point must
reach no rational node at all. -/
def routes : List (Name × List Name × List Name) :=
  ([("add", [k "addW"]), ("sub", [k "addW"]), ("mul", [k "mulW"]), ("div", [k "divW"]),
    ("arith", arithK), ("arithReg", arithK), ("arithEnv", arithK), ("arithRegEnv", arithK)].map
    fun (o, ks) => (x o, ks, arithFb)) ++
  ([("arithM32", m32Fb), ("arithM64", m64Fb), ("arithInt", intFb), ("arithM32Env", m32Fb),
    ("arithM64Env", m64Fb), ("arithIntEnv", intFb)].map fun (o, fb) => (x o, arithK, arithFb ++ fb)) ++
  (["sqrt", "fsqrt", "fsqrtEnv"].map fun o => (x o, [k "sqrtW"], sqrtFb)) ++
  (["fma", "fmaEnv"].map fun o => (x o, [k "fmaW"], fmaFb)) ++
  (["compare", "fcom", "fucom", "fcomi", "fucomi", "cmpPredWith", "cmpPred", "fcomEnv", "fucomEnv",
    "fcomiEnv", "fucomiEnv"].map fun o => (x o, [k "cmpW"], cmpFb)) ++
  ([("fcomM32", m32Fb), ("fcomM64", m64Fb), ("fcomM32Env", m32Fb), ("fcomM64Env", m64Fb)].map
    fun (o, fb) => (x o, [k "cmpW"], cmpFb ++ [x (o.replace "Env" "")] ++ fb)) ++
  (["fild", "ofInt", "fildEnv"].map fun o => (x o, [k "ofIntBig"], [k "rndSlow", x "Ref.ofInt"])) ++
  (["ofInt128", "ofUInt128"].map fun o => (x o, [k "ofIntBig"], [k "rndSlow"])) ++
  ([("fist", [x "Ref.fist"]), ("fisttp", [x "Ref.fist"]), ("fistEnv", [x "Ref.fist"]),
    ("fisttpEnv", [x "Ref.fist"])].map fun (o, fb) => (x o, [], fb)) ++
  ([("add", [k "addW"], arithFb), ("sub", [k "addW"], arithFb), ("mul", [k "mulW"], arithFb),
    ("div", [k "divW"], arithFb), ("sqrt", [k "sqrtW"], sqrtFb), ("fma", [k "fmaW"], fmaFb),
    ("addFast", [k "addW"], arithFb), ("subFast", [k "addW"], arithFb),
    ("mulFast", [k "mulW"], arithFb), ("divFast", [k "divW"], arithFb),
    ("sqrtFast", [k "sqrtW"], sqrtFb), ("fmaFast", [k "fmaW"], fmaFb),
    ("ofInt128", [k "ofIntBig"], [k "rndSlow"]), ("ofUInt128", [k "ofIntBig"], [k "rndSlow"]),
    ("toUInt32AnnexF", [ld "toUIntAnnexFFin"], []), ("toUInt64AnnexF", [ld "toUIntAnnexFFin"], []),
    ("fmin", [`IEEEFloat.Fast.cmpKeyB], []), ("fmax", [`IEEEFloat.Fast.cmpKeyB], []),
    ("ofUInt64", [k "addW"], arithFb ++ m32Fb)] ++
   (["eq", "ne", "lt", "le", "gt", "ge"].map fun o => (o, [k "cmpW"], cmpFb))).map
    (fun (o, ks, fb) => (ld o, ks, fb)) ++
  [(cn "u64ToF80With", [k "addW"], arithFb ++ m32Fb),
   (cn "f80ToU64Seq", [k "addW", k "cmpW"], arithFb ++ cmpFb),
   (cn "f80ToU64With", [k "addW", k "cmpW"], arithFb ++ cmpFb),
   (cn "fistTruncEnv", [], [x "Ref.fist"])]

def routeOf (e : Name) : List Name × List Name :=
  match routes.find? (·.1 == e) with
  | some (_, ks, fb) => (ks, fb)
  | none => ([], [])

/-- Each kernel and its allowed fallbacks, walked on its own. -/
def kernels : List (Name × List Name) :=
  [(k "addW", [k "rndSlow"]), (k "mulW", [k "rndSlow"]), (k "divW", [k "rndSlow"]),
   (k "sqrtW", []), (k "fmaW", [k "rndSlow"]), (k "cmpW", []), (k "ofIntBig", [k "rndSlow"])]

/-! ## Rational nodes -/

/-- The specification functions of `X87/Spec/Basic.lean` and
`X87/Arith/Basic.lean` that compute values (not the bit-level helpers
`ofCanon`, `reg`, `markDE`, `unsupportedResult`, `cmpOutcome`), and the
spec-only definitions. -/
def specFns : List Name :=
  ["fld32", "fld64", "fst32", "fst64", "ofInt", "fild", "fist", "fisttp", "add", "sub", "mul",
   "div", "sqrt", "fma", "arith", "arithReg", "arithM32", "arithM64", "arithInt", "fsqrt",
   "compare", "fcom", "fcomM32", "fcomM64", "fucom", "ftst", "fcomi", "fucomi", "cmpPredWith",
   "cmpPred"].map x ++ specOnly ++ [`X86Float.C.toUIntAnnexF, `IEEEFloat.C.fmin, `IEEEFloat.C.fmax]

/-- `n` is a specification function or one of its compiled auxiliaries. -/
def specOf : Name → Bool
  | .anonymous => false
  | n@(.str p _) => specFns.contains n || specOf p
  | n@(.num p _) => specFns.contains n || specOf p

/-- Integer code under the rational prefixes, walked like any other
declaration (with its compiled auxiliaries). -/
def integerDecls : List Name :=
  [`X86Float.Spec.intIndefinite, x "Ref.fxamOf", `IEEEFloat.Ref.cmp, `IEEEFloat.Ref.sint]

/-- `n` is one of `ns` or a compiled auxiliary of one. -/
def under (ns : List Name) : Name → Bool
  | .anonymous => false
  | n@(.str p _) => ns.contains n || under ns p
  | n@(.num p _) => ns.contains n || under ns p

/-- A compiled closed term (`_closed_N`) is a value, not a function: it is
walked, and its code is checked, whatever its name. -/
def isClosed : Name → Bool
  | .str _ s => s.startsWith "_closed"
  | _ => false

def isRational (n : Name) : Bool :=
  !isClosed n && !under integerDecls n &&
    (specOf n || (`Rat).isPrefixOf n || (`IEEEFloat.Spec).isPrefixOf n ||
    (`X86Float.Spec).isPrefixOf n || (`IEEEFloat.Ref).isPrefixOf n || (`X86Float.Ref).isPrefixOf n ||
    (`X86Float.X87.Ref).isPrefixOf n)

/-! ## The walk -/

structure Walk where
  /-- Every declaration reached. -/
  seen : NameSet := {}
  /-- The allowed fallbacks reached. -/
  fallbacks : NameSet := {}
  /-- The rational nodes reached outside the fallbacks, with a call path. -/
  rational : Array (Name × List Name) := #[]

/-- Walk the whole compiled call graph from `c`: a callee on `allowed` is
recorded and not entered, a rational callee is recorded as a violation, and
every other callee is walked. -/
def walk (env : Environment) (c : Name) (allowed : List Name) : Walk := Id.run do
  let mut w : Walk := {}
  let mut todo : List (Name × List Name) := [(c, [])]
  while !todo.isEmpty do
    let (n, path) := todo.head!
    todo := todo.tail!
    if w.seen.contains n then continue
    w := { w with seen := w.seen.insert n }
    let some d := IR.findEnvDecl env n | continue
    for callee in (IR.collectUsedDecls env [d]).toList do
      if callee == n then continue
      if allowed.contains callee then
        w := { w with fallbacks := w.fallbacks.insert callee }
      else if isRational callee then
        w := { w with rational := w.rational.push (callee, n :: path) }
      else todo := (callee, n :: path) :: todo
  return w

def reaches (w : Walk) (kern : Name) : Bool :=
  w.seen.contains kern || w.seen.contains (kern ++ `_redArg)

/-- Report a walk's violations and missing kernels; the number of problems. -/
def report (what : Name) (w : Walk) (kerns : List Name) : IO Nat := do
  let mut bad := 0
  for (r, path) in w.rational do
    bad := bad + 1
    IO.println s!"{what} reaches {r} outside its fallbacks: {(r :: path).reverse}"
  for kern in kerns do
    if !reaches w kern then
      bad := bad + 1; IO.println s!"compiled {what} does not reach the kernel {kern}"
  return bad

/-! ## Probe generation -/

def probeSource (env : Environment) (p imp : Name) (es : Array Name) : String := Id.run do
  let mut s := s!"/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import {imp}

/-!
# Compiled callers of the x87 entry points under `import {imp}`

A downstream `module` that imports only `{imp}` and calls every x87 entry
point it provides, one definition per entry point.  Written by
`lake env lean --run tests/lean/X86FloatTest/X87ArithCsimpCheck.lean --gen`;
`X87ArithCsimpCheck.lean` walks the compiled code of each definition.  Test
code only.
-/

public section

namespace X86FloatTest.{p}

"
  let cl := importClosure env imp
  for e in es do
    if cl.contains (moduleOf env e) then
      s := s ++ s!"def «p_{"_".intercalate (e.components.map toString)}» := @{e}\n"
  return s ++ s!"\nend X86FloatTest.{p}\n"

/-! ## The check -/

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  if args.head? == some "--gen" then
    let env ← importModules (probes.toArray.map ({ module := ·.2 })) {} (loadExts := true)
      (level := .private)
    let es := entryPoints env
    for (p, imp) in probes do
      IO.FS.writeFile s!"tests/lean/X86FloatTest/{p}.lean" (probeSource env p imp es)
    IO.println s!"wrote {probes.length} probe modules for {es.size} entry points"
    return 0
  -- `--probe M` adds a probe module (the bite tests)
  let extraProbes := match args with
    | ["--probe", m] => [m.toName]
    | _ => []
  let env ← importModules ((`X86Float :: (probes.map (probeModule ·.1)) ++ extraProbes).toArray.map
    ({ module := · })) {} (loadExts := true) (level := .private)
  let csimp := (Compiler.CSimp.ext.getState env).map
  let mut bad := 0
  let es := entryPoints env
  -- the exact first hook target of each hooked entry under `import X86Float`
  for (c, t) in hooked do
    match csimp.find? c with
    | some e =>
      if e.toDeclName != t then
        bad := bad + 1; IO.println s!"{c}: hook target {e.toDeclName}, expected {t}"
    | none => bad := bad + 1; IO.println s!"{c}: no @[csimp] hook"
  for e in es do
    if csimp.contains e && !hooked.any (·.1 == e) then
      bad := bad + 1; IO.println s!"{e}: hooked entry point missing from `hooked`"
  for (e, _) in routes do
    if !es.contains e then
      bad := bad + 1; IO.println s!"{e}: routed name is not an entry point (stale entry)"
  -- every library module that imports an entry point's module imports its hook
  let mods := env.header.moduleNames.filter fun m =>
    (`X86Float).isPrefixOf m && !defsModules.contains m
  for m in mods do
    let cl := importClosure env m
    for e in es do
      let some h := csimp.find? e | continue
      if cl.contains (moduleOf env e) && !cl.contains (moduleOf env h.thmName) then
        bad := bad + 1
        IO.println s!"{m} imports {e} without its hook {h.thmName} (module {moduleOf env h.thmName})"
  -- the probes' compiled callers
  let mut integerSeen : NameSet := {}
  let mut reached : Std.HashMap Name NameSet := {}
  let mut calls := 0
  let allProbes := probes.map (probeModule ·.1) ++ extraProbes
  for pm in allProbes do
    let closure := importClosure env pm
    let mut called : NameSet := {}
    for (n, ci) in env.constants.toList do
      unless moduleOf env n == pm do continue
      let .defnInfo d := ci | continue
      if n.isInternal then continue
      let some e := (d.value.getUsedConstants.filter es.contains)[0]? | continue
      called := called.insert e
      if (IR.findEnvDecl env n).isNone then
        bad := bad + 1; IO.println s!"{n} has no compiled code"; continue
      calls := calls + 1
      let (kerns, allowed) := routeOf e
      let w := walk env n allowed
      reached := reached.insert e (w.fallbacks.foldl (·.insert ·) (reached.getD e {}))
      integerSeen := integerDecls.foldl (fun a i => if w.seen.contains i then a.insert i else a) integerSeen
      bad := bad + (← report n w kerns)
    for e in es do
      if closure.contains (moduleOf env e) && !called.contains e then
        bad := bad + 1
        IO.println s!"{pm} does not call the entry point {e} (regenerate the probes with --gen)"
  -- every listed fallback is reached
  for (e, _, fb) in routes do
    for f in fb do
      if !(reached.getD e {}).contains f then
        bad := bad + 1; IO.println s!"{e}: listed fallback {f} is not reached (stale entry)"
  for n in integerDecls do
    if !integerSeen.contains n then
      bad := bad + 1; IO.println s!"integer declaration {n} is not reached (stale entry)"
  for (kern, allowed) in kernels do
    if (IR.findEnvDecl env kern).isNone then
      bad := bad + 1; IO.println s!"kernel {kern} has no IR declaration"; continue
    let w := walk env kern allowed
    bad := bad + (← report kern w [])
    for f in allowed do
      if !w.fallbacks.contains f then
        bad := bad + 1; IO.println s!"{kern}: listed fallback {f} is not reached (stale entry)"
  IO.println s!"x87: {es.size} entry points, {calls} compiled probe calls under \
    {allProbes.length} imports, {mods.size} modules with their hooks and {kernels.length} kernels \
    walked, rational code only through the listed fallbacks: {bad} problems"
  return if bad == 0 then 0 else 1

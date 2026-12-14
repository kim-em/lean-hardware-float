/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# Generating the `X86Float` aliases of the core

Reads `tests/x86-names-pre-split.txt` (every public name `import X86Float`
exposed before the core was split out, with the module that defined it),
`tests/x86-names-redefined.txt` (pre-split names defined in the x86 layer
again, never aliased) and the built `IEEEFloat` library, and prints one row
per generated line for `scripts/gen-aliases.sh`:

* `F <module> <x86 namespace> <core namespace> <name>`: the pre-split name
  `X86Float.R` now lives in the core as `IEEEFloat.R`; export it into the
  x86 namespace (an `export` in the pre-split module).  This includes the
  equation lemmas (`R.eq_1`, `R.eq_def`) of moved definitions: those in the
  baseline, and every one Lean generates on first use (`getUnfoldEqnFor?`,
  `getEqnsFor?`, on the core definition, whose body is the pre-split one),
  since `#check X86Float.R.eq_def` elaborated before the split whether or
  not the baseline had realized it;
* `R <module> <core name>`: an equation lemma to realize in that module
  before it is exported (equation lemmas are created on first use).  Every
  equation lemma is realized and exported in the module of its definition;
* `S <module> <x86 name>.eq_def <core name> <binders> <attributes> <statement>`: a
  theorem `X86Float.R.eq_def` with the statement of the core `R.eq_def`,
  for a moved non-recursive definition whose `eq_def` neither the baseline
  nor the core realized (see `eqnInfo`).  The statement is not written
  out, nor taken from `R.eq_1`: printed in full it names elaborated
  instances and auxiliary proofs (`R._proof_1`), and whether `R.eq_1` has
  the same statement depends on the toolchain, so the generated text would
  differ between toolchains.  It is computed when the theorem is
  elaborated, by `delta`-expanding the right-hand side of the printed
  `<statement>` `∀ xs, R xs = R xs` under its binders, named `<binders>`
  as in `R.eq_def` so that named arguments still work (`delta` does not
  realize `R.eq_def`), and proved by `rfl`.  It carries the `dsimp`
  attributes of `R.eq_def` (`defeq`, `backward_defeq`), `<attributes>`.  The `delta` runs in
  a tactic block whose goal is not known in advance, which a public
  statement allows only under `backward.proofsInPublic`; the block's proof
  is discarded, only its type is kept;
* `M <module> <core type> <x86 namespace> <name>`: the pre-split name
  `X86Float.T.m` stayed in the x86 layer but `T` is now the core type
  `IEEEFloat.T`; export it into `IEEEFloat.T` so that dot notation
  (`x.m` for `x : T`) still finds it.  Emitted at the end of the module,
  after the definition.

Compiler auxiliaries (`match_N`, `proof_N`, names with a `_`-prefixed
component) are not API and are not aliased.
-/

open Lean

def isCompilerAux (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_"

def isEqnName (n : Name) : Bool :=
  match n with
  | .str _ s => (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3) || s == "eq_def"
  | _ => false

/-- Identifiers that are Lean keywords and need `«»` in an `export` list. -/
def keywords : List String :=
  ["syntax", "macro", "open", "export", "end", "namespace", "section", "theorem", "def", "where",
   "instance", "structure", "inductive", "class", "match", "with", "fun", "let", "have", "show",
   "from", "at", "by", "do", "then", "else", "if", "for", "in", "unless", "return", "mut",
   "variable", "universe", "example", "abbrev", "axiom", "deriving", "local", "private",
   "protected", "partial", "unsafe", "noncomputable", "mutual", "notation", "prefix", "infix",
   "infixl", "infixr", "postfix", "elab", "attribute", "import", "calc", "suffices", "obtain",
   "nomatch", "nofun", "try", "catch", "finally", "break", "continue", "Type", "Sort", "Prop"]

def esc (s : String) : String :=
  let t := (Name.mkSimple s).toString (escape := true)
  if t.startsWith "«" || !keywords.contains t then t else s!"«{t}»"

/-- A name with every component escaped. -/
def escName (n : Name) : String := ".".intercalate (n.components.map fun c => esc c.toString)

/-- Is `c` a type former (an inductive type, or a definition whose type ends in a sort)? -/
def isTypeFormer (c : ConstantInfo) : Bool :=
  match c with
  | .inductInfo _ => true
  | .defnInfo d => d.type.getForallBody.isSort
  | _ => false

/-- How the pre-split `d.eq_def` of a moved definition `d` is provided. -/
inductive EqDef where
  /-- realized and aliased: the baseline had it, `d` is recursive (`unfold`
  generates it anyway), or the core realized it -/
  | realize
  /-- a theorem in the x86 namespace with the statement of `d.eq_def`,
  computed from `stmt` (`∀ xs, d xs = d xs`, binders `xs` named `names`,
  universe parameters `lvls`) and proved by `rfl`, with the attributes
  `attrs` of `d.eq_def` -/
  | stated (stmt : String) (names : List String) (lvls : List Name) (attrs : List String)
  /-- not provided: Lean generates no `eq_def` for `d` -/
  | none
deriving BEq

/-- Rename every binder of `e` to `b_<depth>`: distinct from every binder
it is nested in, so the printer never needs an inaccessible name.  The
outermost `∀` binders are named `top` instead, where given. -/
partial def renameBinders (e : Expr) (d : Nat := 0) (top : Array Name := #[]) : Expr :=
  match e with
  | .forallE _ t b bi =>
    .forallE (top[d]?.getD (.mkSimple s!"b_{d}")) (renameBinders t d) (renameBinders b (d + 1) top) bi
  | .lam _ t b bi => .lam (.mkSimple s!"b_{d}") (renameBinders t d) (renameBinders b (d + 1)) bi
  | .letE _ t v b nd => .letE (.mkSimple s!"b_{d}") (renameBinders t d) (renameBinders v d)
      (renameBinders b (d + 1)) nd
  | .app f a => .app (renameBinders f d) (renameBinders a d)
  | .mdata m b => .mdata m (renameBinders b d)
  | .proj s i b => .proj s i (renameBinders b d)
  | _ => e

/-- A closed term, printed so that it elaborates back to itself: every
argument and universe explicit except instances (synthesized again, so
that the text does not depend on the toolchain's instance paths), full
names, matchers as applications. -/
def printClosed (e : Expr) (top : Array Name := #[]) : MetaM String := do
  let opts := (← getOptions)
    |>.setBool `pp.explicit true |>.setBool `pp.instances false
    |>.setBool `pp.fullNames true |>.setBool `pp.universes true
    |>.setBool `pp.match false |>.setBool `pp.proofs true |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.notation false |>.setBool `pp.structureInstances false
    |>.setBool `pp.fieldNotation false |>.setBool `pp.mvars false |>.set `format.width (100000 : Nat)
  withOptions (fun _ => opts) do
    return (toString (← Meta.ppExpr (renameBinders e (top := top)))).replace "\n" " "

/-- The equation lemmas `d.eq_N` that Lean generates for the definition `d`
on first use (realized in the current environment), and how `d.eq_def` is
provided (`hasDef`: the baseline had it).

Realizing a non-recursive definition's `eq_def` is not neutral: once it is
in the environment, `unfold d` in an importing module rewrites with it,
top-down and without entering the result, instead of delta-expanding every
occurrence (`Lean.Meta.unfold`).  So it is realized only where it already
existed before the split or would exist anyway.  Whether generating
`d.eq_N` also realizes `d.eq_def` depends on the toolchain, so that is
not taken into account: the generated text is the same on every
toolchain that builds the library. -/
def eqnInfo (d : Name) (hasDef : Bool) : MetaM (Array Name × EqDef) := do
  let inCore := (← getEnv).contains (Name.str d "eq_def")
  let mut eqs := #[]
  try
    if let some es ← Meta.getEqnsFor? d then eqs := es
  catch _ => pure ()
  let isRec ← try Lean.Meta.isRecursiveDefinition d catch _ => pure false
  if hasDef || isRec || inCore then
    try
      if (← Meta.getUnfoldEqnFor? d (nonRec := true)).isSome then return (eqs, .realize)
    catch _ => pure ()
    return (eqs, .none)
  -- the statement `eq_def` would have, in a throwaway branch of the environment
  let s ← saveState
  let defType ← try
      match ← Meta.getUnfoldEqnFor? d (nonRec := true) with
      | some u =>
        let c ← getConstInfo u
        -- `dsimp` uses `d.eq_def` according to these
        let env ← getEnv
        let attrs := if defeqAttr.hasTag env u then ["defeq"]
          else if backwardDefeqAttr.hasTag env u then ["backward_defeq"] else []
        pure (some (c.type, c.levelParams, attrs))
      | none => pure none
    catch _ => pure none
  -- universe parameters renamed `u_1`, …: those of `d` may be inaccessible
  -- (`noConfusion`'s)
  let lvls := match defType with
    | some (_, ls, _) => (List.range ls.length).map (fun i => Name.mkSimple s!"u_{i + 1}")
    | none => []
  -- `∀ xs, d xs = d xs`, the statement before the right-hand side is unfolded
  let stmt ← match defType with
    | some (t, ls, _) =>
      Meta.forallTelescope (t.instantiateLevelParams ls (lvls.map .param)) fun xs body => do
        let some (_, lhs, _) := body.eq? | pure none
        -- the binders keep the names of `d.eq_def` (named arguments), except
        -- inaccessible, repeated or escaped ones
        let ns ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName
        let ok (n : Name) : Bool :=
          n.isAtomic && !n.hasMacroScopes && !n.isInternal && esc n.toString == n.toString &&
            !n.toString.startsWith "b_" && (ns.filter (· == n)).size == 1
        let top := ns.mapIdx fun i n => if ok n then n else .mkSimple s!"b_{i}"
        let str ← printClosed (← Meta.mkForallFVars xs (← Meta.mkEq lhs lhs)) top
        pure (some (str, top.toList.map toString))
    | none => pure none
  s.restore
  match stmt, defType with
  | some (str, names), some (_, _, attrs) => return (eqs, .stated str names lvls attrs)
  | _, _ => return (eqs, .none)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let [namesFile, skipFile] := args | throw <| IO.userError "usage: genaliases NAMES SKIP"
  let env ← importModules #[{ module := `IEEEFloat }] {} (loadExts := true) (level := .exported)
  let skip := (← IO.FS.lines skipFile).filter (fun l => !l.isEmpty && !l.startsWith "#") |>.toList
  let core (n : Name) : Name := n.replacePrefix `X86Float `IEEEFloat
  -- a pre-split name is aliased iff its core counterpart exists and it is not redefined
  let moved (n : Name) : Bool :=
    n.getRoot == `X86Float && !skip.contains n.toString && env.contains (core n) &&
      !isPrivateName (core n)
  let rows := (← IO.FS.lines namesFile).filterMap fun line =>
    match (line.splitOn "\t").take 3 with
    | [nm, _, mod] => some (nm.toName, mod)
    | _ => none
  -- every equation lemma of a moved definition, as `import X86Float` could
  -- elaborate it before the split: the baseline's (realized when it was
  -- recorded) and those Lean would have generated on first use
  let defs := rows.filter fun (n, _) =>
    n.getRoot == `X86Float && !isCompilerAux n && !isEqnName n && moved n &&
      (env.find? (core n) matches some (.defnInfo _))
  let ctx : Core.Context := { fileName := "<genaliases>", fileMap := default, maxHeartbeats := 0 }
  let baseline : Std.HashSet Name := rows.foldl (fun s (n, _) => s.insert n) {}
  let act : MetaM (Array (Name × String × Array Name × EqDef)) :=
    defs.mapM fun (n, mod) => do
      let (es, how) ← eqnInfo (core n) (baseline.contains (.str n "eq_def"))
      return (n, mod, es, how)
  let (lazy, st) ← (act.run' {} {}).toIO ctx { env }
  let mut eqns : Std.HashMap Name String := {}
  let mut order : Array Name := #[]
  let mut stated : Array (Name × String × String × List String × List Name × List String) := #[]
  let mut nNoDef := 0
  -- an equation lemma goes in the module of its definition (the baseline
  -- records the module that first realized it, which may be a later one),
  -- so that a downstream module importing only that module still finds it
  let defMod : Std.HashMap Name String := rows.foldl (fun m (n, mod) => m.insert n mod) {}
  for (n, mod) in rows do
    if n.getRoot == `X86Float && !isCompilerAux n && isEqnName n && moved n.getPrefix &&
        !eqns.contains n then
      eqns := eqns.insert n (defMod.getD n.getPrefix mod); order := order.push n
  for (n, mod, es, how) in lazy do
    for e in es do
      let x := Name.str n e.getString!
      if !eqns.contains x then eqns := eqns.insert x mod; order := order.push x
    let x := Name.str n "eq_def"
    match how with
    | .realize => if !eqns.contains x then eqns := eqns.insert x mod; order := order.push x
    | .stated str ns ls as => stated := stated.push (n, mod, str, ns, ls, as)
    | .none => nNoDef := nNoDef + 1; IO.eprintln s!"eq_def not provided: {x}"
  let mut nF := 0
  let mut nR := 0
  let mut nM := 0
  let mut nLazy := 0
  for (n, mod) in rows do
    if n.getRoot != `X86Float || isCompilerAux n || isEqnName n then continue
    if moved n then
      IO.println s!"F\t{mod}\t{escName n.getPrefix}\t{escName (core n).getPrefix}\t{esc n.getString!}"
      nF := nF + 1
    else
      -- an x86 method on a type that moved to the core
      let T := n.getPrefix
      if T.getRoot != `X86Float || T == `X86Float then continue
      let some c := env.find? (core T) | continue
      if !isTypeFormer c || skip.contains T.toString then continue
      if env.contains (core n) then continue
      IO.println s!"M\t{mod}\t{escName (core T)}\t{escName T}\t{esc n.getString!}"
      nM := nM + 1
  for n in order do
    let mod := eqns[n]!
    let base := n.getPrefix
    -- universe-polymorphic lemmas (of `recOn`, `noConfusion`, …) are
    -- realized at level 0: the realization is what persists, not the `have`
    let lvls := match st.env.find? (core n) with
      | some c => c.levelParams.length
      | none => 0
    let inst := if lvls == 0 then "" else ".{" ++ ", ".intercalate (List.replicate lvls "0") ++ "}"
    IO.println s!"R\t{mod}\t{escName (core n)}{inst}"
    IO.println s!"F\t{mod}\t{escName base.getPrefix}\t{escName (core base).getPrefix}\t{esc base.getString!}.{n.getString!}"
    nR := nR + 1; nF := nF + 1
    if !baseline.contains n then nLazy := nLazy + 1
  for (n, mod, str, ns, ls, as) in stated do
    let u := if ls.isEmpty then "" else ".{" ++ ", ".intercalate (ls.map toString) ++ "}"
    IO.println s!"S\t{mod}\t{escName (.str n "eq_def")}{u}\t{escName (core n)}\t{" ".intercalate ns}\t{",".intercalate as}\t{str}"
  IO.eprintln s!"{nF} aliases ({nR} equation lemmas, {nLazy} of them generated on first use), {stated.size} eq_def theorems, {nNoDef} eq_def not provided, {nM} method aliases"
  return 0

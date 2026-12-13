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
  equation lemmas (`R.eq_1`, `R.eq_def`) of moved definitions that the
  baseline exported;
* `R <module> <core name>`: an equation lemma to realize in that module
  before it is exported (equation lemmas are created on first use);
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

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let [namesFile, skipFile] := args | throw <| IO.userError "usage: genaliases NAMES SKIP"
  let env ← importModules #[{ module := `IEEEFloat }] {} (loadExts := true)
  let skip := (← IO.FS.lines skipFile).filter (fun l => !l.isEmpty && !l.startsWith "#") |>.toList
  let core (n : Name) : Name := n.replacePrefix `X86Float `IEEEFloat
  -- a pre-split name is aliased iff its core counterpart exists and it is not redefined
  let moved (n : Name) : Bool :=
    n.getRoot == `X86Float && !skip.contains n.toString && env.contains (core n) &&
      !isPrivateName (core n)
  let mut nF := 0
  let mut nR := 0
  let mut nM := 0
  for line in ← IO.FS.lines namesFile do
    let [nm, _, mod] := (line.splitOn "\t").take 3 | continue
    let n := nm.toName
    if n.getRoot != `X86Float || isCompilerAux n then continue
    if isEqnName n then
      -- the equation lemma of a moved definition
      let base := n.getPrefix
      if !moved base then continue
      let last := n.getString!
      IO.println s!"R\t{mod}\t{escName (core n)}"
      IO.println s!"F\t{mod}\t{escName base.getPrefix}\t{escName (core base).getPrefix}\t{esc base.getString!}.{last}"
      nR := nR + 1; nF := nF + 1
    else if moved n then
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
  IO.eprintln s!"{nF} aliases ({nR} equation lemmas), {nM} method aliases"
  return 0

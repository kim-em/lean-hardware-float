import Lean

/-!
# Generating the `X86Float` aliases of the core

Reads `tests/x86-names-pre-split.txt` (every public name `import X86Float`
exposed before the core was split out, with the module that defined it) and
the built `IEEEFloat` library.  For each pre-split name `X86Float.R` whose
declaration now lives in the core as `IEEEFloat.R`, it emits
`export IEEEFloat.<ns> (<last>)` inside `namespace X86Float.<ns>`, grouped by
the pre-split module, so that importing that module (or `X86Float`) still
resolves `X86Float.R`.  Prints `<module>\t<line>` pairs for
`scripts/gen-aliases.sh`, which writes them between the
`BEGIN/END GENERATED ALIASES` markers of each file.

Names in `tests/x86-names-redefined.txt` are skipped: they are defined in
the x86 layer itself (for example `X86Float.Spec.add`, the x86 instance of
the generic `IEEEFloat.Spec.add`).
-/

open Lean

def isAux (n : Name) : Bool :=
  n.components.any fun c =>
    let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
      s == "eq_def"

/-- Identifiers that are Lean keywords and need `«»` in an `export` list. -/
def keywords : List String :=
  ["syntax", "macro", "open", "export", "end", "namespace", "section", "theorem", "def", "where",
   "instance", "structure", "inductive", "class", "match", "with", "fun", "let", "have", "show",
   "from", "at", "by", "do", "then", "else", "if", "for", "in", "unless", "return", "mut",
   "variable", "universe", "example", "abbrev", "axiom", "deriving", "local", "private",
   "protected", "partial", "unsafe", "noncomputable", "mutual", "notation", "prefix", "infix",
   "infixl", "infixr", "postfix", "elab", "attribute", "import", "calc", "suffices", "obtain",
   "nomatch", "nofun", "try", "catch", "finally", "break", "continue", "Type", "Sort", "Prop"]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let [namesFile, skipFile] := args | throw <| IO.userError "usage: genaliases NAMES SKIP"
  let env ← importModules #[{ module := `IEEEFloat }] {} (loadExts := true)
  let skip := (← IO.FS.lines skipFile).filter (fun l => !l.isEmpty && !l.startsWith "#") |>.toList
  let mut count := 0
  for line in ← IO.FS.lines namesFile do
    let parts := line.splitOn "\t"
    let [nm, kind, mod] := parts.take 3 | continue
    if nm.startsWith "ALIAS" then continue
    let _ := kind
    let n := nm.toName
    if isAux n then continue
    if skip.contains nm then continue
    let some r := n.replacePrefix `X86Float `IEEEFloat |> some | continue
    if r == n then continue
    if !env.contains r then continue
    if isPrivateName r then continue
    let ns := r.getPrefix
    let xns := n.getPrefix
    let last := Name.mkSimple (r.getString!)
    let lastStr := last.toString (escape := true)
    -- keywords (such as `syntax`) must be quoted too
    let lastStr := if lastStr.startsWith "«" || !keywords.contains lastStr then lastStr else s!"«{lastStr}»"
    IO.println s!"{mod}\t{xns}\t{ns}\t{lastStr}"
    count := count + 1
  IO.eprintln s!"{count} aliases"
  return 0

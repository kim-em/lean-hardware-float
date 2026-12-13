/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The shared foundation of `X86Float.Legacy.Frozen` is the pre-split one

`X86Float.Legacy.Frozen` copies the pre-split x86 operations and every
behaviour-sensitive helper (NaN rules, rounding, the operation helpers);
`Spec.add_eq_frozen` and the rest prove the live operations equal to them by
`rfl`.  What the frozen copies still share with the live code is the
encoding layer (`decode`, `encode`, `Value.rat`, the `Bits` accessors, the
format parameters, …).  This check pins that too: it collects every
constant of `X86Float` or `IEEEFloat` that a `Legacy.Frozen` definition
reaches (through types and values, transitively, outside `Legacy.Frozen`)
and compares its type and value, printed with every argument explicit and
full names, against `tests/frozen-foundation.txt`, recorded from the
pre-split revision.  Core names are compared under their pre-split
`X86Float` names, and matcher numbering is ignored.

* `lake env lean --run tests/lean/X86FloatTest/FrozenCheck.lean check
  tests/frozen-foundation.txt`: exit 1 on a missing or different entry
  (run by `scripts/audit.sh`);
* `… names`: print the pre-split names of the closure;
* `… dump NAMES OUT`: write the entries for the names in `NAMES` from the
  current revision (how `tests/frozen-foundation.txt` is recorded, at the
  pre-split revision, from the output of `names`).
-/

open Lean Meta

def ppOpts : Options := ({} : Options).setBool `pp.fullNames true |>.setBool `pp.universes true
  |>.setBool `pp.proofs true |>.setBool `pp.funBinderTypes true
  |>.setBool `pp.notation false |>.setBool `pp.coercions false |>.setBool `pp.explicit true
  |>.set `format.width (100000 : Nat)

def oneLine (s : String) : String :=
  (s.splitOn "\n").map (fun l => l.trimAscii.toString) |> String.intercalate " "

/-- Pre-split spelling: core names under `X86Float`, matcher numbers dropped. -/
def normalize (s : String) : String := Id.run do
  let s := s.replace "IEEEFloat." "X86Float."
  -- `….match_<n>` → `….match_N`
  let mut out := ""
  let mut i := 0
  let cs := s.toList.toArray
  while i < cs.size do
    if cs[i]! == 'm' && (String.ofList (cs.extract i (i + 6)).toList) == "match_" then
      out := out ++ "match_N"
      i := i + 6
      while i < cs.size && cs[i]!.isDigit do i := i + 1
    else
      out := out.push cs[i]!
      i := i + 1
  return out

def isOurs (n : Name) : Bool := n.getRoot == `X86Float || n.getRoot == `IEEEFloat

def isFrozen (n : Name) : Bool := (`X86Float.Legacy.Frozen).isPrefixOf n

/-- Not recorded (but traversed): the post-split `Legacy` copies, whose
matchers the frozen copies share, and compiler auxiliaries (`match_N`,
`proof_N`, `_sparseCasesOn_N`, …), which are generated from their parent's
body and whose names are not stable. -/
def isSkipped (n : Name) : Bool :=
  (`X86Float.Legacy).isPrefixOf n ||
  n.components.any fun c =>
    let s := c.toString
    s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_"

/-- The constants of `X86Float`/`IEEEFloat` outside `Legacy.Frozen` that the
frozen definitions reach. -/
def closure (env : Environment) : Array Name := Id.run do
  let mut todo : Array Name := #[]
  for (n, _) in env.constants.toList do
    if isFrozen n then todo := todo.push n
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if !isFrozen n && !isSkipped n then out := out.push n
    let used := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])
    let more := match ci with
      | .inductInfo i => i.ctors.toArray
      | _ => #[]
    for m in used ++ more do
      if isOurs m && !seen.contains m then todo := todo.push m
  return out.qsort (·.toString < ·.toString)

def entry (env : Environment) (n : Name) : IO String := do
  let some ci := env.find? n | return s!"{normalize n.toString}\t?\t?"
  let ctx : Core.Context := { fileName := "<frozen>", fileMap := default, maxHeartbeats := 0, options := ppOpts }
  let pp (e : Expr) : IO String := do
    let (s, _) ← (do let f ← ppExpr e; pure (toString f) : MetaM String).run'.toIO ctx { env }
    return normalize (oneLine s)
  let v ← match ci with
    | .defnInfo d => pp d.value
    | _ => pure ""
  return s!"{normalize n.toString}\t{← pp ci.type}\t{v}"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X86Float }] {} (loadExts := true)
  match args with
  | ["names"] =>
    for n in closure env do IO.println (normalize n.toString)
    return 0
  | ["dump", namesFile, out] =>
    let mut lines := #[]
    for l in ← IO.FS.lines namesFile do
      if l.isEmpty then continue
      -- the name as it is spelled in this revision
      let n := l.toName
      let n := if env.contains n then n else n.replacePrefix `X86Float `IEEEFloat
      lines := lines.push (← entry env n)
    IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
    return 0
  | ["check", file] =>
    let mut want : Std.HashMap String String := {}
    for l in ← IO.FS.lines file do
      if l.isEmpty || l.startsWith "#" then continue
      let k := (l.splitOn "\t").head!
      want := want.insert k l
    let mut bad := 0
    let ns := closure env
    for n in ns do
      let e ← entry env n
      let k := (e.splitOn "\t").head!
      match want[k]? with
      | none =>
        bad := bad + 1
        IO.println s!"not in {file}: {k} (a frozen definition reaches it; freeze it or record it)"
      | some w =>
        if w != e then
          bad := bad + 1
          IO.println s!"changed since the pre-split revision: {k}"
    IO.println s!"frozen foundation: {ns.size} shared definitions, {bad} missing or changed"
    return if bad == 0 then 0 else 1
  | _ => throw <| IO.userError "usage: frozencheck (check FILE | names | dump NAMES OUT)"

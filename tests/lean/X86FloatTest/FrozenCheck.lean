/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The shared foundation of `X86Float.Legacy.Frozen` is the pre-split one

`X86Float.Legacy.Frozen` copies the pre-split x86 operations and every
behaviour-sensitive helper (NaN rules, rounding, the operation helpers);
`Spec.add_eq_frozen` and the rest prove the live operations equal to them.  Before milestone 19 the frozen copies shared the encoding layer
(`decode`, `encode`, `Value.rat`, the `Bits` accessors, the format
parameters, …) with the live code; milestone 19 copied it into
`Legacy.Frozen` before rebuilding `decode` on core's `UnpackedFloat`, and
the copies share only the types (`Format`, `Value`, `Flags`, …).  This check
pins both: it collects every constant of `X86Float` or `IEEEFloat` that a
`Legacy.Frozen` definition reaches (through types and values, transitively,
outside `Legacy.Frozen`), and every frozen copy of a recorded definition
(`Frozen.decode` for `decode`, `Frozen.Value.sign` for `Value.sign`, …,
printed with the copies spelled by their live names), and compares its type
and value, printed with every argument explicit and full names, against
`tests/frozen-foundation.txt`, recorded from the pre-split revision.  Every
recorded definition must be shared or copied, and every copy of the encoding
layer must stand for a recorded definition (otherwise nothing would check
it).  Core names are compared under their pre-split `X86Float` names, and
matchers are compared without their number or the definition that first
generated them.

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

/-- A normalized entry with each matcher's parent dropped
(`@X86Float.Value.isFinite.match_N` ↦ `@match_N`).  Lean shares a matcher
between definitions whose matches have the same shape and names it after the
first of them, so the parent says which definition came first in the file,
not what the matcher does. -/
def anonMatchers (s : String) : String :=
  let parts := s.splitOn ".match_N"
  let isIdent (c : Char) : Bool := c.isAlphanum || "_.?!'".contains c
  let n := parts.length
  String.intercalate "" <| parts.zipIdx.map fun (p, i) =>
    if i + 1 == n then p
    else String.ofList (p.toList.reverse.dropWhile isIdent).reverse ++ "match_N"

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

/-- Compiler auxiliaries (`match_N`, `proof_N`, `_…`). -/
def isSkipped' (n : Name) : Bool :=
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

/-- The frozen copies of the encoding layer live in `X86Float.Legacy.Frozen`
under their live names relative to `IEEEFloat` (`Frozen.decode` for
`IEEEFloat.decode`, `Frozen.Value.sign` for `IEEEFloat.Value.sign`, …);
`Frozen.Format` and `Frozen.Value` are the shared types under a local name. -/
def frozenPrefix : Name := `X86Float.Legacy.Frozen

/-- The frozen copies of the encoding layer (formats, encodings, decoded
values, `decode` and `encode`).  Each must stand for a recorded definition:
the snapshot checks nothing else.  The rest of `Legacy.Frozen` (rounding and
the operations) is the frozen reference itself. -/
def isEncodingCopy (n : Name) : Bool :=
  [`Format, `Value, `Bits, `decode, `encode].any fun p => (frozenPrefix ++ p).isPrefixOf n

/-- The live name a frozen copy stands for. -/
def liveOf (n : Name) : Name := n.replacePrefix frozenPrefix `IEEEFloat

/-- `n` minus a trailing matcher component (`….match_3` ↦ `…`). -/
def dropMatcher (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "match_" then p else n
  | _ => n

/-- Render an expression in which every frozen copy (in `copies`), the two type
aliases and the matchers of the copies (and of other frozen definitions with a
live counterpart, such as `Frozen.Value.Valid`) are spelled by their live names, so that it
prints as the pre-split definition did. -/
def renameCopies (copies liveDefs : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const c us =>
      let base := dropMatcher c
      if frozenPrefix.isPrefixOf c && (copies.contains base || (base != c && liveDefs.contains base) ||
          base == frozenPrefix ++ `Format || base == frozenPrefix ++ `Value) then
        some (.const (liveOf c) us)
      else none
    | _ => none

def entry (env : Environment) (n : Name) (copies : NameSet := {}) : IO String := do
  -- the frozen definitions with a live counterpart, whose matchers the copies share
  let liveDefs : NameSet := env.constants.toList.foldl (init := {}) fun acc (c, _) =>
    if isFrozen c && env.contains (liveOf c) then acc.insert c else acc
  let some ci := env.find? n | return s!"{normalize n.toString}\t?\t?"
  let ctx : Core.Context := { fileName := "<frozen>", fileMap := default, maxHeartbeats := 0, options := ppOpts }
  let pp (e : Expr) : IO String := do
    let e := renameCopies copies liveDefs e
    let (s, _) ← (do let f ← ppExpr e; pure (toString f) : MetaM String).run'.toIO ctx { env }
    return normalize (oneLine s)
  let v ← match ci with
    | .defnInfo d => pp d.value
    | _ => pure ""
  let shown := if copies.contains n then liveOf n else n
  return s!"{normalize shown.toString}\t{← pp ci.type}\t{v}"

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
    -- the frozen copies of recorded definitions (`Frozen.decode` for `decode`, …)
    let mut copies : NameSet := {}
    for (c, _) in env.constants.toList do
      if isFrozen c && !isSkipped' c && c != frozenPrefix ++ `Format &&
          c != frozenPrefix ++ `Value && env.contains (liveOf c) then
        if want.contains (normalize (liveOf c).toString) then
          copies := copies.insert c
        else if isEncodingCopy c then
          -- a copy of the encoding layer that the snapshot cannot check
          bad := bad + 1
          IO.println s!"frozen copy not in {file}: {c} (remove it, or freeze what it copies)"
    let mut covered : NameSet := {}
    for n in ns ++ copies.toArray do
      let e ← entry env n copies
      covered := covered.insert (normalize (if copies.contains n then liveOf n else n).toString).toName
      let k := (e.splitOn "\t").head!
      match want[k]? with
      | none =>
        bad := bad + 1
        IO.println s!"not in {file}: {k} (a frozen definition reaches it; freeze it or record it)"
      | some w =>
        if anonMatchers w != anonMatchers e then
          bad := bad + 1
          IO.println s!"changed since the pre-split revision: {k}\n  want {w}\n  have {e}"
    -- every recorded definition is still shared or has a frozen copy
    for (k, _) in want.toList do
      if !covered.contains k.toName then
        bad := bad + 1
        IO.println s!"in {file} but neither shared nor copied: {k}"
    IO.println s!"frozen foundation: {ns.size} shared definitions, {copies.size} frozen copies, {bad} missing or changed"
    return if bad == 0 then 0 else 1
  | _ => throw <| IO.userError "usage: frozencheck (check FILE | names | dump NAMES OUT)"

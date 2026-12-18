/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Lean

/-!
# The degenerate-format branch of the literal conversions, in compiled code

`IEEEFloat.LitConv.ofDecimalImpl` and `ofHexImpl` run the rational-free
workers `ofDecimalWF` / `ofHexWF` for a well-formed format and round the
exact rational in `ofDecimalDegen` / `ofHexDegen` for a degenerate one
(`IEEEFloat/Literal/Convert.lean`).  A routing walk may leave a call of a
degenerate worker unexplored only where the compiled code itself guards it:
the call is in the `Bool.false` alternative of a `case` on a variable bound
to `wfB x`, for the same format argument `x`.  `guardedBody` checks that for
a whole compiled body; a call anywhere else (the well-formed branch, a join
point, an unguarded body) makes it false, and the walk then follows the
worker and reports its rational code.  Used by `LiteralCsimpCheck.lean` and
`F128CsimpCheck.lean`.
-/

open Lean

namespace HardwareFloatTest.DegenGuard

/-- The workers of the degenerate-format branch. -/
def degenWorkers : List Name := [`IEEEFloat.LitConv.ofDecimalDegen, `IEEEFloat.LitConv.ofHexDegen]

/-- The well-formedness test the branch must be on. -/
def wfTest : Name := `IEEEFloat.LitConv.wfB

def argVar : IR.Arg → Option IR.VarId
  | .var x => some x
  | _ => none

/-- Every call of a degenerate worker in `b` is guarded: `wfVars` are the
variables bound to `wfB x` (with `x`), `falseFmts` the format variables `x`
known to have `wfB x = false` at this point. -/
partial def guardedIn (b : IR.FnBody) (wfVars : List (IR.VarId × IR.VarId))
    (falseFmts : List IR.VarId) : Bool :=
  match b with
  | .vdecl x _ e rest =>
    let ok := match e with
      | .fap c ys .. | .pap c ys .. =>
        if degenWorkers.contains c then
          match ys[0]? >>= argVar with
          | some v => falseFmts.contains v
          | none => false
        else true
      | _ => true
    let wfVars := match e with
      | .fap c ys .. => if c == wfTest then
          match ys[0]? >>= argVar with
          | some v => (x, v) :: wfVars
          | none => wfVars
        else wfVars
      | _ => wfVars
    ok && guardedIn rest wfVars falseFmts
  | .jdecl _ _ v rest => guardedIn v wfVars falseFmts && guardedIn rest wfVars falseFmts
  | .case _ x _ alts =>
    alts.all fun
      | .ctor info body =>
        let ff := match wfVars.lookup x with
          | some v => if info.name == `Bool.false then v :: falseFmts else falseFmts
          | none => falseFmts
        guardedIn body wfVars ff
      | .default body => guardedIn body wfVars falseFmts
  | .ret _ | .jmp _ _ | .unreachable => true
  | other => guardedIn other.body wfVars falseFmts

/-- The compiled body of `n` calls the degenerate workers only under the
guard. -/
def guardedBody (env : Environment) (n : Name) : Bool :=
  match IR.findEnvDecl env n with
  | some (.fdecl _ _ _ body _) => guardedIn body [] []
  | _ => false

/-- The callees of a declaration `n` that a routing walk follows: all of
them, except a degenerate worker when `n`'s compiled body guards every call
of one. -/
def followed (env : Environment) (n : Name) (used : List Name) : List Name :=
  if used.any degenWorkers.contains && guardedBody env n then
    used.filter (!degenWorkers.contains ·)
  else used

end HardwareFloatTest.DegenGuard

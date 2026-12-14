/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Generic
public import IEEEFloat.Theory.Compare

@[expose] public section

/-!
# Comparison predicates (IEEE 754-2019 §5.11)

A comparison as an operator and a predicate: `CmpPred` names the predicates
of §5.11, `CmpPred.holds p c` says whether `p` holds of two operands whose
relation is `c` (exactly one of less, equal, greater, unordered; §5.11's
truth table), and `CmpPred.spec P f p a b` is the predicate under a policy,
defined from the specification's comparisons `Spec.eq`, `Spec.lt`,
`Spec.le` and `Spec.unordered`.

The predicates:

| `CmpPred` | §5.11 | holds when |
|-----------|-------|------------|
| `eq`        | `=`   | equal |
| `ne`        | `?<>`, `NOT(=)` | less, greater or unordered |
| `lt`        | `<`   | less |
| `le`        | `<=`  | less or equal |
| `gt`        | `>`   | greater |
| `ge`        | `>=`  | greater or equal |
| `unordered` | `?`   | unordered |
| `ordered`   | `<=>`, `NOT(?)` | less, equal or greater |
| `lg`        | `<>`  | less or greater |
| `ueq`       | `?=`  | unordered or equal |
| `ult`       | `?<`, `NOT(>=)` | unordered or less |
| `ule`       | `?<=`, `NOT(>)` | unordered, less or equal |
| `ugt`       | `?>`, `NOT(<=)` | unordered or greater |
| `uge`       | `?>=`, `NOT(<)` | unordered, greater or equal |

A NaN operand makes the operands unordered, so it makes every *ordered*
predicate (`eq lt le gt ge ordered lg`, `CmpPred.isOrdered`) false and every
other one (`ne unordered ueq ult ule ugt uge`) true (`holds_unordered`).

The predicate decides only the result.  §5.11 also gives each predicate a
quiet form (invalid only for a signalling NaN) and a signalling form
(invalid for any NaN); those are the flags of `Spec.compare P f signaling`,
which the architecture layers' flag-returning forms report.
-/

namespace IEEEFloat

/-- A comparison predicate of IEEE 754-2019 §5.11 (see the module
documentation for the table). -/
inductive CmpPred where
  | eq | ne | lt | le | gt | ge
  | unordered | ordered | lg | ueq | ult | ule | ugt | uge
deriving DecidableEq, Repr, Inhabited

namespace CmpPred

open Spec (Cmp)

/-- Does `p` hold of operands that compare less? -/
def onLt : CmpPred → Bool
  | .ne | .lt | .le | .ordered | .lg | .ult | .ule => true
  | _ => false
/-- Does `p` hold of operands that compare equal? -/
def onEq : CmpPred → Bool
  | .eq | .le | .ge | .ordered | .ueq | .ule | .uge => true
  | _ => false
/-- Does `p` hold of operands that compare greater? -/
def onGt : CmpPred → Bool
  | .ne | .gt | .ge | .ordered | .lg | .ugt | .uge => true
  | _ => false
/-- Does `p` hold of unordered operands? -/
def onUnordered : CmpPred → Bool
  | .ne | .unordered | .ueq | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- Does `p` hold of operands in the relation `c`? (§5.11's truth table.) -/
def holds (p : CmpPred) : Cmp → Bool
  | .lt => p.onLt
  | .eq => p.onEq
  | .gt => p.onGt
  | .unordered => p.onUnordered

/-- The ordered predicates, false when the operands are unordered. -/
def isOrdered : CmpPred → Bool
  | .eq | .lt | .le | .gt | .ge | .ordered | .lg => true
  | _ => false

/-- The negation (`NOT(p)` in §5.11). -/
def not : CmpPred → CmpPred
  | .eq => .ne | .ne => .eq
  | .lt => .uge | .uge => .lt
  | .le => .ugt | .ugt => .le
  | .gt => .ule | .ule => .gt
  | .ge => .ult | .ult => .ge
  | .unordered => .ordered | .ordered => .unordered
  | .lg => .ueq | .ueq => .lg

/-- The predicate with its operands exchanged (`a < b` is `b > a`). -/
def swap : CmpPred → CmpPred
  | .lt => .gt | .gt => .lt
  | .le => .ge | .ge => .le
  | .ult => .ugt | .ugt => .ult
  | .ule => .uge | .uge => .ule
  | p => p

/-- Unordered operands: the ordered predicates are false, the others true. -/
theorem holds_unordered (p : CmpPred) : p.holds .unordered = !p.isOrdered := by
  cases p <;> rfl

theorem holds_not (p : CmpPred) (c : Cmp) : p.not.holds c = !p.holds c := by
  cases p <;> cases c <;> rfl

theorem holds_swap (p : CmpPred) (c : Cmp) : p.swap.holds c.swap = p.holds c := by
  cases p <;> cases c <;> rfl

theorem not_not (p : CmpPred) : p.not.not = p := by cases p <;> rfl
theorem swap_swap (p : CmpPred) : p.swap.swap = p := by cases p <;> rfl

variable (P : Policy) (f : Format)

/-- The predicate `p` of `a` and `b` under the policy `P`, defined from the
specification's comparisons (results only). -/
def spec (p : CmpPred) (a b : Bits f) : Bool :=
  let eq (x y : Bits f) := (Spec.eq P f x y).1
  let lt (x y : Bits f) := (Spec.lt P f x y).1
  let le (x y : Bits f) := (Spec.le P f x y).1
  let un (x y : Bits f) := (Spec.unordered P f x y).1
  match p with
  | .eq => eq a b
  | .ne => !eq a b
  | .lt => lt a b
  | .le => le a b
  | .gt => lt b a
  | .ge => le b a
  | .unordered => un a b
  | .ordered => !un a b
  | .lg => lt a b || lt b a
  | .ueq => un a b || eq a b
  | .ult => un a b || lt a b
  | .ule => un a b || le a b
  | .ugt => un a b || lt b a
  | .uge => un a b || le b a

/-- The four-way relation of `a` and `b` under `P` (after input flushing). -/
def rel (a b : Bits f) : Cmp := (Spec.compare P f false a b).1

theorem compare_fst (s : Bool) (a b : Bits f) : (Spec.compare P f s a b).1 = rel P f a b := by
  unfold rel Spec.compare Policy.unpack2
  split
  · rfl
  · rfl

theorem rel_swap (a b : Bits f) : rel P f b a = (rel P f a b).swap := by
  unfold rel Spec.compare Policy.unpack2
  split
  · exact Spec.cmp_swap a b
  · exact Spec.cmp_swap _ _

theorem rel_of_noFlush (h : P.flushInput f = none) (a b : Bits f) : rel P f a b = Spec.cmp f a b := by
  unfold rel Spec.compare Policy.unpack2; rw [h]

/-- **The table**: the specification's predicate is `holds` of the relation. -/
theorem spec_eq_holds (p : CmpPred) (a b : Bits f) : spec P f p a b = p.holds (rel P f a b) := by
  have hs := rel_swap P f a b
  unfold spec Spec.eq Spec.lt Spec.le Spec.unordered
  simp only [compare_fst, hs]
  cases p <;> cases rel P f a b <;> rfl

/-- A NaN operand without input flushing: the ordered predicates are false,
the others true. -/
theorem spec_of_isNaN (h : P.flushInput f = none) (p : CmpPred) {a b : Bits f}
    (hn : a.isNaN = true ∨ b.isNaN = true) : spec P f p a b = !p.isOrdered := by
  rw [spec_eq_holds, rel_of_noFlush P f h, (Spec.cmp_unordered_iff a b).2 hn, holds_unordered]

theorem spec_not (p : CmpPred) (a b : Bits f) : spec P f p.not a b = !spec P f p a b := by
  rw [spec_eq_holds, spec_eq_holds, holds_not]

theorem spec_swap (p : CmpPred) (a b : Bits f) : spec P f p.swap b a = spec P f p a b := by
  rw [spec_eq_holds, spec_eq_holds, rel_swap, holds_swap]

/-- `a ≥ b` holds exactly when the operands are ordered and `b ≤ a`. -/
theorem spec_ge_iff (a b : Bits f) :
    spec P f .ge a b = true ↔ (Spec.unordered P f a b).1 = false ∧ (Spec.le P f b a).1 = true := by
  have h1 : (Spec.le P f b a).1 = CmpPred.ge.holds (rel P f a b) := spec_eq_holds P f .ge a b
  have h2 : (Spec.unordered P f a b).1 = CmpPred.unordered.holds (rel P f a b) :=
    spec_eq_holds P f .unordered a b
  show (Spec.le P f b a).1 = true ↔ _
  rw [h1, h2]; cases rel P f a b <;> simp [holds, onLt, onEq, onGt, onUnordered]

end CmpPred

end IEEEFloat

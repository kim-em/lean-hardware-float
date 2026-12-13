/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Spec.Value

@[expose] public section

/-!
# Results C permits, for any target

C (Annex F) fixes every result bit of an operation except where it says
otherwise.  This module states, for each value-returning operation, which
results C permits, as a predicate `…PermittedBy eval … r` relative to an
*evaluation function* `eval`: the target's result in its default
environment.  An architecture layer instantiates `eval` with its own
operations and proves that its results are permitted (x86:
`X86Float.C.BinOp.Permitted` and `X86Float/C/Permitted.lean`).  The rules,
in priority order:

* **Signalling-NaN operands**: C11 F.2.1 does not define the behaviour of
  signalling NaNs, so if any operand is a signalling NaN, every result is
  permitted.  This applies to every operation here, `-x` and `fabs`
  included.
* **Same-format conversions** are the identity (a cast to the operand's own
  type, C11 §6.5.4p5–6): the permitted result is the operand itself, NaN sign
  and payload included.
* **`fmin`/`fmax` of two zeros of opposite signs**: C11 F.10.9.2–3 permit
  either zero, so both operands are accepted.
* **`-x` and `fabs`** are sign-bit operations (C11 F.3; IEEE 754-2019
  §5.5.1): the permitted result is exactly the target's result, NaNs
  included.
* **Otherwise** (`+ - * /`, `sqrt`, `fma`, conversions between different
  formats, `fmin`/`fmax`): a NaN result must be a *quiet* NaN (C11 F.2.1;
  IEEE 754-2019 §6.2), with any sign and payload.  A non-NaN result is the
  target's result exactly.  `QuietRel r x` says this of a result `r` where
  the target produces `x`.

**Encoding assumption.** "Quiet" is read with the encoding IEEE 754-2019
§6.2.1 recommends (x86-64 and AArch64 use it): a NaN is quiet when the most
significant bit of its trailing significand is set (`Bits.isQNaN`).  The
predicates are not correct for targets with the opposite convention, such
as legacy MIPS.

`…permittedBy_eval` give the conditions under which an evaluation is
permitted: it never returns a signalling NaN where the rule requires a quiet
one, an `fmin`/`fmax` zero tie returns an operand, and a same-format
conversion of a non-signalling operand is the identity.  All the predicates
are decidable.
-/

namespace IEEEFloat
namespace C

variable {f : Format}

/-! ## Quiet-NaN results -/

/-- `r` is a result C permits for an operation whose target result is `x`
and whose NaN results must be quiet: a non-NaN `x` is forced exactly; a NaN
`x` allows any quiet NaN. -/
def QuietRel (r x : Bits f) : Prop :=
  (x.isNaN = false → r = x) ∧ (x.isNaN = true → r.isQNaN = true)

instance (r x : Bits f) : Decidable (QuietRel r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit form of `QuietRel`. -/
theorem permitted_iff (x86 r : Bits f) :
    QuietRel r x86 ↔ if x86.isNaN then r.isQNaN = true else r = x86 := by
  unfold QuietRel
  cases x86.isNaN <;> simp

private theorem isQNaN_of_not_isSNaN {a : Bits f} (hn : a.isNaN = true) (hs : a.isSNaN = false) :
    a.isQNaN = true := by
  unfold Bits.isQNaN Bits.isNaN Bits.isSNaN at *
  generalize decode a = v at *
  cases v with
  | nan s m =>
    simp only [Value.isQNaN, Value.isSNaN, Value.cls] at *
    split at hs <;> simp_all
  | inf s => simp [Value.isNaN] at hn
  | finite s be m => simp [Value.isNaN] at hn

/-- A result that is not a signalling NaN is permitted for itself. -/
theorem QuietRel.of_not_isSNaN {x : Bits f} (hx : x.isSNaN = false) : QuietRel x x :=
  ⟨fun _ => rfl, fun h => isQNaN_of_not_isSNaN h hx⟩

/-! ## The operations -/

/-- Value-returning binary operations of the C view. -/
inductive BinOp
  | add | sub | mul | div | fmin | fmax
  deriving DecidableEq, Repr

/-- Value-returning unary operations of the C view. -/
inductive UnOp
  | sqrt | neg | fabs
  deriving DecidableEq, Repr

/-- The case in which C leaves the choice open between the operands: `fmin`
or `fmax` of two zeros of opposite signs (C11 F.10.9.2–3). -/
def BinOp.zeroTie (op : BinOp) (a b : Bits f) : Bool :=
  (op == .fmin || op == .fmax) && a.isZero && b.isZero && a.sign != b.sign

/-- The sign-bit operations, whose result is exact (`-x` and `fabs`). -/
def UnOp.isExact : UnOp → Bool
  | .sqrt => false
  | .neg | .fabs => true

theorem BinOp.isZero_of_zeroTie {op : BinOp} {a b : Bits f} (h : op.zeroTie a b = true) :
    a.isZero = true ∧ b.isZero = true := by
  unfold BinOp.zeroTie at h
  cases ha : a.isZero <;> cases hb : b.isZero <;> simp_all

/-! ## The permitted results, relative to an evaluation -/

/-- C permits `r` as the result of `op a b`, where the target computes
`eval op a b`: anything if an operand is a signalling NaN (C11 F.2.1);
either zero for an `fmin`/`fmax` zero tie; otherwise `QuietRel` with the
target's result. -/
def BinOp.PermittedBy (eval : BinOp → Bits f → Bits f → Bits f) (op : BinOp) (a b r : Bits f) :
    Prop :=
  if (a.isSNaN || b.isSNaN) then True
  else if op.zeroTie a b then r = a ∨ r = b else QuietRel r (eval op a b)

/-- C permits `r` as the result of `op a`: anything if `a` is a signalling
NaN; otherwise exactly the target's result for `-x` and `fabs`, and
`QuietRel` with it for `sqrt`. -/
def UnOp.PermittedBy (eval : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) : Prop :=
  if a.isSNaN then True
  else if op.isExact then r = eval op a else QuietRel r (eval op a)

/-- C permits `r` as the result of `fma x y z`: anything if an operand is a
signalling NaN, otherwise `QuietRel` with the target's result. -/
def FmaPermittedBy (eval : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) : Prop :=
  if (x.isSNaN || y.isSNaN || z.isSNaN) then True else QuietRel r (eval x y z)

/-- C permits `r` as the result of converting `a` from `src` to `dst`:
anything if `a` is a signalling NaN; `a` itself if the formats are equal;
otherwise `QuietRel` with the target's result. -/
def ConvertPermittedBy {src dst : Format} (eval : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) : Prop :=
  if a.isSNaN then True
  else if h : src = dst then r = h ▸ a else QuietRel r (eval a)

instance BinOp.decPermittedBy (eval : BinOp → Bits f → Bits f → Bits f) (op : BinOp)
    (a b r : Bits f) : Decidable (op.PermittedBy eval a b r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance UnOp.decPermittedBy (eval : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) :
    Decidable (op.PermittedBy eval a r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance decFmaPermittedBy (eval : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) :
    Decidable (FmaPermittedBy eval x y z r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance decConvertPermittedBy {src dst : Format} (eval : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) : Decidable (ConvertPermittedBy eval a r) :=
  inferInstanceAs (Decidable (ite _ _ _))

/-! ## When an evaluation is permitted -/

theorem BinOp.permittedBy_eval {eval : BinOp → Bits f → Bits f → Bits f}
    (hs : ∀ op a b, (eval op a b).isSNaN = false)
    (hz : ∀ op a b, op.zeroTie a b = true → eval op a b = a ∨ eval op a b = b)
    (op : BinOp) (a b : Bits f) : op.PermittedBy eval a b (eval op a b) := by
  unfold BinOp.PermittedBy
  split
  · trivial
  split
  · exact hz op a b ‹_›
  · exact QuietRel.of_not_isSNaN (hs op a b)

theorem UnOp.permittedBy_eval {eval : UnOp → Bits f → Bits f}
    (hs : ∀ op a, op.isExact = false → (eval op a).isSNaN = false)
    (op : UnOp) (a : Bits f) : op.PermittedBy eval a (eval op a) := by
  unfold UnOp.PermittedBy
  split
  · trivial
  split
  · rfl
  · exact QuietRel.of_not_isSNaN (hs op a (by simp_all))

theorem fmaPermittedBy_eval {eval : Bits f → Bits f → Bits f → Bits f}
    (hs : ∀ x y z, (eval x y z).isSNaN = false) (x y z : Bits f) :
    FmaPermittedBy eval x y z (eval x y z) := by
  unfold FmaPermittedBy
  split
  · trivial
  · exact QuietRel.of_not_isSNaN (hs x y z)

theorem convertPermittedBy_eval {src dst : Format} {eval : Bits src → Bits dst}
    (hs : ∀ a, (eval a).isSNaN = false)
    (hself : ∀ (h : src = dst) (a : Bits src), a.isSNaN = false → eval a = h ▸ a)
    (a : Bits src) : ConvertPermittedBy eval a (eval a) := by
  unfold ConvertPermittedBy
  split
  · trivial
  rename_i ha
  split
  · exact hself ‹_› a (by simpa using ha)
  · exact QuietRel.of_not_isSNaN (hs a)

/-! ## Explicit forms -/

theorem BinOp.permittedBy_iff (eval : BinOp → Bits f → Bits f → Bits f) (op : BinOp)
    (a b r : Bits f) :
    op.PermittedBy eval a b r ↔
      if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (eval op a b).isNaN then r.isQNaN = true else r = eval op a b := by
  unfold BinOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem UnOp.permittedBy_iff (eval : UnOp → Bits f → Bits f) (op : UnOp) (a r : Bits f) :
    op.PermittedBy eval a r ↔
      if a.isSNaN then True
      else if op.isExact then r = eval op a
      else if (eval op a).isNaN then r.isQNaN = true else r = eval op a := by
  unfold UnOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem fmaPermittedBy_iff (eval : Bits f → Bits f → Bits f → Bits f) (x y z r : Bits f) :
    FmaPermittedBy eval x y z r ↔
      if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (eval x y z).isNaN then r.isQNaN = true else r = eval x y z := by
  unfold FmaPermittedBy
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

theorem convertPermittedBy_iff {src dst : Format} (eval : Bits src → Bits dst) (a : Bits src)
    (r : Bits dst) :
    ConvertPermittedBy eval a r ↔
      if a.isSNaN then True
      else if h : src = dst then r = h ▸ a
      else if (eval a).isNaN then r.isQNaN = true else r = eval a := by
  unfold ConvertPermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact permitted_iff _ _

end C
end IEEEFloat

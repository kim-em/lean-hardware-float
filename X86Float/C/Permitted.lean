/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Theory.NaNRel
public import X86Float.Theory.QuietNaN
public import IEEEFloat.C.Permitted

@[expose] public section

-- BEGIN GENERATED ALIASES (scripts/gen-aliases.sh)
/-- Realizes the equation lemmas of moved definitions exported below. -/
private theorem realizeEquationLemmas : True := by
  have := @IEEEFloat.C.UnOp.isExact.eq_1
  have := @IEEEFloat.C.UnOp.isExact.eq_2
  have := @IEEEFloat.C.UnOp.isExact.eq_3
  have := @IEEEFloat.C.BinOp.add.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.casesOn.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorElim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorElimType.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ctorIdx.eq_1
  have := @IEEEFloat.C.BinOp.div.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.fmax.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.fmin.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.mul.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.noConfusion.eq_1.{0}
  have := @IEEEFloat.C.BinOp.noConfusionType.eq_1.{0}
  have := @IEEEFloat.C.BinOp.ofNat.eq_1
  have := @IEEEFloat.C.BinOp.recOn.eq_1.{0}
  have := @IEEEFloat.C.BinOp.sub.elim.eq_1.{0}
  have := @IEEEFloat.C.BinOp.zeroTie.eq_1
  have := @IEEEFloat.C.QuietRel.eq_1
  have := @IEEEFloat.C.UnOp.casesOn.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorElim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorElimType.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ctorIdx.eq_1
  have := @IEEEFloat.C.UnOp.fabs.elim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.neg.elim.eq_1.{0}
  have := @IEEEFloat.C.UnOp.noConfusion.eq_1.{0}
  have := @IEEEFloat.C.UnOp.noConfusionType.eq_1.{0}
  have := @IEEEFloat.C.UnOp.ofNat.eq_1
  have := @IEEEFloat.C.UnOp.recOn.eq_1.{0}
  have := @IEEEFloat.C.UnOp.sqrt.elim.eq_1.{0}
  have := @IEEEFloat.C.instDecidableEqBinOp.eq_1
  have := @IEEEFloat.C.instDecidableEqUnOp.eq_1
  have := @IEEEFloat.C.instDecidableQuietRel.eq_1
  have := @IEEEFloat.C.instReprBinOp.eq_1
  have := @IEEEFloat.C.instReprUnOp.eq_1
  trivial
namespace X86Float.C
export IEEEFloat.C (BinOp QuietRel UnOp instDecidableEqBinOp instDecidableEqUnOp instDecidableQuietRel instReprBinOp instReprUnOp)
export IEEEFloat.C (permitted_iff QuietRel.eq_1 instDecidableEqBinOp.eq_1 instDecidableEqUnOp.eq_1 instDecidableQuietRel.eq_1 instReprBinOp.eq_1 instReprUnOp.eq_1)
end X86Float.C
namespace X86Float.C.BinOp
export IEEEFloat.C.BinOp (add casesOn ctorElim ctorElimType ctorIdx div fmax fmin)
export IEEEFloat.C.BinOp (isZero_of_zeroTie mul noConfusion noConfusionType ofNat ofNat_ctorIdx rec recOn)
export IEEEFloat.C.BinOp (sub zeroTie casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1)
export IEEEFloat.C.BinOp (ofNat.eq_1 recOn.eq_1 zeroTie.eq_1)
end X86Float.C.BinOp
namespace X86Float.C.BinOp.add
export IEEEFloat.C.BinOp.add (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.add
namespace X86Float.C.BinOp.div
export IEEEFloat.C.BinOp.div (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.div
namespace X86Float.C.BinOp.fmax
export IEEEFloat.C.BinOp.fmax (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.fmax
namespace X86Float.C.BinOp.fmin
export IEEEFloat.C.BinOp.fmin (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.fmin
namespace X86Float.C.BinOp.mul
export IEEEFloat.C.BinOp.mul (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.mul
namespace X86Float.C.BinOp.sub
export IEEEFloat.C.BinOp.sub (elim sizeOf_spec elim.eq_1)
end X86Float.C.BinOp.sub
namespace X86Float.C.UnOp
export IEEEFloat.C.UnOp (casesOn ctorElim ctorElimType ctorIdx fabs isExact neg noConfusion)
export IEEEFloat.C.UnOp (noConfusionType ofNat ofNat_ctorIdx rec recOn sqrt isExact.eq_1 isExact.eq_2)
export IEEEFloat.C.UnOp (isExact.eq_3 casesOn.eq_1 ctorElim.eq_1 ctorElimType.eq_1 ctorIdx.eq_1 noConfusion.eq_1 noConfusionType.eq_1 ofNat.eq_1)
export IEEEFloat.C.UnOp (recOn.eq_1)
end X86Float.C.UnOp
namespace X86Float.C.UnOp.fabs
export IEEEFloat.C.UnOp.fabs (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.fabs
namespace X86Float.C.UnOp.neg
export IEEEFloat.C.UnOp.neg (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.neg
namespace X86Float.C.UnOp.sqrt
export IEEEFloat.C.UnOp.sqrt (elim sizeOf_spec elim.eq_1)
end X86Float.C.UnOp.sqrt
namespace X86Float.C.instReprBinOp
export IEEEFloat.C.instReprBinOp (repr)
end X86Float.C.instReprBinOp
namespace X86Float.C.instReprUnOp
export IEEEFloat.C.instReprUnOp (repr)
end X86Float.C.instReprUnOp
/-! `eq_def` of moved non-recursive definitions, as before the split: the
statement of `eq_1`, or written out.  (Realizing the core `eq_def` would
change what `unfold` does in importing modules.) -/
theorem X86Float.C.BinOp.add.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.add.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.add.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.casesOn.eq_1.{u_1} := @IEEEFloat.C.BinOp.casesOn.eq_1.{u_1}
theorem X86Float.C.BinOp.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.ctorElim.eq_1.{u_1} := @IEEEFloat.C.BinOp.ctorElim.eq_1.{u_1}
theorem X86Float.C.BinOp.div.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.div.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.div.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.fmax.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.fmax.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.fmax.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.fmin.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.fmin.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.fmin.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.mul.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.mul.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.mul.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.noConfusion.eq_1.{u_1} := @IEEEFloat.C.BinOp.noConfusion.eq_1.{u_1}
theorem X86Float.C.BinOp.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.noConfusionType.eq_1.{u_1} := @IEEEFloat.C.BinOp.noConfusionType.eq_1.{u_1}
theorem X86Float.C.BinOp.recOn.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.recOn.eq_1.{u_1} := @IEEEFloat.C.BinOp.recOn.eq_1.{u_1}
theorem X86Float.C.BinOp.sub.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.BinOp.sub.elim.eq_1.{u_1} := @IEEEFloat.C.BinOp.sub.elim.eq_1.{u_1}
theorem X86Float.C.BinOp.zeroTie.eq_def : type_of% @IEEEFloat.C.BinOp.zeroTie.eq_1 := @IEEEFloat.C.BinOp.zeroTie.eq_1
theorem X86Float.C.QuietRel.eq_def : type_of% @IEEEFloat.C.QuietRel.eq_1 := @IEEEFloat.C.QuietRel.eq_1
theorem X86Float.C.UnOp.casesOn.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.casesOn.eq_1.{u_1} := @IEEEFloat.C.UnOp.casesOn.eq_1.{u_1}
theorem X86Float.C.UnOp.ctorElim.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.ctorElim.eq_1.{u_1} := @IEEEFloat.C.UnOp.ctorElim.eq_1.{u_1}
theorem X86Float.C.UnOp.fabs.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.fabs.elim.eq_1.{u_1} := @IEEEFloat.C.UnOp.fabs.elim.eq_1.{u_1}
theorem X86Float.C.UnOp.neg.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.neg.elim.eq_1.{u_1} := @IEEEFloat.C.UnOp.neg.elim.eq_1.{u_1}
theorem X86Float.C.UnOp.noConfusion.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.noConfusion.eq_1.{u_1} := @IEEEFloat.C.UnOp.noConfusion.eq_1.{u_1}
theorem X86Float.C.UnOp.noConfusionType.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.noConfusionType.eq_1.{u_1} := @IEEEFloat.C.UnOp.noConfusionType.eq_1.{u_1}
theorem X86Float.C.UnOp.recOn.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.recOn.eq_1.{u_1} := @IEEEFloat.C.UnOp.recOn.eq_1.{u_1}
theorem X86Float.C.UnOp.sqrt.elim.eq_def.{u_1} : type_of% @IEEEFloat.C.UnOp.sqrt.elim.eq_1.{u_1} := @IEEEFloat.C.UnOp.sqrt.elim.eq_1.{u_1}
theorem X86Float.C.instDecidableEqBinOp.eq_def : type_of% @IEEEFloat.C.instDecidableEqBinOp.eq_1 := @IEEEFloat.C.instDecidableEqBinOp.eq_1
theorem X86Float.C.instDecidableEqUnOp.eq_def : type_of% @IEEEFloat.C.instDecidableEqUnOp.eq_1 := @IEEEFloat.C.instDecidableEqUnOp.eq_1
theorem X86Float.C.instDecidableQuietRel.eq_def : type_of% @IEEEFloat.C.instDecidableQuietRel.eq_1 := @IEEEFloat.C.instDecidableQuietRel.eq_1
theorem X86Float.C.instReprBinOp.eq_def : type_of% @IEEEFloat.C.instReprBinOp.eq_1 := @IEEEFloat.C.instReprBinOp.eq_1
theorem X86Float.C.instReprUnOp.eq_def : type_of% @IEEEFloat.C.instReprUnOp.eq_1 := @IEEEFloat.C.instReprUnOp.eq_1
theorem X86Float.C.BinOp.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.C.BinOp → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.C.BinOp.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 2))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0)) (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.add))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1)) (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.sub))           (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.mul))))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 3)) (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.div))         (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 4)) (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.fmin))           (PULift.{u, u} (b_0 IEEEFloat.C.BinOp.fmax))))) := by intros; rfl
theorem X86Float.C.BinOp.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.C.BinOp),   @Eq.{1} Nat (IEEEFloat.C.BinOp.ctorIdx b_0)     (@IEEEFloat.C.BinOp.casesOn.{1} (fun (b_1 : IEEEFloat.C.BinOp) => Nat) b_0 (nat_lit 0) (nat_lit 1) (nat_lit 2)       (nat_lit 3) (nat_lit 4) (nat_lit 5)) := by intros; rfl
theorem X86Float.C.BinOp.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.C.BinOp (IEEEFloat.C.BinOp.ofNat b_0)     (@cond.{1} IEEEFloat.C.BinOp (Nat.ble b_0 (nat_lit 2))       (@cond.{1} IEEEFloat.C.BinOp (Nat.ble b_0 (nat_lit 0)) IEEEFloat.C.BinOp.add         (@cond.{1} IEEEFloat.C.BinOp (Nat.ble b_0 (nat_lit 1)) IEEEFloat.C.BinOp.sub IEEEFloat.C.BinOp.mul))       (@cond.{1} IEEEFloat.C.BinOp (Nat.ble b_0 (nat_lit 3)) IEEEFloat.C.BinOp.div         (@cond.{1} IEEEFloat.C.BinOp (Nat.ble b_0 (nat_lit 4)) IEEEFloat.C.BinOp.fmin IEEEFloat.C.BinOp.fmax))) := by intros; rfl
theorem X86Float.C.UnOp.ctorElimType.eq_def.{u} : ∀ {b_0 : IEEEFloat.C.UnOp → Sort u} (b_1 : Nat),   @Eq.{(max 1 u) + 1} (Sort (max 1 u)) (@IEEEFloat.C.UnOp.ctorElimType.{u} b_0 b_1)     (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 0)) (PULift.{u, u} (b_0 IEEEFloat.C.UnOp.sqrt))       (@cond.{(max 1 u) + 1} (Sort (max 1 u)) (Nat.ble b_1 (nat_lit 1)) (PULift.{u, u} (b_0 IEEEFloat.C.UnOp.neg))         (PULift.{u, u} (b_0 IEEEFloat.C.UnOp.fabs)))) := by intros; rfl
theorem X86Float.C.UnOp.ctorIdx.eq_def : ∀ (b_0 : IEEEFloat.C.UnOp),   @Eq.{1} Nat (IEEEFloat.C.UnOp.ctorIdx b_0)     (@IEEEFloat.C.UnOp.casesOn.{1} (fun (b_1 : IEEEFloat.C.UnOp) => Nat) b_0 (nat_lit 0) (nat_lit 1) (nat_lit 2)) := by intros; rfl
theorem X86Float.C.UnOp.isExact.eq_def : ∀ (b_0 : IEEEFloat.C.UnOp),   @Eq.{1} Bool (IEEEFloat.C.UnOp.isExact b_0)     (IEEEFloat.C.UnOp.isExact.match_1.{1} (fun (b_1 : IEEEFloat.C.UnOp) => Bool) b_0 (fun (b_1 : Unit) => Bool.false)       (fun (b_1 : Unit) => Bool.true) fun (b_1 : Unit) => Bool.true) := by intros; rfl
theorem X86Float.C.UnOp.ofNat.eq_def : ∀ (b_0 : Nat),   @Eq.{1} IEEEFloat.C.UnOp (IEEEFloat.C.UnOp.ofNat b_0)     (@cond.{1} IEEEFloat.C.UnOp (Nat.ble b_0 (nat_lit 0)) IEEEFloat.C.UnOp.sqrt       (@cond.{1} IEEEFloat.C.UnOp (Nat.ble b_0 (nat_lit 1)) IEEEFloat.C.UnOp.neg IEEEFloat.C.UnOp.fabs)) := by intros; rfl
-- END GENERATED ALIASES

/-!
# Results C permits, at x86

The predicates themselves are architecture-neutral and live in the core
(`IEEEFloat/C/Permitted.lean`: `QuietRel`, `BinOp`, `UnOp`,
`BinOp.PermittedBy` and the rest, relative to an evaluation function).  This
module instantiates them at the x86 evaluation, under the pre-split names
(`BinOp.Permitted`, `FmaPermitted`, …), and proves the x86 witnesses.

C (Annex F) fixes every result bit of an operation except where it says
otherwise. This module states, for each value-returning operation, which
results C permits, as a predicate `Permitted … r` next to the x86 result. It
gives a compiler a target-independent semantics. The rules, in priority order:

* **Signalling-NaN operands**: C11 F.2.1 does not define the behaviour of
  signalling NaNs, so if any operand is a signalling NaN, every result is
  permitted. This applies to every operation here, `-x` and `fabs` included.
* **Same-format conversions** are the identity (a cast to the operand's own
  type, C11 §6.5.4p5–6): the permitted result is the operand itself, NaN sign
  and payload included.
* **`fmin`/`fmax` of two zeros of opposite signs**: C11 F.10.9.2–3 permit
  either zero, so both operands are accepted.
* **`-x` and `fabs`** are sign-bit operations (C11 F.3; IEEE 754-2019
  §5.5.1): the permitted result is exactly the x86 result `Spec.neg`/
  `Spec.abs`, NaNs included.
* **Otherwise** (`+ - * /`, `sqrt`, `fma`, conversions between different
  formats, `fmin`/`fmax`): a NaN result must be a *quiet* NaN (C11 F.2.1;
  IEEE 754-2019 §6.2), with any sign and payload. A non-NaN result is fixed;
  in particular, if exactly one operand of `fmin`/`fmax` is a (quiet) NaN,
  the result is exactly the other operand. `QuietRel r x` says this of a
  result `r` where x86 produces `x`.

**Encoding assumption.** "Quiet" is read with the encoding IEEE 754-2019
§6.2.1 recommends, which x86 uses: a NaN is quiet when the most significant
bit of its trailing significand is set (`Bits.isQNaN`). The predicates are for
targets with that encoding. They are not correct for targets with the
opposite convention, such as legacy MIPS; NaN policies of other architectures
are out of scope (PLAN.md).

For each predicate:

* `BinOp.eval`, `UnOp.eval`, `fmaEval`, `convertEval` are evaluation
  functions: the x86 result in the default environment. `eval_permitted`
  says the evaluation is permitted. This rests on the x86 operations never
  producing a signalling NaN, and on a same-format conversion of a
  non-signalling operand being the identity (`X86Float/Theory/QuietNaN.lean`).
* `permitted_iff` makes the predicate explicit.
* `Permitted.congr` makes it compositional. A result permitted on operands
  related by `NaNRel` is permitted, provided the related operands are not
  signalling NaNs (`NaNRel` forgets a NaN's kind). This holds for every
  operation except `-x`, `fabs` and same-format conversions, whose result
  keeps the operand's NaN sign and payload. For `-x` and `fabs`,
  compositionality is `NaNRel.neg`/`NaNRel.abs`: the results on related
  operands are related.
* `Double`/`Single` give the format-specialised predicates (`BinPermitted`,
  `UnPermitted`, `FmaPermitted`, `ToFloatPermitted`, `ToDoublePermitted`) on
  `C.Double.T`/`C.Single.T`. They are decidable, so `decide` and `if` work on
  concrete values such as `0#64`. `x86_permitted` says the SSE instructions'
  results are permitted.
* The generic predicates are decidable too. For concrete values, write the
  operands at type `Bits f` (`(0 : Bits Format.binary64)`) rather than as
  `BitVec` literals (`0#64`). Instance search does not reduce `f.width` to
  a numeral, so it does not match a `BitVec 64` against a `Bits Format.binary64`.

`copysign` and `signbit` are deliberately not included, because they observe
a NaN's sign.
-/

namespace X86Float
namespace C

open IEEEFloat.C (BinOp.PermittedBy UnOp.PermittedBy FmaPermittedBy ConvertPermittedBy QuietRel.of_not_isSNaN)

variable {f : Format}

/-! ## Quiet-NaN results -/

/-- An x86 result that is not a signalling NaN is permitted. -/
theorem QuietRel.self {x : Bits f} (hx : x.isSNaN = false) : QuietRel x x :=
  ⟨fun _ => rfl, fun h => Bits.isQNaN_of_isSNaN h hx⟩

/-- A permitted result is `NaNRel`-related to the x86 result. -/
theorem QuietRel.nanRel {r x : Bits f} (h : QuietRel r x) : NaNRel r x := by
  cases hx : x.isNaN
  · exact .inl (h.1 hx)
  · have := h.2 hx
    rw [Bits.isQNaN_eq] at this
    exact .inr ⟨by cases hn : r.isNaN <;> simp_all, hx⟩

/-- `QuietRel` depends on the x86 result only up to `NaNRel`. -/
theorem QuietRel.congr {r x y : Bits f} (h : QuietRel r x) (hxy : NaNRel x y) : QuietRel r y := by
  refine ⟨fun hy => ?_, fun hy => h.2 (hxy.isNaN_eq.trans hy)⟩
  have hx : x.isNaN = false := hxy.isNaN_eq.trans hy
  rw [h.1 hx]; exact hxy.eq_of_not_isNaN hx

theorem NaNRel.isZero_eq {a a' : Bits f} (h : NaNRel a a') : a.isZero = a'.isZero := by
  rcases h with rfl | ⟨ha, ha'⟩
  · rfl
  · have z : ∀ c : Bits f, c.isNaN = true → c.isZero = false := fun c hc => by
      cases hz : c.isZero
      · rfl
      · rw [Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hz)] at hc; cases hc
    rw [z a ha, z a' ha']

theorem NaNRel.eq_of_isZero {a a' : Bits f} (h : NaNRel a a') (ha : a.isZero = true) : a = a' :=
  h.eq_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha))

/-! ## The operations -/

/-- The x86 result of a binary operation, in the default environment. -/
def BinOp.eval (f : Format) : BinOp → Bits f → Bits f → Bits f
  | .add, a, b => (Spec.add f .nearestEven a b).1
  | .sub, a, b => (Spec.sub f .nearestEven a b).1
  | .mul, a, b => (Spec.mul f .nearestEven a b).1
  | .div, a, b => (Spec.div f .nearestEven a b).1
  | .fmin, a, b => C.fmin a b
  | .fmax, a, b => C.fmax a b

/-- The x86 result of a unary operation, in the default environment. -/
def UnOp.eval (f : Format) : UnOp → Bits f → Bits f
  | .sqrt, a => (Spec.sqrt f .nearestEven a).1
  | .neg, a => Spec.neg f a
  | .fabs, a => Spec.abs f a

/-- The x86 result of `fma`, in the default environment. -/
def fmaEval (f : Format) (x y z : Bits f) : Bits f := (Spec.fma f .nearestEven x y z).1

/-- The x86 result of a conversion from `src` to `dst`, in the default
environment (`cvtsd2ss`, `cvtss2sd`). -/
def convertEval (src dst : Format) (a : Bits src) : Bits dst :=
  (Spec.convert src dst .nearestEven a).1

/-- C permits `r` as the result of `op a b`: anything if an operand is a
signalling NaN (C11 F.2.1); either zero for an `fmin`/`fmax` zero tie;
otherwise `QuietRel` with the x86 result.  The core predicate
`IEEEFloat.C.BinOp.PermittedBy` at the x86 evaluation. -/
def BinOp.Permitted (op : BinOp) (a b r : Bits f) : Prop := op.PermittedBy (BinOp.eval f) a b r

/-- C permits `r` as the result of `op a`: anything if `a` is a signalling
NaN (C11 F.2.1); otherwise exactly the x86 result for `-x` and `fabs`, and
`QuietRel` with it for `sqrt` (`UnOp.PermittedBy` at the x86 evaluation). -/
def UnOp.Permitted (op : UnOp) (a r : Bits f) : Prop := op.PermittedBy (UnOp.eval f) a r

/-- C permits `r` as the result of `fma x y z`: anything if an operand is a
signalling NaN (C11 F.2.1), otherwise `QuietRel` with the x86 result
(`FmaPermittedBy` at the x86 evaluation). -/
def FmaPermitted (x y z r : Bits f) : Prop := FmaPermittedBy (fmaEval f) x y z r

/-- C permits `r` as the result of converting `a` from `src` to `dst`:
anything if `a` is a signalling NaN (C11 F.2.1); `a` itself if the formats
are equal (a same-type cast is the identity, C11 §6.5.4p5–6); otherwise
`QuietRel` with the x86 result (`ConvertPermittedBy` at the x86
evaluation). -/
def ConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) : Prop :=
  ConvertPermittedBy (convertEval src dst) a r

instance BinOp.decPermitted (op : BinOp) (a b r : Bits f) : Decidable ((BinOp.Permitted op) a b r) :=
  inferInstanceAs (Decidable (op.PermittedBy _ a b r))
instance UnOp.decPermitted (op : UnOp) (a r : Bits f) : Decidable ((UnOp.Permitted op) a r) :=
  inferInstanceAs (Decidable (op.PermittedBy _ a r))
instance decFmaPermitted (x y z r : Bits f) : Decidable (FmaPermitted x y z r) :=
  inferInstanceAs (Decidable (FmaPermittedBy _ x y z r))
instance decConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) :
    Decidable (ConvertPermitted src dst a r) :=
  inferInstanceAs (Decidable (ConvertPermittedBy _ a r))

/-! ## The evaluations are permitted -/

/-- No binary operation returns a signalling NaN. -/
theorem BinOp.eval_isSNaN (hf : f.WF) (op : BinOp) (a b : Bits f) :
    (BinOp.eval f op a b).isSNaN = false := by
  cases op
  · exact Spec.add_isSNaN hf a b
  · exact Spec.sub_isSNaN hf a b
  · exact Spec.mul_isSNaN hf a b
  · exact Spec.div_isSNaN hf a b
  · exact C.fmin_isSNaN hf a b
  · exact C.fmax_isSNaN hf a b

theorem BinOp.eval_permitted (hf : f.WF) (op : BinOp) (a b : Bits f) :
    (BinOp.Permitted op) a b (BinOp.eval f op a b) := by
  unfold BinOp.Permitted BinOp.PermittedBy
  split
  · trivial
  split
  · rename_i h
    have ⟨ha, hb⟩ := BinOp.isZero_of_zeroTie h
    unfold BinOp.zeroTie at h
    cases op <;> simp at h
    · exact C.fmin_zeros hf ha hb
    · exact C.fmax_zeros hf ha hb
  · exact QuietRel.self (BinOp.eval_isSNaN hf op a b)

theorem UnOp.eval_permitted (hf : f.WF) (op : UnOp) (a : Bits f) :
    (UnOp.Permitted op) a (UnOp.eval f op a) := by
  unfold UnOp.Permitted UnOp.PermittedBy
  split
  · trivial
  cases op
  · exact QuietRel.self (Spec.sqrt_isSNaN hf a)
  · exact rfl
  · exact rfl

theorem fmaEval_permitted (hf : f.WF) (x y z : Bits f) :
    FmaPermitted x y z (fmaEval f x y z) := by
  unfold FmaPermitted FmaPermittedBy
  split
  · trivial
  · exact QuietRel.self (Spec.fma_isSNaN hf x y z)

theorem convertEval_permitted (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    ConvertPermitted src dst a (convertEval src dst a) := by
  unfold ConvertPermitted ConvertPermittedBy
  split
  · trivial
  rename_i ha
  split
  · rename_i h
    subst h
    exact Spec.convert_self hdst _ (by simpa using ha)
  · exact QuietRel.self (Spec.convert_isSNaN src dst hdst .nearestEven a)

/-! ## Explicit forms -/

theorem BinOp.permitted_iff (op : BinOp) (a b r : Bits f) :
    (BinOp.Permitted op) a b r ↔
      if (a.isSNaN || b.isSNaN) then True
      else if op.zeroTie a b then r = a ∨ r = b
      else if (BinOp.eval f op a b).isNaN then r.isQNaN = true else r = BinOp.eval f op a b := by
  unfold BinOp.Permitted BinOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

theorem UnOp.permitted_iff (op : UnOp) (a r : Bits f) :
    (UnOp.Permitted op) a r ↔
      if a.isSNaN then True
      else if op.isExact then r = UnOp.eval f op a
      else if (UnOp.eval f op a).isNaN then r.isQNaN = true else r = UnOp.eval f op a := by
  unfold UnOp.Permitted UnOp.PermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

theorem UnOp.permitted_neg_iff {a : Bits f} (ha : a.isSNaN = false) (r : Bits f) :
    UnOp.Permitted .neg a r ↔ r = Spec.neg f a := by
  unfold UnOp.Permitted UnOp.PermittedBy; simp [ha, UnOp.isExact, UnOp.eval]
theorem UnOp.permitted_fabs_iff {a : Bits f} (ha : a.isSNaN = false) (r : Bits f) :
    UnOp.Permitted .fabs a r ↔ r = Spec.abs f a := by
  unfold UnOp.Permitted UnOp.PermittedBy; simp [ha, UnOp.isExact, UnOp.eval]

theorem fmaPermitted_iff (x y z r : Bits f) :
    FmaPermitted x y z r ↔
      if (x.isSNaN || y.isSNaN || z.isSNaN) then True
      else if (fmaEval f x y z).isNaN then r.isQNaN = true else r = fmaEval f x y z := by
  unfold FmaPermitted FmaPermittedBy
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

theorem convertPermitted_iff (src dst : Format) (a : Bits src) (r : Bits dst) :
    ConvertPermitted src dst a r ↔
      if a.isSNaN then True
      else if h : src = dst then r = h ▸ a
      else if (convertEval src dst a).isNaN then r.isQNaN = true
      else r = convertEval src dst a := by
  unfold ConvertPermitted ConvertPermittedBy
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

/-- A same-format conversion permits exactly the operand (unless it is a
signalling NaN). -/
theorem convertPermitted_self_iff {a : Bits f} (ha : a.isSNaN = false) (r : Bits f) :
    ConvertPermitted f f a r ↔ r = a := by
  unfold ConvertPermitted ConvertPermittedBy; simp [ha]

/-! ## Compositionality -/

/-- Evaluating on operands related by `NaNRel` gives `NaNRel`-related results. -/
theorem BinOp.eval_congr (hf : f.WF) (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : NaNRel (BinOp.eval f op a b) (BinOp.eval f op a' b') := by
  cases op
  · exact NaNRel.add hf _ ha hb
  · exact NaNRel.sub hf _ ha hb
  · exact NaNRel.mul hf _ ha hb
  · exact NaNRel.div hf _ ha hb
  · exact NaNRel.fmin hf ha hb
  · exact NaNRel.fmax hf ha hb

/-- Evaluating on `NaNRel`-related operands gives `NaNRel`-related results;
for `-x` and `fabs` this is `NaNRel.neg`/`NaNRel.abs`. -/
theorem UnOp.eval_congr (hf : f.WF) (op : UnOp) {a a' : Bits f} (ha : NaNRel a a') :
    NaNRel (UnOp.eval f op a) (UnOp.eval f op a') := by
  cases op
  · exact NaNRel.sqrt hf _ ha
  · exact NaNRel.neg ha
  · exact NaNRel.abs ha

theorem fmaEval_congr (hf : f.WF) {x x' y y' z z' : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z') :
    NaNRel (fmaEval f x y z) (fmaEval f x' y' z') :=
  NaNRel.fma hf _ hx hy hz

theorem convertEval_congr (src dst : Format) (hdst : dst.WF) {a a' : Bits src}
    (ha : NaNRel a a') : NaNRel (convertEval src dst a) (convertEval src dst a') :=
  NaNRel.convert src dst hdst _ ha

theorem BinOp.zeroTie_congr (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : op.zeroTie a b = op.zeroTie a' b' := by
  unfold BinOp.zeroTie
  by_cases hza : a.isZero = true
  · by_cases hzb : b.isZero = true
    · rw [← ha.eq_of_isZero hza, ← hb.eq_of_isZero hzb]
    · simp [hzb, ← hb.isZero_eq]
  · simp [hza, ← ha.isZero_eq]

/-- Compositionality: a result permitted on `NaNRel`-related operands is
permitted. The related operands `a'`, `b'` must not be signalling NaNs, since
`NaNRel` forgets the kind of a NaN and every result is permitted on a
signalling operand. -/
theorem BinOp.Permitted.congr (hf : f.WF) {op : BinOp} {a a' b b' r : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') (hs : (a'.isSNaN || b'.isSNaN) = false)
    (h : (BinOp.Permitted op) a' b' r) : (BinOp.Permitted op) a b r := by
  unfold BinOp.Permitted BinOp.PermittedBy at h ⊢
  rw [ite_eq_right (by simp [hs])] at h
  by_cases hs0 : (a.isSNaN || b.isSNaN) = true
  · rw [ite_eq_left hs0]; trivial
  rw [ite_eq_right hs0]
  by_cases ht : op.zeroTie a b = true
  · rw [ite_eq_left ht]; rw [ite_eq_left (BinOp.zeroTie_congr op ha hb ▸ ht)] at h
    have hz := op.isZero_of_zeroTie ht
    rw [ha.eq_of_isZero hz.1, hb.eq_of_isZero hz.2]; exact h
  · rw [ite_eq_right ht]; rw [ite_eq_right (BinOp.zeroTie_congr op ha hb ▸ ht)] at h
    exact QuietRel.congr h (NaNRel.symm (BinOp.eval_congr hf op ha hb))

/-- Compositionality for `sqrt`, the unary operation that is not exact, on a
non-signalling `a'`. It does not hold for `-x` and `fabs`: their permitted
result keeps the operand's NaN sign and payload. -/
theorem UnOp.Permitted.congr (hf : f.WF) {op : UnOp} (hop : op.isExact = false) {a a' r : Bits f}
    (ha : NaNRel a a') (hs : a'.isSNaN = false) (h : (UnOp.Permitted op) a' r) : (UnOp.Permitted op) a r := by
  unfold UnOp.Permitted UnOp.PermittedBy at h ⊢
  rw [hs, hop] at h
  rw [hop]
  split
  · trivial
  · exact QuietRel.congr h (NaNRel.symm (UnOp.eval_congr hf op ha))

theorem FmaPermitted.congr (hf : f.WF) {x x' y y' z z' r : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z')
    (hs : (x'.isSNaN || y'.isSNaN || z'.isSNaN) = false) (h : FmaPermitted x' y' z' r) :
    FmaPermitted x y z r := by
  unfold FmaPermitted FmaPermittedBy at h ⊢
  rw [hs] at h
  split
  · trivial
  · exact QuietRel.congr h (NaNRel.symm (fmaEval_congr hf hx hy hz))

/-- Compositionality for a conversion between different formats, on a
non-signalling `a'`. A same-format conversion is the identity, so it keeps
the operand's NaN sign and payload, and is not compositional. -/
theorem ConvertPermitted.congr (src dst : Format) (hdst : dst.WF) (hne : src ≠ dst)
    {a a' : Bits src} {r : Bits dst} (ha : NaNRel a a') (hs : a'.isSNaN = false)
    (h : ConvertPermitted src dst a' r) : ConvertPermitted src dst a r := by
  unfold ConvertPermitted ConvertPermittedBy at h ⊢
  rw [hs] at h
  simp only [Bool.false_eq_true, ite_false, hne, dite_false] at h
  split
  · trivial
  · exact QuietRel.congr h (NaNRel.symm (convertEval_congr src dst hdst ha))

/-! ## `double` -/

namespace Double

/-- `BinOp.Permitted` on `double`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary64) op a b r
/-- `UnOp.Permitted` on `double`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary64) op a r
/-- `C.FmaPermitted` on `double`. -/
abbrev FmaPermitted (x y z r : T) : Prop := C.FmaPermitted (f := Format.binary64) x y z r
/-- The results C permits for `(float)a`. -/
abbrev ToFloatPermitted (a : T) (r : Single.T) : Prop :=
  ConvertPermitted Format.binary64 Format.binary32 a r

-- `T` is `BitVec n`, not syntactically `Bits f`, so the generic instances
-- are not found by unification at instance transparency; these apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary64) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary64) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  decFmaPermitted (f := Format.binary64) x y z r
instance (a : T) (r : BitVec 32) : Decidable (ToFloatPermitted a r) :=
  decConvertPermitted Format.binary64 Format.binary32 a r

/-- The C `double` view of `BinOp.eval`, agreeing with `C.Double.add` etc. -/
theorem eval_add (a b : T) : BinOp.eval Format.binary64 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary64 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary64 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary64 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary64 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary64 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary64 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary64 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary64 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary64 x y z = fma x y z := rfl
theorem eval_toFloat (a : T) : convertEval Format.binary64 Format.binary32 a = toFloat a := rfl

/-- The SSE2 instructions' results (`addsd`, `subsd`, `mulsd`, `divsd`, `sqrtsd`,
`vfmadd`, `cvtsd2ss`, and the `xorpd`/`andpd` sign-bit operations) are
permitted results of the C operations. -/
theorem x86_permitted (a b c : T) :
    BinPermitted .add a b (F64.add a b) ∧ BinPermitted .sub a b (F64.sub a b) ∧
    BinPermitted .mul a b (F64.mul a b) ∧ BinPermitted .div a b (F64.div a b) ∧
    UnPermitted .sqrt a (F64.sqrt a) ∧ FmaPermitted a b c (F64.fma a b c) ∧
    UnPermitted .neg a (F64.neg a) ∧ UnPermitted .fabs a (F64.abs a) ∧
    ToFloatPermitted a (F64.toF32 a) :=
  have hf := Format.binary64_wf
  ⟨BinOp.eval_permitted hf .add a b, BinOp.eval_permitted hf .sub a b,
   BinOp.eval_permitted hf .mul a b, BinOp.eval_permitted hf .div a b,
   UnOp.eval_permitted hf .sqrt a, fmaEval_permitted hf a b c,
   UnOp.eval_permitted hf .neg a, UnOp.eval_permitted hf .fabs a,
   convertEval_permitted Format.binary64 Format.binary32 Format.binary32_wf a⟩

/-- `0.0 / 0.0`: any quiet NaN is permitted, e.g. the negative default NaN
x86 produces. -/
theorem zero_div_zero_permitted (r : T) (hr : Bits.isQNaN (f := Format.binary64) r = true) :
    BinPermitted .div 0#64 0#64 r :=
  ⟨fun h => absurd h (by decide), fun _ => hr⟩

end Double

/-! ## `float` -/

namespace Single

/-- `BinOp.Permitted` on `float`. -/
abbrev BinPermitted (op : BinOp) (a b r : T) : Prop :=
  BinOp.Permitted (f := Format.binary32) op a b r
/-- `UnOp.Permitted` on `float`. -/
abbrev UnPermitted (op : UnOp) (a r : T) : Prop := UnOp.Permitted (f := Format.binary32) op a r
/-- `C.FmaPermitted` on `float`. -/
abbrev FmaPermitted (x y z r : T) : Prop := C.FmaPermitted (f := Format.binary32) x y z r
/-- The results C permits for `(double)a`. -/
abbrev ToDoublePermitted (a : T) (r : Double.T) : Prop :=
  ConvertPermitted Format.binary32 Format.binary64 a r

-- `T` is `BitVec n`, not syntactically `Bits f`, so the generic instances
-- are not found by unification at instance transparency; these apply them.
instance (op : BinOp) (a b r : T) : Decidable (BinPermitted op a b r) :=
  BinOp.decPermitted (f := Format.binary32) op a b r
instance (op : UnOp) (a r : T) : Decidable (UnPermitted op a r) :=
  UnOp.decPermitted (f := Format.binary32) op a r
instance (x y z r : T) : Decidable (FmaPermitted x y z r) :=
  decFmaPermitted (f := Format.binary32) x y z r
instance (a : T) (r : BitVec 64) : Decidable (ToDoublePermitted a r) :=
  decConvertPermitted Format.binary32 Format.binary64 a r

theorem eval_add (a b : T) : BinOp.eval Format.binary32 .add a b = add a b := rfl
theorem eval_sub (a b : T) : BinOp.eval Format.binary32 .sub a b = sub a b := rfl
theorem eval_mul (a b : T) : BinOp.eval Format.binary32 .mul a b = mul a b := rfl
theorem eval_div (a b : T) : BinOp.eval Format.binary32 .div a b = div a b := rfl
theorem eval_fmin (a b : T) : BinOp.eval Format.binary32 .fmin a b = fmin a b := rfl
theorem eval_fmax (a b : T) : BinOp.eval Format.binary32 .fmax a b = fmax a b := rfl
theorem eval_sqrt (a : T) : UnOp.eval Format.binary32 .sqrt a = sqrt a := rfl
theorem eval_neg (a : T) : UnOp.eval Format.binary32 .neg a = neg a := rfl
theorem eval_fabs (a : T) : UnOp.eval Format.binary32 .fabs a = fabs a := rfl
theorem eval_fma (x y z : T) : fmaEval Format.binary32 x y z = fma x y z := rfl
theorem eval_toDouble (a : T) : convertEval Format.binary32 Format.binary64 a = toDouble a := rfl

/-- The SSE instructions' results (`addss`, …, `vfmadd`, `cvtss2sd`, and the
sign-bit operations) are permitted. -/
theorem x86_permitted (a b c : T) :
    BinPermitted .add a b (F32.add a b) ∧ BinPermitted .sub a b (F32.sub a b) ∧
    BinPermitted .mul a b (F32.mul a b) ∧ BinPermitted .div a b (F32.div a b) ∧
    UnPermitted .sqrt a (F32.sqrt a) ∧ FmaPermitted a b c (F32.fma a b c) ∧
    UnPermitted .neg a (F32.neg a) ∧ UnPermitted .fabs a (F32.abs a) ∧
    ToDoublePermitted a (F32.toF64 a) :=
  have hf := Format.binary32_wf
  ⟨BinOp.eval_permitted hf .add a b, BinOp.eval_permitted hf .sub a b,
   BinOp.eval_permitted hf .mul a b, BinOp.eval_permitted hf .div a b,
   UnOp.eval_permitted hf .sqrt a, fmaEval_permitted hf a b c,
   UnOp.eval_permitted hf .neg a, UnOp.eval_permitted hf .fabs a,
   convertEval_permitted Format.binary32 Format.binary64 Format.binary64_wf a⟩

theorem zero_div_zero_permitted (r : T) (hr : Bits.isQNaN (f := Format.binary32) r = true) :
    BinPermitted .div 0#32 0#32 r :=
  ⟨fun h => absurd h (by decide), fun _ => hr⟩

end Single

/-! ## Deciding on concrete values -/

-- `0.0 / 0.0` permits the negative default NaN x86 produces, and any other
-- quiet NaN, but not a signalling NaN.
example : Double.BinPermitted .div 0#64 0#64 0xFFF8000000000000#64 := by decide
example : Double.BinPermitted .div 0#64 0#64 0x7FF8000000000001#64 := by decide
example : ¬ Double.BinPermitted .div 0#64 0#64 0x7FF0000000000001#64 := by decide
example : ¬ Double.BinPermitted .div 0#64 0#64 0#64 := by decide
example : Single.BinPermitted .div 0#32 0#32 0xFFC00000#32 := by decide
example : ¬ Single.BinPermitted .div 0#32 0#32 0x7F800001#32 := by decide

-- A non-NaN result is forced: `1.0 + 1.0` permits only `2.0`. (Rounding does
-- not reduce in the elaborator's `decide`, so these use `decide +kernel`.)
example : Double.BinPermitted .add 0x3FF0000000000000#64 0x3FF0000000000000#64
    0x4000000000000000#64 := by decide +kernel
example : ¬ Double.BinPermitted .add 0x3FF0000000000000#64 0x3FF0000000000000#64
    0x3FF0000000000000#64 := by decide +kernel

-- `fmin`/`fmax` of `−0` and `+0`, in either order, permit either zero, and
-- nothing else.
example : Double.BinPermitted .fmin 0x8000000000000000#64 0#64 0#64 := by decide
example : Double.BinPermitted .fmin 0x8000000000000000#64 0#64 0x8000000000000000#64 := by decide
example : Double.BinPermitted .fmin 0#64 0x8000000000000000#64 0#64 := by decide
example : Double.BinPermitted .fmax 0#64 0x8000000000000000#64 0x8000000000000000#64 := by decide
example : ¬ Double.BinPermitted .fmin 0#64 0x8000000000000000#64 0x7FF8000000000000#64 := by
  decide
example : Single.BinPermitted .fmax 0x80000000#32 0#32 0x80000000#32 := by decide
-- With exactly one (quiet) NaN operand, the result is exactly the other operand.
example : Double.BinPermitted .fmin 0x7FF8000000000001#64 0x8000000000000000#64
    0x8000000000000000#64 := by decide
example : ¬ Double.BinPermitted .fmin 0x7FF8000000000001#64 0x8000000000000000#64
    0#64 := by decide
-- A signalling NaN operand permits any result (C11 F.2.1).
example : Double.BinPermitted .fmin 0x7FF0000000000001#64 0x8000000000000000#64
    0#64 := by decide
example : Double.BinPermitted .add 0#64 0x7FF0000000000001#64 0x7FF0000000000001#64 := by decide

-- `-x` is exact: the negation of `+qNaN` is `−qNaN`, and no other NaN.
example : Double.UnPermitted .neg 0x7FF8000000000000#64 0xFFF8000000000000#64 := by decide
example : ¬ Double.UnPermitted .neg 0x7FF8000000000000#64 0x7FF8000000000000#64 := by decide
example : Single.UnPermitted .fabs 0xFFC00001#32 0x7FC00001#32 := by decide
example : ¬ Single.UnPermitted .fabs 0xFFC00001#32 0x7FC00000#32 := by decide
-- ... except on a signalling NaN, where anything is permitted.
example : Double.UnPermitted .neg 0x7FF0000000000001#64 0#64 := by decide

-- Conversions: `(float)` of a quiet NaN permits any quiet NaN, not a
-- signalling one; `(float)` of a signalling NaN permits anything.
example : Double.ToFloatPermitted 0x7FF8000000000001#64 0x7FC00000#32 := by decide
example : Double.ToFloatPermitted 0x7FF8000000000001#64 0xFFC00001#32 := by decide
example : ¬ Double.ToFloatPermitted 0x7FF8000000000001#64 0x7F800001#32 := by decide
example : Double.ToFloatPermitted 0x7FF0000000000001#64 0x7F800001#32 := by decide
example : Single.ToDoublePermitted 0x3F800000#32 0x3FF0000000000000#64 := by decide +kernel

-- The generic predicates on concrete values. `Bits f` is `BitVec f.width`, and
-- `f.width` does not reduce to a numeral during instance search, so a literal
-- such as `0#64` (of type `BitVec 64`) is not recognised as a `Bits
-- Format.binary64`. Write the operands at type `Bits f` instead, e.g.
-- `(0 : Bits Format.binary64)`, or use the `Double`/`Single` predicates.
example : ConvertPermitted Format.binary64 Format.binary128
    (0 : Bits Format.binary64) (0 : Bits Format.binary128) := by decide +kernel
example : ¬ ConvertPermitted Format.binary64 Format.binary128
    (0 : Bits Format.binary64) (1 : Bits Format.binary128) := by decide +kernel
example : BinOp.Permitted .div (0 : Bits Format.binary16) 0 0xFE00 := by decide
-- A same-format conversion is the identity, NaN payload and sign included.
example : ConvertPermitted Format.binary64 Format.binary64
    (0xFFF8000000000001 : Bits Format.binary64) 0xFFF8000000000001 := by decide
example : ¬ ConvertPermitted Format.binary64 Format.binary64
    (0xFFF8000000000001 : Bits Format.binary64) 0x7FF8000000000000 := by decide

-- `if` works on these predicates.
example : (if Double.BinPermitted .div 0#64 0#64 0xFFF8000000000000#64 then 1 else 0) = 1 := by
  decide

end C
end X86Float

-- BEGIN GENERATED METHOD ALIASES (scripts/gen-aliases.sh)
namespace IEEEFloat.C.BinOp
export X86Float.C.BinOp (Permitted decPermitted eval eval_congr eval_isSNaN eval_permitted permitted_iff zeroTie_congr)
end IEEEFloat.C.BinOp
namespace IEEEFloat.C.QuietRel
export X86Float.C.QuietRel (congr nanRel self)
end IEEEFloat.C.QuietRel
namespace IEEEFloat.C.UnOp
export X86Float.C.UnOp (Permitted decPermitted eval eval_congr eval_permitted permitted_fabs_iff permitted_iff permitted_neg_iff)
end IEEEFloat.C.UnOp
-- END GENERATED METHOD ALIASES

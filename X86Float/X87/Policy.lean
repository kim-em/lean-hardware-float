/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.Policy

open IEEEFloat

@[expose] public section

/-!
# The x87 policy

The `IEEEFloat.Policy` of the x87 FPU, exceptions masked, at precision
control *extended* (Intel SDM Vol. 1 §4.8.3.5 and its NaN table, x87
column; §4.9.1.5 for tininess).  It is the x86-64 SSE policy
(`X86Float.x86Policy`) except for NaN selection among several NaN
operands:

* one NaN operand: that NaN, quieted (as SSE);
* a quiet and a signalling NaN: the quiet one, wherever it is;
* two NaNs of the same kind: the one with the larger significand, quieted.
  The SDM does not say which wins when the significands are equal and the
  signs differ; on the AMD EPYC 9R14 the positive one does, in either
  operand order, for quiet and signalling pairs alike, and on the Intel
  Xeon 8488C in the cases checked there (`fadd` and `fmul` of a quiet
  pair, `fadd` of a signalling pair, both orders).  This is a hardware
  observation (docs/SPEC.md §23; *Sources, and what was observed*, row 1);
* invalid is raised iff some operand is signalling.

The three-operand rule (`nan3`, for the library's `fma`, which has no x87
instruction) is the same choice among all NaN operands.  The default NaN
(*QNaN floating-point indefinite*), conversions of NaNs between formats,
`0 × ∞ + qNaN`, tininess after rounding, the denormal-operand flag, the
absence of flushing and the integer indefinite are those of SSE.

`x87StorePolicy` is the policy of the narrowing stores `fst`/`fstp m32fp`
and `m64fp`: their SDM page says that a denormal source raises no `#D`
(the AMD EPYC 9R14 and the Intel Xeon 8488C agree; docs/SPEC.md,
*Sources, and what was observed*).
-/

namespace X86Float
namespace X87

variable {f : Format}

/-- The rank of a NaN in x87 NaN selection: quiet before signalling, then
the larger fraction, then the positive sign. -/
def nanRank (a : Bits f) : Bool × Nat × Bool := (a.isQNaN, a.frac, !a.sign)

/-- Does `a` win against `b` in x87 NaN selection (both NaNs)? -/
def nanWins (a b : Bits f) : Bool :=
  let (qa, ma, pa) := nanRank a
  let (qb, mb, pb) := nanRank b
  if qa != qb then qa
  else if ma != mb then decide (mb < ma)
  else pa || !pb

/-- x87 NaN propagation over the operands of an operation: `none` if no
operand is a NaN; otherwise the winning NaN (`nanWins`), quieted, with
invalid iff some operand is a signalling NaN. -/
def propagate (ops : List (Bits f)) : Option (Bits f × Flags) :=
  match ops.filter Bits.isNaN with
  | [] => none
  | n :: ns =>
    let w := ns.foldl (fun w c => if nanWins c w then c else w) n
    some (NaN.quiet w, { invalid := ops.any Bits.isSNaN })

end X87

/-- The x87 policy, exceptions masked, precision control extended. -/
def x87Policy : IEEEFloat.Policy :=
  { x86Policy with
    nan :=
      { nan1 := fun a => X87.propagate [a]
        nan2 := fun a b => X87.propagate [a, b]
        nan3 := fun x y z => X87.propagate [x, y, z]
        defaultNaN := NaN.default
        convert := NaN.convert } }

/-- The policy of the narrowing stores (`fst`/`fstp` to `m32fp` and
`m64fp`): `x87Policy` without the denormal-operand flag. -/
def x87StorePolicy : IEEEFloat.Policy := { x87Policy with denormalOperand := false }

/-- The x87 policy differs from the SSE policy only in its NaN rules. -/
theorem x87Policy_eqExceptNaN : x87Policy.EqExceptNaN x86Policy := rfl

end X86Float

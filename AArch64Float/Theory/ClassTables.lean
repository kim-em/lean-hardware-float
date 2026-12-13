/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.Unpack

@[expose] public section

/-!
# A64 special-value class tables

For each of `fadd fsub fmul fdiv fsqrt fmadd`, `fcvt` (with `AHP` clear) and
`fmin fmax fminnm fmaxnm`: the result class and the source of the result
payload as a function of the operand classes (finite, ±∞, ±0, quiet NaN,
signalling NaN) of the **unpacked** operands (`unpacked env a`: under `FZ`,
or `FZ16` for half, a subnormal is the zero of its sign; unpacking keeps
every other class, `isNaN_unpacked` …), under the A64 NaN rules:

* a signalling NaN first, in operand order (fused: `Va, Vn, Vm`), then a
  quiet NaN; the chosen NaN is processed (`processNaN env.dn`: quieted with
  sign and payload kept, or the default NaN under `DN`, `processNaN_spec`);
  invalid iff it is signalling;
* `fmadd`: `0 × ∞ + qNaN` is the default NaN with invalid;
* every result's flags include the unpacking flags of the operands
  (`unpackFlags`: `IDC` for a subnormal flushed under `FZ`).

Each table (`fadd_table` …) is an `if` cascade, followed by one lemma per
row.  The finite rows (`fadd_finite` …) give `(aarch64Policy env).finite`
of the exact result with the IEEE 754 zero-sign rule; `aarch64Policy_finite`
spells that out (tininess before rounding, output flushing under
`FZ`/`FZ16` raising underflow only, `UFE` exact-tiny underflow).  The
derived `fnmul fmsub fnmadd fnmsub` are short corollaries.
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

private theorem pair_congr {α : Type} {p q : α × Flags} (h : p = q) (A B : Flags) :
    ((p.1, p.2 ||| A ||| B) : α × Flags) = (q.1, q.2 ||| A ||| B) := by rw [h]

private theorem pair_congr3 {α : Type} {p q : α × Flags} (h : p = q) (A B C : Flags) :
    ((p.1, p.2 ||| A ||| B ||| C) : α × Flags) = (q.1, q.2 ||| A ||| B ||| C) := by rw [h]

private theorem pair_congr1 {α : Type} {p q : α × Flags} (h : p = q) (A : Flags) :
    ((p.1, p.2 ||| A) : α × Flags) = (q.1, q.2 ||| A) := by rw [h]

section
variable (env : Env)

/-! ## Rounding under the A64 policy -/

/-- A finite result under the A64 policy: an exact zero has the given sign;
with output flushing (`FZ`, `FZ16` for half) a nonzero result that is tiny
before rounding is the zero of its sign, raising underflow only; otherwise
the rounding with tininess before rounding, where under `UFE` a tiny result
raises underflow even when exact. -/
theorem aarch64Policy_finite (rm : RoundingMode) (q : Rat) (zs : Bool) :
    (aarch64Policy env).finite f rm q zs =
      if q = 0 then (IEEEFloat.Spec.zero f zs, {})
      else if flushes env f && isTinyWith .beforeRounding f rm q then
        (IEEEFloat.Spec.zero f (decide (q < 0)), { underflow := true })
      else
        let r := roundWith .beforeRounding f rm q
        (encode r.1, bif env.ufe && isTinyWith .beforeRounding f rm q then
          { r.2 with underflow := true } else r.2) := by
  unfold Policy.finite Policy.roundBits Policy.round
  by_cases hq : q = 0
  · simp [hq, IEEEFloat.Spec.zero]
  simp only [hq, ite_false]
  have ho : (aarch64Policy env).flushOutput f =
      bif flushes env f then some { underflow := true } else none := by
    show flushOutput env f = _
    unfold flushOutput flushes; split <;> rfl
  rw [ho]
  cases hfl : flushes env f
  · simp only [Policy.isTiny, Bool.cond_false, aarch64Policy_exactTinyUnderflow,
      aarch64Policy_tininess]
    have : decide (q ≠ 0) = true := by simp [hq]
    rw [this]
    cases env.ufe <;> cases isTinyWith .beforeRounding f rm q <;> rfl
  · simp only [Bool.cond_true, aarch64Policy_tininess, Bool.true_and]
    by_cases ht : isTinyWith .beforeRounding f rm q = true
    · simp [ht, hq, IEEEFloat.Spec.zero]
    · simp [ht]

/-! ## The two-operand tables -/

/-- The class table of `fadd` (`a + b`), on the unpacked operands `x`, `y`:
* a signalling NaN, `x` first, then a quiet NaN, `x` first: that NaN
  processed; invalid iff it is signalling;
* `∞ + ∞` of equal signs: that infinity; of opposite signs: the default NaN
  with invalid;
* an infinity plus a finite value: the infinity;
* both finite: the rounding of the exact sum, with the IEEE zero sign
  `sumZeroSign`.
The flags of unpacking are added in every row. -/
theorem fadd_table (a b : Bits f) :
    Spec.fadd f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else if x.isInf && y.isInf then
          (if x.sign = y.sign then (IEEEFloat.Spec.inf f x.sign, {})
           else (defaultNaN f, { invalid := true }))
        else if x.isInf then (IEEEFloat.Spec.inf f x.sign, {})
        else if y.isInf then (IEEEFloat.Spec.inf f y.sign, {})
        else (aarch64Policy env).finite f env.mode ((decode x).rat + (decode y).rat)
          (IEEEFloat.Spec.sumZeroSign f env.mode (decode x) (decode y))
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  unfold Spec.fadd IEEEFloat.Spec.add
  rw [unpack2_eq]
  generalize unpacked env a = x
  generalize unpacked env b = y
  refine pair_congr ?_ _ _
  rw [aarch64Policy_nan2, selectNaN_two]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h2 : y.isSNaN = true
  · simp [h1, h2]
  by_cases h3 : x.isNaN = true
  · simp [h1, h2, h3]
  by_cases h4 : y.isNaN = true
  · simp [h1, h2, h3, h4]
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]
  simp only [Bool.not_eq_true] at h3 h4
  unfold Bits.isNaN at h3 h4
  unfold Bits.isInf
  rw [← Ref.decode_sign x, ← Ref.decode_sign y]
  generalize decode x = X at *
  generalize decode y = Y at *
  cases X <;> cases Y <;> simp_all [Value.isNaN, Value.isInf, Value.sign, Flags.or_empty]
  split <;> simp_all

/-- The class table of `fsub` (`a - b`): as `fadd` with the sign of `b`
flipped; the zero sign of an exact zero is that of `a + (-b)`. -/
theorem fsub_table (a b : Bits f) :
    Spec.fsub f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else if x.isInf && y.isInf then
          (if x.sign ≠ y.sign then (IEEEFloat.Spec.inf f x.sign, {})
           else (defaultNaN f, { invalid := true }))
        else if x.isInf then (IEEEFloat.Spec.inf f x.sign, {})
        else if y.isInf then (IEEEFloat.Spec.inf f (!y.sign), {})
        else (aarch64Policy env).finite f env.mode ((decode x).rat - (decode y).rat)
          (IEEEFloat.Spec.sumZeroSign f env.mode (decode x) (decode (IEEEFloat.Spec.neg f y)))
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  unfold Spec.fsub IEEEFloat.Spec.sub
  rw [unpack2_eq]
  generalize unpacked env a = x
  generalize unpacked env b = y
  refine pair_congr ?_ _ _
  rw [aarch64Policy_nan2, selectNaN_two]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h2 : y.isSNaN = true
  · simp [h1, h2]
  by_cases h3 : x.isNaN = true
  · simp [h1, h2, h3]
  by_cases h4 : y.isNaN = true
  · simp [h1, h2, h3, h4]
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]
  simp only [Bool.not_eq_true] at h3 h4
  unfold Bits.isNaN at h3 h4
  unfold Bits.isInf
  rw [← Ref.decode_sign x, ← Ref.decode_sign y, IEEEFloat.Spec.decode_neg]
  generalize decode x = X at *
  generalize decode y = Y at *
  cases X <;> cases Y <;> simp_all [Value.isNaN, Value.isInf, Value.sign, Flags.or_empty]
  split <;> simp_all

/-- The class table of `fmul` (`a × b`), with `s` the xor of the signs:
NaN operands as for `fadd`; `∞ × 0` and `0 × ∞` (a flushed subnormal is a
zero) are invalid; otherwise an infinite operand gives the infinity of sign
`s`; finite operands give the rounding of the exact product, an exact zero
having sign `s`. -/
theorem fmul_table (a b : Bits f) :
    Spec.fmul f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else if x.isInf then
          (if y.isZero then (defaultNaN f, { invalid := true })
           else (IEEEFloat.Spec.inf f (x.sign != y.sign), {}))
        else if y.isInf then
          (if x.isZero then (defaultNaN f, { invalid := true })
           else (IEEEFloat.Spec.inf f (x.sign != y.sign), {}))
        else (aarch64Policy env).finite f env.mode ((decode x).rat * (decode y).rat) (x.sign != y.sign)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  unfold Spec.fmul IEEEFloat.Spec.mul
  rw [unpack2_eq]
  generalize unpacked env a = x
  generalize unpacked env b = y
  refine pair_congr ?_ _ _
  rw [aarch64Policy_nan2, selectNaN_two]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h2 : y.isSNaN = true
  · simp [h1, h2]
  by_cases h3 : x.isNaN = true
  · simp [h1, h2, h3]
  by_cases h4 : y.isNaN = true
  · simp [h1, h2, h3, h4]
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]
  simp only [Bool.not_eq_true] at h3 h4
  unfold Bits.isNaN at h3 h4
  unfold Bits.isInf Bits.isZero
  generalize decode x = X at *
  generalize decode y = Y at *
  cases X <;> cases Y <;> simp_all [Value.isNaN, Value.isInf, Flags.or_empty]

/-- The class table of `fdiv` (`a / b`), with `s` the xor of the signs:
NaN operands as for `fadd`; `∞ / ∞` invalid; `∞ / y` the infinity of sign
`s`; `x / ∞` the zero of sign `s`; `0 / 0` invalid; `x / 0` (`x ≠ 0`) the
infinity of sign `s` with divide-by-zero (a flushed subnormal divisor is a
zero); otherwise the rounding of the exact quotient, an exact zero having
sign `s`. -/
theorem fdiv_table (a b : Bits f) :
    Spec.fdiv f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else if x.isInf && y.isInf then (defaultNaN f, { invalid := true })
        else if x.isInf then (IEEEFloat.Spec.inf f (x.sign != y.sign), {})
        else if y.isInf then (IEEEFloat.Spec.zero f (x.sign != y.sign), {})
        else if y.isZero then
          (if x.isZero then (defaultNaN f, { invalid := true })
           else (IEEEFloat.Spec.inf f (x.sign != y.sign), { divByZero := true }))
        else (aarch64Policy env).finite f env.mode ((decode x).rat / (decode y).rat) (x.sign != y.sign)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  unfold Spec.fdiv IEEEFloat.Spec.div
  rw [unpack2_eq]
  generalize unpacked env a = x
  generalize unpacked env b = y
  refine pair_congr ?_ _ _
  rw [aarch64Policy_nan2, selectNaN_two]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h2 : y.isSNaN = true
  · simp [h1, h2]
  by_cases h3 : x.isNaN = true
  · simp [h1, h2, h3]
  by_cases h4 : y.isNaN = true
  · simp [h1, h2, h3, h4]
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ite_false]
  simp only [Bool.not_eq_true] at h3 h4
  unfold Bits.isNaN at h3 h4
  unfold Bits.isInf Bits.isZero
  generalize decode x = X at *
  generalize decode y = Y at *
  cases X <;> cases Y <;> simp_all [Value.isNaN, Value.isInf, Flags.or_empty]

/-- The class table of `fsqrt`, on the unpacked operand `x`: a NaN is
processed (invalid iff signalling); `√+∞ = +∞`; `√−∞` is invalid; `√±0 = ±0`
(a flushed subnormal gives the zero of its sign); a negative nonzero
operand is invalid; a positive finite one gives the correctly rounded
square root under the A64 policy (`sqrtPosP`). -/
theorem fsqrt_table (a : Bits f) :
    Spec.fsqrt f env a =
      let x := unpacked env a
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if x.isInf then
          (if x.sign then (defaultNaN f, { invalid := true }) else (IEEEFloat.Spec.inf f false, {}))
        else if x.isZero then (x, {})
        else if x.sign then (defaultNaN f, { invalid := true })
        else IEEEFloat.Spec.sqrtPosP (aarch64Policy env) f env.mode (decode x).rat
      (r.1, r.2 ||| unpackFlags env a) := by
  unfold Spec.fsqrt IEEEFloat.Spec.sqrt
  rw [unpack1_eq]
  generalize unpacked env a = x
  refine pair_congr1 ?_ _
  rw [aarch64Policy_nan1, selectNaN_one]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h3 : x.isNaN = true
  · simp [h1, h3]
  simp only [h1, h3, Bool.false_eq_true, ite_false]
  simp only [Bool.not_eq_true] at h3
  unfold Bits.isNaN at h3
  unfold Bits.isInf Bits.isZero
  rw [← Ref.decode_sign x]
  generalize decode x = X at *
  rcases X with ⟨s, be, m⟩ | (_ | _) | ⟨s, m⟩ <;> simp_all [Value.isNaN, Value.isInf, Value.sign,
    Flags.or_empty]
  cases s <;> simp

/-- The class table of `fmadd n m a` (`Va + Vn · Vm`), on the unpacked
operands `x = Vn`, `y = Vm`, `z = Va`, with `zeroInf` the `0 × ∞` condition
and `x.sign != y.sign` the sign of the product:
* a signalling NaN in the order `Va, Vn, Vm`: that NaN processed, invalid;
* else a quiet NaN `Va`: the default NaN with invalid if `zeroInf`
  (`0 × ∞ + qNaN`), otherwise `Va` processed;
* else a quiet NaN `Vn` or `Vm` (in that order): processed;
* `zeroInf`: the default NaN with invalid;
* an infinite product: `∞ + (−∞)` is invalid, otherwise the infinity of the
  product's sign;
* `Va` infinite (finite product): `Va`'s infinity;
* all finite: the single rounding of the exact `Vn · Vm + Va`, with the IEEE
  zero sign. -/
theorem fmadd_table (n m a : Bits f) :
    Spec.fmadd f env n m a =
      let x := unpacked env n
      let y := unpacked env m
      let z := unpacked env a
      let zeroInf := (x.isZero && y.isInf) || (x.isInf && y.isZero)
      let r : Bits f × Flags :=
        if z.isSNaN then (processNaN env.dn z, { invalid := true })
        else if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if z.isNaN then
          (if zeroInf then (defaultNaN f, { invalid := true }) else (processNaN env.dn z, {}))
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else if zeroInf then (defaultNaN f, { invalid := true })
        else if x.isInf || y.isInf then
          (if z.isInf && z.sign != (x.sign != y.sign) then (defaultNaN f, { invalid := true })
           else (IEEEFloat.Spec.inf f (x.sign != y.sign), {}))
        else if z.isInf then (IEEEFloat.Spec.inf f z.sign, {})
        else
          let p := (decode x).rat * (decode y).rat
          (aarch64Policy env).finite f env.mode (p + (decode z).rat)
            (if p = 0 && z.isZero && (x.sign != y.sign) == z.sign then x.sign != y.sign
             else env.mode == .down)
      (r.1, r.2 ||| unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  unfold Spec.fmadd IEEEFloat.Spec.fma
  rw [unpack3_eq]
  generalize unpacked env n = x
  generalize unpacked env m = y
  generalize unpacked env a = z
  refine pair_congr3 ?_ _ _ _
  rw [aarch64Policy_nan3, selectNaN_three, ← Ref.decode_sign x, ← Ref.decode_sign y,
    ← Ref.decode_sign z]
  have e1 : ∀ c : Bits f, (decode c).isZero = c.isZero := fun _ => rfl
  have e2 : ∀ c : Bits f, (decode c).isInf = c.isInf := fun _ => rfl
  simp only [e1, e2]
  have hzi : ((x.isZero && y.isInf) || (x.isInf && y.isZero)) = true →
      x.isNaN = false ∧ y.isNaN = false := by
    intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero h1),
        Bits.isNaN_eq_false_of_isInf h2⟩
    · exact ⟨Bits.isNaN_eq_false_of_isInf h1,
        Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero h2)⟩
  by_cases h1 : z.isSNaN = true
  · have : z.isQNaN = false := by rw [isQNaN_eq, h1]; simp
    simp [h1, this]
  by_cases h2 : x.isSNaN = true
  · simp [h1, h2, Bits.isNaN_of_isSNaN h2]
  by_cases h3 : y.isSNaN = true
  · simp [h1, h2, h3, Bits.isNaN_of_isSNaN h3]
  by_cases h4 : z.isNaN = true
  · have hq : z.isQNaN = true := by rw [isQNaN_eq, h4]; simpa using h1
    simp only [h1, h2, h3, h4, hq, Bool.false_eq_true, ite_false, ite_true]
    by_cases hz : ((x.isZero && y.isInf) || (x.isInf && y.isZero)) = true
    · obtain ⟨hx, hy⟩ := hzi hz
      simp [hz, hx, hy]
    · simp [hz]
  have hq : z.isQNaN = false := by rw [isQNaN_eq]; simp at h4; simp [h4]
  by_cases h5 : x.isNaN = true
  · simp [h1, h2, h3, h4, h5, hq]
  by_cases h6 : y.isNaN = true
  · simp [h1, h2, h3, h4, h5, h6, hq]
  simp [h1, h2, h3, h4, h5, h6, Flags.or_empty]

/-! ## Conversion between formats -/

/-- The class table of `fcvt` from `src` to `dst` with `AHP` clear, on the
operand `x` unpacked with `FZ16` ignored (`FZ` flushes a non-half source,
raising `IDC`): a NaN by `convertNaN` (sign kept, fraction shifted to the
destination width with the quiet bit set, invalid iff signalling; the
default NaN under `DN`); an infinity keeps its sign; a finite value (a zero
included) is rounded to `dst` under the `fcvt` policy, an exact zero
keeping its sign. -/
theorem fcvt_table (h : env.ahp = false) (src dst : Format) (a : Bits src) :
    Spec.fcvt env src dst a =
      let x := unpacked { env with fz16 := false } a
      let r : Bits dst × Flags :=
        if x.isNaN then convertNaN env.dn src dst x
        else if x.isInf then (IEEEFloat.Spec.inf dst x.sign, {})
        else (fcvtPolicy env).finite dst env.mode (decode x).rat x.sign
      (r.1, r.2 ||| unpackFlags env a) := by
  unfold Spec.fcvt IEEEFloat.Spec.convert
  have hh : (fcvtPolicy env).convertHook env.mode src dst a = none := by
    show (bif env.ahp then _ else none) = none; rw [h]; rfl
  rw [hh]
  simp only
  rw [show fcvtPolicy env = aarch64Policy { env with fz16 := false } from rfl, unpack1_eq]
  show _ = (_, _ ||| unpackFlags { env with fz16 := false } a)
  generalize unpacked { env with fz16 := false } a = x
  refine pair_congr1 ?_ _
  unfold Bits.isNaN Bits.isInf
  rw [← Ref.decode_sign x]
  generalize hX : decode x = X
  cases X <;> simp [Value.isNaN, Value.isInf, Value.sign, Flags.or_empty, IEEEFloat.Spec.inf] <;> rfl

/-- `convertNaN`: the default NaN under `DN`; invalid iff the source is
signalling, under `DN` too. -/
theorem convertNaN_dn (src dst : Format) (a : Bits src) :
    convertNaN true src dst a = (defaultNaN dst, { invalid := a.isSNaN }) := rfl

theorem convertNaN_snd (dn : Bool) (src dst : Format) (a : Bits src) :
    (convertNaN dn src dst a).2 = { invalid := a.isSNaN } := rfl

/-! ## Minimum and maximum -/

/-- The class table of `fmin` (`max = false`) and `fmax` (`max = true`), on
the unpacked operands: NaN operands as for `fadd`; otherwise `minMaxCore`
(`minMaxCore_finite`, `fmin_inf` …). -/
theorem minMax_table (max : Bool) (a b : Bits f) :
    Spec.minMax f env max a b =
      let x := unpacked env a
      let y := unpacked env b
      let r : Bits f × Flags :=
        if x.isSNaN then (processNaN env.dn x, { invalid := true })
        else if y.isSNaN then (processNaN env.dn y, { invalid := true })
        else if x.isNaN then (processNaN env.dn x, {})
        else if y.isNaN then (processNaN env.dn y, {})
        else Spec.minMaxCore f env max x y
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  unfold Spec.minMax
  rw [unpack2_eq]
  generalize unpacked env a = x
  generalize unpacked env b = y
  refine pair_congr ?_ _ _
  rw [aarch64Policy_nan2, selectNaN_two]
  by_cases h1 : x.isSNaN = true
  · simp [h1]
  by_cases h2 : y.isSNaN = true
  · simp [h1, h2]
  by_cases h3 : x.isNaN = true
  · simp [h1, h2, h3]
  by_cases h4 : y.isNaN = true
  · simp [h1, h2, h3, h4]
  simp [h1, h2, h3, h4]

/-- `minMaxCore` of two finite values: the rounding (under the A64 policy) of
the smaller (`max = false`) or larger value; an exact zero result, from two
zeros, has the sign `s₁ ∨ s₂` for min and `s₁ ∧ s₂` for max (`−0 < +0`). -/
theorem minMaxCore_finite (max : Bool) {x y : Bits f} (hx : x.isFinite = true)
    (hy : y.isFinite = true) :
    Spec.minMaxCore f env max x y =
      (aarch64Policy env).finite f env.mode
        (bif max then (if (decode y).rat < (decode x).rat then (decode x).rat else (decode y).rat)
         else (if (decode x).rat < (decode y).rat then (decode x).rat else (decode y).rat))
        (bif max then x.sign && y.sign else x.sign || y.sign) := by
  have key : ∀ c : Bits f, c.isFinite = true → ∀ zs : Bool,
      (if (decode c).isInf then ((c, {}) : Bits f × Flags)
       else if (decode c).isZero then (IEEEFloat.Spec.zero f zs, {})
       else (aarch64Policy env).finite f env.mode (decode c).rat (decode c).sign) =
      (aarch64Policy env).finite f env.mode (decode c).rat zs := by
    intro c hc zs
    have hi : (decode c).isInf = false := Bits.isInf_eq_false_of_isFinite hc
    rw [hi]
    by_cases hz : (decode c).isZero = true
    · have h0 := IEEEFloat.Spec.rat_eq_zero_of_isZero (a := c) hz
      simp [hz, h0, Policy.finite, IEEEFloat.Spec.zero]
    · have h0 : (decode c).rat ≠ 0 := fun h => hz (IEEEFloat.Spec.isZero_of_rat_eq_zero hc h)
      simp [hz, h0, Policy.finite]
  unfold Spec.minMaxCore
  cases max
  · simp only [Bool.cond_false, beq_iff_eq]
    by_cases h : IEEEFloat.Spec.cmp f x y = .lt
    · have h' := (IEEEFloat.Spec.cmp_lt_iff_of_finite hx hy).1 h
      simp only [h, ite_true, ite_eq_left h']; exact key x hx _
    · have h' := mt (IEEEFloat.Spec.cmp_lt_iff_of_finite hx hy).2 h
      simp only [h, ite_false, ite_eq_right h']; exact key y hy _
  · simp only [Bool.cond_true, beq_iff_eq]
    by_cases h : IEEEFloat.Spec.cmp f x y = .gt
    · have h' := (IEEEFloat.Spec.cmp_gt_iff_of_finite hx hy).1 h
      simp only [h, ite_true, ite_eq_left h']; exact key x hx _
    · have h' := mt (IEEEFloat.Spec.cmp_gt_iff_of_finite hx hy).2 h
      simp only [h, ite_false, ite_eq_right h']; exact key y hy _

end

/-! ## Rows of the tables -/

/-- Simplification set for the rows: unpacking keeps the classes, and a NaN
or an infinity is not flushed. -/
macro "a64_row" : tactic => `(tactic| (simp [isSNaN_unpacked, isNaN_unpacked, isInf_unpacked,
  isQNaN_unpacked, isFinite_unpacked, sign_unpacked, unpacked_of_isNaN, unpacked_of_isInf,
  unpackFlags_of_isNaN, unpackFlags_of_isInf, Bits.isNaN_of_isSNaN, isNaN_of_isQNaN,
  isSNaN_of_isQNaN, Bits.isSNaN_of_not_isNaN, Bits.isNaN_eq_false_of_isInf,
  Bits.isNaN_eq_false_of_isFinite, Bits.isInf_eq_false_of_isFinite, Flags.or_empty,
  Flags.empty_or', *]))

section
variable [hf : f.IsWF] (env : Env) {a b : Bits f}

/-! ### NaN rows of the two-operand tables -/

omit hf in
theorem fadd_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.fadd f env a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  rw [fadd_table]; a64_row
theorem fadd_snan_right (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.fadd f env a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  rw [fadd_table]; a64_row
theorem fadd_qnan_left (ha : a.isQNaN = true) (hb : b.isSNaN = false) :
    Spec.fadd f env a b = (processNaN env.dn a, unpackFlags env b) := by
  rw [fadd_table]; a64_row
theorem fadd_qnan_right (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.fadd f env a b = (processNaN env.dn b, unpackFlags env a) := by
  rw [fadd_table]; a64_row

omit hf in
theorem fsub_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.fsub f env a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  rw [fsub_table]; a64_row
theorem fsub_snan_right (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.fsub f env a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  rw [fsub_table]; a64_row
theorem fsub_qnan_left (ha : a.isQNaN = true) (hb : b.isSNaN = false) :
    Spec.fsub f env a b = (processNaN env.dn a, unpackFlags env b) := by
  rw [fsub_table]; a64_row
theorem fsub_qnan_right (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.fsub f env a b = (processNaN env.dn b, unpackFlags env a) := by
  rw [fsub_table]; a64_row

omit hf in
theorem fmul_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.fmul f env a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  rw [fmul_table]; a64_row
theorem fmul_snan_right (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.fmul f env a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  rw [fmul_table]; a64_row
theorem fmul_qnan_left (ha : a.isQNaN = true) (hb : b.isSNaN = false) :
    Spec.fmul f env a b = (processNaN env.dn a, unpackFlags env b) := by
  rw [fmul_table]; a64_row
theorem fmul_qnan_right (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.fmul f env a b = (processNaN env.dn b, unpackFlags env a) := by
  rw [fmul_table]; a64_row

omit hf in
theorem fdiv_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.fdiv f env a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  rw [fdiv_table]; a64_row
theorem fdiv_snan_right (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.fdiv f env a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  rw [fdiv_table]; a64_row
theorem fdiv_qnan_left (ha : a.isQNaN = true) (hb : b.isSNaN = false) :
    Spec.fdiv f env a b = (processNaN env.dn a, unpackFlags env b) := by
  rw [fdiv_table]; a64_row
theorem fdiv_qnan_right (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.fdiv f env a b = (processNaN env.dn b, unpackFlags env a) := by
  rw [fdiv_table]; a64_row

omit hf in
theorem minMax_snan_left (max : Bool) (b : Bits f) (ha : a.isSNaN = true) :
    Spec.minMax f env max a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  rw [minMax_table]; a64_row
theorem minMax_snan_right (max : Bool) (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.minMax f env max a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  rw [minMax_table]; a64_row
theorem minMax_qnan_left (max : Bool) (ha : a.isQNaN = true) (hb : b.isSNaN = false) :
    Spec.minMax f env max a b = (processNaN env.dn a, unpackFlags env b) := by
  rw [minMax_table]; a64_row
theorem minMax_qnan_right (max : Bool) (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.minMax f env max a b = (processNaN env.dn b, unpackFlags env a) := by
  rw [minMax_table]; a64_row

/-! ### `fadd` -/

omit hf in
theorem fadd_inf_inf (ha : a.isInf = true) (hb : b.isInf = true) :
    Spec.fadd f env a b =
      if a.sign = b.sign then (IEEEFloat.Spec.inf f a.sign, {}) else (defaultNaN f, { invalid := true }) := by
  rw [fadd_table]; a64_row

theorem fadd_inf_left (ha : a.isInf = true) (hb : b.isFinite = true) :
    Spec.fadd f env a b = (IEEEFloat.Spec.inf f a.sign, unpackFlags env b) := by
  rw [fadd_table]; a64_row

theorem fadd_inf_right (ha : a.isFinite = true) (hb : b.isInf = true) :
    Spec.fadd f env a b = (IEEEFloat.Spec.inf f b.sign, unpackFlags env a) := by
  rw [fadd_table]; a64_row

/-- **Finite arithmetic for `fadd`**: the rounding under the A64 policy of
the exact sum of the unpacked operands, with the IEEE zero sign. -/
theorem fadd_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.fadd f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode ((decode x).rat + (decode y).rat)
        (IEEEFloat.Spec.sumZeroSign f env.mode (decode x) (decode y))
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [fadd_table]; a64_row

/-! ### `fsub` -/

omit hf in
theorem fsub_inf_inf (ha : a.isInf = true) (hb : b.isInf = true) :
    Spec.fsub f env a b =
      if a.sign ≠ b.sign then (IEEEFloat.Spec.inf f a.sign, {}) else (defaultNaN f, { invalid := true }) := by
  rw [fsub_table]; a64_row

theorem fsub_inf_left (ha : a.isInf = true) (hb : b.isFinite = true) :
    Spec.fsub f env a b = (IEEEFloat.Spec.inf f a.sign, unpackFlags env b) := by
  rw [fsub_table]; a64_row

theorem fsub_inf_right (ha : a.isFinite = true) (hb : b.isInf = true) :
    Spec.fsub f env a b = (IEEEFloat.Spec.inf f (!b.sign), unpackFlags env a) := by
  rw [fsub_table]; a64_row

/-- **Finite arithmetic for `fsub`**: the rounding of the exact difference;
the zero sign is that of `a + (-b)`. -/
theorem fsub_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.fsub f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode ((decode x).rat - (decode y).rat)
        (IEEEFloat.Spec.sumZeroSign f env.mode (decode x) (decode (IEEEFloat.Spec.neg f y)))
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [fsub_table]; a64_row

/-! ### `fmul` -/

/-- `∞ × 0` (the zero possibly a flushed subnormal) is invalid. -/
theorem fmul_inf_zero (ha : a.isInf = true) (hb : (unpacked env b).isZero = true) :
    Spec.fmul f env a b = (defaultNaN f, { invalid := true } ||| unpackFlags env b) := by
  have hbn : b.isNaN = false := by
    rw [← isNaN_unpacked env b]; exact Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero hb)
  rw [fmul_table]; a64_row

theorem fmul_zero_inf (ha : (unpacked env a).isZero = true) (hb : b.isInf = true) :
    Spec.fmul f env a b = (defaultNaN f, { invalid := true } ||| unpackFlags env a) := by
  have han : a.isNaN = false := by
    rw [← isNaN_unpacked env a]; exact Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)
  have hai : (unpacked env a).isInf = false :=
    Bits.isInf_eq_false_of_isFinite (Bits.isFinite_of_isZero ha)
  rw [isInf_unpacked] at hai
  rw [fmul_table]; a64_row

theorem fmul_inf_left (ha : a.isInf = true) (hb : b.isNaN = false)
    (hb0 : (unpacked env b).isZero = false) :
    Spec.fmul f env a b = (IEEEFloat.Spec.inf f (a.sign != b.sign), unpackFlags env b) := by
  rw [fmul_table]; a64_row

theorem fmul_inf_right (ha : a.isNaN = false) (ha0 : (unpacked env a).isZero = false)
    (hb : b.isInf = true) :
    Spec.fmul f env a b = (IEEEFloat.Spec.inf f (a.sign != b.sign), unpackFlags env a) := by
  by_cases hai : a.isInf = true
  · have : a.isZero = false := by rw [← unpacked_of_isInf env hai]; exact ha0
    have := IEEEFloat.Spec.isZero_of_isInf hb
    rw [fmul_table]; a64_row
  · simp only [Bool.not_eq_true] at hai
    rw [fmul_table]; a64_row

/-- **Finite arithmetic for `fmul`**: the rounding of the exact product of
the unpacked operands; an exact zero has the xor of the signs. -/
theorem fmul_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.fmul f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode ((decode x).rat * (decode y).rat)
        (a.sign != b.sign)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [fmul_table]; a64_row

/-! ### `fdiv` -/

omit hf in
theorem fdiv_inf_inf (ha : a.isInf = true) (hb : b.isInf = true) :
    Spec.fdiv f env a b = (defaultNaN f, { invalid := true }) := by
  rw [fdiv_table]; a64_row

theorem fdiv_inf_left (ha : a.isInf = true) (hb : b.isFinite = true) :
    Spec.fdiv f env a b = (IEEEFloat.Spec.inf f (a.sign != b.sign), unpackFlags env b) := by
  rw [fdiv_table]; a64_row

theorem fdiv_inf_right (ha : a.isFinite = true) (hb : b.isInf = true) :
    Spec.fdiv f env a b = (IEEEFloat.Spec.zero f (a.sign != b.sign), unpackFlags env a) := by
  rw [fdiv_table]; a64_row

/-- `0 / 0` (zeros after unpacking) is invalid. -/
theorem fdiv_zero_zero (ha : (unpacked env a).isZero = true) (hb : (unpacked env b).isZero = true) :
    Spec.fdiv f env a b = (defaultNaN f, { invalid := true } ||| unpackFlags env a ||| unpackFlags env b) := by
  have hfa := Bits.isFinite_of_isZero ha
  have hfb := Bits.isFinite_of_isZero hb
  rw [isFinite_unpacked] at hfa hfb
  rw [fdiv_table]; a64_row

/-- `x / 0` for a finite `x` that is not a zero after unpacking: the
infinity of the xor sign, with divide-by-zero. -/
theorem fdiv_by_zero (ha : a.isFinite = true) (ha0 : (unpacked env a).isZero = false)
    (hb : (unpacked env b).isZero = true) :
    Spec.fdiv f env a b =
      (IEEEFloat.Spec.inf f (a.sign != b.sign),
        { divByZero := true } ||| unpackFlags env a ||| unpackFlags env b) := by
  have hfb := Bits.isFinite_of_isZero hb
  rw [isFinite_unpacked] at hfb
  rw [fdiv_table]; a64_row

/-- **Finite arithmetic for `fdiv`**: the rounding of the exact quotient of
the unpacked operands, for a divisor that is not a zero after unpacking. -/
theorem fdiv_finite (ha : a.isFinite = true) (hb : b.isFinite = true)
    (hb0 : (unpacked env b).isZero = false) :
    Spec.fdiv f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode ((decode x).rat / (decode y).rat)
        (a.sign != b.sign)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [fdiv_table]; a64_row

/-! ### `fsqrt` -/

omit hf in
theorem fsqrt_snan (ha : a.isSNaN = true) :
    Spec.fsqrt f env a = (processNaN env.dn a, { invalid := true }) := by
  rw [fsqrt_table]; a64_row

omit hf in
theorem fsqrt_qnan (ha : a.isQNaN = true) : Spec.fsqrt f env a = (processNaN env.dn a, {}) := by
  rw [fsqrt_table]; a64_row

omit hf in
theorem fsqrt_inf (ha : a.isInf = true) :
    Spec.fsqrt f env a =
      if a.sign then (defaultNaN f, { invalid := true }) else (IEEEFloat.Spec.inf f false, {}) := by
  rw [fsqrt_table]; a64_row

/-- `√±0 = ±0`; a flushed subnormal gives the zero of its sign. -/
theorem fsqrt_zero (ha : (unpacked env a).isZero = true) :
    Spec.fsqrt f env a = (unpacked env a, unpackFlags env a) := by
  have hfa := Bits.isFinite_of_isZero ha
  rw [isFinite_unpacked] at hfa
  rw [fsqrt_table]; a64_row

theorem fsqrt_neg (ha : a.isFinite = true) (ha0 : (unpacked env a).isZero = false)
    (hs : a.sign = true) :
    Spec.fsqrt f env a = (defaultNaN f, { invalid := true } ||| unpackFlags env a) := by
  rw [fsqrt_table]; a64_row

/-- **Finite arithmetic for `fsqrt`**: a positive operand (nonzero after
unpacking) gives the correctly rounded square root under the A64 policy. -/
theorem fsqrt_pos (ha : a.isFinite = true) (ha0 : (unpacked env a).isZero = false)
    (hs : a.sign = false) :
    Spec.fsqrt f env a =
      let r := IEEEFloat.Spec.sqrtPosP (aarch64Policy env) f env.mode (decode (unpacked env a)).rat
      (r.1, r.2 ||| unpackFlags env a) := by
  rw [fsqrt_table]; a64_row

/-! ### `fmadd` -/

section
variable {n m : Bits f}

/-- The factors of a `0 × ∞` product are not NaNs. -/
theorem zeroInf_isNaN
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = true) :
    n.isNaN = false ∧ m.isNaN = false := by
  have k : ∀ c : Bits f, (unpacked env c).isZero = true → c.isNaN = false := fun c h => by
    rw [← isNaN_unpacked env c]; exact Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero h)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨k n h1, Bits.isNaN_eq_false_of_isInf h2⟩
  · exact ⟨Bits.isNaN_eq_false_of_isInf h1, k m h2⟩

omit hf in
theorem fmadd_snan_a (n m : Bits f) (ha : a.isSNaN = true) :
    Spec.fmadd f env n m a =
      (processNaN env.dn a, { invalid := true } ||| unpackFlags env n ||| unpackFlags env m) := by
  rw [fmadd_table]; a64_row

theorem fmadd_snan_n (m : Bits f) (ha : a.isSNaN = false) (hn : n.isSNaN = true) :
    Spec.fmadd f env n m a =
      (processNaN env.dn n, { invalid := true } ||| unpackFlags env m ||| unpackFlags env a) := by
  rw [fmadd_table]; a64_row

theorem fmadd_snan_m (ha : a.isSNaN = false) (hn : n.isSNaN = false) (hm : m.isSNaN = true) :
    Spec.fmadd f env n m a =
      (processNaN env.dn m, { invalid := true } ||| unpackFlags env n ||| unpackFlags env a) := by
  rw [fmadd_table]; a64_row

/-- `0 × ∞ + qNaN` (the zero possibly a flushed subnormal) is the default NaN
with invalid. -/
theorem fmadd_zeroInf_qnan (ha : a.isQNaN = true)
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = true) :
    Spec.fmadd f env n m a =
      (defaultNaN f, { invalid := true } ||| unpackFlags env n ||| unpackFlags env m) := by
  obtain ⟨hn', hm'⟩ := zeroInf_isNaN env hz
  have hn := Bits.isSNaN_of_not_isNaN hn'
  have hm := Bits.isSNaN_of_not_isNaN hm'
  rw [fmadd_table]; a64_row

/-- A quiet NaN `Va` without signalling NaNs and not `0 × ∞`: `Va` processed. -/
theorem fmadd_qnan_a (ha : a.isQNaN = true) (hn : n.isSNaN = false) (hm : m.isSNaN = false)
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = false) :
    Spec.fmadd f env n m a = (processNaN env.dn a, unpackFlags env n ||| unpackFlags env m) := by
  rw [fmadd_table]; a64_row

theorem fmadd_qnan_n (ha : a.isNaN = false) (hn : n.isQNaN = true) (hm : m.isSNaN = false) :
    Spec.fmadd f env n m a = (processNaN env.dn n, unpackFlags env m ||| unpackFlags env a) := by
  rw [fmadd_table]; a64_row

theorem fmadd_qnan_m (ha : a.isNaN = false) (hn : n.isNaN = false) (hm : m.isQNaN = true) :
    Spec.fmadd f env n m a = (processNaN env.dn m, unpackFlags env n ||| unpackFlags env a) := by
  rw [fmadd_table]; a64_row

/-- `0 × ∞ + c` for a non-NaN `c`: the default NaN with invalid. -/
theorem fmadd_zeroInf (ha : a.isNaN = false)
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = true) :
    Spec.fmadd f env n m a =
      (defaultNaN f, { invalid := true } ||| unpackFlags env n ||| unpackFlags env m |||
        unpackFlags env a) := by
  obtain ⟨hn, hm⟩ := zeroInf_isNaN env hz
  rw [fmadd_table]; a64_row

/-- An infinite product (not `0 × ∞`) plus an infinity of the other sign is
invalid. -/
theorem fmadd_inf_inf_opp (hn : n.isNaN = false) (hm : m.isNaN = false)
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = false)
    (hp : (n.isInf || m.isInf) = true) (ha : a.isInf = true) (hs : a.sign = !(n.sign != m.sign)) :
    Spec.fmadd f env n m a =
      (defaultNaN f, { invalid := true } ||| unpackFlags env n ||| unpackFlags env m) := by
  rw [fmadd_table]; a64_row

/-- An infinite product (not `0 × ∞`) plus a finite value or an infinity of
the same sign: the infinity of the product's sign. -/
theorem fmadd_inf_product (ha : a.isNaN = false) (hn : n.isNaN = false) (hm : m.isNaN = false)
    (hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = false)
    (hp : (n.isInf || m.isInf) = true) (hs : (a.isInf && a.sign != (n.sign != m.sign)) = false) :
    Spec.fmadd f env n m a =
      (IEEEFloat.Spec.inf f (n.sign != m.sign),
        unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  rw [fmadd_table]; a64_row

/-- A finite product plus an infinity: that infinity. -/
theorem fmadd_inf_addend (hn : n.isFinite = true) (hm : m.isFinite = true) (ha : a.isInf = true) :
    Spec.fmadd f env n m a =
      (IEEEFloat.Spec.inf f a.sign, unpackFlags env n ||| unpackFlags env m) := by
  have hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = false := by
    simp [Bits.isInf_eq_false_of_isFinite hn, Bits.isInf_eq_false_of_isFinite hm]
  rw [fmadd_table]; a64_row

/-- **Finite arithmetic for `fmadd`**: three finite operands give the single
rounding of the exact `Va + Vn · Vm` of the unpacked operands.  An exact
zero has the sign of the product when the product is zero, `Va` is a zero
and the two signs agree; otherwise it is `-0` exactly in round down. -/
theorem fmadd_finite (hn : n.isFinite = true) (hm : m.isFinite = true) (ha : a.isFinite = true) :
    Spec.fmadd f env n m a =
      let x := unpacked env n
      let y := unpacked env m
      let z := unpacked env a
      let p := (decode x).rat * (decode y).rat
      let r := (aarch64Policy env).finite f env.mode (p + (decode z).rat)
        (if p = 0 && z.isZero && (n.sign != m.sign) == a.sign then n.sign != m.sign
         else env.mode == .down)
      (r.1, r.2 ||| unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  have hz : (((unpacked env n).isZero && m.isInf) || (n.isInf && (unpacked env m).isZero)) = false := by
    simp [Bits.isInf_eq_false_of_isFinite hn, Bits.isInf_eq_false_of_isFinite hm]
  rw [fmadd_table]; a64_row

end

/-! ### `fcvt` -/

section
variable {src dst : Format} [hs : src.IsWF] {c : Bits src} (h : env.ahp = false)
include h

omit hs in
theorem fcvt_nan (hc : c.isNaN = true) : Spec.fcvt env src dst c = convertNaN env.dn src dst c := by
  rw [fcvt_table env h]; a64_row

omit hs in
theorem fcvt_inf (hc : c.isInf = true) :
    Spec.fcvt env src dst c = (IEEEFloat.Spec.inf dst c.sign, {}) := by
  rw [fcvt_table env h]; a64_row

/-- **Finite arithmetic for `fcvt`**: the rounding to `dst` of the source
value (unpacked with `FZ16` ignored), an exact zero keeping its sign. -/
theorem fcvt_finite (hc : c.isFinite = true) :
    Spec.fcvt env src dst c =
      let x := unpacked { env with fz16 := false } c
      let r := (fcvtPolicy env).finite dst env.mode (decode x).rat c.sign
      (r.1, r.2 ||| unpackFlags env c) := by
  rw [fcvt_table env h]; a64_row

end

end

/-! ### `minMaxCore` with infinities -/

theorem decode_eq_inf {x : Bits f} (h : x.isInf = true) : decode x = .inf x.sign := by
  unfold Bits.isInf at h; rw [← Ref.decode_sign x]
  cases hx : decode x <;> simp_all [Value.isInf, Value.sign]

section
variable (env : Env) (max : Bool) {x y : Bits f}

private theorem minMaxCore_pick (hc : (bif max then IEEEFloat.Spec.cmp f x y == .gt
      else IEEEFloat.Spec.cmp f x y == .lt) = false) :
    Spec.minMaxCore f env max x y =
      if (decode y).isInf then (y, {})
      else if (decode y).isZero then
        (IEEEFloat.Spec.zero f (bif max then x.sign && y.sign else x.sign || y.sign), {})
      else (aarch64Policy env).finite f env.mode (decode y).rat (decode y).sign := by
  unfold Spec.minMaxCore; simp only [hc]; rfl

/-- The absorbing infinity (`−∞` for min, `+∞` for max) on the left is the
result. -/
theorem minMaxCore_inf_absorb_left (hx : x.isInf = true) (hs : x.sign = !max) (hy : y.isNaN = false) :
    Spec.minMaxCore f env max x y = (x, {}) := by
  have hc := IEEEFloat.Spec.cmp_inf_left (decode_eq_inf hx) hy
  by_cases hyx : decode y = .inf x.sign
  · have hxy : y = x := decode_injective (hyx.trans (decode_eq_inf hx).symm)
    subst hxy
    rw [minMaxCore_pick env max (by rw [hc, ite_eq_left hyx]; cases max <;> rfl), hyx]; rfl
  · unfold Spec.minMaxCore
    rw [hc, ite_eq_right hyx]
    simp only [hs]
    cases max <;> simp [decode_eq_inf hx, Value.isInf]

/-- The absorbing infinity on the right is the result. -/
theorem minMaxCore_inf_absorb_right (hx : x.isNaN = false) (hy : y.isInf = true) (hs : y.sign = !max) :
    Spec.minMaxCore f env max x y = (y, {}) := by
  have hc := IEEEFloat.Spec.cmp_inf_right hx (decode_eq_inf hy)
  rw [minMaxCore_pick env max (by
    rw [hc]; split
    · cases max <;> rfl
    · cases max <;> simp_all), decode_eq_inf hy]; rfl

/-- The neutral infinity (`+∞` for min, `−∞` for max) on the left gives the
other operand, as `fmin y y`. -/
theorem minMaxCore_inf_neutral_left (hx : x.isInf = true) (hs : x.sign = max) (hy : y.isNaN = false) :
    Spec.minMaxCore f env max x y = Spec.minMaxCore f env max y y := by
  have hc := IEEEFloat.Spec.cmp_inf_left (decode_eq_inf hx) hy
  rw [minMaxCore_pick env max (by
    rw [hc]; split
    · cases max <;> rfl
    · cases max <;> simp_all),
    minMaxCore_pick env max (by rw [IEEEFloat.Spec.cmp_self y hy]; cases max <;> rfl), hs]
  cases max <;> simp

/-- The neutral infinity on the right gives the other operand. -/
theorem minMaxCore_inf_neutral_right (hx : x.isNaN = false) (hy : y.isInf = true) (hs : y.sign = max) :
    Spec.minMaxCore f env max x y = Spec.minMaxCore f env max x x := by
  have hc := IEEEFloat.Spec.cmp_inf_right hx (decode_eq_inf hy)
  by_cases hxy : decode x = .inf y.sign
  · have : x = y := decode_injective (hxy.trans (decode_eq_inf hy).symm)
    subst this; rfl
  · unfold Spec.minMaxCore
    rw [hc, ite_eq_right hxy, IEEEFloat.Spec.cmp_self x hx]
    cases max <;> simp_all

/-- `fmin y y` / `fmax y y` of a non-NaN `y`: `y` through rounding (an
infinity as is, a zero keeping its sign). -/
theorem minMaxCore_self (hy : y.isNaN = false) :
    Spec.minMaxCore f env max y y =
      if y.isInf then (y, {}) else (aarch64Policy env).finite f env.mode (decode y).rat y.sign := by
  rw [minMaxCore_pick env max (by rw [IEEEFloat.Spec.cmp_self y hy]; cases max <;> rfl),
    Ref.decode_sign]
  show (if y.isInf then _ else _) = _
  by_cases hi : y.isInf = true
  · simp [hi]
  · simp only [hi, Bool.false_eq_true, ite_false]
    by_cases hz : (decode y).isZero = true
    · have h0 := IEEEFloat.Spec.rat_eq_zero_of_isZero (a := y) hz
      simp only [hz, ite_true, h0, Policy.finite]
      cases max <;> simp [IEEEFloat.Spec.zero]
    · simp [hz]

end

/-! ### Rows of `fmin`, `fmax` (`minMax false`, `minMax true`) -/

section
variable [hf : f.IsWF] (env : Env) (max : Bool) {a b : Bits f}

theorem minMax_of_not_isNaN (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.minMax f env max a b =
      let r := Spec.minMaxCore f env max (unpacked env a) (unpacked env b)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [minMax_table]; a64_row

/-- **Finite arithmetic for `fmin`/`fmax`**: the rounding of the smaller
(larger) unpacked value; an exact zero result has the sign `s₁ ∨ s₂` for min
and `s₁ ∧ s₂` for max (`−0 < +0`). -/
theorem minMax_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.minMax f env max a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode
        (bif max then (if (decode y).rat < (decode x).rat then (decode x).rat else (decode y).rat)
         else (if (decode x).rat < (decode y).rat then (decode x).rat else (decode y).rat))
        (bif max then a.sign && b.sign else a.sign || b.sign)
      (r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [minMax_of_not_isNaN env max (Bits.isNaN_eq_false_of_isFinite ha)
    (Bits.isNaN_eq_false_of_isFinite hb),
    minMaxCore_finite env max (by rw [isFinite_unpacked]; exact ha) (by rw [isFinite_unpacked]; exact hb),
    sign_unpacked, sign_unpacked]

/-- `fmin(−∞, b)` is `−∞`, `fmax(+∞, b)` is `+∞` (`b` not a NaN). -/
theorem minMax_inf_absorb_left (ha : a.isInf = true) (hs : a.sign = !max) (hb : b.isNaN = false) :
    Spec.minMax f env max a b = (a, unpackFlags env b) := by
  rw [minMax_of_not_isNaN env max (Bits.isNaN_eq_false_of_isInf ha) hb, unpacked_of_isInf env ha,
    minMaxCore_inf_absorb_left env max ha hs (by rw [isNaN_unpacked]; exact hb),
    unpackFlags_of_isInf env ha]
  simp [Flags.empty_or']

theorem minMax_inf_absorb_right (ha : a.isNaN = false) (hb : b.isInf = true) (hs : b.sign = !max) :
    Spec.minMax f env max a b = (b, unpackFlags env a) := by
  rw [minMax_of_not_isNaN env max ha (Bits.isNaN_eq_false_of_isInf hb), unpacked_of_isInf env hb,
    minMaxCore_inf_absorb_right env max (by rw [isNaN_unpacked]; exact ha) hb hs,
    unpackFlags_of_isInf env hb]
  simp [Flags.empty_or', Flags.or_empty]

/-- `fmin(+∞, b)` is `fmin(b, b)` and `fmax(−∞, b)` is `fmax(b, b)`. -/
theorem minMax_inf_neutral_left (ha : a.isInf = true) (hs : a.sign = max) (hb : b.isNaN = false) :
    Spec.minMax f env max a b = Spec.minMax f env max b b := by
  rw [minMax_of_not_isNaN env max (Bits.isNaN_eq_false_of_isInf ha) hb, minMax_of_not_isNaN env max hb hb,
    unpacked_of_isInf env ha,
    minMaxCore_inf_neutral_left env max ha hs (by rw [isNaN_unpacked]; exact hb),
    unpackFlags_of_isInf env ha]
  simp [Flags.or_empty, Flags.or_assoc, Flags.or_self]

theorem minMax_inf_neutral_right (ha : a.isNaN = false) (hb : b.isInf = true) (hs : b.sign = max) :
    Spec.minMax f env max a b = Spec.minMax f env max a a := by
  rw [minMax_of_not_isNaN env max ha (Bits.isNaN_eq_false_of_isInf hb), minMax_of_not_isNaN env max ha ha,
    unpacked_of_isInf env hb,
    minMaxCore_inf_neutral_right env max (by rw [isNaN_unpacked]; exact ha) hb hs,
    unpackFlags_of_isInf env hb]
  simp [Flags.or_empty, Flags.or_assoc, Flags.or_self]

/-- `fmin(b, b)`, `fmax(b, b)`: `b` unpacked and through rounding (an
infinity as is, a zero keeping its sign). -/
theorem minMax_self (hb : b.isNaN = false) :
    Spec.minMax f env max b b =
      let y := unpacked env b
      let r : Bits f × Flags :=
        if b.isInf then (y, {}) else (aarch64Policy env).finite f env.mode (decode y).rat b.sign
      (r.1, r.2 ||| unpackFlags env b) := by
  rw [minMax_of_not_isNaN env max hb hb,
    minMaxCore_self env max (by rw [isNaN_unpacked]; exact hb), isInf_unpacked, sign_unpacked]
  simp [Flags.or_assoc, Flags.or_self]

/-! ### `fminnm`, `fmaxnm` (`minMaxNum false`, `minMaxNum true`) -/

omit hf in
/-- The table of `FPMinNum`/`FPMaxNum`: a lone quiet NaN is replaced by the
neutral infinity (`+∞` for min, `−∞` for max) before `FPMin`/`FPMax`. -/
theorem minMaxNum_table (a b : Bits f) :
    Spec.minMaxNum f env max a b =
      if a.isQNaN && !b.isQNaN then Spec.minMax f env max (IEEEFloat.Spec.inf f max) b
      else if !a.isQNaN && b.isQNaN then Spec.minMax f env max a (IEEEFloat.Spec.inf f max)
      else Spec.minMax f env max a b := by
  unfold Spec.minMaxNum
  cases a.isQNaN <;> cases b.isQNaN <;> rfl

omit hf in
theorem minMaxNum_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.minMaxNum f env max a b = (processNaN env.dn a, { invalid := true } ||| unpackFlags env b) := by
  have haq : a.isQNaN = false := by rw [isQNaN_eq, ha]; simp
  rw [minMaxNum_table]
  by_cases hbq : b.isQNaN = true
  · simp only [haq, hbq, Bool.false_and, Bool.not_false, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false]
    rw [minMax_snan_left env max _ ha, unpackFlags_of_isNaN env (isNaN_of_isQNaN hbq),
      unpackFlags_of_isInf env (IEEEFloat.Spec.inf_isInf _)]
  · simp only [Bool.not_eq_true] at hbq
    simp only [haq, hbq, Bool.false_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ite_false]
    exact minMax_snan_left env max _ ha

theorem minMaxNum_snan_right (ha : a.isSNaN = false) (hb : b.isSNaN = true) :
    Spec.minMaxNum f env max a b = (processNaN env.dn b, { invalid := true } ||| unpackFlags env a) := by
  have hbq : b.isQNaN = false := by rw [isQNaN_eq, hb]; simp
  rw [minMaxNum_table]
  by_cases haq : a.isQNaN = true
  · simp only [haq, hbq, Bool.not_false, Bool.and_self, ite_true]
    rw [minMax_snan_right env max (Bits.isSNaN_of_not_isNaN
        (Bits.isNaN_eq_false_of_isInf (IEEEFloat.Spec.inf_isInf _))) hb,
      unpackFlags_of_isNaN env (isNaN_of_isQNaN haq), unpackFlags_of_isInf env (IEEEFloat.Spec.inf_isInf _)]
  · simp only [Bool.not_eq_true] at haq
    simp only [haq, hbq, Bool.false_and, Bool.not_false, Bool.and_false, Bool.false_eq_true, ite_false]
    exact minMax_snan_right env max ha hb

/-- Two quiet NaNs: the first, processed. -/
theorem minMaxNum_qnan_qnan (ha : a.isQNaN = true) (hb : b.isQNaN = true) :
    Spec.minMaxNum f env max a b = (processNaN env.dn a, {}) := by
  rw [minMaxNum_table]
  simp only [ha, hb, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [minMax_qnan_left env max ha (isSNaN_of_isQNaN hb), unpackFlags_of_isNaN env (isNaN_of_isQNaN hb)]

/-- **A lone quiet NaN is ignored**: `fminnm(qNaN, b) = fmin(b, b)`, that is
`b` (unpacked, through rounding), for a non-NaN `b`. -/
theorem minMaxNum_qnan_left (ha : a.isQNaN = true) (hb : b.isNaN = false) :
    Spec.minMaxNum f env max a b = Spec.minMax f env max b b := by
  have hbq : b.isQNaN = false := by rw [isQNaN_eq, hb]; rfl
  rw [minMaxNum_table]
  simp only [ha, hbq, Bool.not_false, Bool.and_self, ite_true]
  exact minMax_inf_neutral_left env max (IEEEFloat.Spec.inf_isInf _) (IEEEFloat.Spec.inf_sign _) hb

theorem minMaxNum_qnan_right (ha : a.isNaN = false) (hb : b.isQNaN = true) :
    Spec.minMaxNum f env max a b = Spec.minMax f env max a a := by
  have haq : a.isQNaN = false := by rw [isQNaN_eq, ha]; rfl
  rw [minMaxNum_table]
  simp only [haq, hb, Bool.false_and, Bool.not_false, Bool.and_self, Bool.false_eq_true, ite_false,
    ite_true]
  exact minMax_inf_neutral_right env max ha (IEEEFloat.Spec.inf_isInf _) (IEEEFloat.Spec.inf_sign _)

omit hf in
/-- Without NaN operands `fminnm`/`fmaxnm` are `fmin`/`fmax`. -/
theorem minMaxNum_of_not_isNaN (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.minMaxNum f env max a b = Spec.minMax f env max a b := by
  have haq : a.isQNaN = false := by rw [isQNaN_eq, ha]; rfl
  have hbq : b.isQNaN = false := by rw [isQNaN_eq, hb]; rfl
  rw [minMaxNum_table]; simp [haq, hbq]

end

/-- `fmin`, `fmax`, `fminnm`, `fmaxnm` are `minMax`/`minMaxNum` at `false`/`true`, so the rows
above apply to them. -/
theorem fmin_fmax_eq (env : Env) :
    Spec.fmin f env = Spec.minMax f env false ∧ Spec.fmax f env = Spec.minMax f env true ∧
    Spec.fminnm f env = Spec.minMaxNum f env false ∧ Spec.fmaxnm f env = Spec.minMaxNum f env true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The derived instructions -/

section
variable (env : Env)

/-- `fnmul` is the rounded product, then negated: its class table is that of
`fmul` with the result's sign bit flipped (also for a NaN result, under
`DN` too). -/
theorem fnmul_eq (a b : Bits f) :
    Spec.fnmul f env a b = (Spec.fneg f (Spec.fmul f env a b).1, (Spec.fmul f env a b).2) := rfl

/-- `fmsub n m a` (`Va − Vn · Vm`) is `fmadd` with `Vn` negated first, so its
class table is `fmadd_table` at `fneg n` (a NaN `Vn` is chosen with its sign
flipped). -/
theorem fmsub_eq (n m a : Bits f) : Spec.fmsub f env n m a = Spec.fmadd f env (Spec.fneg f n) m a := rfl
/-- `fnmadd n m a` (`−Va − Vn · Vm`): `Va` and `Vn` negated first. -/
theorem fnmadd_eq (n m a : Bits f) :
    Spec.fnmadd f env n m a = Spec.fmadd f env (Spec.fneg f n) m (Spec.fneg f a) := rfl
/-- `fnmsub n m a` (`−Va + Vn · Vm`): `Va` negated first. -/
theorem fnmsub_eq (n m a : Bits f) : Spec.fnmsub f env n m a = Spec.fmadd f env n m (Spec.fneg f a) := rfl

variable [hf : f.IsWF] {n m a b : Bits f}

omit hf in
/-- `fnmul` of a signalling NaN `a`: the processed NaN with its sign flipped. -/
theorem fnmul_snan_left (b : Bits f) (ha : a.isSNaN = true) :
    Spec.fnmul f env a b =
      (Spec.fneg f (processNaN env.dn a), { invalid := true } ||| unpackFlags env b) := by
  rw [fnmul_eq, fmul_snan_left env b ha]

/-- **Finite arithmetic for `fnmul`**: the negation of the rounded product. -/
theorem fnmul_finite (ha : a.isFinite = true) (hb : b.isFinite = true) :
    Spec.fnmul f env a b =
      let x := unpacked env a
      let y := unpacked env b
      let r := (aarch64Policy env).finite f env.mode ((decode x).rat * (decode y).rat)
        (a.sign != b.sign)
      (Spec.fneg f r.1, r.2 ||| unpackFlags env a ||| unpackFlags env b) := by
  rw [fnmul_eq, fmul_finite env ha hb]

/-- **Finite arithmetic for `fmsub`**: the single rounding of
`Va + (−Vn) · Vm`, with the zero sign of that sum. -/
theorem fmsub_finite (hn : n.isFinite = true) (hm : m.isFinite = true) (ha : a.isFinite = true) :
    Spec.fmsub f env n m a =
      let x := unpacked env n
      let y := unpacked env m
      let z := unpacked env a
      let p := (-(decode x).rat) * (decode y).rat
      let r := (aarch64Policy env).finite f env.mode (p + (decode z).rat)
        (if p = 0 && z.isZero && ((!n.sign) != m.sign) == a.sign then (!n.sign) != m.sign
         else env.mode == .down)
      (r.1, r.2 ||| unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  rw [fmsub_eq]; unfold Spec.fneg
  rw [fmadd_finite env (by rw [isFinite_neg]; exact hn) hm ha]
  simp only [unpacked_neg, IEEEFloat.Spec.rat_neg, unpackFlags_neg, IEEEFloat.Spec.sign_neg]

/-- **Finite arithmetic for `fnmadd`**: the single rounding of
`(−Va) + (−Vn) · Vm`. -/
theorem fnmadd_finite (hn : n.isFinite = true) (hm : m.isFinite = true) (ha : a.isFinite = true) :
    Spec.fnmadd f env n m a =
      let x := unpacked env n
      let y := unpacked env m
      let z := unpacked env a
      let p := (-(decode x).rat) * (decode y).rat
      let r := (aarch64Policy env).finite f env.mode (p + -(decode z).rat)
        (if p = 0 && z.isZero && ((!n.sign) != m.sign) == !a.sign then (!n.sign) != m.sign
         else env.mode == .down)
      (r.1, r.2 ||| unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  rw [fnmadd_eq]; unfold Spec.fneg
  rw [fmadd_finite env (by rw [isFinite_neg]; exact hn) hm (by rw [isFinite_neg]; exact ha)]
  simp only [unpacked_neg, IEEEFloat.Spec.rat_neg, unpackFlags_neg, IEEEFloat.Spec.sign_neg,
    IEEEFloat.Spec.isZero_neg]

/-- **Finite arithmetic for `fnmsub`**: the single rounding of
`(−Va) + Vn · Vm`. -/
theorem fnmsub_finite (hn : n.isFinite = true) (hm : m.isFinite = true) (ha : a.isFinite = true) :
    Spec.fnmsub f env n m a =
      let x := unpacked env n
      let y := unpacked env m
      let z := unpacked env a
      let p := (decode x).rat * (decode y).rat
      let r := (aarch64Policy env).finite f env.mode (p + -(decode z).rat)
        (if p = 0 && z.isZero && (n.sign != m.sign) == !a.sign then n.sign != m.sign
         else env.mode == .down)
      (r.1, r.2 ||| unpackFlags env n ||| unpackFlags env m ||| unpackFlags env a) := by
  rw [fnmsub_eq]; unfold Spec.fneg
  rw [fmadd_finite env hn hm (by rw [isFinite_neg]; exact ha)]
  simp only [unpacked_neg, IEEEFloat.Spec.rat_neg, unpackFlags_neg, IEEEFloat.Spec.sign_neg,
    IEEEFloat.Spec.isZero_neg]

end

end AArch64Float

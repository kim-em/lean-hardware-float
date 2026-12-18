/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.Policy
public import IEEEFloat.Theory.BitFields
public import IEEEFloat.Theory.Compare

@[expose] public section

/-!
# Unpacking and NaN selection under the A64 policy

The building blocks of the A64 class tables, comparisons and conversions:

* `unpacked env a`, the operand after `FPUnpack`: a subnormal becomes the
  zero of its sign when `flushes env f` (`FZ16` for half, `FZ` otherwise),
  every other operand is unchanged; `unpackFlags env a`, the flags that
  raises (`IDC` exactly when a non-half subnormal is flushed under `FZ`).
  `unpack1_eq` … `unpack3_eq` turn the policy's `unpack1/2/3` into these;
  unpacking keeps every class but subnormal, and the sign
  (`isNaN_unpacked`, `sign_unpacked`, …);
* NaN selection as an `if` cascade (`selectNaN_one`, `selectNaN_two`,
  `selectNaN_three`: the first signalling NaN in operand order, else the
  first quiet one);
* the processed NaN (`processNaN_spec`): a quiet NaN, which without `DN` has
  the chosen NaN's sign and payload, and with `DN` is the default NaN (sign
  0, payload 0, `defaultNaN_spec`).
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-! ## The fields of the A64 policy -/

section
variable (env : Env)

@[simp] theorem aarch64Policy_denormalFlag (ops : List (Bits f)) :
    (aarch64Policy env).denormalFlag f ops = {} := rfl
@[simp] theorem aarch64Policy_denormalValue (v : Value f) :
    (aarch64Policy env).denormalValue v = {} := rfl
@[simp] theorem aarch64Policy_invalid :
    (aarch64Policy env).invalid f = (defaultNaN f, { invalid := true }) := rfl
theorem aarch64Policy_nan1 (a : Bits f) : (aarch64Policy env).nan.nan1 a = selectNaN env.dn [a] := rfl
theorem aarch64Policy_nan2 (a b : Bits f) :
    (aarch64Policy env).nan.nan2 a b = selectNaN env.dn [a, b] := rfl
/-- The fused order is `Va, Vn, Vm`: `fma x y z` is `Vn · Vm + Va` with `z = Va`. -/
theorem aarch64Policy_nan3 (x y z : Bits f) :
    (aarch64Policy env).nan.nan3 x y z = selectNaN env.dn [z, x, y] := rfl
@[simp] theorem aarch64Policy_tininess : (aarch64Policy env).tininess = .beforeRounding := rfl
@[simp] theorem aarch64Policy_exactTinyUnderflow : (aarch64Policy env).exactTinyUnderflow = env.ufe :=
  rfl
@[simp] theorem aarch64Policy_fmaZeroInfQNaN : (aarch64Policy env).fmaZeroInfQNaN = true := rfl

end

/-! ## The unpacked operand -/

/-- Does the FPCR flush subnormal operands (and results) of format `f`?
`FZ16` for half precision, `FZ` for every other format. -/
def flushes (env : Env) (f : Format) : Bool := if f = Format.binary16 then env.fz16 else env.fz

/-- The operand `a` after unpacking (`FPUnpack`): a subnormal becomes the
zero of its sign when `flushes env f`. -/
def unpacked (env : Env) (a : Bits f) : Bits f :=
  if flushes env f && a.isSubnormal then IEEEFloat.Spec.zero f a.sign else a

/-- The flags raised by unpacking `a`: `IDC` (the denormal flag) exactly when
`a` is a subnormal of a format other than half and `FZ` is set. -/
def unpackFlags (env : Env) (a : Bits f) : Flags :=
  { denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal }

private theorem flushIn_eq (env : Env) (a : Bits f) (h : flushes env f = true) (fl : Flags)
    (hfl : flushInput env f = some fl) :
    flushIn fl a = (unpacked env a, unpackFlags env a) := by
  unfold flushIn unpacked unpackFlags
  have h' := h
  unfold flushInput at hfl
  unfold flushes at h'
  by_cases hf : f = Format.binary16
  · subst hf
    simp only [ite_true] at hfl h'
    rw [h'] at hfl; cases hfl
    cases a.isSubnormal <;> simp [h, IEEEFloat.Spec.zero]
  · simp only [hf, ite_false] at hfl h'
    rw [h'] at hfl; cases hfl
    cases ha : a.isSubnormal <;> simp [hf, h, h', IEEEFloat.Spec.zero]

theorem unpacked_of_flushes_false {env : Env} (h : flushes env f = false) (a : Bits f) :
    unpacked env a = a := by
  simp [unpacked, h]

theorem unpackFlags_of_flushes_false {env : Env} (h : flushes env f = false) (a : Bits f) :
    unpackFlags env a = {} := by
  unfold unpackFlags; unfold flushes at h
  by_cases hf : f = Format.binary16
  · simp [hf]
  · simp only [hf, ite_false] at h; simp [h]

private theorem flushInput_none_of_flushes (env : Env) (h : flushes env f = false) : flushInput env f = none := by
  unfold flushInput; unfold flushes at h
  by_cases hf : f = Format.binary16
  · simp only [hf, ite_true] at h ⊢; rw [h]; rfl
  · simp only [hf, ite_false] at h ⊢; rw [h]; rfl

private theorem flushInput_some (env : Env) (h : flushes env f = true) :
    ∃ fl, flushInput env f = some fl := by
  unfold flushInput; unfold flushes at h
  by_cases hf : f = Format.binary16
  · simp only [hf, ite_true] at h ⊢; rw [h]; exact ⟨_, rfl⟩
  · simp only [hf, ite_false] at h ⊢; rw [h]; exact ⟨_, rfl⟩

/-- Unpacking one operand under the A64 policy. -/
theorem unpack1_eq (env : Env) {α : Type} (a : Bits f) (k : Bits f → α × Flags) :
    (aarch64Policy env).unpack1 a k =
      ((k (unpacked env a)).1, (k (unpacked env a)).2 ||| unpackFlags env a) := by
  show (match flushInput env f with
    | none => k a
    | some fl => let (a, ga) := flushIn fl a; let (r, h) := k a; (r, h ||| ga)) = _
  cases h : flushes env f
  · rw [flushInput_none_of_flushes env h, unpacked_of_flushes_false h, unpackFlags_of_flushes_false h,
      Flags.or_empty]
  · obtain ⟨fl, hfl⟩ := flushInput_some env h
    rw [hfl]; simp only; rw [flushIn_eq env a h fl hfl]

/-- Unpacking two operands under the A64 policy. -/
theorem unpack2_eq (env : Env) {α : Type} (a b : Bits f) (k : Bits f → Bits f → α × Flags) :
    (aarch64Policy env).unpack2 a b k =
      ((k (unpacked env a) (unpacked env b)).1,
        (k (unpacked env a) (unpacked env b)).2 ||| unpackFlags env a ||| unpackFlags env b) := by
  show (match flushInput env f with
    | none => k a b
    | some fl =>
      let (a, ga) := flushIn fl a; let (b, gb) := flushIn fl b; let (r, h) := k a b
      (r, h ||| ga ||| gb)) = _
  cases h : flushes env f
  · rw [flushInput_none_of_flushes env h, unpacked_of_flushes_false h, unpacked_of_flushes_false h,
      unpackFlags_of_flushes_false h, unpackFlags_of_flushes_false h, Flags.or_empty,
      Flags.or_empty]
  · obtain ⟨fl, hfl⟩ := flushInput_some env h
    rw [hfl]; simp only; rw [flushIn_eq env a h fl hfl, flushIn_eq env b h fl hfl]

/-- Unpacking three operands under the A64 policy. -/
theorem unpack3_eq (env : Env) {α : Type} (x y z : Bits f)
    (k : Bits f → Bits f → Bits f → α × Flags) :
    (aarch64Policy env).unpack3 x y z k =
      ((k (unpacked env x) (unpacked env y) (unpacked env z)).1,
        (k (unpacked env x) (unpacked env y) (unpacked env z)).2 ||| unpackFlags env x |||
          unpackFlags env y ||| unpackFlags env z) := by
  show (match flushInput env f with
    | none => k x y z
    | some fl =>
      let (x, gx) := flushIn fl x; let (y, gy) := flushIn fl y; let (z, gz) := flushIn fl z
      let (r, h) := k x y z
      (r, h ||| gx ||| gy ||| gz)) = _
  cases h : flushes env f
  · rw [flushInput_none_of_flushes env h]
    simp only [unpacked_of_flushes_false h, unpackFlags_of_flushes_false h, Flags.or_empty]
  · obtain ⟨fl, hfl⟩ := flushInput_some env h
    rw [hfl]; simp only
    rw [flushIn_eq env x h fl hfl, flushIn_eq env y h fl hfl, flushIn_eq env z h fl hfl]

/-! ## What unpacking keeps -/

theorem isFinite_of_isSubnormal {a : Bits f} (h : a.isSubnormal = true) : a.isFinite = true := by
  unfold Bits.isSubnormal at h; unfold Bits.isFinite
  cases hx : decode a <;> simp_all [Value.isFinite, Value.isSubnormal, Value.cls]
  split at h <;> simp_all

theorem isSubnormal_eq_false_of_isNaN {a : Bits f} (h : a.isNaN = true) : a.isSubnormal = false := by
  cases hs : a.isSubnormal
  · rfl
  · rw [Bits.isNaN_eq_false_of_isFinite (isFinite_of_isSubnormal hs)] at h; cases h

theorem isSubnormal_eq_false_of_isInf {a : Bits f} (h : a.isInf = true) : a.isSubnormal = false := by
  cases hs : a.isSubnormal
  · rfl
  · rw [Bits.isInf_eq_false_of_isFinite (isFinite_of_isSubnormal hs)] at h; cases h

theorem isZero_eq_false_of_isSubnormal {a : Bits f} (h : a.isSubnormal = true) : a.isZero = false := by
  unfold Bits.isSubnormal at h; unfold Bits.isZero
  cases hx : decode a <;> simp_all [Value.isZero, Value.isSubnormal, Value.cls]

/-- An operand that is not subnormal is unchanged by unpacking. -/
theorem unpacked_of_not_isSubnormal (env : Env) {a : Bits f} (h : a.isSubnormal = false) :
    unpacked env a = a := by
  simp [unpacked, h]

theorem unpackFlags_of_not_isSubnormal (env : Env) {a : Bits f} (h : a.isSubnormal = false) :
    unpackFlags env a = {} := by
  simp [unpackFlags, h]

/-- A flushed subnormal is the zero of its sign. -/
theorem unpacked_of_isSubnormal {env : Env} (hfz : flushes env f = true) {a : Bits f}
    (h : a.isSubnormal = true) : unpacked env a = IEEEFloat.Spec.zero f a.sign := by
  simp [unpacked, h, hfz]

theorem unpacked_of_isNaN (env : Env) {a : Bits f} (h : a.isNaN = true) : unpacked env a = a :=
  unpacked_of_not_isSubnormal env (isSubnormal_eq_false_of_isNaN h)

theorem unpacked_of_isInf (env : Env) {a : Bits f} (h : a.isInf = true) : unpacked env a = a :=
  unpacked_of_not_isSubnormal env (isSubnormal_eq_false_of_isInf h)

theorem unpackFlags_of_isNaN (env : Env) {a : Bits f} (h : a.isNaN = true) : unpackFlags env a = {} :=
  unpackFlags_of_not_isSubnormal env (isSubnormal_eq_false_of_isNaN h)

theorem unpackFlags_of_isInf (env : Env) {a : Bits f} (h : a.isInf = true) : unpackFlags env a = {} :=
  unpackFlags_of_not_isSubnormal env (isSubnormal_eq_false_of_isInf h)

section
variable [hf : f.IsWF] (env : Env) (a : Bits f)

omit hf in
private theorem unpacked_cases (P : Bits f → Prop) (h1 : P a)
    (h2 : flushes env f = true → a.isSubnormal = true → P (IEEEFloat.Spec.zero f a.sign)) :
    P (unpacked env a) := by
  unfold unpacked
  cases h : flushes env f <;> cases hs : a.isSubnormal <;> simp [h1, h2, h, hs]

theorem isNaN_unpacked : (unpacked env a).isNaN = a.isNaN := by
  apply unpacked_cases env a (fun x => x.isNaN = a.isNaN) rfl
  intro _ hs
  rw [Bits.isNaN_eq_false_of_isFinite (isFinite_of_isSubnormal hs),
    Bits.isNaN_eq_false_of_isFinite (Bits.isFinite_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _))]

theorem isSNaN_unpacked : (unpacked env a).isSNaN = a.isSNaN := by
  apply unpacked_cases env a (fun x => x.isSNaN = a.isSNaN) rfl
  intro _ hs
  rw [Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite (isFinite_of_isSubnormal hs)),
    Bits.isSNaN_of_not_isNaN (Bits.isNaN_eq_false_of_isFinite
      (Bits.isFinite_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _)))]

omit hf in
/-- A quiet NaN is a NaN that is not signalling. -/
theorem isQNaN_eq (b : Bits f) : b.isQNaN = (b.isNaN && !b.isSNaN) := by
  unfold Bits.isQNaN Bits.isNaN Bits.isSNaN
  cases decode b with
  | finite => simp [Value.isQNaN, Value.isNaN, Value.isSNaN, Value.cls]; split <;> (try split) <;> simp
  | inf => simp [Value.isQNaN, Value.isNaN, Value.isSNaN, Value.cls]
  | nan => simp [Value.isQNaN, Value.isNaN, Value.isSNaN, Value.cls]; split <;> simp

omit hf in
theorem isNaN_of_isQNaN {b : Bits f} (h : b.isQNaN = true) : b.isNaN = true := by
  rw [isQNaN_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1

omit hf in
theorem isSNaN_of_isQNaN {b : Bits f} (h : b.isQNaN = true) : b.isSNaN = false := by
  rw [isQNaN_eq] at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

theorem isQNaN_unpacked : (unpacked env a).isQNaN = a.isQNaN := by
  rw [isQNaN_eq, isQNaN_eq, isNaN_unpacked, isSNaN_unpacked]

theorem isInf_unpacked : (unpacked env a).isInf = a.isInf := by
  apply unpacked_cases env a (fun x => x.isInf = a.isInf) rfl
  intro _ hs
  rw [Bits.isInf_eq_false_of_isFinite (isFinite_of_isSubnormal hs),
    Bits.isInf_eq_false_of_isFinite (Bits.isFinite_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _))]

theorem isFinite_unpacked : (unpacked env a).isFinite = a.isFinite := by
  apply unpacked_cases env a (fun x => x.isFinite = a.isFinite) rfl
  intro _ hs
  rw [isFinite_of_isSubnormal hs, Bits.isFinite_of_isZero (IEEEFloat.Spec.zero_isZero hf.wf _)]

omit hf in
theorem sign_unpacked : (unpacked env a).sign = a.sign := by
  apply unpacked_cases env a (fun x => x.sign = a.sign) rfl
  intro _ _; exact IEEEFloat.Spec.zero_sign _

/-- A flushed operand is a zero; otherwise zeros stay zeros. -/
theorem isZero_unpacked :
    (unpacked env a).isZero = (a.isZero || (flushes env f && a.isSubnormal)) := by
  unfold unpacked
  cases h : flushes env f <;> cases hs : a.isSubnormal <;>
    simp [IEEEFloat.Spec.zero_isZero hf.wf, isZero_eq_false_of_isSubnormal, hs]

/-- The value of the unpacked operand: `0` if it was flushed. -/
theorem rat_unpacked :
    (decode (unpacked env a)).rat = if flushes env f && a.isSubnormal then 0 else (decode a).rat := by
  unfold unpacked
  cases h : flushes env f <;> cases hs : a.isSubnormal <;> simp
  rw [IEEEFloat.Spec.decode_zero hf.wf]; simp [Value.rat, Value.toRat?, Value.sig]

end

/-! ## Unpacking commutes with negation -/

theorem neg_zero [hf : f.IsWF] (s : Bool) :
    IEEEFloat.Spec.neg f (IEEEFloat.Spec.zero f s) = IEEEFloat.Spec.zero f (!s) := by
  apply decode_injective
  rw [IEEEFloat.Spec.decode_neg, IEEEFloat.Spec.decode_zero hf.wf, IEEEFloat.Spec.decode_zero hf.wf]

theorem isFinite_neg (a : Bits f) : (IEEEFloat.Spec.neg f a).isFinite = a.isFinite := by
  unfold Bits.isFinite; rw [IEEEFloat.Spec.decode_neg]; cases decode a <;> rfl

theorem unpacked_neg [f.IsWF] (env : Env) (a : Bits f) :
    unpacked env (IEEEFloat.Spec.neg f a) = IEEEFloat.Spec.neg f (unpacked env a) := by
  unfold unpacked
  rw [IEEEFloat.Spec.isSubnormal_neg, IEEEFloat.Spec.sign_neg]
  cases flushes env f && a.isSubnormal
  · rfl
  · exact (neg_zero _).symm

theorem unpackFlags_neg (env : Env) (a : Bits f) :
    unpackFlags env (IEEEFloat.Spec.neg f a) = unpackFlags env a := by
  unfold unpackFlags; rw [IEEEFloat.Spec.isSubnormal_neg]

/-- `IDC`: unpacking raises only the denormal flag, exactly for a subnormal
of a format other than half under `FZ`. -/
theorem unpackFlags_eq (env : Env) (a : Bits f) :
    unpackFlags env a = { denormal := decide (f ≠ Format.binary16) && env.fz && a.isSubnormal } := rfl

/-! ## NaN selection -/

theorem selectNaN_one (dn : Bool) (a : Bits f) :
    selectNaN dn [a] =
      if a.isSNaN then some (processNaN dn a, { invalid := true })
      else if a.isNaN then some (processNaN dn a, {}) else none := by
  unfold selectNaN
  cases hs : a.isSNaN <;> cases hn : a.isNaN <;> simp [List.find?, hs, hn]

theorem selectNaN_two (dn : Bool) (a b : Bits f) :
    selectNaN dn [a, b] =
      if a.isSNaN then some (processNaN dn a, { invalid := true })
      else if b.isSNaN then some (processNaN dn b, { invalid := true })
      else if a.isNaN then some (processNaN dn a, {})
      else if b.isNaN then some (processNaN dn b, {}) else none := by
  unfold selectNaN
  cases hs : a.isSNaN <;> cases hs' : b.isSNaN <;> cases hn : a.isNaN <;> cases hn' : b.isNaN <;>
    simp [List.find?, hs, hn, hs', hn']

theorem selectNaN_three (dn : Bool) (a b c : Bits f) :
    selectNaN dn [a, b, c] =
      if a.isSNaN then some (processNaN dn a, { invalid := true })
      else if b.isSNaN then some (processNaN dn b, { invalid := true })
      else if c.isSNaN then some (processNaN dn c, { invalid := true })
      else if a.isNaN then some (processNaN dn a, {})
      else if b.isNaN then some (processNaN dn b, {})
      else if c.isNaN then some (processNaN dn c, {}) else none := by
  unfold selectNaN
  cases hs : a.isSNaN <;> cases hs' : b.isSNaN <;> cases hs'' : c.isSNaN <;>
    cases hn : a.isNaN <;> cases hn' : b.isNaN <;> cases hn'' : c.isNaN <;>
    simp [List.find?, hs, hn, hs', hn', hs'', hn'']

/-! ## The processed NaN and the default NaN -/

theorem decode_defaultNaN [hf : f.IsWF] : decode (defaultNaN f) = .nan false (Value.quietBit f) :=
  decode_encode ⟨Bits.quietBit_pos f, Bits.quietBit_lt hf.wf⟩

/-- The A64 default NaN is a quiet NaN with sign 0, the quiet bit set and
payload 0. -/
theorem defaultNaN_spec [hf : f.IsWF] :
    (defaultNaN f).isQNaN = true ∧ (defaultNaN f).sign = false ∧
      (defaultNaN f).frac = Value.quietBit f := by
  have hd := decode_defaultNaN (f := f)
  refine ⟨?_, by rw [← Ref.decode_sign, hd]; rfl,
    by unfold defaultNaN; rw [IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields]
       exact Bits.frac_ofFields (Bijection.maxBExp_lt f) (Bits.quietBit_lt hf.wf)⟩
  unfold Bits.isQNaN; rw [hd]
  simp [Value.isQNaN, Value.cls, Nat.div_self (Bits.quietBit_pos f)]

/-- **The processed NaN** (`FPProcessNaN`) of a NaN `a` is a quiet NaN; without
`DN` it is `a` with the quiet bit set (sign and payload kept), with `DN` the
default NaN (sign 0, payload 0). -/
theorem processNaN_spec [hf : f.IsWF] (dn : Bool) {a : Bits f} (ha : a.isNaN = true) :
    (processNaN dn a).isQNaN = true ∧ (processNaN dn a).sign = (!dn && a.sign) ∧
      (processNaN dn a).frac % Value.quietBit f = (bif dn then 0 else a.frac % Value.quietBit f) := by
  cases dn
  · exact ⟨Bits.isQNaN_quiet hf.wf ha, Bits.sign_quiet hf.wf a, Bits.payload_quiet hf.wf a⟩
  · obtain ⟨h1, h2, h3⟩ := defaultNaN_spec (f := f)
    exact ⟨h1, h2, by show (defaultNaN f).frac % _ = 0; rw [h3, Nat.mod_self]⟩

theorem processNaN_isNaN [hf : f.IsWF] (dn : Bool) {a : Bits f} (ha : a.isNaN = true) :
    (processNaN dn a).isNaN = true := by
  have := (processNaN_spec dn ha).1
  unfold Bits.isQNaN at this; unfold Bits.isNaN
  cases h : decode (processNaN dn a) <;> simp_all [Value.isQNaN, Value.isNaN, Value.cls]
  split at this <;> (try split at this) <;> simp_all

/-- Without `DN`, processing a quiet NaN gives it back unchanged. -/
theorem processNaN_of_isQNaN [hf : f.IsWF] {a : Bits f} (ha : a.isQNaN = true) :
    processNaN false a = a := Bits.quiet_of_isQNaN hf.wf ha

end AArch64Float

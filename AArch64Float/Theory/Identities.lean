/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import AArch64Float.Theory.ClassTables

@[expose] public section

/-!
# A64 algebraic identities

Short corollaries of the class tables (`AArch64Float.Theory.ClassTables`):

* commutativity of `fadd` and `fmul`, bits and flags, whenever at most one
  operand is a NaN (`fadd_comm`, `fmul_comm`; with two NaN operands the
  first one is chosen, so the results may differ), and for all operands
  under `DN` (`fadd_comm_of_dn`, `fmul_comm_of_dn`);
* `fsub a b = fadd a (fneg b)`, bits and flags, for a non-NaN `b`
  (`fsub_eq_fadd_fneg`; for a NaN `b` the chosen NaN has the other sign);
* sign laws: `fneg` is an involution, `fabs` ignores a preceding `fneg`
  and is idempotent, `fnmul` is `fneg` of `fmul` (on the result bits, so
  `fneg (fnmul a b) = fmul a b`), and the fused negations compose
  (`fmsub (fneg n) = fmadd n`, `fnmadd (fneg n) = fnmsub n`).

The comparison-predicate relationships are in `AArch64Float.Theory.Compare`.
-/

namespace AArch64Float

open IEEEFloat

variable {f : Format}

/-! ## Sign laws -/

/-- `fneg` is an involution. -/
theorem fneg_fneg (a : Bits f) : Spec.fneg f (Spec.fneg f a) = a := IEEEFloat.Spec.neg_neg a

/-- `fabs` ignores a preceding `fneg`. -/
theorem fabs_fneg (a : Bits f) : Spec.fabs f (Spec.fneg f a) = Spec.fabs f a := IEEEFloat.Spec.abs_neg a

/-- `fabs` is idempotent. -/
theorem fabs_fabs (a : Bits f) : Spec.fabs f (Spec.fabs f a) = Spec.fabs f a := IEEEFloat.Spec.abs_abs a

/-- `fneg` flips the sign bit and keeps the class (NaNs included). -/
theorem fneg_sign (a : Bits f) : (Spec.fneg f a).sign = !a.sign := IEEEFloat.Spec.sign_neg a
theorem fneg_cls (a : Bits f) : (Spec.fneg f a).cls = a.cls := IEEEFloat.Spec.cls_neg a

section
variable (env : Env)

/-- `fnmul` is `fmul` with the result negated: negating it again gives
`fmul`, bits and flags. -/
theorem fneg_fnmul (a b : Bits f) :
    (Spec.fneg f (Spec.fnmul f env a b).1, (Spec.fnmul f env a b).2) = Spec.fmul f env a b := by
  rw [fnmul_eq, fneg_fneg]

/-- `fmsub` with a negated `Vn` is `fmadd`. -/
theorem fmsub_fneg (n m a : Bits f) : Spec.fmsub f env (Spec.fneg f n) m a = Spec.fmadd f env n m a := by
  rw [fmsub_eq, fneg_fneg]

/-- `fnmadd` with a negated `Vn` is `fnmsub`. -/
theorem fnmadd_fneg (n m a : Bits f) :
    Spec.fnmadd f env (Spec.fneg f n) m a = Spec.fnmsub f env n m a := by
  rw [fnmadd_eq, fneg_fneg, fnmsub_eq]

/-- `fnmsub` with a negated `Va` is `fmadd`. -/
theorem fnmsub_fneg (n m a : Bits f) :
    Spec.fnmsub f env n m (Spec.fneg f a) = Spec.fmadd f env n m a := by
  rw [fnmsub_eq, fneg_fneg]

/-! ## Commutativity -/

variable [hf : f.IsWF]

/-- `fadd` is commutative, bits and flags, when neither operand is a NaN. -/
theorem fadd_comm_of_not_isNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.fadd f env a b = Spec.fadd f env b a := by
  rw [fadd_table, fadd_table]
  simp only [isSNaN_unpacked, isNaN_unpacked, ha, hb, Bits.isSNaN_of_not_isNaN ha,
    Bits.isSNaN_of_not_isNaN hb, Bool.false_eq_true, ite_false, Bool.and_comm (unpacked env b).isInf]
  rw [Rat.add_comm, IEEEFloat.Spec.sumZeroSign_comm, Flags.or_assoc, Flags.or_comm (unpackFlags env a),
    ← Flags.or_assoc]
  cases (unpacked env a).isInf <;> cases (unpacked env b).isInf <;> simp
  by_cases h : (unpacked env a).sign = (unpacked env b).sign
  · simp [h]
  · simp [h, Ne.symm h]

/-- `fadd` is commutative, bits and flags, whenever at most one operand is a
NaN: the NaN operand is chosen in either order. -/
theorem fadd_comm {a b : Bits f} (h : a.isNaN = false ∨ b.isNaN = false) :
    Spec.fadd f env a b = Spec.fadd f env b a := by
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · exact fadd_comm_of_not_isNaN env ha hb
  · cases hbs : b.isSNaN
    · have hbq : b.isQNaN = true := by rw [isQNaN_eq, hb, hbs]; rfl
      rw [fadd_qnan_right env ha hbq, fadd_qnan_left env hbq (Bits.isSNaN_of_not_isNaN ha)]
    · rw [fadd_snan_right env (Bits.isSNaN_of_not_isNaN ha) hbs, fadd_snan_left env a hbs]
  · cases has : a.isSNaN
    · have haq : a.isQNaN = true := by rw [isQNaN_eq, ha, has]; rfl
      rw [fadd_qnan_left env haq (Bits.isSNaN_of_not_isNaN hb), fadd_qnan_right env hb haq]
    · rw [fadd_snan_left env b has, fadd_snan_right env (Bits.isSNaN_of_not_isNaN hb) has]
  · simp_all

/-- `fmul` is commutative, bits and flags, when neither operand is a NaN. -/
theorem fmul_comm_of_not_isNaN {a b : Bits f} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Spec.fmul f env a b = Spec.fmul f env b a := by
  rw [fmul_table, fmul_table]
  simp only [isSNaN_unpacked, isNaN_unpacked, ha, hb, Bits.isSNaN_of_not_isNaN ha,
    Bits.isSNaN_of_not_isNaN hb, Bool.false_eq_true, ite_false]
  have hs : ((unpacked env b).sign != (unpacked env a).sign) =
      ((unpacked env a).sign != (unpacked env b).sign) := by
    cases (unpacked env a).sign <;> cases (unpacked env b).sign <;> rfl
  rw [Rat.mul_comm, hs, Flags.or_assoc, Flags.or_comm (unpackFlags env a), ← Flags.or_assoc]
  cases hai : (unpacked env a).isInf <;> cases hbi : (unpacked env b).isInf <;> simp
  simp [IEEEFloat.Spec.isZero_of_isInf hai, IEEEFloat.Spec.isZero_of_isInf hbi]

/-- `fmul` is commutative, bits and flags, whenever at most one operand is a
NaN. -/
theorem fmul_comm {a b : Bits f} (h : a.isNaN = false ∨ b.isNaN = false) :
    Spec.fmul f env a b = Spec.fmul f env b a := by
  cases ha : a.isNaN <;> cases hb : b.isNaN
  · exact fmul_comm_of_not_isNaN env ha hb
  · cases hbs : b.isSNaN
    · have hbq : b.isQNaN = true := by rw [isQNaN_eq, hb, hbs]; rfl
      rw [fmul_qnan_right env ha hbq, fmul_qnan_left env hbq (Bits.isSNaN_of_not_isNaN ha)]
    · rw [fmul_snan_right env (Bits.isSNaN_of_not_isNaN ha) hbs, fmul_snan_left env a hbs]
  · cases has : a.isSNaN
    · have haq : a.isQNaN = true := by rw [isQNaN_eq, ha, has]; rfl
      rw [fmul_qnan_left env haq (Bits.isSNaN_of_not_isNaN hb), fmul_qnan_right env hb haq]
    · rw [fmul_snan_left env b has, fmul_snan_right env (Bits.isSNaN_of_not_isNaN hb) has]
  · simp_all

omit hf in
/-- Two NaN operands under `DN`: the default NaN, invalid iff either is
signalling, in either order. -/
private theorem nan_nan_dn {a b : Bits f} (hdn : env.dn = true) (ha : a.isNaN = true)
    (hb : b.isNaN = true) (op : Bits f → Bits f → Bits f × Flags)
    (hsl : ∀ {x : Bits f} (y : Bits f), x.isSNaN = true →
      op x y = (processNaN env.dn x, { invalid := true } ||| unpackFlags env y))
    (hsr : ∀ {x y : Bits f}, x.isSNaN = false → y.isSNaN = true →
      op x y = (processNaN env.dn y, { invalid := true } ||| unpackFlags env x))
    (hql : ∀ {x y : Bits f}, x.isQNaN = true → y.isSNaN = false →
      op x y = (processNaN env.dn x, unpackFlags env y)) :
    op a b = (defaultNaN f, { invalid := a.isSNaN || b.isSNaN }) := by
  have hpa : processNaN env.dn a = defaultNaN f := by rw [hdn]; rfl
  have hpb : processNaN env.dn b = defaultNaN f := by rw [hdn]; rfl
  have hua := unpackFlags_of_isNaN env ha
  have hub := unpackFlags_of_isNaN env hb
  cases has : a.isSNaN
  · cases hbs : b.isSNaN
    · rw [hql (by rw [isQNaN_eq, ha, has]; rfl) hbs, hpa, hub]; rfl
    · rw [hsr has hbs, hpb, hua, Flags.or_empty]; rfl
  · rw [hsl b has, hpa, hub, Flags.or_empty]; simp

/-- Under `DN`, `fadd` is commutative for all operands. -/
theorem fadd_comm_of_dn (hdn : env.dn = true) (a b : Bits f) :
    Spec.fadd f env a b = Spec.fadd f env b a := by
  by_cases h : a.isNaN = false ∨ b.isNaN = false
  · exact fadd_comm env h
  · simp only [not_or, Bool.not_eq_false] at h
    rw [nan_nan_dn env hdn h.1 h.2 (Spec.fadd f env) (fadd_snan_left env) (fadd_snan_right env)
        (fadd_qnan_left env),
      nan_nan_dn env hdn h.2 h.1 (Spec.fadd f env) (fadd_snan_left env) (fadd_snan_right env)
        (fadd_qnan_left env), Bool.or_comm]

/-- Under `DN`, `fmul` is commutative for all operands. -/
theorem fmul_comm_of_dn (hdn : env.dn = true) (a b : Bits f) :
    Spec.fmul f env a b = Spec.fmul f env b a := by
  by_cases h : a.isNaN = false ∨ b.isNaN = false
  · exact fmul_comm env h
  · simp only [not_or, Bool.not_eq_false] at h
    rw [nan_nan_dn env hdn h.1 h.2 (Spec.fmul f env) (fmul_snan_left env) (fmul_snan_right env)
        (fmul_qnan_left env),
      nan_nan_dn env hdn h.2 h.1 (Spec.fmul f env) (fmul_snan_left env) (fmul_snan_right env)
        (fmul_qnan_left env), Bool.or_comm]

/-! ## Subtraction is addition of the negation -/

/-- `a - b = a + (-b)`, bits and flags, in every FPCR setting, when `b` is not
a NaN (including the round-down zero sign `x - x = -0`, since `fsub` takes
the zero sign of `a + (-b)`). -/
theorem fsub_eq_fadd_fneg (a : Bits f) {b : Bits f} (hb : b.isNaN = false) :
    Spec.fsub f env a b = Spec.fadd f env a (Spec.fneg f b) := by
  rw [fsub_table, fadd_table]
  unfold Spec.fneg
  simp only [unpacked_neg, unpackFlags_neg, IEEEFloat.Spec.isSNaN_neg, IEEEFloat.Spec.isNaN_neg,
    IEEEFloat.Spec.isInf_neg, IEEEFloat.Spec.sign_neg, IEEEFloat.Spec.rat_neg, isNaN_unpacked,
    isSNaN_unpacked, hb, Bits.isSNaN_of_not_isNaN hb, Rat.sub_eq_add_neg, Bool.false_eq_true,
    ite_false]
  cases a.isSNaN <;> cases a.isNaN <;> cases (unpacked env a).isInf <;>
    cases (unpacked env b).isInf <;> simp
  all_goals (cases (unpacked env a).sign <;> cases (unpacked env b).sign <;> simp)

end

end AArch64Float

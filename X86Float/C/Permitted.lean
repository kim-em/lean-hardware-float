/-
Copyright (c) 2026 the lean-x86-float contributors. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float.Theory.NaNRel
import X86Float.Theory.QuietNaN

/-!
# Results C permits

C (Annex F) fixes every result bit of an operation except where it says
otherwise. This module states, for each value-returning operation, which
results C permits, as a predicate `Permitted … r` next to the x86 result. It
gives a compiler a target-independent semantics.

* **Arithmetic and conversions** (`+ - * /`, `sqrt`, `fma`, conversions
  between formats) and **`fmin`/`fmax`**: a NaN result must be a *quiet*
  NaN (C11 F.2.1; IEEE 754-2019 §6.2), with any sign and payload. A non-NaN
  result is fixed. `QuietRel r x` says this of a result `r` where x86 produces
  `x`: if `x` is not a NaN then `r = x`, and if it is, `r` is a quiet NaN.
* **`fmin`/`fmax` of two zeros of opposite signs**: C11 F.10.9.2–3 permit
  either zero, so both operands are accepted. Otherwise `fmin`/`fmax` are as
  above; in particular, if exactly one operand is a NaN, the result is
  exactly the other operand.
* **`-x` and `fabs`** are sign-bit operations (C11 F.3; IEEE 754-2019
  §5.5.1): the permitted result is exactly the x86 result `Spec.neg`/
  `Spec.abs`, NaNs included.

For each predicate:

* `BinOp.eval`, `UnOp.eval`, `fmaEval`, `convertEval` are evaluation
  functions: the x86 result in the default environment. `eval_permitted`
  says the evaluation is permitted. This rests on the x86 operations never
  producing a signalling NaN (`X86Float/Theory/QuietNaN.lean`).
* `permitted_iff` makes the predicate explicit.
* `Permitted.congr` makes it compositional. A result permitted on operands
  related by `NaNRel` is permitted. This holds for every operation except
  `-x` and `fabs` (their result keeps the operand's NaN sign and payload).
  For those, compositionality is `NaNRel.neg`/`NaNRel.abs`: the results on
  related operands are related.
* `Double`/`Single` give the format-specialised predicates (`BinPermitted`,
  `UnPermitted`, `FmaPermitted`, `ToFloatPermitted`, `ToDoublePermitted`) on
  `C.Double.T`/`C.Single.T`. They are decidable, so `decide` and `if` work on
  concrete values. `x86_permitted` says the SSE instructions' results are
  permitted.

`copysign` and `signbit` are deliberately not included, because they observe
a NaN's sign.
-/

namespace X86Float
namespace C

variable {f : Format}

/-! ## Quiet-NaN results -/

/-- `r` is a result C permits for an operation whose x86 result is `x` and
whose NaN results must be quiet (arithmetic, conversions, `fmin`/`fmax`):
a non-NaN `x` is forced exactly; a NaN `x` allows any quiet NaN. -/
def QuietRel (r x : Bits f) : Prop :=
  (x.isNaN = false → r = x) ∧ (x.isNaN = true → r.isQNaN = true)

instance (r x : Bits f) : Decidable (QuietRel r x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit form of `QuietRel`. -/
theorem permitted_iff (x86 r : Bits f) :
    QuietRel r x86 ↔ if x86.isNaN then r.isQNaN = true else r = x86 := by
  unfold QuietRel
  cases x86.isNaN <;> simp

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

/-- Value-returning binary operations of the C view. -/
inductive BinOp
  | add | sub | mul | div | fmin | fmax
  deriving DecidableEq, Repr

/-- Value-returning unary operations of the C view. -/
inductive UnOp
  | sqrt | neg | fabs
  deriving DecidableEq, Repr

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

/-- C permits `r` as the result of `op a b`: either zero for an `fmin`/`fmax`
zero tie, otherwise `QuietRel` with the x86 result. -/
def BinOp.Permitted (op : BinOp) (a b r : Bits f) : Prop :=
  if op.zeroTie a b then r = a ∨ r = b else QuietRel r (op.eval f a b)

/-- C permits `r` as the result of `op a`: exactly the x86 result for `-x`
and `fabs`, `QuietRel` with it for `sqrt`. -/
def UnOp.Permitted (op : UnOp) (a r : Bits f) : Prop :=
  if op.isExact then r = op.eval f a else QuietRel r (op.eval f a)

/-- C permits `r` as the result of `fma x y z`. -/
def FmaPermitted (x y z r : Bits f) : Prop := QuietRel r (fmaEval f x y z)

/-- C permits `r` as the result of converting `a` from `src` to `dst`. -/
def ConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) : Prop :=
  QuietRel r (convertEval src dst a)

instance BinOp.decPermitted (op : BinOp) (a b r : Bits f) : Decidable (op.Permitted a b r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance UnOp.decPermitted (op : UnOp) (a r : Bits f) : Decidable (op.Permitted a r) :=
  inferInstanceAs (Decidable (ite _ _ _))
instance decFmaPermitted (x y z r : Bits f) : Decidable (FmaPermitted x y z r) :=
  inferInstanceAs (Decidable (QuietRel _ _))
instance decConvertPermitted (src dst : Format) (a : Bits src) (r : Bits dst) :
    Decidable (ConvertPermitted src dst a r) :=
  inferInstanceAs (Decidable (QuietRel _ _))

/-! ## The evaluations are permitted -/

/-- No binary operation returns a signalling NaN. -/
theorem BinOp.eval_isSNaN (hf : f.WF) (op : BinOp) (a b : Bits f) :
    (op.eval f a b).isSNaN = false := by
  cases op
  · exact Spec.add_isSNaN hf a b
  · exact Spec.sub_isSNaN hf a b
  · exact Spec.mul_isSNaN hf a b
  · exact Spec.div_isSNaN hf a b
  · exact C.fmin_isSNaN hf a b
  · exact C.fmax_isSNaN hf a b

theorem BinOp.eval_permitted (hf : f.WF) (op : BinOp) (a b : Bits f) :
    op.Permitted a b (op.eval f a b) := by
  unfold BinOp.Permitted
  split
  · rename_i h
    have ⟨ha, hb⟩ := BinOp.isZero_of_zeroTie h
    unfold BinOp.zeroTie at h
    cases op <;> simp at h
    · exact C.fmin_zeros hf ha hb
    · exact C.fmax_zeros hf ha hb
  · exact QuietRel.self (op.eval_isSNaN hf a b)

theorem UnOp.eval_permitted (hf : f.WF) (op : UnOp) (a : Bits f) :
    op.Permitted a (op.eval f a) := by
  cases op
  · exact QuietRel.self (Spec.sqrt_isSNaN hf a)
  · exact rfl
  · exact rfl

theorem fmaEval_permitted (hf : f.WF) (x y z : Bits f) :
    FmaPermitted x y z (fmaEval f x y z) :=
  QuietRel.self (Spec.fma_isSNaN hf x y z)

theorem convertEval_permitted (src dst : Format) (hdst : dst.WF) (a : Bits src) :
    ConvertPermitted src dst a (convertEval src dst a) :=
  QuietRel.self (Spec.convert_isSNaN src dst hdst .nearestEven a)

/-! ## Explicit forms -/

theorem BinOp.permitted_iff (op : BinOp) (a b r : Bits f) :
    op.Permitted a b r ↔
      if op.zeroTie a b then r = a ∨ r = b
      else if (op.eval f a b).isNaN then r.isQNaN = true else r = op.eval f a b := by
  unfold BinOp.Permitted
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

theorem UnOp.permitted_iff (op : UnOp) (a r : Bits f) :
    op.Permitted a r ↔
      if op.isExact then r = op.eval f a
      else if (op.eval f a).isNaN then r.isQNaN = true else r = op.eval f a := by
  unfold UnOp.Permitted
  split
  · exact Iff.rfl
  · exact C.permitted_iff _ _

theorem UnOp.permitted_neg_iff (a r : Bits f) : UnOp.neg.Permitted a r ↔ r = Spec.neg f a :=
  Iff.rfl
theorem UnOp.permitted_fabs_iff (a r : Bits f) : UnOp.fabs.Permitted a r ↔ r = Spec.abs f a :=
  Iff.rfl

theorem fmaPermitted_iff (x y z r : Bits f) :
    FmaPermitted x y z r ↔
      if (fmaEval f x y z).isNaN then r.isQNaN = true else r = fmaEval f x y z :=
  C.permitted_iff _ _

theorem convertPermitted_iff (src dst : Format) (a : Bits src) (r : Bits dst) :
    ConvertPermitted src dst a r ↔
      if (convertEval src dst a).isNaN then r.isQNaN = true else r = convertEval src dst a :=
  C.permitted_iff _ _

/-! ## Compositionality -/

/-- Evaluating on operands related by `NaNRel` gives `NaNRel`-related results. -/
theorem BinOp.eval_congr (hf : f.WF) (op : BinOp) {a a' b b' : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') : NaNRel (op.eval f a b) (op.eval f a' b') := by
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
    NaNRel (op.eval f a) (op.eval f a') := by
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

/-- Compositionality: a result permitted on `NaNRel`-related operands is permitted. -/
theorem BinOp.Permitted.congr (hf : f.WF) {op : BinOp} {a a' b b' r : Bits f}
    (ha : NaNRel a a') (hb : NaNRel b b') (h : op.Permitted a' b' r) : op.Permitted a b r := by
  unfold BinOp.Permitted at h ⊢
  by_cases ht : op.zeroTie a b = true
  · rw [ite_eq_left ht]; rw [ite_eq_left (op.zeroTie_congr ha hb ▸ ht)] at h
    have hz := op.isZero_of_zeroTie ht
    rw [ha.eq_of_isZero hz.1, hb.eq_of_isZero hz.2]; exact h
  · rw [ite_eq_right ht]; rw [ite_eq_right (op.zeroTie_congr ha hb ▸ ht)] at h
    exact QuietRel.congr h (NaNRel.symm (op.eval_congr hf ha hb))

/-- Compositionality for `sqrt`, the unary operation that is not exact. It
does not hold for `-x` and `fabs`: their permitted result keeps the
operand's NaN sign and payload. -/
theorem UnOp.Permitted.congr (hf : f.WF) {op : UnOp} (hop : op.isExact = false) {a a' r : Bits f}
    (ha : NaNRel a a') (h : op.Permitted a' r) : op.Permitted a r := by
  unfold UnOp.Permitted at h ⊢
  rw [hop] at h ⊢
  exact QuietRel.congr h (NaNRel.symm (op.eval_congr hf ha))

theorem FmaPermitted.congr (hf : f.WF) {x x' y y' z z' r : Bits f}
    (hx : NaNRel x x') (hy : NaNRel y y') (hz : NaNRel z z') (h : FmaPermitted x' y' z' r) :
    FmaPermitted x y z r :=
  QuietRel.congr h (NaNRel.symm (fmaEval_congr hf hx hy hz))

theorem ConvertPermitted.congr (src dst : Format) (hdst : dst.WF) {a a' : Bits src} {r : Bits dst}
    (ha : NaNRel a a') (h : ConvertPermitted src dst a' r) : ConvertPermitted src dst a r :=
  QuietRel.congr h (NaNRel.symm (convertEval_congr src dst hdst ha))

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
-- With exactly one NaN operand, the result is exactly the other operand.
example : Double.BinPermitted .fmin 0x7FF0000000000001#64 0x8000000000000000#64
    0x8000000000000000#64 := by decide
example : ¬ Double.BinPermitted .fmin 0x7FF0000000000001#64 0x8000000000000000#64
    0#64 := by decide

-- `-x` is exact: the negation of `+qNaN` is `−qNaN`, and no other NaN.
example : Double.UnPermitted .neg 0x7FF8000000000000#64 0xFFF8000000000000#64 := by decide
example : ¬ Double.UnPermitted .neg 0x7FF8000000000000#64 0x7FF8000000000000#64 := by decide
example : Single.UnPermitted .fabs 0xFF800001#32 0x7F800001#32 := by decide

-- Conversions: `(float)` of a signalling NaN permits a quiet NaN only.
example : Double.ToFloatPermitted 0x7FF0000000000001#64 0x7FC00000#32 := by decide
example : Double.ToFloatPermitted 0x7FF0000000000001#64 0xFFC00000#32 := by decide
example : ¬ Double.ToFloatPermitted 0x7FF0000000000001#64 0x7F800001#32 := by decide
example : Single.ToDoublePermitted 0x3F800000#32 0x3FF0000000000000#64 := by decide +kernel

-- `if` works on these predicates.
example : (if Double.BinPermitted .div 0#64 0#64 0xFFF8000000000000#64 then 1 else 0) = 1 := by
  decide

end C
end X86Float

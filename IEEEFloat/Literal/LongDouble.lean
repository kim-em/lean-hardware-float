/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Bridge

open IEEEFloat

@[expose] public section

/-!
# The `long double` signed parser, for any format

The bridge lemmas of `IEEEFloat/Literal/Bridge.lean` for the `long double`
parsers `parseSignedL` (which accept every suffix): the signed parser for a
format and C type (`signedLiteralL`), the retyping of a printed constant
with the `L` suffix, and the significant digits and magnitude of strings
with any suffix.  Used by the x87 printers (`X86Float/X87/Print.lean`) and
the binary128 printers (`AArch64Float/F128/Print.lean`).  Format-generic;
`X86Float.Literal` re-exports every name (`X86Float/Literal/LongDouble.lean`).
-/

namespace IEEEFloat.Literal.Bridge
open IEEEFloat.Literal Grammar RoundInterval

/-! ## The `long double` signed parser, for any format -/

/-- `signedLiteral` on `parseSignedL`, which accepts every suffix. -/
def signedLiteralL (f : Format) (ty : CType) (s : String) : Except ParseError (Bits f × Flags) := do
  let (neg, l) ← parseSignedL s
  if l.type = ty then
    let r := l.toBits f .nearestEven
    pure (if neg then Spec.neg f r.1 else r.1, r.2)
  else throw (.wrongType ty l.type)

theorem signedLiteralL_ok_iff (f : Format) (ty : CType) (s : String) (b : Bits f) (fl : Flags) :
    signedLiteralL f ty s = .ok (b, fl) ↔
      ∃ neg l, parseSignedL s = .ok (neg, l) ∧ l.type = ty ∧ b = readSigned f neg l.value ∧
        fl = (roundBits f .nearestEven l.value).2 := by
  unfold signedLiteralL
  cases hp : parseSignedL s with
  | error e => simp [bind, Except.bind]
  | ok p =>
    obtain ⟨neg, l⟩ := p
    simp only [bind, Except.bind, Except.ok.injEq, Prod.mk.injEq]
    by_cases ht : l.type = ty
    · simp only [ht, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, toBits_eq,
        readSigned]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨neg, l, ⟨rfl, rfl⟩, ht, h1.symm, h2.symm⟩
      · rintro ⟨neg', l', ⟨rfl, rfl⟩, _, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    · simp only [ht, ite_false, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq, false_iff]
      rintro ⟨neg', l', ⟨rfl, rfl⟩, h, _⟩; exact ht h

/-- A constant with no suffix, given the suffix `c`, is a constant of the
type `c` names, with the same kind and value. -/
theorem floatingConstant_retype {r : List Char} {k : Kind} {m : Nat} {e : Int}
    (h : FloatingConstant r k m e .none) {c : Char} {sfx : Suffix} (hc : SuffixOpt [c] sfx) :
    FloatingConstant (r ++ [c]) k m e sfx := by
  have nil : ∀ {sf : List Char}, SuffixOpt sf .none → sf = [] := by
    intro sf hs
    match sf with
    | [] => rfl
    | [_] => simp [SuffixOpt] at hs
    | _ :: _ :: _ => simp [SuffixOpt] at hs
  cases h with
  | decFrac h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.decFrac h1 h2 hc
  | decInt h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.decInt h1 h2 hc
  | hexFrac h0 h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.hexFrac h0 h1 h2 hc
  | hexInt h0 h1 h2 h3 =>
    rw [nil h3, List.append_nil]; exact FloatingConstant.hexInt h0 h1 h2 hc

theorem suffixOpt_L : SuffixOpt ['L'] CType.longDouble.toSuffix := by
  simp [SuffixOpt, CType.toSuffix]

/-! ## Significant digits of `long double` strings -/

/-- `decimalLiteral?` on `parseSignedL`: the sign and literal of an
optionally signed decimal floating constant with any suffix. -/
def decimalLiteralL? (s : String) : Option (Bool × IEEEFloat.Literal) :=
  match parseSignedL s with
  | .ok (neg, l) => if l.kind = .decimal then some (neg, l) else none
  | .error _ => none

/-- `sigDigits` for strings with any suffix, `l`/`L` included: the
significand's digits without leading or trailing zeros (at least one) of an
optionally signed decimal floating constant, `0` for any other string. -/
def sigDigitsL (s : String) : Nat :=
  match decimalLiteralL? s with
  | some (_, l) => sigDigitsNat l.mant
  | none => 0

/-- `decimalMagnitude` for strings with any suffix. -/
def decimalMagnitudeL (s : String) : Rat :=
  match decimalLiteralL? s with
  | some (_, l) => l.value
  | none => 0

theorem decimalLiteralL?_strip {s : String} {neg : Bool} {l : IEEEFloat.Literal}
    (h : decimalLiteralL? s = some (neg, l)) :
    parseSignedL s = .ok (neg, l) ∧ ∃ m e, sigDigitsL s = numDigits 10 m ∧
      decimalMagnitudeL s = decimalValue m e ∧ l.value = decimalValue m e := by
  unfold decimalLiteralL? at h
  split at h
  · rename_i neg' l' hp
    split at h
    · rename_i hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hval : l'.value = decimalValue l'.mant l'.exp := by
        unfold IEEEFloat.Literal.value; rw [hk]; rfl
      obtain ⟨s1, -, -⟩ := strip10_spec l'.mant l'.mant l'.exp (Nat.le_refl _)
      refine ⟨hp, (strip10 l'.mant l'.mant l'.exp).1, (strip10 l'.mant l'.mant l'.exp).2, ?_, ?_, ?_⟩
      · unfold sigDigitsL decimalLiteralL?; simp only [hp, hk, ite_true]
        unfold sigDigitsNat; rw [strip10_fst _ _ 0 l'.exp]
      · unfold decimalMagnitudeL decimalLiteralL?; simp only [hp, hk, ite_true]
        rw [hval]; exact s1.symm
      · rw [hval]; exact s1.symm
    · simp at h
  · simp at h

theorem signedLiteralL_decimal {f : Format} (hf : f.WF) {ty : CType} {s : String} {b : Bits f}
    {fl : Flags} (hs : signedLiteralL f ty s = .ok (b, fl)) (hd : (decimalLiteralL? s).isSome) :
    ∃ m e, sigDigitsL s = numDigits 10 m ∧ decimalMagnitudeL s = decimalValue m e ∧
      readSigned f b.sign (decimalValue m e) = b := by
  obtain ⟨⟨neg, l⟩, hdl⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨hp, m, e, h1, h2, h3⟩ := decimalLiteralL?_strip hdl
  obtain ⟨neg', l', hp', _, hb, _⟩ := (signedLiteralL_ok_iff _ _ _ _ _).1 hs
  rw [hp] at hp'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hp'
  obtain ⟨rfl, rfl⟩ := hp'
  rw [h3] at hb
  have hsg : b.sign = neg := by rw [hb]; exact readSigned_sign hf neg (decimalValue_nonneg m e)
  exact ⟨m, e, h1, h2, by rw [hsg]; exact hb.symm⟩

end IEEEFloat.Literal.Bridge

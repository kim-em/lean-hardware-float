/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Literal
public import X86Float.Literal.Bridge
public import IEEEFloat.Literal.ShortestFast
public import IEEEFloat.Theory.Explicit

open IEEEFloat

@[expose] public section

/-!
# x87 `long double` printing (milestone 20b)

Hex and shortest decimal printing of 80-bit encodings, as instances of the
generic printers at `Format.x87` (`IEEEFloat/Literal/HexPrint.lean`,
`IEEEFloat/Literal/Shortest.lean`).

* A canonical encoding prints as its `J`-dropped encoding of `Format.x87`.
  A pseudo-denormal prints as its value: the generic printers are given
  its operand (`XBits.operand`), the canonical normal with biased
  exponent 1 and the same sign and fraction, which has the same value.
* An unsupported encoding (unnormal, pseudo-infinity, pseudo-NaN) has no
  value.  It prints in the raw form `[-]x87:0xHHHHHHHHHHHHHHHHHHHH`: `-` iff
  the sign bit is set, then the 20 lower-case hex digits of the whole
  80-bit pattern (so the sign appears twice, once as `-` and once in the
  bits).  Both printers use it (`toShortestDecimal_unsupported`).
* `suffix := true` appends C's `L` to finite outputs, so that the string is
  a `long double` constant.  Infinities, NaNs (`inf`, `qnan:0xP`,
  `snan:0xP`) and the raw form are never suffixed, as in the generic printer.

Theorems:

* `parseHexOutput_toHexString`: the hex output parser recovers every
  canonical encoding and every unsupported encoding exactly, and the equal
  canonical normal for a pseudo-denormal.  `toShortestDecimal` prints an
  unsupported encoding in the same raw form, which the parser reads back
  exactly (`parseHexOutput_toShortestDecimal_unsupported`).
* Through the public parser `X87.ofSignedLiteral?`, on the `L`-suffixed
  strings: every canonical finite encoding is read back exactly
  (`ofSignedLiteral?_toShortestDecimal`, `ofSignedLiteral?_toHexString`),
  and a pseudo-denormal as the canonical normal of the same value
  (`…_pseudoDenormal`).
* Minimality and closeness among decimal strings accepted by
  `X87.ofSignedLiteral?` (`sigDigits_toShortestDecimal_le`,
  `toShortestDecimal_closest`), counted by `Literal.sigDigitsL`.

The compiled shortest printer runs the search on natural numbers
(`shortestCoreFast`, `toShortestDecimal_eq_impl`).
-/

namespace X86Float
namespace Literal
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

end Literal

namespace X87
open IEEEFloat.Literal Grammar RoundInterval

/-! ## The printers -/

/-- The `L` suffix of a finite output, when `suffix` is set. -/
def lSuffixChars (b : Bits fmt) (suffix : Bool) : List Char :=
  if suffix ∧ b.bexp ≠ fmt.maxBExp then ['L'] else []

/-- `x87:0x`, the prefix of the raw form. -/
def rawChars : List Char := ['x', '8', '7', ':', '0', 'x']

/-- The raw form of an encoding: `-` iff the sign bit is set, `x87:0x`, and
the 20 lower-case hex digits of the 80 bits. -/
def rawHexChars (x : F80) : List Char :=
  (if x.sign then ['-'] else []) ++ rawChars ++ (digitsW 16 20 x.toNat).map digitChar

/-- The hex printer on the operand `o` of `x` (`XBits.operand`: `x` without
`J` for a canonical encoding, the canonical normal of the same value for a
pseudo-denormal, none for an unsupported encoding), as characters.  (The
printers are stated over `x.operand` through such functions: the kernel
cannot unfold a `match` on `x.operand` at `Format.x87` for a variable `x`,
see `docs/SPEC.md` §23.) -/
def hexCharsOf (o : Option (Bits fmt × Bool)) (x : F80) (suffix : Bool) : List Char :=
  match o with
  | some (b, _) => Literal.toHexChars b ++ lSuffixChars b suffix
  | none => rawHexChars x

/-- The hex printer, as characters. -/
@[irreducible] def toHexChars (x : F80) (suffix : Bool) : List Char := hexCharsOf x.operand x suffix

/-- **Exact hex printing of an 80-bit encoding.**  A canonical or
pseudo-denormal encoding prints as `toHexString Format.x87` of its operand:
`[-]0x1.HHHp±D` (16 fraction digits at most), `[-]0x0.HHHp-16382`,
`[-]0x0p+0`, `[-]inf`, `[-]qnan:0xP`, `[-]snan:0xP`.  An unsupported
encoding prints as `[-]x87:0x` and its 20 hex digits (`rawHexChars`).
`suffix` appends `L` to finite outputs. -/
def toHexString (x : F80) (suffix : Bool := false) : String :=
  String.ofList (toHexChars x suffix)

/-- The shortest decimal printer on the operand `o` of `x`, as characters:
the generic shortest decimal of the operand, then `L` when `suffix` is
set; the raw form for an encoding without an operand. -/
def decCharsOf (o : Option (Bits fmt × Bool)) (x : F80) (suffix : Bool) : List Char :=
  match o with
  | some (b, _) => (toShortestDec b).render false ++ if suffix then ['L'] else []
  | none => rawHexChars x

/-- The shortest decimal printer, as characters. -/
@[irreducible] def toDecChars (x : F80) (suffix : Bool) : List Char := decCharsOf x.operand x suffix

/-- **Shortest decimal printing of an 80-bit encoding**: the generic
`toShortestDecimal Format.x87` of its operand (canonical encodings and
pseudo-denormals), followed by `L` when `suffix` is set.  An unsupported
encoding prints as the raw form `[-]x87:0x` and its 20 hex digits, as in
`toHexString`.  Meant for finite values; use `toHexString` for infinities
and NaNs. -/
def toShortestDecimal (x : F80) (suffix : Bool := false) : String :=
  String.ofList (toDecChars x suffix)

/-- `decCharsOf` with the search on natural numbers. -/
def decCharsOfFast (o : Option (Bits fmt × Bool)) (x : F80) (suffix : Bool) : List Char :=
  match o with
  | some (b, _) =>
    let r := shortestCoreFast b
    (⟨b.sign, r.1, r.2⟩ : Decimal).render false ++ if suffix then ['L'] else []
  | none => rawHexChars x

/-- `toShortestDecimal` with the search on natural numbers. -/
def toShortestDecimalImpl (x : F80) (suffix : Bool := false) : String :=
  String.ofList (decCharsOfFast x.operand x suffix)

theorem decCharsOfFast_eq (o : Option (Bits fmt × Bool)) (x : F80) (suffix : Bool) :
    decCharsOfFast o x suffix = decCharsOf o x suffix := by
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨b, d⟩ := p
    unfold decCharsOfFast decCharsOf toShortestDec
    dsimp only
    rw [shortestCoreFast_eq]

@[csimp] theorem toShortestDecimal_eq_impl : @toShortestDecimal = @toShortestDecimalImpl := by
  funext x suffix
  unfold toShortestDecimal toShortestDecimalImpl toDecChars
  rw [decCharsOfFast_eq]

/-! ## Operands -/

theorem operand_of_isCanonical {x : F80} (hc : x.isCanonical = true) :
    x.operand = some (x.dropJ, false) := by
  rw [XBits.operand_eq]; simp [hc]

theorem ofCanon_dropJ_of_isCanonical {x : F80} (hc : x.isCanonical = true) : ofCanon x.dropJ = x :=
  XBits.ofCanon_dropJ_of_isCanonical hc

theorem operand_of_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) :
    x.operand = some (Bits.ofFields x.sign 1 x.frac, true) :=
  (XBits.operand_eq_some_true_iff x _).2 ⟨h, rfl⟩

theorem ofCanon_pseudoDenormal (x : F80) : ofCanon (Bits.ofFields x.sign 1 x.frac) = x.pseudoNormal :=
  rfl

theorem bexp_pseudo (x : F80) : (Bits.ofFields x.sign 1 x.frac : Bits fmt).bexp = 1 :=
  Bits.bexp_ofFields (by decide) (Bits.frac_lt x.dropJ)

theorem toHexChars_of_operand {x : F80} {b : Bits fmt} {d : Bool} (h : x.operand = some (b, d))
    (suffix : Bool) : toHexChars x suffix = Literal.toHexChars b ++ lSuffixChars b suffix := by
  unfold toHexChars; rw [h]; rfl

/-- A pseudo-denormal prints as the canonical normal of the same value. -/
theorem toHexString_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) (suffix : Bool) :
    toHexString x suffix = toHexString x.pseudoNormal suffix := by
  unfold toHexString
  rw [toHexChars_of_operand (operand_of_pseudoDenormal h), XBits.pseudoNormal,
    toHexChars_of_operand (XBits.operand_ofCanon _)]

theorem toDecChars_of_operand {x : F80} {b : Bits fmt} {d : Bool} (h : x.operand = some (b, d))
    (suffix : Bool) :
    toDecChars x suffix = (toShortestDec b).render false ++ if suffix then ['L'] else [] := by
  unfold toDecChars; rw [h]; rfl

theorem toDecChars_of_operand_none {x : F80} (h : x.operand = none) (suffix : Bool) :
    toDecChars x suffix = rawHexChars x := by
  unfold toDecChars; rw [h]; rfl

theorem toShortestDecimal_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) (suffix : Bool) :
    toShortestDecimal x suffix = toShortestDecimal x.pseudoNormal suffix := by
  unfold toShortestDecimal
  rw [toDecChars_of_operand (operand_of_pseudoDenormal h), XBits.pseudoNormal,
    toDecChars_of_operand (XBits.operand_ofCanon _)]

/-! ## Hex round trip through the output parser -/

/-- The raw form: `-` exactly when the sign bit of the bits is set, then
`x87:0x` and exactly 20 hex digits, of an unsupported encoding. -/
def parseRaw (cs : List Char) : Option F80 :=
  let sb := splitSign cs
  if sb.2.take 6 = rawChars then
    let s := spanDigits 16 (sb.2.drop 6)
    if s.1.length = 20 ∧ s.2 = [] then
      let x : F80 := BitVec.ofNat (fmt.width + 1) (ofDigits 16 s.1)
      if x.sign = sb.1 ∧ x.cls.isUnsupported = true then some x else none
    else none
  else none

/-- Read back the output of `toHexString` (without the suffix): the generic
forms of `parseHexOutput Format.x87`, as canonical encodings, and the raw
form of an unsupported encoding. -/
def parseHexOutput (s : String) : Option F80 :=
  match Literal.parseHexOutput fmt s with
  | some b => some (ofCanon b)
  | none => parseRaw s.toList

theorem parseHexOutput_of_some {s : String} {b : Bits fmt} (h : Literal.parseHexOutput fmt s = some b) :
    parseHexOutput s = some (ofCanon b) := by
  unfold parseHexOutput
  split
  · rename_i b' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem parseHexOutput_of_none {s : String} (h : Literal.parseHexOutput fmt s = none) :
    parseHexOutput s = parseRaw s.toList := by
  unfold parseHexOutput
  split
  · rename_i b' h'; rw [h] at h'; cases h'
  · rfl

theorem toHexString_operand {x : F80} {b : Bits fmt} {d : Bool} (h : x.operand = some (b, d)) :
    toHexString x = Literal.toHexString fmt b := by
  unfold toHexString Literal.toHexString
  rw [toHexChars_of_operand h, hexSuffixChars_false]
  simp [lSuffixChars]

/-- **Hex round trip.**  For every encoding with an operand (canonical, or
a pseudo-denormal), the output parser returns the canonical encoding of the
operand. -/
theorem parseHexOutput_toHexString_operand {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) : parseHexOutput (toHexString x) = some (ofCanon b) := by
  rw [toHexString_operand h]
  exact parseHexOutput_of_some (Literal.parseHexOutput_toHexString Format.x87_wf b)

/-- **Hex round trip, canonical encodings**: the exact bits, for every
canonical encoding (finite, infinite, or NaN with any payload). -/
theorem parseHexOutput_toHexString {x : F80} (hc : x.isCanonical = true) :
    parseHexOutput (toHexString x) = some x := by
  rw [parseHexOutput_toHexString_operand (operand_of_isCanonical hc),
    ofCanon_dropJ_of_isCanonical hc]

theorem toHexChars_of_operand_none {x : F80} (h : x.operand = none) (suffix : Bool) :
    toHexChars x suffix = rawHexChars x := by
  unfold toHexChars; rw [h]; rfl

/-- The generic output parser rejects the raw form. -/
theorem parseHexChars_raw (neg : Bool) (rest : List Char) :
    parseHexChars fmt ((if neg then ['-'] else []) ++ rawChars ++ rest) = none := by
  cases neg <;>
    simp [parseHexChars, splitSign, parseSpecial, infChars, qnanChars, snanChars, rawChars,
      parseHexNum, parseHexBody]

theorem toNat_lt_16_pow (x : F80) : x.toNat < 16 ^ 20 := by
  have := x.isLt; exact Nat.lt_of_lt_of_le this (by decide)

theorem parseRaw_rawHexChars {x : F80} (hu : x.cls.isUnsupported = true) :
    parseRaw (rawHexChars x) = some x := by
  unfold parseRaw rawHexChars
  rw [List.append_assoc, show rawChars ++ (digitsW 16 20 x.toNat).map digitChar =
    'x' :: (['8', '7', ':', '0', 'x'] ++ (digitsW 16 20 x.toNat).map digitChar) from rfl,
    splitSign_signed _ _ _ (by decide),
    ← show rawChars ++ (digitsW 16 20 x.toNat).map digitChar =
    'x' :: (['8', '7', ':', '0', 'x'] ++ (digitsW 16 20 x.toNat).map digitChar) from rfl]
  dsimp only
  rw [List.take_left' (l₁ := rawChars) (i := 6) rfl, List.drop_left' (l₁ := rawChars) (i := 6) rfl, ← List.append_nil (List.map digitChar _),
    spanDigits_map (by decide) _ (digitsW_lt (by decide) _ _) [] trivial,
    length_digitsW, ofDigits_digitsW, Nat.mod_eq_of_lt (toNat_lt_16_pow x), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  simp [hu]

/-- **Hex round trip, unsupported encodings**: the exact bits, from the
raw form. -/
theorem parseHexOutput_toHexString_unsupported {x : F80} (hu : x.cls.isUnsupported = true) :
    parseHexOutput (toHexString x) = some x := by
  have e : toHexString x = String.ofList (rawHexChars x) := by
    unfold toHexString; rw [toHexChars_of_operand_none ((XBits.operand_eq_none_iff x).2 hu)]
  rw [e, parseHexOutput_of_none, String.toList_ofList]
  · exact parseRaw_rawHexChars hu
  · unfold Literal.parseHexOutput rawHexChars
    rw [String.toList_ofList, parseHexChars_raw]

/-- **Shortest decimal of an unsupported encoding**: the raw form, the same
string as `toHexString`, whatever `suffix` is. -/
theorem toShortestDecimal_unsupported {x : F80} (hu : x.cls.isUnsupported = true) (suffix : Bool) :
    toShortestDecimal x suffix = String.ofList (rawHexChars x) ∧
      toShortestDecimal x suffix = toHexString x := by
  have hn := (XBits.operand_eq_none_iff x).2 hu
  unfold toShortestDecimal toHexString
  rw [toDecChars_of_operand_none hn, toHexChars_of_operand_none hn]
  exact ⟨rfl, rfl⟩

/-- **Round trip of the shortest decimal printer, unsupported encodings**:
the output parser reads the exact bits back from the raw form. -/
theorem parseHexOutput_toShortestDecimal_unsupported {x : F80} (hu : x.cls.isUnsupported = true)
    (suffix : Bool) : parseHexOutput (toShortestDecimal x suffix) = some x := by
  rw [(toShortestDecimal_unsupported hu suffix).2]
  exact parseHexOutput_toHexString_unsupported hu

/-- **Hex round trip, every encoding.**  The output parser returns the bits
of every canonical and every unsupported encoding, and for a
pseudo-denormal the canonical normal of the same value. -/
theorem parseHexOutput_toHexString_eq (x : F80) :
    parseHexOutput (toHexString x) =
      some (if x.cls = .pseudoDenormal then x.pseudoNormal else x) := by
  by_cases hp : x.cls = .pseudoDenormal
  · simp only [hp, ↓reduceIte]; exact parseHexOutput_toHexString_operand (operand_of_pseudoDenormal hp)
  · simp only [hp, ↓reduceIte]
    by_cases hu : x.cls.isUnsupported = true
    · exact parseHexOutput_toHexString_unsupported hu
    · refine parseHexOutput_toHexString ((XBits.isCanonical_iff_cls x).2 ?_)
      revert hp hu
      cases x.cls <;> simp [XClass.isUnsupported]

/-- **Hex round trip, pseudo-denormals**: the canonical normal of the same
value. -/
theorem parseHexOutput_toHexString_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) :
    parseHexOutput (toHexString x) = some x.pseudoNormal ∧ x.pseudoNormal.toRat? = x.toRat? :=
  ⟨parseHexOutput_toHexString_operand (operand_of_pseudoDenormal h),
    (XBits.toRat?_pseudoDenormal h).symm⟩

/-! ## Round trips through the public parser -/

theorem ofSignedLiteral?_eq (s : String) :
    ofSignedLiteral? s = (Literal.signedLiteralL fmt .longDouble s).map fun p => (ofCanon p.1, p.2) := by
  unfold ofSignedLiteral? Literal.signedLiteralL
  cases parseSignedL s with
  | error e => rfl
  | ok p =>
    obtain ⟨neg, l⟩ := p
    by_cases ht : l.type = .longDouble <;> simp [ht, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw, Except.map]

theorem ofSignedLiteral?_ok {s : String} {b : Bits fmt} {fl : Flags}
    (h : Literal.signedLiteralL fmt .longDouble s = .ok (b, fl)) :
    ofSignedLiteral? s = .ok (ofCanon b, fl) := by
  rw [ofSignedLiteral?_eq, h]; rfl

theorem signedLiteralL_of_ofSignedLiteral? {s : String} {b : Bits fmt} {fl : Flags}
    (h : ofSignedLiteral? s = .ok (ofCanon b, fl)) :
    Literal.signedLiteralL fmt .longDouble s = .ok (b, fl) := by
  rw [ofSignedLiteral?_eq] at h
  cases h' : Literal.signedLiteralL fmt .longDouble s with
  | error e => rw [h'] at h; cases h
  | ok p =>
    obtain ⟨p1, p2⟩ := p
    rw [h'] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [XBits.ofCanon_injective h1, h2]

theorem parseSignedL_render (b : Bits fmt) :
    parseSignedL (String.ofList ((toShortestDec b).render false ++ ['L'])) =
      .ok ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, .longDouble⟩) := by
  obtain ⟨r, hr, hc⟩ := Literal.render_floatingConstant (toShortestDec b) false
  refine (parseSignedL_ok_iff _ _ _).2 ⟨_, r ++ ['L'], ?_, Literal.signOpt_ite _ _ rfl,
    Literal.floatingConstant_retype hc Literal.suffixOpt_L⟩
  rw [String.toList_ofList, hr]; simp

theorem toShortestDecimal_true {x : F80} {b : Bits fmt} {d : Bool} (h : x.operand = some (b, d)) :
    toShortestDecimal x true = String.ofList ((toShortestDec b).render false ++ ['L']) := by
  unfold toShortestDecimal; rw [toDecChars_of_operand h]; rfl

/-- The constant `parseSignedL` reads from the `L`-suffixed shortest
decimal string of an encoding with operand `b`. -/
theorem parseSignedL_toShortestDecimal {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    parseSignedL (toShortestDecimal x true) =
      .ok ((toShortestDec b).neg,
        ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, .longDouble⟩) := by
  rw [toShortestDecimal_true h]; exact parseSignedL_render _

/-- **Shortest decimal, public round trip**, for an encoding whose operand
`b` is finite: `X87.ofSignedLiteral?` reads the `L`-suffixed string as the
canonical encoding of `b`. -/
theorem ofSignedLiteral?_toShortestDecimal_operand {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) (hfin : b.bexp ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toShortestDecimal x true) = .ok (ofCanon b, fl) := by
  have hp := parseSignedL_toShortestDecimal h
  refine ⟨_, ofSignedLiteral?_ok ((Literal.signedLiteralL_ok_iff _ _ _ _ _).2
    ⟨_, _, hp, rfl, (readSigned_toShortestDec Format.x87_wf b hfin).symm, rfl⟩)⟩

/-- **Shortest decimal, public round trip, canonical encodings.**
`X87.ofSignedLiteral?` reads the `L`-suffixed shortest decimal string of
every canonical finite encoding (both zeros included) as exactly that
encoding. -/
theorem ofSignedLiteral?_toShortestDecimal {x : F80} (hc : x.isCanonical = true)
    (hfin : x.bexp ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toShortestDecimal x true) = .ok (x, fl) := by
  have := ofSignedLiteral?_toShortestDecimal_operand (operand_of_isCanonical hc) hfin
  rwa [ofCanon_dropJ_of_isCanonical hc] at this

/-- **Shortest decimal, public round trip, pseudo-denormals**: the string
reads back as the canonical normal of the same value. -/
theorem ofSignedLiteral?_toShortestDecimal_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) :
    (∃ fl, ofSignedLiteral? (toShortestDecimal x true) = .ok (x.pseudoNormal, fl)) ∧
      x.pseudoNormal.toRat? = x.toRat? :=
  ⟨ofSignedLiteral?_toShortestDecimal_operand (operand_of_pseudoDenormal h)
      (by rw [bexp_pseudo]; decide),
    (XBits.toRat?_pseudoDenormal h).symm⟩

/-- The constant `parseSignedL` reads from the `L`-suffixed hex string of
an encoding whose operand `b` is finite. -/
theorem parseSignedL_toHexString {x : F80} {b : Bits fmt} {d : Bool} (h : x.operand = some (b, d))
    (hfin : b.bexp ≠ fmt.maxBExp) :
    ∃ l, parseSignedL (toHexString x true) = .ok (b.sign, l) ∧ l.kind = .hex ∧
      l.type = .longDouble ∧ l.value = (toHexNum b).magnitude := by
  obtain ⟨r, m, e, hr, hc, hv⟩ :=
    Literal.hexRender_floatingConstant (toHexNum b) (toHexNum_lead_lt b) (toHexNum_frac_lt b) false
  refine ⟨⟨.hex, m, e, .longDouble⟩, (parseSignedL_ok_iff _ _ _).2 ⟨_, r ++ ['L'], ?_,
    Literal.signOpt_ite _ _ rfl, Literal.floatingConstant_retype hc Literal.suffixOpt_L⟩, rfl, rfl, hv⟩
  unfold toHexString
  rw [toHexChars_of_operand h, String.toList_ofList]
  unfold Literal.toHexChars lSuffixChars
  simp only [hfin, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
  have hn : (toHexNum b).neg = b.sign := rfl
  have hr' : (toHexNum b).render = (if b.sign then ['-'] else []) ++ r := by
    rw [← hn]; simpa using hr
  rw [hr', List.append_assoc]

/-- **Hex, public round trip**, for an encoding whose operand `b` is
finite. -/
theorem ofSignedLiteral?_toHexString_operand {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) (hfin : b.bexp ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toHexString x true) = .ok (ofCanon b, fl) := by
  obtain ⟨l, hp, _, ht, hv⟩ := parseSignedL_toHexString h hfin
  refine ⟨_, ofSignedLiteral?_ok ((Literal.signedLiteralL_ok_iff _ _ _ _ _).2
    ⟨_, l, hp, ht, ?_, rfl⟩)⟩
  rw [hv]; exact (readSigned_toHexNum Format.x87_wf b hfin).symm

/-- **Hex, public round trip, canonical encodings.**  `X87.ofSignedLiteral?`
reads the `L`-suffixed hex string of every canonical finite encoding (both
zeros included) as exactly that encoding. -/
theorem ofSignedLiteral?_toHexString {x : F80} (hc : x.isCanonical = true)
    (hfin : x.bexp ≠ fmt.maxBExp) :
    ∃ fl, ofSignedLiteral? (toHexString x true) = .ok (x, fl) := by
  have := ofSignedLiteral?_toHexString_operand (operand_of_isCanonical hc) hfin
  rwa [ofCanon_dropJ_of_isCanonical hc] at this

/-- **Hex, public round trip, pseudo-denormals**: the canonical normal of
the same value. -/
theorem ofSignedLiteral?_toHexString_pseudoDenormal {x : F80} (h : x.cls = .pseudoDenormal) :
    (∃ fl, ofSignedLiteral? (toHexString x true) = .ok (x.pseudoNormal, fl)) ∧
      x.pseudoNormal.toRat? = x.toRat? :=
  ⟨ofSignedLiteral?_toHexString_operand (operand_of_pseudoDenormal h)
      (by rw [bexp_pseudo]; decide),
    (XBits.toRat?_pseudoDenormal h).symm⟩

/-! ## Minimality and closeness -/

theorem decimalLiteralL?_render (b : Bits fmt) :
    Literal.decimalLiteralL? (String.ofList ((toShortestDec b).render false ++ ['L'])) =
      some ((toShortestDec b).neg, ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, .longDouble⟩) := by
  unfold Literal.decimalLiteralL?; rw [parseSignedL_render]; rfl

theorem sigDigitsL_render (b : Bits fmt) :
    Literal.sigDigitsL (String.ofList ((toShortestDec b).render false ++ ['L'])) =
      numDigits 10 (toShortestDec b).m := by
  unfold Literal.sigDigitsL; rw [decimalLiteralL?_render]
  simp only
  apply Literal.sigDigitsNat_of_mod
  by_cases h : (toShortestDec b).m = 0
  · exact .inl h
  · exact .inr ((toShortestDec_m Format.x87_wf _).2 h)

theorem decimalMagnitudeL_render (b : Bits fmt) :
    Literal.decimalMagnitudeL (String.ofList ((toShortestDec b).render false ++ ['L'])) =
      (toShortestDec b).magnitude := by
  unfold Literal.decimalMagnitudeL; rw [decimalLiteralL?_render]; rfl

theorem decimalLiteralL?_toShortestDecimal {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    Literal.decimalLiteralL? (toShortestDecimal x true) =
      some ((toShortestDec b).neg,
        ⟨.decimal, (toShortestDec b).m, (toShortestDec b).e, .longDouble⟩) := by
  rw [toShortestDecimal_true h]; exact decimalLiteralL?_render _

/-- The shortest decimal string has the significant digits of its
significand. -/
theorem sigDigitsL_toShortestDecimal {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    Literal.sigDigitsL (toShortestDecimal x true) = numDigits 10 (toShortestDec b).m := by
  rw [toShortestDecimal_true h]; exact sigDigitsL_render _

theorem decimalMagnitudeL_toShortestDecimal {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) :
    Literal.decimalMagnitudeL (toShortestDecimal x true) = (toShortestDec b).magnitude := by
  rw [toShortestDecimal_true h]; exact decimalMagnitudeL_render _

/-- **Minimality, public parser.**  For an encoding whose operand `b` is
finite (a canonical finite encoding, `b` its `J`-dropped bits, or a
pseudo-denormal, `b` its normal), every optionally signed decimal string
that `X87.ofSignedLiteral?` reads as `ofCanon b` has at least as many
significant digits (`Literal.sigDigitsL`) as the shortest decimal
string. -/
theorem sigDigits_toShortestDecimal_le {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) (hfin : b.bexp ≠ fmt.maxBExp) {s : String} {fl : Flags}
    (hs : ofSignedLiteral? s = .ok (ofCanon b, fl)) (hd : (Literal.decimalLiteralL? s).isSome) :
    Literal.sigDigitsL (toShortestDecimal x true) ≤ Literal.sigDigitsL s := by
  obtain ⟨m, e, h1, -, h3⟩ :=
    Literal.signedLiteralL_decimal Format.x87_wf (signedLiteralL_of_ofSignedLiteral? hs) hd
  rw [sigDigitsL_toShortestDecimal h, h1]
  exact toShortestDec_minimal Format.x87_wf b hfin m e h3

/-- **Closeness, public parser, with the tie rule.**  Among optionally
signed decimal strings that `X87.ofSignedLiteral?` reads as `ofCanon b` and
that have at most as many significant digits, the shortest decimal string
has the exact magnitude closest to `|b|` (`magnitude b`); an equally close
string of a different value is only possible when the output is an even
multiple of `10^(decExp |b| - k + 1)`, `k` its number of significant
digits. -/
theorem toShortestDecimal_closest {x : F80} {b : Bits fmt} {d : Bool}
    (h : x.operand = some (b, d)) (hfin : b.bexp ≠ fmt.maxBExp) {s : String} {fl : Flags}
    (hs : ofSignedLiteral? s = .ok (ofCanon b, fl)) (hd : (Literal.decimalLiteralL? s).isSome)
    (hk : Literal.sigDigitsL s ≤ Literal.sigDigitsL (toShortestDecimal x true)) :
    absDiff (Literal.decimalMagnitudeL (toShortestDecimal x true)) (magnitude b) ≤
        absDiff (Literal.decimalMagnitudeL s) (magnitude b) ∧
      (absDiff (Literal.decimalMagnitudeL s) (magnitude b) =
          absDiff (Literal.decimalMagnitudeL (toShortestDecimal x true)) (magnitude b) →
        Literal.decimalMagnitudeL s ≠ Literal.decimalMagnitudeL (toShortestDecimal x true) →
        ∃ c : Nat, c % 2 = 0 ∧ Literal.decimalMagnitudeL (toShortestDecimal x true) =
          (c : Rat) * 10 ^ (decExp (magnitude b) - Literal.sigDigitsL (toShortestDecimal x true) + 1)) := by
  obtain ⟨m, e, h1, h2, h3⟩ :=
    Literal.signedLiteralL_decimal Format.x87_wf (signedLiteralL_of_ofSignedLiteral? hs) hd
  rw [sigDigitsL_toShortestDecimal h, h1] at hk
  rw [sigDigitsL_toShortestDecimal h, decimalMagnitudeL_toShortestDecimal h, h2]
  exact toShortestDec_closest Format.x87_wf b hfin m e hk h3

/-- **Minimality, canonical encodings.** -/
theorem sigDigits_toShortestDecimal_le_canonical {x : F80} (hc : x.isCanonical = true)
    (hfin : x.bexp ≠ fmt.maxBExp) {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (x, fl))
    (hd : (Literal.decimalLiteralL? s).isSome) :
    Literal.sigDigitsL (toShortestDecimal x true) ≤ Literal.sigDigitsL s := by
  rw [← ofCanon_dropJ_of_isCanonical hc] at hs
  exact sigDigits_toShortestDecimal_le (operand_of_isCanonical hc) hfin hs hd

/-- **Closeness, canonical encodings**, with `|x|` the magnitude of the
`J`-dropped encoding. -/
theorem toShortestDecimal_closest_canonical {x : F80} (hc : x.isCanonical = true)
    (hfin : x.bexp ≠ fmt.maxBExp) {s : String} {fl : Flags} (hs : ofSignedLiteral? s = .ok (x, fl))
    (hd : (Literal.decimalLiteralL? s).isSome)
    (hk : Literal.sigDigitsL s ≤ Literal.sigDigitsL (toShortestDecimal x true)) :
    absDiff (Literal.decimalMagnitudeL (toShortestDecimal x true)) (magnitude x.dropJ) ≤
        absDiff (Literal.decimalMagnitudeL s) (magnitude x.dropJ) ∧
      (absDiff (Literal.decimalMagnitudeL s) (magnitude x.dropJ) =
          absDiff (Literal.decimalMagnitudeL (toShortestDecimal x true)) (magnitude x.dropJ) →
        Literal.decimalMagnitudeL s ≠ Literal.decimalMagnitudeL (toShortestDecimal x true) →
        ∃ c : Nat, c % 2 = 0 ∧ Literal.decimalMagnitudeL (toShortestDecimal x true) =
          (c : Rat) * 10 ^ (decExp (magnitude x.dropJ) -
            Literal.sigDigitsL (toShortestDecimal x true) + 1)) := by
  rw [← ofCanon_dropJ_of_isCanonical hc] at hs
  exact toShortestDecimal_closest (operand_of_isCanonical hc) hfin hs hd hk

end X87
end X86Float

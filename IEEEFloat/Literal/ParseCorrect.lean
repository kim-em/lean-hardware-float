/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import IEEEFloat.Literal.Parse

@[expose] public section

/-!
# Correctness of the C11 floating-constant parser

`parseCFloat` accepts exactly the strings described by the declarative
grammar `IEEEFloat.Grammar.FloatingConstant` (with suffix none/`f`/`F`), and
returns exactly the attributes the grammar assigns; an `l`/`L` suffix on a
valid constant, and nothing else, gives `ParseError.longDouble`.
`parseCFloatL` and `parseSignedL`, for the long double entry points, accept
every suffix.
-/

namespace IEEEFloat

open Grammar

namespace Grammar

end Grammar

namespace Parse

/-- `r` does not start with a base-`b` digit. -/
def NoDigitHead (b : Nat) : List Char → Prop
  | [] => True
  | c :: _ => isDigit b c = false

theorem ne_of_isDigit {b : Nat} {c d : Char} (h : isDigit b c = true) (hd : isDigit b d = false) :
    c ≠ d := by
  rintro rfl; simp_all

theorem isDigit_dot (b : Nat) : isDigit b '.' = false := by
  unfold isDigit; split <;> decide

theorem isDigit_plus (b : Nat) : isDigit b '+' = false := by
  unfold isDigit; split <;> decide

theorem isDigit_minus (b : Nat) : isDigit b '-' = false := by
  unfold isDigit; split <;> decide

theorem isDigit_x (b : Nat) : isDigit b 'x' = false := by
  unfold isDigit; split <;> decide

theorem isDigit_X (b : Nat) : isDigit b 'X' = false := by
  unfold isDigit; split <;> decide

theorem foldl_step (b : Nat) (xs ds : List Char) :
    ds.foldl (step b) (numeral b xs) = numeral b (xs ++ ds) := by
  simp [numeral, List.foldl_append]; rfl

theorem foldl_step_zero (b : Nat) (ds : List Char) :
    ds.foldl (step b) 0 = numeral b ds := rfl

/-! ### Digit scanning -/

theorem scanDigits_append (b : Nat) (ds r : List Char) (acc n : Nat)
    (hds : ∀ c ∈ ds, isDigit b c = true) (hr : NoDigitHead b r) :
    scanDigits b (ds ++ r) acc n = (ds.foldl (step b) acc, n + ds.length, r) := by
  induction ds generalizing acc n with
  | nil =>
    cases r with
    | nil => simp [scanDigits]
    | cons c t => simp [NoDigitHead] at hr; simp [scanDigits, hr]
  | cons d ds ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hds
    simp only [List.cons_append, scanDigits, hds.1, ite_true, List.foldl_cons, List.length_cons]
    rw [ih _ _ hds.2]; simp; lia

theorem scanDigits_split (b : Nat) (cs : List Char) (acc n : Nat) :
    ∃ ds r, cs = ds ++ r ∧ (∀ c ∈ ds, isDigit b c = true) ∧ NoDigitHead b r ∧
      scanDigits b cs acc n = (ds.foldl (step b) acc, n + ds.length, r) := by
  induction cs generalizing acc n with
  | nil => exact ⟨[], [], rfl, by simp, trivial, rfl⟩
  | cons c cs ih =>
    cases hc : isDigit b c with
    | false => exact ⟨[], c :: cs, rfl, by simp, hc, by simp [scanDigits, hc]⟩
    | true =>
      obtain ⟨ds, r, rfl, hds, hr, heq⟩ := ih (step b acc c) (n + 1)
      refine ⟨c :: ds, r, rfl, ?_, hr, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hc, hds⟩
      · simp only [scanDigits, hc, ite_true, heq, List.foldl_cons, List.length_cons]; simp; lia

/-! ### The significand -/

theorem scanBody_frac (b : Nat) (ip fp r : List Char) (hip : DigitSeqOpt b ip)
    (hfp : DigitSeqOpt b fp) (hr : NoDigitHead b r) :
    scanBody b (ip ++ '.' :: (fp ++ r)) = (numeral b (ip ++ fp), ip.length, fp.length, true, r) := by
  unfold scanBody
  rw [scanDigits_append b ip _ 0 0 hip (by simp [NoDigitHead, isDigit_dot])]
  simp only
  rw [scanDigits_append b fp r _ 0 hfp hr, foldl_step_zero, foldl_step]
  simp

theorem scanBody_int (b : Nat) (ds r : List Char) (hds : DigitSeqOpt b ds)
    (hr : NoDigitHead b r) (hdot : ∀ t, r ≠ '.' :: t) :
    scanBody b (ds ++ r) = (numeral b ds, ds.length, 0, false, r) := by
  unfold scanBody
  rw [scanDigits_append b ds r 0 0 hds hr]
  split
  · rename_i h; simp at h; exact absurd h.2.2 (hdot _)
  · simp_all [foldl_step_zero]

theorem scanBody_sound {b : Nat} {cs : List Char} {v ni nf : Nat} {dot : Bool} {r : List Char}
    (h : scanBody b cs = (v, ni, nf, dot, r)) :
    (dot = true ∧ ∃ ip fp, cs = ip ++ '.' :: (fp ++ r) ∧ DigitSeqOpt b ip ∧ DigitSeqOpt b fp ∧
        NoDigitHead b r ∧ v = numeral b (ip ++ fp) ∧ ni = ip.length ∧ nf = fp.length) ∨
    (dot = false ∧ ∃ ds, cs = ds ++ r ∧ DigitSeqOpt b ds ∧ NoDigitHead b r ∧
        v = numeral b ds ∧ ni = ds.length ∧ nf = 0) := by
  obtain ⟨ip, r0, rfl, hip, hr0, heq⟩ := scanDigits_split b cs 0 0
  unfold scanBody at h
  rw [heq] at h
  cases r0 with
  | nil =>
    simp at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact Or.inr ⟨rfl, ip, by simp, hip, hr0, rfl, by simp, rfl⟩
  | cons c r' =>
    by_cases hc : c = '.'
    · subst hc
      obtain ⟨fp, r2, rfl, hfp, hr2, heq2⟩ := scanDigits_split b r' (ip.foldl (step b) 0) 0
      simp only [heq2] at h
      simp at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      left
      refine ⟨rfl, ip, fp, rfl, hip, hfp, hr2, ?_, rfl, by simp⟩
      rw [foldl_step_zero, foldl_step]
    · simp [hc] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, ip, rfl, hip, hr0, rfl, by simp, rfl⟩

/-! ### Signs and exponents -/

/-- `r` does not start with a sign. -/
def NoSignHead : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '+' ∧ c ≠ '-'

theorem scanSign_sound {cs r : List Char} {neg : Bool} (h : scanSign cs = (neg, r)) :
    ∃ sg, cs = sg ++ r ∧ SignOpt sg neg := by
  cases cs with
  | nil => simp [scanSign] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], rfl, by simp [SignOpt]⟩
  | cons c t =>
    simp only [scanSign] at h
    by_cases hp : c = '+'
    · subst hp; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨['+'], rfl, by simp [SignOpt]⟩
    · by_cases hm : c = '-'
      · subst hm; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨['-'], rfl, by simp [SignOpt]⟩
      · simp [hp, hm] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], rfl, by simp [SignOpt]⟩

theorem scanSign_complete {sg r : List Char} {neg : Bool} (hsg : SignOpt sg neg)
    (hr : NoSignHead r) : scanSign (sg ++ r) = (neg, r) := by
  rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases r with
    | nil => rfl
    | cons c t => simp [NoSignHead] at hr; simp [scanSign, hr.1, hr.2]
  · simp [scanSign]
  · simp [scanSign]

theorem noSignHead_of_digits {b : Nat} {ds r : List Char} (hds : DigitSeq b ds) :
    NoSignHead (ds ++ r) := by
  obtain ⟨hne, hd⟩ := hds
  cases ds with
  | nil => exact absurd rfl hne
  | cons d t =>
    have := hd d (by simp)
    exact ⟨ne_of_isDigit this (isDigit_plus b), ne_of_isDigit this (isDigit_minus b)⟩

theorem scanExp_sound {L cs r : List Char} {x : Int} (h : scanExp L cs = some (x, r)) :
    ∃ ex, cs = ex ++ r ∧ ExpPart L ex x ∧ NoDigitHead 10 r := by
  cases cs with
  | nil => simp [scanExp] at h
  | cons c t =>
    simp only [scanExp] at h
    split at h
    · rename_i hc
      rcases hs : scanSign t with ⟨neg, t'⟩
      rw [hs] at h
      obtain ⟨sg, rfl, hsg⟩ := scanSign_sound hs
      obtain ⟨ds, r', rfl, hds, hr, heq⟩ := scanDigits_split 10 t' 0 0
      simp only [heq] at h
      split at h
      · simp at h
      · rename_i hn
        simp at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨c :: (sg ++ ds), by simp, ⟨c, sg, ds, neg, rfl, hc, hsg, ⟨?_, hds⟩, rfl⟩, hr⟩
        rintro rfl; simp at hn
    · simp at h

theorem scanExp_complete {L ex r : List Char} {x : Int} (hex : ExpPart L ex x)
    (hr : NoDigitHead 10 r) : scanExp L (ex ++ r) = some (x, r) := by
  obtain ⟨c, sg, ds, neg, rfl, hc, hsg, hds, rfl⟩ := hex
  simp only [List.cons_append, scanExp, hc, ite_true, List.append_assoc]
  rw [scanSign_complete hsg (noSignHead_of_digits hds)]
  simp only
  rw [scanDigits_append 10 ds r 0 0 hds.2 hr]
  have : ds.length ≠ 0 := by intro h; exact hds.1 (List.length_eq_zero_iff.mp h)
  simp [this, foldl_step_zero]

/-! ### Suffixes -/

theorem suffixOpt_cases {sf : List Char} {sfx : Suffix} (h : SuffixOpt sf sfx) :
    sf = [] ∨ ∃ c, sf = [c] ∧ (c = 'f' ∨ c = 'F' ∨ c = 'l' ∨ c = 'L') := by
  match sf, sfx, h with
  | [], _, _ => exact Or.inl rfl
  | [c], .float, h => right; simp [SuffixOpt] at h; exact ⟨c, rfl, by grind⟩
  | [c], .long, h => right; simp [SuffixOpt] at h; exact ⟨c, rfl, by grind⟩
  | [_], .none, h => simp [SuffixOpt] at h
  | _ :: _ :: _, sfx, h => cases sfx <;> simp [SuffixOpt] at h

theorem scanSuffix_ok (r : List Char) (ty : CType) :
    scanSuffix r = .ok ty ↔ SuffixOpt r ty.toSuffix ∧ ty ≠ .longDouble := by
  match r with
  | [] => cases ty <;> simp [scanSuffix, SuffixOpt, CType.toSuffix]
  | [c] =>
    cases ty <;> simp only [scanSuffix, SuffixOpt, CType.toSuffix] <;> split <;> (try split) <;>
      simp_all
  | _ :: _ :: _ => cases ty <;> simp [scanSuffix, SuffixOpt]

theorem scanSuffixL_ok (r : List Char) (ty : CType) :
    scanSuffixL r = .ok ty ↔ SuffixOpt r ty.toSuffix := by
  match r with
  | [] => cases ty <;> simp [scanSuffixL, SuffixOpt, CType.toSuffix]
  | [c] =>
    cases ty <;> simp only [scanSuffixL, SuffixOpt, CType.toSuffix] <;> split <;> (try split) <;>
      simp_all <;> grind
  | _ :: _ :: _ => cases ty <;> simp [scanSuffixL, SuffixOpt]

theorem scanSuffix_long (r : List Char) :
    scanSuffix r = .error .longDouble ↔ SuffixOpt r .long := by
  match r with
  | [] => simp [scanSuffix, SuffixOpt]
  | [c] => simp only [scanSuffix, SuffixOpt]; split <;> (try split) <;> grind
  | _ :: _ :: _ => simp [scanSuffix, SuffixOpt]

/-! ### Soundness -/

theorem decimal_sound {cs r : List Char} {k : Kind} {m : Nat} {e : Int} {sfx : Suffix}
    (h : decimal cs = .ok (k, m, e, r)) (hsf : SuffixOpt r sfx) :
    FloatingConstant cs k m e sfx := by
  unfold decimal at h
  rcases hb : scanBody 10 cs with ⟨m', ni, nf, dot, r0⟩
  rw [hb] at h
  simp only at h
  split at h
  · simp at h
  · rename_i hn
    split at h
    · rename_i x r' hx
      simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨ex, rfl, hex, -⟩ := scanExp_sound hx
      rcases scanBody_sound hb with
        ⟨-, ip, fp, rfl, hip, hfp, -, rfl, rfl, rfl⟩ | ⟨-, ds, rfl, hds, -, rfl, rfl, rfl⟩
      · rw [show ∀ a b c d : List Char, a ++ '.' :: (b ++ (c ++ d)) = (a ++ '.' :: b) ++ c ++ d
          by simp]
        refine .decFrac ⟨rfl, hip, hfp, ?_⟩ (Or.inr hex) hsf
        by_cases hi : ip = [] <;> simp_all
      · have hne : ds ≠ [] := by rintro rfl; simp at hn
        simpa [List.append_assoc] using FloatingConstant.decInt ⟨hne, hds⟩ hex hsf
    · split at h
      · rename_i hdot
        simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rcases scanBody_sound hb with
          ⟨-, ip, fp, rfl, hip, hfp, -, rfl, rfl, rfl⟩ | ⟨h1, -⟩
        · rw [show ∀ a b d : List Char, a ++ '.' :: (b ++ d) = (a ++ '.' :: b) ++ [] ++ d
            by simp]
          have := FloatingConstant.decFrac (ip := ip) (fp := fp) ⟨rfl, hip, hfp, ?_⟩
            (Or.inl ⟨rfl, rfl⟩) hsf
          · simpa using this
          · by_cases hi : ip = [] <;> simp_all
        · simp_all
      · simp at h

theorem hex_sound {pre cs r : List Char} {k : Kind} {m : Nat} {e : Int} {sfx : Suffix}
    (hpre : pre = ['0', 'x'] ∨ pre = ['0', 'X'])
    (h : hex cs = .ok (k, m, e, r)) (hsf : SuffixOpt r sfx) :
    FloatingConstant (pre ++ cs) k m e sfx := by
  unfold hex at h
  rcases hb : scanBody 16 cs with ⟨m', ni, nf, dot, r0⟩
  rw [hb] at h
  simp only at h
  split at h
  · simp at h
  · rename_i hn
    split at h
    · rename_i x r' hx
      simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨ex, rfl, hex, -⟩ := scanExp_sound hx
      rcases scanBody_sound hb with
        ⟨-, ip, fp, rfl, hip, hfp, -, rfl, rfl, rfl⟩ | ⟨-, ds, rfl, hds, -, rfl, rfl, rfl⟩
      · rw [show ∀ p a b c d : List Char,
            p ++ (a ++ '.' :: (b ++ (c ++ d))) = p ++ (a ++ '.' :: b) ++ c ++ d by simp]
        refine .hexFrac hpre ⟨rfl, hip, hfp, ?_⟩ hex hsf
        by_cases hi : ip = [] <;> simp_all
      · have hne : ds ≠ [] := by rintro rfl; simp at hn
        simpa [List.append_assoc] using FloatingConstant.hexInt hpre ⟨hne, hds⟩ hex hsf
    · simp at h

theorem isHexPrefix_true {cs : List Char} (h : isHexPrefix cs = true) :
    ∃ pre, (pre = ['0', 'x'] ∨ pre = ['0', 'X']) ∧ cs = pre ++ cs.drop 2 := by
  match cs, h with
  | c :: x :: t, h =>
    simp [isHexPrefix] at h
    obtain ⟨rfl, rfl | rfl⟩ := h
    · exact ⟨['0', 'x'], by simp⟩
    · exact ⟨['0', 'X'], by simp⟩

theorem core_sound {cs r : List Char} {k : Kind} {m : Nat} {e : Int} {sfx : Suffix}
    (h : core cs = .ok (k, m, e, r)) (hsf : SuffixOpt r sfx) :
    FloatingConstant cs k m e sfx := by
  unfold core at h
  split at h
  · rename_i hp
    obtain ⟨pre, hpre, hcs⟩ := isHexPrefix_true hp
    rw [hcs]; exact hex_sound hpre h hsf
  · exact decimal_sound h hsf

/-! ### Completeness -/

theorem noDigitHead_suffix {sf : List Char} {sfx : Suffix} (h : SuffixOpt sf sfx) :
    NoDigitHead 10 sf := by
  rcases suffixOpt_cases h with rfl | ⟨c, rfl, hc⟩
  · trivial
  · rcases hc with rfl | rfl | rfl | rfl <;> simp only [NoDigitHead] <;> decide

theorem scanExp_suffix {sf : List Char} {sfx : Suffix} (h : SuffixOpt sf sfx) :
    scanExp ['e', 'E'] sf = none := by
  rcases suffixOpt_cases h with rfl | ⟨c, rfl, hc⟩
  · rfl
  · rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem expPart_head {L ex : List Char} {x : Int} (h : ExpPart L ex x) :
    ∃ c t, ex = c :: t ∧ c ∈ L := by
  obtain ⟨c, sg, ds, neg, rfl, hc, -⟩ := h
  exact ⟨c, _, rfl, hc⟩

theorem noX_digits {b : Nat} {ds : List Char} (h : DigitSeqOpt b ds) :
    ∀ c ∈ ds, c ≠ 'x' ∧ c ≠ 'X' := fun c hc =>
  ⟨ne_of_isDigit (h c hc) (isDigit_x b), ne_of_isDigit (h c hc) (isDigit_X b)⟩

theorem noX_exp {ex : List Char} {x : Int} (h : ExpPart ['e', 'E'] ex x) :
    ∀ c ∈ ex, c ≠ 'x' ∧ c ≠ 'X' := by
  obtain ⟨c, sg, ds, neg, rfl, hc, hsg, hds, -⟩ := h
  intro d hd
  simp only [List.mem_cons, List.mem_append] at hd
  rcases hd with rfl | hd | hd
  · simp at hc; rcases hc with rfl | rfl <;> decide
  · rcases hsg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hd <;> subst hd <;> decide
  · exact noX_digits hds.2 d hd

theorem noX_suffix {sf : List Char} {sfx : Suffix} (h : SuffixOpt sf sfx) :
    ∀ c ∈ sf, c ≠ 'x' ∧ c ≠ 'X' := by
  rcases suffixOpt_cases h with rfl | ⟨c, rfl, hc⟩
  · simp
  · intro d hd; simp at hd; subst hd; rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem isHexPrefix_false {s : List Char} (h : ∀ c ∈ s, c ≠ 'x' ∧ c ≠ 'X') :
    isHexPrefix s = false := by
  match s, h with
  | [], _ => rfl
  | [_], _ => rfl
  | c :: x :: t, h =>
    have := h x (by simp)
    simp [isHexPrefix, this.1, this.2]

theorem core_complete {s : List Char} {k : Kind} {m : Nat} {e : Int} {sfx : Suffix}
    (h : FloatingConstant s k m e sfx) : ∃ r, core s = .ok (k, m, e, r) ∧ SuffixOpt r sfx := by
  cases h with
  | @decFrac fc ip fp ex sf x _ hfc hep hsf =>
    obtain ⟨rfl, hip, hfp, hne⟩ := hfc
    refine ⟨sf, ?_, hsf⟩
    have hx : isHexPrefix (ip ++ '.' :: fp ++ ex ++ sf) = false := by
      apply isHexPrefix_false
      intro c hc
      simp only [List.mem_append, List.mem_cons] at hc
      rcases hc with ((hc | rfl | hc) | hc) | hc
      · exact noX_digits hip c hc
      · decide
      · exact noX_digits hfp c hc
      · rcases hep with ⟨rfl, -⟩ | hep
        · simp at hc
        · exact noX_exp hep c hc
      · exact noX_suffix hsf c hc
    simp only [core, hx]
    rw [show ∀ a b c d : List Char, a ++ '.' :: b ++ c ++ d = a ++ '.' :: (b ++ (c ++ d))
      by simp]
    have hlen : ip.length + fp.length ≠ 0 := by
      rcases hne with h | h <;> simp_all
    rcases hep with ⟨rfl, rfl⟩ | hep
    · rw [List.nil_append, decimal, scanBody_frac 10 ip fp sf hip hfp (noDigitHead_suffix hsf)]
      simp only []; simp only [hlen, ↓reduceIte]; simp [scanExp_suffix hsf]
    · obtain ⟨c, t, rfl, hc⟩ := expPart_head hep
      have hnd : NoDigitHead 10 (c :: t ++ sf) := by
        simp at hc; rcases hc with rfl | rfl <;> simp only [List.cons_append, NoDigitHead] <;> decide
      rw [decimal, scanBody_frac 10 ip fp _ hip hfp hnd]
      have hse := scanExp_complete hep (noDigitHead_suffix hsf)
      simp only [List.cons_append] at hse ⊢
      simp only [hlen, ↓reduceIte]
      simp [hse]
  | @decInt ds ex sf x _ hds hep hsf =>
    refine ⟨sf, ?_, hsf⟩
    have hx : isHexPrefix (ds ++ ex ++ sf) = false := by
      apply isHexPrefix_false
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · exact noX_digits hds.2 c hc
      · exact noX_exp hep c hc
      · exact noX_suffix hsf c hc
    simp only [core, hx]
    simp only [Bool.false_eq_true, ite_false, List.append_assoc]
    obtain ⟨c, t, rfl, hc⟩ := expPart_head hep
    have hnd : NoDigitHead 10 (c :: t ++ sf) := by
      simp at hc; rcases hc with rfl | rfl <;> simp only [List.cons_append, NoDigitHead] <;> decide
    have hnd' : ∀ u, c :: t ++ sf ≠ '.' :: u := by
      simp at hc; rcases hc with rfl | rfl <;> simp
    have hlen : ds.length ≠ 0 := by
      intro h; exact hds.1 (List.length_eq_zero_iff.mp h)
    rw [decimal, scanBody_int 10 ds _ hds.2 hnd hnd']
    have hse := scanExp_complete hep (noDigitHead_suffix hsf)
    simp only [List.cons_append, Nat.add_zero] at hse ⊢
    simp only [hlen, ↓reduceIte]
    simp [hse]
  | @hexFrac pre fc ip fp ex sf x _ hpre hfc hep hsf =>
    obtain ⟨rfl, hip, hfp, hne⟩ := hfc
    refine ⟨sf, ?_, hsf⟩
    have hlen : ip.length + fp.length ≠ 0 := by
      rcases hne with h | h <;> simp_all
    obtain ⟨c, t, rfl, hc⟩ := expPart_head hep
    have hnd : NoDigitHead 16 (c :: t ++ sf) := by
      simp at hc; rcases hc with rfl | rfl <;> simp only [List.cons_append, NoDigitHead] <;> decide
    rcases hpre with rfl | rfl <;>
    · simp only [core, isHexPrefix, List.cons_append, List.nil_append, List.drop_succ_cons,
        List.drop_zero]
      simp only [Bool.and_self, Bool.or_true, Bool.true_or, decide_true, ite_true]
      rw [show ∀ a b c d : List Char, a ++ '.' :: b ++ c ++ d = a ++ '.' :: (b ++ (c ++ d))
        by simp]
      rw [Parse.hex, scanBody_frac 16 ip fp _ hip hfp hnd]
      have hse := scanExp_complete hep (noDigitHead_suffix hsf)
      simp only [List.cons_append] at hse ⊢
      simp only [hlen, ↓reduceIte]
      simp [hse]
  | @hexInt pre ds ex sf x _ hpre hds hep hsf =>
    refine ⟨sf, ?_, hsf⟩
    have hlen : ds.length ≠ 0 := by
      intro h; exact hds.1 (List.length_eq_zero_iff.mp h)
    obtain ⟨c, t, rfl, hc⟩ := expPart_head hep
    have hnd : NoDigitHead 16 (c :: t ++ sf) := by
      simp at hc; rcases hc with rfl | rfl <;> simp only [List.cons_append, NoDigitHead] <;> decide
    have hnd' : ∀ u, c :: t ++ sf ≠ '.' :: u := by
      simp at hc; rcases hc with rfl | rfl <;> simp
    rcases hpre with rfl | rfl <;>
    · simp only [core, isHexPrefix, List.cons_append, List.nil_append, List.drop_succ_cons,
        List.drop_zero]
      simp only [Bool.and_self, Bool.or_true, Bool.true_or, decide_true, ite_true]
      rw [List.append_assoc, Parse.hex, scanBody_int 16 ds _ hds.2 hnd hnd']
      have hse := scanExp_complete hep (noDigitHead_suffix hsf)
      simp only [List.cons_append, Nat.add_zero] at hse ⊢
      simp only [hlen, ↓reduceIte]
      simp [hse]

theorem core_iff (s : List Char) (k : Kind) (m : Nat) (e : Int) (sfx : Suffix) :
    FloatingConstant s k m e sfx ↔ ∃ r, core s = .ok (k, m, e, r) ∧ SuffixOpt r sfx :=
  ⟨core_complete, fun ⟨_, h, hsf⟩ => core_sound h hsf⟩

theorem noSignHead_append {b : Nat} {ds r : List Char} (hds : DigitSeqOpt b ds)
    (hr : NoSignHead r) : NoSignHead (ds ++ r) := by
  cases ds with
  | nil => exact hr
  | cons d t =>
    have := hds d (by simp)
    exact ⟨ne_of_isDigit this (isDigit_plus b), ne_of_isDigit this (isDigit_minus b)⟩

/-- A floating constant never begins with a sign. -/
theorem noSignHead_of_floatingConstant {s : List Char} {k : Kind} {m : Nat} {e : Int}
    {sfx : Suffix} (h : FloatingConstant s k m e sfx) : NoSignHead s := by
  cases h with
  | @decFrac fc ip fp ex sf x _ hfc _ _ =>
    obtain ⟨rfl, hip, -, -⟩ := hfc
    simp only [List.append_assoc, List.cons_append]
    exact noSignHead_append hip (by simp [NoSignHead])
  | decInt hds _ _ => rw [List.append_assoc]; exact noSignHead_of_digits hds
  | hexFrac hpre _ _ _ => rcases hpre with rfl | rfl <;> simp [NoSignHead]
  | hexInt hpre _ _ _ => rcases hpre with rfl | rfl <;> simp [NoSignHead]

theorem chars_ok_iff (cs : List Char) (l : Literal) :
    chars cs = .ok l ↔
      FloatingConstant cs l.kind l.mant l.exp l.type.toSuffix ∧ l.type ≠ .longDouble := by
  constructor
  · intro h
    unfold chars at h
    split at h
    · simp at h
    · rename_i k m e r hc
      cases hs : scanSuffix r with
      | error err => simp [hs, Except.map] at h
      | ok ty =>
        simp [hs, Except.map] at h; subst h
        obtain ⟨hsf, hty⟩ := (scanSuffix_ok r ty).1 hs
        exact ⟨core_sound hc hsf, hty⟩
  · rintro ⟨h, hty⟩
    obtain ⟨r, hc, hsf⟩ := core_complete h
    unfold chars
    rw [hc]
    simp [(scanSuffix_ok r l.type).2 ⟨hsf, hty⟩, Except.map]

theorem charsL_ok_iff (cs : List Char) (l : Literal) :
    charsL cs = .ok l ↔ FloatingConstant cs l.kind l.mant l.exp l.type.toSuffix := by
  constructor
  · intro h
    unfold charsL at h
    split at h
    · simp at h
    · rename_i k m e r hc
      cases hs : scanSuffixL r with
      | error err => simp [hs, Except.map] at h
      | ok ty =>
        simp [hs, Except.map] at h; subst h
        exact core_sound hc ((scanSuffixL_ok r ty).1 hs)
  · intro h
    obtain ⟨r, hc, hsf⟩ := core_complete h
    unfold charsL
    rw [hc]
    simp [(scanSuffixL_ok r l.type).2 hsf, Except.map]

theorem chars_longDouble_iff (cs : List Char) :
    chars cs = .error .longDouble ↔ ∃ k m e, FloatingConstant cs k m e .long := by
  constructor
  · intro h
    unfold chars at h
    split at h
    · simp at h
    · rename_i k m e r hc
      cases hs : scanSuffix r with
      | error err =>
        simp [hs, Except.map] at h; subst h
        exact ⟨k, m, e, core_sound hc ((scanSuffix_long r).1 hs)⟩
      | ok ty => simp [hs, Except.map] at h
  · rintro ⟨k, m, e, h⟩
    obtain ⟨r, hc, hsf⟩ := core_complete h
    unfold chars
    rw [hc]
    simp [(scanSuffix_long r).2 hsf, Except.map]

end Parse

/-- `parseCFloat` accepts exactly the C11 floating constants with suffix
none/`f`/`F`, and returns exactly the attributes of the grammar.

Since the grammar carries the attributes, this also pins down the value:
for a fractional constant `ip . fp` with exponent `x`, `l.mant` is
`numeral b (ip ++ fp)` (which is `numeral b ip · b^|fp| + numeral b fp`,
see `Grammar.numeral_append`) and `l.exp` is `x - |fp|` (decimal) or
`x - 4·|fp|` (hex), so `l.value` is the exact rational value of the
constant. -/
theorem parseCFloat_ok_iff (s : String) (l : Literal) :
    parseCFloat s = .ok l ↔
      Grammar.FloatingConstant s.toList l.kind l.mant l.exp l.type.toSuffix ∧
        l.type ≠ .longDouble :=
  Parse.chars_ok_iff s.toList l

/-- `parseCFloatL` accepts exactly the C11 floating constants, with any
suffix (`l`/`L` included), and returns exactly the attributes of the
grammar. -/
theorem parseCFloatL_ok_iff (s : String) (l : Literal) :
    parseCFloatL s = .ok l ↔
      Grammar.FloatingConstant s.toList l.kind l.mant l.exp l.type.toSuffix :=
  Parse.charsL_ok_iff s.toList l

/-- `parseCFloat` reports `longDouble` exactly for valid floating constants
with an `l`/`L` suffix. -/
theorem parseCFloat_longDouble_iff (s : String) :
    parseCFloat s = .error .longDouble ↔
      ∃ k m e, Grammar.FloatingConstant s.toList k m e .long :=
  Parse.chars_longDouble_iff s.toList

/-- `parseCFloat` fails only with `longDouble` or a syntax error (never
`wrongType`). -/
theorem parseCFloat_error (s : String) (err : ParseError) (h : parseCFloat s = .error err) :
    err = .longDouble ∨ ∃ msg, err = .syntax msg := by
  unfold parseCFloat Parse.chars at h
  split at h
  · simp at h; exact Or.inr ⟨_, h.symm⟩
  · rename_i r _
    cases hs : Parse.scanSuffix r with
    | ok _ => simp [hs, Except.map] at h
    | error e =>
      simp [hs, Except.map] at h; subst h
      unfold Parse.scanSuffix at hs
      split at hs
      · simp at hs
      · split at hs
        · simp at hs
        · split at hs
          · simp at hs; exact Or.inl hs.symm
          · simp at hs; exact Or.inr ⟨_, hs.symm⟩
      · simp at hs; exact Or.inr ⟨_, hs.symm⟩

/-- `parseSigned` accepts exactly an optional sign `+`/`-` followed by a C11
floating constant (suffix none/`f`/`F`); `neg` records whether the sign was
`-`. -/
theorem parseSigned_ok_iff (s : String) (neg : Bool) (l : Literal) :
    parseSigned s = .ok (neg, l) ↔
      ∃ sg r, s.toList = sg ++ r ∧ Grammar.SignOpt sg neg ∧
        Grammar.FloatingConstant r l.kind l.mant l.exp l.type.toSuffix ∧
          l.type ≠ .longDouble := by
  unfold parseSigned
  constructor
  · intro h
    rcases hs : Parse.scanSign s.toList with ⟨neg', r⟩
    rw [hs] at h
    obtain ⟨sg, hsr, hsg⟩ := Parse.scanSign_sound hs
    cases hc : Parse.chars r with
    | error _ => simp [hc, Except.map] at h
    | ok l' =>
      simp [hc, Except.map] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨sg, r, hsr, hsg, (Parse.chars_ok_iff r _).1 hc⟩
  · rintro ⟨sg, r, hsr, hsg, h, hty⟩
    rw [hsr, Parse.scanSign_complete hsg (Parse.noSignHead_of_floatingConstant h)]
    simp [(Parse.chars_ok_iff r l).2 ⟨h, hty⟩, Except.map]

/-- `parseSignedL` accepts exactly an optional sign `+`/`-` followed by a
C11 floating constant with any suffix (`l`/`L` included). -/
theorem parseSignedL_ok_iff (s : String) (neg : Bool) (l : Literal) :
    parseSignedL s = .ok (neg, l) ↔
      ∃ sg r, s.toList = sg ++ r ∧ Grammar.SignOpt sg neg ∧
        Grammar.FloatingConstant r l.kind l.mant l.exp l.type.toSuffix := by
  unfold parseSignedL
  constructor
  · intro h
    rcases hs : Parse.scanSign s.toList with ⟨neg', r⟩
    rw [hs] at h
    obtain ⟨sg, hsr, hsg⟩ := Parse.scanSign_sound hs
    cases hc : Parse.charsL r with
    | error _ => simp [hc, Except.map] at h
    | ok l' =>
      simp [hc, Except.map] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨sg, r, hsr, hsg, (Parse.charsL_ok_iff r _).1 hc⟩
  · rintro ⟨sg, r, hsr, hsg, h⟩
    rw [hsr, Parse.scanSign_complete hsg (Parse.noSignHead_of_floatingConstant h)]
    simp [(Parse.charsL_ok_iff r l).2 h, Except.map]

end IEEEFloat

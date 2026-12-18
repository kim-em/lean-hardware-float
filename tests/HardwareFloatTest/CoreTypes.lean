/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import HardwareFloatTest.Rng
import HardwareFloatTest.Fault
import HardwareFloatTest.Gen

/-!
# Decoding on Lean core's model (block `core-types`)

`decode` reads a NaN from the raw bits and every other encoding of a
well-formed format through core's `UnpackedFloat.unpack`
(docs/SPEC.md §1).  This block runs the compiled `decode` and checks, on
every encoding of every format with `e ≤ 4` and `p ≤ 6` (well-formed or not),
on every binary16 and bfloat16 encoding, and on edge and random binary32 and
binary64 encodings:

* `decode b` is `fieldRead b`, an independent field reading by `Nat`
  arithmetic on `b.toNat` (compiled `decode` runs the library's field
  reading `decodeFields`, through `decode_eq_decodeFields`), and so is `decode`'s definition on a
  non-NaN encoding of a well-formed format, core's `unpack` read as fields
  (`Value.ofUnpacked`);
* `encode (decode b) = b` (`encode_decode`);
* `encode` assembles the fields of a value it does not pack through core
  (an invalid value, a NaN, or any value of a format that is not
  well-formed) without reducing them: known answers `encodeKats`, checked by
  the kernel on the definition and at run time on the compiled code;
* for a well-formed format, `Core.ofValue (decode b)` is core's `unpack b`
  (`Core.unpack_eq`), and for a non-NaN `b`, core's `pack` of it is `b`
  (`Core.pack_ofValue`).

The block also runs `checkHelpers` (below, with no fault applied): the
value types' instances and binary128 classification, the valid-value view,
the comparison bridge and the specification's rounding helpers.

Under `--fault` the decoded value is perturbed before the checks: `nan` flips
the lowest payload bit of a NaN (keeping it a NaN), `ulp` adds one to the
trailing field of a nonzero finite value, `zerosign` flips the sign of a
zero.  Each must be detected.
-/

namespace HardwareFloatTest.CoreTypes

open IEEEFloat

/-! The kernel evaluates `decode` through core's `unpack` and core's `pack`
directly (compiled code runs the field readings): on every encoding of
`⟨3, 3⟩`, decoding then encoding is the identity, and core's `pack` of the
unpacked view of every non-NaN encoding is the encoding (`Core.pack_ofValue`). -/
example : ∀ b : Bits Format.tiny33, encode (decode b) = b := by decide +kernel
example : ∀ b : Bits Format.tiny33, b.isNaN = false →
    (Float.Model.UnpackedFloat.pack Format.tiny33.toCore (Core.ofValue (decode b))).toNat = b.toNat := by
  decide +kernel

/-- The fields of an encoding, read by `Nat` arithmetic on `b.toNat`
(sign, biased exponent, trailing significand), as a `Value`. -/
def fieldRead {f : Format} (b : Bits f) : Value f :=
  let t := f.p - 1
  let s := b.toNat / 2 ^ (f.e + t) % 2 == 1
  let be := b.toNat / 2 ^ t % 2 ^ f.e
  let m := b.toNat % 2 ^ t
  if be = 2 ^ f.e - 1 then (if m = 0 then .inf s else .nan s m) else .finite s be m

/-! Known answers for `encode` on values it assembles from their fields, with
fields out of range left unreduced: `s·2^(e+p-1) + be·2^(p-1) + m`, modulo
`2^width`.  In `⟨3, 3⟩` (width 6, two trailing bits, `maxBExp = 7`) and in
`⟨2, 2⟩`, which is not well-formed (width 4, one trailing bit). -/

/-- The format `⟨2, 2⟩`, which is not well-formed. -/
def fmt22 : Format := ⟨2, 2⟩

-- trailing field out of range: not reduced (masking it would give `0`)
example : (encode (.finite false 0 4 : Value Format.tiny33)).toNat = 4 := by decide +kernel
-- trailing field out of range carries into the exponent field
example : (encode (.finite false 1 5 : Value Format.tiny33)).toNat = 9 := by decide +kernel
-- a finite value with the all-ones exponent
example : (encode (.finite true 7 0 : Value Format.tiny33)).toNat = 60 := by decide +kernel
-- exponent field out of range carries into the sign bit
example : (encode (.finite false 8 1 : Value Format.tiny33)).toNat = 33 := by decide +kernel
-- NaNs keep sign and payload (signalling, quiet, out of range wraps modulo `2^width`)
example : (encode (.nan false 1 : Value Format.tiny33)).toNat = 29 := by decide +kernel
example : (encode (.nan true 2 : Value Format.tiny33)).toNat = 62 := by decide +kernel
example : (encode (.nan true 5 : Value Format.tiny33)).toNat = 1 := by decide +kernel
example : (encode (.inf true : Value Format.tiny33)).toNat = 60 := by decide +kernel
-- a format that is not well-formed: every value is assembled from its fields
example : (encode (.finite true 1 1 : Value fmt22)).toNat = 11 := by decide +kernel
example : (encode (.inf false : Value fmt22)).toNat = 6 := by decide +kernel
example : (encode (.nan true 1 : Value fmt22)).toNat = 15 := by decide +kernel
example : (encode (.finite false 0 3 : Value fmt22)).toNat = 3 := by decide +kernel

/-- The same known answers, on the compiled `encode`. -/
def encodeKats : List Bool :=
  [ (encode (.finite false 0 4 : Value Format.tiny33)).toNat == 4,
    (encode (.finite false 1 5 : Value Format.tiny33)).toNat == 9,
    (encode (.finite true 7 0 : Value Format.tiny33)).toNat == 60,
    (encode (.finite false 8 1 : Value Format.tiny33)).toNat == 33,
    (encode (.nan false 1 : Value Format.tiny33)).toNat == 29,
    (encode (.nan true 2 : Value Format.tiny33)).toNat == 62,
    (encode (.nan true 5 : Value Format.tiny33)).toNat == 1,
    (encode (.inf true : Value Format.tiny33)).toNat == 60,
    (encode (.finite true 1 1 : Value fmt22)).toNat == 11,
    (encode (.inf false : Value fmt22)).toNat == 6,
    (encode (.nan true 1 : Value fmt22)).toNat == 15,
    (encode (.finite false 0 3 : Value fmt22)).toNat == 3 ]

/-- The fault on a decoded value. -/
def perturb {f : Format} (fault : FaultKind) : Value f → Value f
  | .nan s m => if fault == .nanPayload then .nan s (if m == 1 then 3 else m ^^^ 1) else .nan s m
  | .finite s be m =>
    if fault == .ulp && (be != 0 || m != 0) then .finite s be (m + 1)
    else if fault == .zeroSign && be == 0 && m == 0 then .finite (!s) be m
    else .finite s be m
  | v => v

/-- Check one encoding; returns the number of failures (0 or 1). -/
def checkOne (fault : FaultKind) (f : Format) (n : Nat) : Nat :=
  let b : Bits f := BitVec.ofNat f.width n
  let v := perturb fault (decode b)
  let ok1 := v == fieldRead b
  let ok2 := encode v == b
  let ok3 := if h : f.WF then
      haveI : f.IsWF := ⟨h⟩
      let u := Float.Model.UnpackedFloat.unpack f.toCore b
      (Core.ofValue v == u) &&
        -- `decode`'s definition on a non-NaN encoding: core's `unpack`, read as fields
        -- (compiled `decode` runs the field reading, `decode_eq_decodeFields`)
        (b.isNaN || perturb fault (Value.ofUnpacked f u) == fieldRead b) &&
        (b.isNaN || (Float.Model.UnpackedFloat.pack f.toCore (Core.ofValue v) == b))
    else true
  if ok1 && ok2 && ok3 then 0 else 1

def formatName (f : Format) : String := s!"⟨{f.e}, {f.p}⟩"

/-! ## The value types, the valid-value view and the specification's helpers

`checkHelpers` runs, on compiled code (no fault applies to it):

* the value types' instances: `Hashable` (the hash of the bit field, for
  `F128` the mixed hash of the two words), `Inhabited` (`+0`), `Repr` (the
  `ofBits` form, padded hex) and `ToString` (the shortest decimal of
  `toShortestDecimal` for a finite value, the hex printer's form otherwise;
  through `Literal.toValueChars`, compiled as `toValueCharsFast`), and
  `BF16.ofBits`/`lift`, on every binary16 and bfloat16 encoding (strings on a
  sample) and on the binary32, binary64 and binary128 edge corpora;
* `F128.cls`/`isNormal`/`isQNaN`/`toRat?` (compiled through their
  word-level `@[csimp]`) against the `Bits` definitions;
* on every encoding of `tiny33`, binary16 and bfloat16: `decodeValid`,
  `encodeValid` and `bitsEquivValid` against `decode`/`encode`; `Value.Valid`
  decided on decoded values (true) and on out-of-range fields (false);
  `Value.flipSign` against `Spec.neg`; `Core.packValue` of a non-NaN value is
  its encoding (`Core.pack_ofValue`); `Spec.Cmp.toOrdering` of `Spec.cmp`
  against core's `UnpackedFloat.compare` (`Core.compare_eq`) and
  `Spec.Cmp.swap` against the exchanged operands (all pairs of `tiny33`, a
  sample and the edge corpus for the 16-bit formats); `Format.ofCore` inverts
  `toCore`;
* in every rounding mode on `tiny33` and binary16: `Spec.finite` of
  `s · 2^k` against the reference's `Ref.finiteInt`; `Spec.sqrtPos` of the
  positive finite values (every one of `tiny33`, every seventh of
  binary16) against `Ref.sqrtPos`; and rounding a nonzero `-q` is the
  negation of rounding `q` in `RoundingMode.swapDir`;
* known answers for the derived instances of `Value`, `FpClass`, `Format`,
  `Flags`, `Tininess` and `Spec.Cmp`. -/

/-- Lower-case hex of `n`, padded to `w` digits. -/
def hexPad (n w : Nat) : String :=
  let d := (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - d.length) '0' ++ d)

/-- The printer's specification: the shortest decimal of a finite
encoding, the hex form of an infinity or NaN. -/
def printSpec (f : Format) (b : Bits f) : String :=
  if b.bexp = f.maxBExp then Literal.toHexString f b else Literal.toShortestDecimal f b

/-- Count failing named checks, printing the first few. -/
def tally (what : String) (cs : List (String × Bool)) : IO (Nat × Nat) := do
  let bad := cs.filter (!·.2)
  for (n, _) in bad.take 10 do IO.println s!"  FAIL {what}: {n}"
  return (cs.length, bad.length)

/-- The binary128 edge encodings: both signs, exponents 0, 1, the bias,
`maxBExp - 1` and `maxBExp`, fractions 0, 1, the quiet bit, the quiet bit
+ 1 and all ones. -/
def f128Corpus : List F128 := Id.run do
  let mut xs := []
  for s in [0, 1] do
    for e in [0, 1, 0x3FFF, 0x7FFE, 0x7FFF] do
      for m in [0, 1, 2 ^ 111, 2 ^ 111 + 1, 2 ^ 112 - 1] do
        xs := F128.ofBits (BitVec.ofNat 128 (s * 2 ^ 127 + e * 2 ^ 112 + m)) :: xs
  return xs

def valueTypeChecks : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  for i in List.range 65536 do
    let b : BitVec 16 := BitVec.ofNat 16 i
    let x := F16.ofBits b
    let y := BF16.ofBits b
    cs := (s!"F16/BF16 0x{hexPad i 4}",
      hash x == hash x.bits && hash y == hash y.bits &&
      y.bits == i.toUInt16 && y.toBits == b &&
      BF16.lift (b, { invalid := true }) == (y, { invalid := true }) &&
      reprStr x == s!"IEEEFloat.F16.ofBits 0x{hexPad i 4}#16" &&
      reprStr y == s!"IEEEFloat.BF16.ofBits 0x{hexPad i 4}#16" &&
      (i % 97 != 0 ||
        (toString x == printSpec Format.binary16 b && toString y == printSpec Format.bfloat16 b &&
         String.ofList (Literal.toValueChars (f := Format.binary16) b) == printSpec Format.binary16 b))) :: cs
  for n in floatCorpus ⟨5, 11⟩ do
    let b : BitVec 16 := BitVec.ofNat 16 n.toNat
    cs := (s!"F16/BF16 strings 0x{hexPad n.toNat 4}",
      toString (F16.ofBits b) == printSpec Format.binary16 b &&
      toString (BF16.ofBits b) == printSpec Format.bfloat16 b &&
      String.ofList (Literal.toValueChars (f := Format.bfloat16) b) == printSpec Format.bfloat16 b) :: cs
  for n in floatCorpus ⟨8, 24⟩ do
    let x : F32 := ⟨n.toUInt32⟩
    cs := (s!"F32 0x{hexPad n.toNat 8}", hash x == hash x.bits &&
      toString x == printSpec Format.binary32 x.toBits) :: cs
  for n in floatCorpus ⟨11, 53⟩ do
    let x : F64 := ⟨n⟩
    cs := (s!"F64 0x{hexPad n.toNat 16}", hash x == hash x.bits &&
      toString x == printSpec Format.binary64 x.toBits &&
      String.ofList (Literal.toValueChars (f := Format.binary64) x.toBits) == printSpec Format.binary64 x.toBits) :: cs
  for x in f128Corpus do
    let b := x.toBits
    cs := (s!"F128 0x{hexPad b.toNat 32}",
      x.cls == Bits.cls (f := Format.binary128) b &&
      x.isQNaN == Bits.isQNaN (f := Format.binary128) b &&
      x.isNormal == (Bits.cls (f := Format.binary128) b == .normal) &&
      x.toRat? == Bits.toRat? (f := Format.binary128) b &&
      hash x == mixHash (hash x.lo) (hash x.hi) &&
      reprStr x == s!"IEEEFloat.F128.ofBits 0x{hexPad b.toNat 32}#128" &&
      toString x == printSpec Format.binary128 b) :: cs
  cs := cs ++ [
    ("defaults are +0", (default : F16) == F16.ofBits 0 && (default : BF16) == BF16.ofBits 0 &&
      (default : F128) == F128.ofBits 0),
    ("F128 classes seen", (f128Corpus.map (·.cls)).eraseDups.length == 6),
    ("F128 isNormal of 1", (F128.ofBits (BitVec.ofNat 128 (0x3FFF * 2 ^ 112))).isNormal &&
      (F128.ofBits (BitVec.ofNat 128 (0x3FFF * 2 ^ 112))).toRat? == some 1),
    ("F128 quiet NaN", (F128.ofBits (BitVec.ofNat 128 (0x7FFF * 2 ^ 112 + 2 ^ 111))).isQNaN &&
      !(F128.ofBits (BitVec.ofNat 128 (0x7FFF * 2 ^ 112 + 1))).isQNaN &&
      !(F128.ofBits (BitVec.ofNat 128 (0x7FFF * 2 ^ 112))).isQNaN),
    ("toString known answers", toString (F16.ofBits 0x3c00#16) == "1e0" &&
      toString (BF16.ofBits 0xff80#16) == "-inf" && toString (F32.ofBits 0x80000000#32) == "-0e0" &&
      toString (F128.ofBits (BitVec.ofNat 128 (0x3FFF * 2 ^ 112))) == "1e0")]
  return cs

def modesAll : List RoundingMode := [.nearestEven, .nearestAway, .up, .down, .towardZero, .odd]

/-- The valid-value view, the comparison bridge and the sign helpers on
every encoding of `f`. -/
def valueChecks (f : Format) [f.IsWF] : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  let bs : List (Bits f) := (List.range (2 ^ f.width)).map (BitVec.ofNat f.width)
  let e := bitsEquivValid f
  for b in bs do
    let v := decode b
    cs := (s!"{formatName f} 0x{hexPad b.toNat 4}",
      (decodeValid b).1 == v && encodeValid (decodeValid b) == b &&
      e.invFun (e.toFun b) == b && (e.toFun b).1 == v && decide v.Valid &&
      encode v.flipSign == Spec.neg f b &&
      (b.isNaN || Core.packValue v == b)) :: cs
  -- the comparison bridge on all pairs (small formats) or a strided sample
  let step := if f.width ≤ 8 then 1 else 509
  let sample := (List.range (2 ^ f.width / step)).map fun i => (BitVec.ofNat f.width (i * step) : Bits f)
  let sample := if f.width ≤ 8 then sample else sample ++ (floatCorpus ⟨f.e, f.p⟩).map (BitVec.ofNat f.width ·.toNat)
  for a in sample do
    for b in sample do
      let c := Spec.cmp f a b
      cs := (s!"{formatName f} cmp 0x{hexPad a.toNat 4} 0x{hexPad b.toNat 4}",
        c.toOrdering == Float.Model.UnpackedFloat.compare (Float.Model.UnpackedFloat.unpack f.toCore a)
          (Float.Model.UnpackedFloat.unpack f.toCore b) &&
        Spec.cmp f b a == c.swap) :: cs
  -- out-of-range fields are not valid
  cs := cs ++ [
    (s!"{formatName f} invalid fields",
      !decide (Value.finite false f.maxBExp 0 : Value f).Valid &&
      !decide (Value.finite true 0 (2 ^ f.fracBits) : Value f).Valid &&
      !decide (Value.nan false 0 : Value f).Valid &&
      !decide (Value.nan true (2 ^ f.fracBits) : Value f).Valid &&
      decide (Value.inf true : Value f).Valid),
    (s!"{formatName f} ofCore", Format.ofCore f.toCore == f)]
  return cs

/-- `Spec.finite` against `Ref.finiteInt`, `Spec.sqrtPos` against
`Ref.sqrtPos`, and `RoundingMode.swapDir` under negation, in every mode. -/
def roundChecks (f : Format) : List (String × Bool) := Id.run do
  let mut cs : List (String × Bool) := []
  for rm in modesAll do
    for s in (List.range 81).map (fun i : Nat => (i : Int) - 40) do
      for k in (List.range 31).map (fun i : Nat => (i : Int) - 22) do
        let q : Rat := (s : Rat) * (2 : Rat) ^ k
        for zs in [false, true] do
          cs := (s!"{formatName f} {reprStr rm} finite {s}·2^{k} {zs}",
            Spec.finite f rm q zs == Ref.finiteInt f rm s k zs) :: cs
        let r := roundBits f rm q
        let r' := roundBits f rm.swapDir (-q)
        -- a nonzero `q`: rounding an exact zero gives `+0` in every mode
        if s != 0 then
          cs := (s!"{formatName f} {reprStr rm} swapDir {s}·2^{k}",
            (Spec.neg f r'.1, r'.2) == r) :: cs
    let stride := if f.width ≤ 8 then 1 else 7
    for i in List.range (2 ^ (f.width - 1) / stride) do
      let n := i * stride
      let v := decode (BitVec.ofNat f.width n : Bits f)
      if v.isFinite && !v.isZero then
        cs := (s!"{formatName f} {reprStr rm} sqrtPos {n}",
          Spec.sqrtPos f rm ((v.sig : Rat) * (2 : Rat) ^ v.qexp) == Ref.sqrtPos f rm v.sig v.qexp) :: cs
  return cs

/-- Known answers for the derived instances. -/
def instanceChecks : List (String × Bool) := [
  ("Value repr", reprStr (Value.nan true 1 : Value Format.binary16) == "IEEEFloat.Value.nan true 1" &&
    reprStr (Value.finite false 1 2 : Value Format.binary16) == "IEEEFloat.Value.finite false 1 2"),
  ("Value default", (default : Value Format.binary16) == .finite false 0 0),
  ("FpClass default", (default : FpClass) == .zero),
  ("Format default", (default : Format) == ⟨0, 0⟩),
  ("Flags default", (default : Flags) == {}),
  ("Tininess", reprStr Tininess.beforeRounding == "IEEEFloat.Tininess.beforeRounding" &&
    (default : Tininess) == .beforeRounding && Tininess.beforeRounding != .afterRounding &&
    Tininess.afterRounding == .afterRounding),
  ("Spec.Cmp default", (default : Spec.Cmp) == .lt),
  ("Spec.Cmp.toOrdering", [Spec.Cmp.lt, .eq, .gt, .unordered].map Spec.Cmp.toOrdering ==
    [some .lt, some .eq, some .gt, none]),
  ("Spec.Cmp.swap", [Spec.Cmp.lt, .eq, .gt, .unordered].map Spec.Cmp.swap == [.gt, .eq, .lt, .unordered]),
  ("swapDir", modesAll.map RoundingMode.swapDir ==
    [.nearestEven, .nearestAway, .down, .up, .towardZero, .odd])]

/-- Returns (checks, failures). -/
def checkHelpers : IO (Nat × Nat) := do
  let rs ← [tally "value types" valueTypeChecks,
    tally "tiny33" (valueChecks Format.tiny33), tally "binary16" (valueChecks Format.binary16),
    tally "bfloat16" (valueChecks Format.bfloat16),
    tally "rounding tiny33" (roundChecks Format.tiny33),
    tally "rounding binary16" (roundChecks Format.binary16),
    tally "instances" instanceChecks].mapM id
  let r := rs.foldl (fun (c, f) (c', f') => (c + c', f + f')) (0, 0)
  IO.println s!"  value types, valid values and specification helpers: {r.1} checked, {r.2} failures"
  return r

def check (fault : FaultKind) : IO (Nat × Nat) := do
  IO.println "decode on core's unpack against the field reading"
  let mut checked := 0
  let mut failures := 0
  -- every encoding of the small formats, well-formed or not, and of binary16, bfloat16
  let small := (List.range 5).flatMap fun e => (List.range 7).map fun p => (⟨e, p⟩ : Format)
  for f in small ++ [Format.binary16, Format.bfloat16] do
    let mut bad := 0
    for n in List.range (2 ^ f.width) do
      bad := bad + checkOne fault f n
    checked := checked + 2 ^ f.width
    if bad != 0 then IO.println s!"  FAIL {formatName f}: {bad} encodings"
    failures := failures + bad
  -- edges and random encodings of binary32 and binary64
  for f in [Format.binary32, Format.binary64] do
    let w := f.width
    let fb := f.fracBits
    let top := 2 ^ (f.e + fb)
    let pos : List Nat := [0, 1, 2 ^ fb - 1, 2 ^ fb, (2 ^ f.e - 2) * 2 ^ fb + 2 ^ fb - 1,
      (2 ^ f.e - 1) * 2 ^ fb, (2 ^ f.e - 1) * 2 ^ fb + 1, (2 ^ f.e - 1) * 2 ^ fb + 2 ^ (fb - 1),
      2 ^ (w - 1) - 1]
    let mut ns := pos ++ pos.map (· + top)
    let mut g := Rng.ofSeed (Rng.deriveSeed 19 (formatName f))
    for _ in [0:20000] do
      let (x, g') := g.below (2 ^ w); g := g'; ns := x :: ns
    let mut bad := 0
    for n in ns do
      bad := bad + checkOne fault f n
    checked := checked + ns.length
    if bad != 0 then IO.println s!"  FAIL {formatName f}: {bad} encodings"
    failures := failures + bad
  -- known answers for the field assembly of `encode`
  let katBad := (encodeKats.filter (! ·)).length
  if katBad != 0 then IO.println s!"  FAIL encode known answers: {katBad}"
  checked := checked + encodeKats.length
  failures := failures + katBad
  IO.println s!"  checked {checked}, failures {failures}"
  let (c, b) ← checkHelpers
  return (checked + c, failures + b)

end HardwareFloatTest.CoreTypes

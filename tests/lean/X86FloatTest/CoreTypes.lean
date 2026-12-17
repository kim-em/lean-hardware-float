/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import X86Float
import X86FloatTest.Rng
import X86FloatTest.Fault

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
* for a well-formed format, `Core.ofValue (decode b)` is core's `unpack b`
  (`Core.unpack_eq`), and for a non-NaN `b`, core's `pack` of it is `b`
  (`Core.pack_ofValue`).

Under `--fault` the decoded value is perturbed before the checks: `nan` flips
the lowest payload bit of a NaN (keeping it a NaN), `ulp` adds one to the
trailing field of a nonzero finite value, `zerosign` flips the sign of a
zero.  Each must be detected.
-/

namespace X86FloatTest.CoreTypes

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
  IO.println s!"  checked {checked}, failures {failures}"
  return (checked, failures)

end X86FloatTest.CoreTypes

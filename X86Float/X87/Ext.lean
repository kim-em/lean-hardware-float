/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
module

public import X86Float.X87.Spec.Basic
public import IEEEFloat.Types

open IEEEFloat

@[expose] public section

/-!
# The x87 extended value type `X86Float.X87.Ext`

`X86Float.X87.Ext` is an x87 80-bit double extended-precision value (C's
`long double` on x86-64): a structure around its two machine words, the
64-bit significand `sig` (the integer bit `J` in bit 63, then the 63
fraction bits) and the 16-bit sign-and-exponent word `se` (the sign in
bit 15, the biased exponent in bits 0–14), as the processor stores them
(`fstp m80fp`: `sig` at offset 0, `se` at offset 8).  Every one of the
`2^80` patterns is a value, the non-canonical ones (pseudo-denormals,
unnormals, pseudo-infinities, pseudo-NaNs) included.

**The bit-pattern boundary.**  The specification works on the 80-bit
encoding `X87.F80` (`XBits Format.x87`, which is `BitVec 80`):

* `x.toBits : F80` (a `BitVec 80`) is `x.se ++ x.sig`, and
  `Ext.ofBits : F80 → Ext` splits an encoding into its words, with `toBits_ofBits` and
  `ofBits_toBits` (`simp`);
* `x.sig`, `x.se` and the constructor `⟨sig, se⟩` (`Ext.mk sig se`) are the
  same value as machine words, for compiled code; `toNat_toBits`,
  `se_toNat` and `sig_toNat` relate the words to the encoding.

There is no `OfNat` instance: a constant is written `Ext.ofBits 0x…#80` or
`⟨sig, se⟩`.  Equality is extensional through `toBits` (`Ext.ext`).

**Instances.**  `DecidableEq` is equality of the 80 bits, not IEEE 754
equality: `+0` and `−0` differ, a NaN equals itself, and so does every
non-canonical encoding.  `Hashable` hashes the two words, `Inhabited` is
`+0`, and `Repr` prints an expression that reads back as the value with no
namespace open, `X86Float.X87.Ext.ofBits 0x3fff8000000000000000#80`.
`ToString` (`X86Float/X87/Literal/Print.lean`) prints the shortest decimal that
reads back as a finite value, and the hex printer's form otherwise.  There
are no arithmetic or order instances.

The operations are in `X86Float/X87/API.lean` (value level) and
`X86Float/X87/APIEnv.lean` (under the control word).
-/

namespace X86Float
namespace X87

/-- An x87 80-bit extended value, as its two machine words. -/
structure Ext where
  /-- The significand: the integer bit `J` (bit 63) and the 63 fraction bits. -/
  sig : UInt64
  /-- The sign (bit 15) and the biased exponent (bits 0–14). -/
  se : UInt16
deriving DecidableEq

namespace Ext

/-- The 80-bit encoding, as the specification reads it (`X87.F80`). -/
@[inline] def toBits (x : Ext) : F80 := x.se.toBitVec ++ x.sig.toBitVec

/-- The value with encoding `b`. -/
@[inline] def ofBits (b : F80) : Ext := ⟨b.toNat.toUInt64, (b.toNat >>> 64).toUInt16⟩

/-- The encoding as a number: `se · 2^64 + sig`. -/
theorem toNat_toBits (x : Ext) : x.toBits.toNat = x.se.toNat * 2 ^ 64 + x.sig.toNat :=
  BitVec.toNat_append_eq_mul_add _ _

theorem toNat_mk (sig : UInt64) (se : UInt16) :
    (⟨sig, se⟩ : Ext).toBits.toNat = se.toNat * 2 ^ 64 + sig.toNat := toNat_toBits _

/-- The sign-and-exponent word is the top 16 bits. -/
theorem se_toNat (x : Ext) : x.se.toNat = x.toBits.toNat / 2 ^ 64 := by
  rw [toNat_toBits]
  have := x.sig.toNat_lt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt this, Nat.zero_add]

/-- The significand word is the low 64 bits. -/
theorem sig_toNat (x : Ext) : x.sig.toNat = x.toBits.toNat % 2 ^ 64 := by
  rw [toNat_toBits, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.sig.toNat_lt]

theorem toNat_toBits_lt (x : Ext) : x.toBits.toNat < 2 ^ 80 := x.toBits.isLt

@[simp] theorem se_ofBits (b : F80) : (ofBits b).se.toNat = b.toNat / 2 ^ 64 := by
  show (b.toNat >>> 64).toUInt16.toNat = _
  rw [Nat.shiftRight_eq_div_pow]
  have : b.toNat / 2 ^ 64 < 2 ^ 16 := by
    have : b.toNat < 2 ^ 80 := b.isLt
    rw [Nat.div_lt_iff_lt_mul (by decide)]; lia
  simp only [Nat.toUInt16]
  exact Nat.mod_eq_of_lt this

@[simp] theorem sig_ofBits (b : F80) : (ofBits b).sig.toNat = b.toNat % 2 ^ 64 := by
  show b.toNat.toUInt64.toNat = _
  simp

@[simp] theorem toBits_ofBits (b : F80) : (ofBits b).toBits = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toBits, se_ofBits, sig_ofBits]
  have := Nat.div_add_mod b.toNat (2 ^ 64)
  lia

/-- Word-wise exclusive or is exclusive or of the encodings. -/
theorem toBits_xor (x : Ext) (a : UInt64) (b : UInt16) :
    (⟨x.sig ^^^ a, x.se ^^^ b⟩ : Ext).toBits = x.toBits ^^^ (⟨a, b⟩ : Ext).toBits := by
  unfold toBits
  exact BitVec.xor_append.symm

/-- Word-wise conjunction is conjunction of the encodings. -/
theorem toBits_and (x : Ext) (a : UInt64) (b : UInt16) :
    (⟨x.sig &&& a, x.se &&& b⟩ : Ext).toBits = x.toBits &&& (⟨a, b⟩ : Ext).toBits := by
  unfold toBits
  exact BitVec.and_append.symm

@[ext] theorem ext {x y : Ext} (h : x.toBits = y.toBits) : x = y := by
  have hs : x.se = y.se := UInt16.toNat_inj.1 (by rw [se_toNat, se_toNat, h])
  have hg : x.sig = y.sig := UInt64.toNat_inj.1 (by rw [sig_toNat, sig_toNat, h])
  cases x; cases y; simp_all

@[simp] theorem ofBits_toBits (x : Ext) : ofBits x.toBits = x := ext (toBits_ofBits _)

theorem toBits_inj {x y : Ext} : x.toBits = y.toBits ↔ x = y := ⟨ext, fun h => h ▸ rfl⟩
theorem ofBits_inj {a b : F80} : ofBits a = ofBits b ↔ a = b :=
  ⟨fun h => by simpa using congrArg toBits h, fun h => h ▸ rfl⟩

/-- A value equals `ofBits b` exactly when its encoding is `b`. -/
theorem eq_ofBits_iff {x : Ext} {b : F80} : x = ofBits b ↔ x.toBits = b :=
  ⟨fun h => h ▸ toBits_ofBits b, fun h => h ▸ (ofBits_toBits x).symm⟩

/-- A value equals `ofBits b` when its encoding has the number of `b`. -/
theorem eq_ofBits_of_toNat {x : Ext} {b : F80} (h : x.toBits.toNat = b.toNat) : x = ofBits b :=
  eq_ofBits_iff.2 (BitVec.eq_of_toNat_eq h)

/-- Two values are equal when their encodings have the same number. -/
theorem eq_of_toNat_eq {x y : Ext} (h : x.toBits.toNat = y.toBits.toNat) : x = y :=
  ext (BitVec.eq_of_toNat_eq h)

instance : Hashable Ext := ⟨fun x => mixHash (hash x.se) (hash x.sig)⟩
/-- `+0`. -/
instance : Inhabited Ext := ⟨⟨0, 0⟩⟩
/-- `X86Float.X87.Ext.ofBits 0x…#80`, the hex digits padded to the width. -/
instance : Repr Ext := ⟨fun x prec => Repr.addAppParen ("X86Float.X87.Ext.ofBits " ++ repr x.toBits) prec⟩

theorem default_eq : (default : Ext) = ofBits 0 := by decide

/-- A specification result on encodings, as a value. -/
@[inline] def lift {β : Type} (r : F80 × β) : Ext × β := (ofBits r.1, r.2)

@[simp] theorem lift_fst {β : Type} (r : F80 × β) : (lift r).1 = ofBits r.1 := rfl
@[simp] theorem lift_snd {β : Type} (r : F80 × β) : (lift r).2 = r.2 := rfl
@[simp] theorem lift_mk {β : Type} (a : F80) (b : β) : lift (a, b) = (ofBits a, b) := rfl

/-- A pair with a value first equals `lift r` when the encodings agree. -/
theorem eq_lift_iff {β : Type} {p : Ext × β} {r : F80 × β} :
    p = lift r ↔ p.1.toBits = r.1 ∧ p.2 = r.2 := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := r
  simp only [lift_mk, Prod.mk.injEq, eq_ofBits_iff]

end Ext

end X87
end X86Float

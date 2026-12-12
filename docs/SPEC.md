# Specification of lean-x86-float

This document states every rule of the specification layer in prose, next to
the Lean definition that implements it, so that the specification can be
audited without reading any proof. The sources are IEEE 754-2019 and the
Intel SDM (Vol. 1 §4.8–4.9 and Chapter 11; Vol. 2 instruction pages). Every
rule below has been checked against hardware with `tests/hw` (see
`tests/ORACLES.md`); AMD Zen 4 hardware agrees with every rule, including
FMA `0 × ∞ + qNaN` (see `fma`).

All definitions are in the namespace `X86Float`.

## 1. Formats and encodings — `X86Float/Format.lean`, `X86Float/Spec/Value.lean`

| Lean | Rule |
|---|---|
| `Format` | A format is `⟨e, p⟩`: exponent width `e` and precision `p`, **including** the hidden bit. |
| `Format.WF` | Well-formed iff `e ≥ 2` and `p ≥ 3`. With three precision bits there are two fraction bits: a quiet bit and at least one payload bit, so a signalling NaN exists. `⟨3, 3⟩` (`Format.tiny33`) has 64 encodings and every class. |
| `Format.width` | `1 + e + (p − 1)` bits. |
| `Format.bias`, `emax`, `emin` | `bias = 2^(e−1) − 1`, `emax = bias`, `emin = 1 − bias`. |
| `binary16`, `bfloat16`, `binary32`, `binary64`, `binary128` | `⟨5,11⟩`, `⟨8,8⟩`, `⟨8,24⟩`, `⟨11,53⟩`, `⟨15,113⟩`. |
| `Bits f` | `BitVec f.width`. `Bits binary32` is definitionally `BitVec 32`, and `Bits binary64` is `BitVec 64`. |
| `Bits.sign`, `bexp`, `frac` | The sign is the most significant bit. Below it come `e` bits of biased exponent, then `p − 1` bits of trailing significand. |
| `Value` | The decoded view keeps every bit. `finite s be m` covers zeros and subnormals (`be = 0`) and normals (`0 < be < 2^e − 1`). `inf s`. `nan s m` with `m ≠ 0`; the top bit of `m` is the quiet bit and the rest is the payload. |
| `decode`, `encode` | Mutually inverse: `encode (decode b) = b` for every bit pattern, including every NaN payload, and `decode (encode v) = v` for every valid `v` (`X86Float/Spec/Bijection.lean`). |
| `Value.cls` | Exactly one of zero, subnormal, normal, infinite, quiet NaN, signalling NaN. A NaN is quiet iff its quiet bit is 1. |
| `Value.toRat?` | A finite value is `(−1)^s · sig · 2^qexp`, where `sig = m` for `be = 0` and `2^(p−1) + m` otherwise, and `qexp = max(be, 1) − bias − (p − 1)`. Both zeros map to `0`. Infinities and NaNs map to `none`. |

Three relations are kept distinct throughout:
- **bit equality**: `=` on `Bits f`;
- **numerical equality**: `Spec.cmp a b = .eq`, where `−0 = +0` and a NaN equals nothing;
- **the ordered comparisons**: `Spec.cmp`, with results `lt`, `eq`, `gt` and `unordered`.

## 2. Rounding — `X86Float/Spec/Round.lean`

`round f rm q : Value f × Flags` rounds a rational.

- **Modes** (`RoundingMode`): `nearestEven` (SSE `RC=00`), `down` (`RC=01`),
  `up` (`RC=10`), `towardZero` (`RC=11`), `nearestAway`, and `odd`
  (round to odd, used internally by the theory).
- **Binade and quantum.** For `q ≠ 0`, let `E = ⌊log₂ |q|⌋` (`Rat'.log2`) and
  `Q = max(E, emin) − (p − 1)` (`Format.quantumExp`). The result is
  `|q| / 2^Q` rounded to an integer `m` in the chosen direction
  (`roundToInt`), times `2^Q`, with the sign of `q`. Because `Q` is fixed
  below `2^emin`, underflow is gradual. If rounding carries to `m = 2^p`,
  the value moves to the next binade.
  - `nearestEven`: nearest, with ties to an even `m`;
  - `nearestAway`: nearest, with ties away from zero;
  - `towardZero`: truncate;
  - `up` and `down`: toward +∞ and −∞;
  - `odd`: truncate, then if inexact make `m` odd.
- **Overflow.** Overflow happens when the rounded result's exponent exceeds
  `emax`. This is IEEE 754's rule: the result rounded with an unbounded
  exponent range exceeds the largest finite value. The result then depends
  on the mode (`overflowValue`):
  - `nearestEven` and `nearestAway` give ±∞;
  - `towardZero` and `odd` give ±max finite;
  - `up` gives +∞, or −max finite for a negative result;
  - `down` gives −∞, or +max finite for a positive result.

  Flags: overflow and precision.
- **Tininess is detected after rounding**, as SSE does (`isTiny`). A
  nonzero `q` is *tiny* when `q` rounded to `p` bits with an unbounded
  exponent range has magnitude `< 2^emin`. With underflow masked, the
  underflow flag is raised iff the result is tiny **and** inexact.
  Hardware: `cvtsd2ss(2^−126 − 2^−152)` gives the minimum normal with only
  the precision flag; tininess before rounding would also have raised
  underflow.
- **Precision** is raised iff the result differs from `q`, including on
  overflow.
- **Zero.** `round` of `0` is `+0`. The sign of an *exact* zero result is
  stated by each operation (§6.3). A nonzero `q` that rounds to zero keeps
  the sign of `q`.
- `roundBits` is `round` followed by `encode`.

The acceptance criteria for `round` (characterisation and uniqueness for
each mode, without reference to the definition) are in the theory layer.

## 3. Flags — `Flags`

There are six flags, in MXCSR bit order: invalid (IE, bit 0), denormal
operand (DE, 1), divide-by-zero (ZE, 2), overflow (OE, 3), underflow (UE, 4)
and precision (PE, 5). `Flags.toNat` gives the MXCSR bits.

**Exception priority** (SDM Vol. 1 §4.9.2), highest first:
1. invalid caused by a signalling NaN operand;
2. a quiet NaN operand. This is not an exception, but it suppresses
   everything below;
3. any other invalid operation, or divide-by-zero;
4. denormal operand;
5. overflow or underflow, together with precision;
6. precision.

Only the denormal condition (4) lets lower-priority conditions be reported
as well. So DE is raised exactly when no condition 1–3 applies and some
operand is subnormal. Examples, all observed on hardware:
- `divsd(denormal, +0)` raises ZE only;
- `addsd(denormal, QNaN)` raises nothing;
- `sqrtsd(−denormal)` raises IE only;
- `mulsd(denormal, ∞)` raises DE.

Exceptions to the DE rule:
- the truncating conversions `cvtts*2si` never raise DE;
- `cvtsi2s*` has no floating-point operand.

## 4. NaN rules, by instruction family — `X86Float/Spec/NaN.lean`

| Family | Rule (Lean) |
|---|---|
| Arithmetic: `add sub mul div sqrt fma` | `NaN.propagate`: the result is the **first** NaN operand, quieted: its quiet bit is set and its sign and payload are kept. Operand order is first source (the destination register), then second source. For FMA3 it is the order of the form's expression: first factor, second factor, addend. Invalid is raised iff some operand is a signalling NaN. |
| Invalid operation without NaN operands | `NaN.invalid`: the **default NaN** (*QNaN floating-point indefinite*: sign 1, quiet bit set, payload 0; binary64 `0xFFF8000000000000`, binary32 `0xFFC00000`), with invalid. |
| Conversions `cvtss2sd`, `cvtsd2ss` | `NaN.convert`: the sign is kept. The fraction is shifted to the destination width: widening appends zero bits, narrowing drops the low bits. Then the quiet bit is set. Invalid iff the source is a signalling NaN. |
| Sign-bit operations `neg`, `abs` | `Spec.neg`, `Spec.abs`: change the sign bit only. No quieting and no flags. |
| `min`, `max` | `Spec.min`, `Spec.max`: when either operand is a NaN, the **second** operand is returned **unchanged**, signalling NaNs included. Invalid is raised for any NaN operand, quiet or signalling. |
| Comparisons | No NaN results. `comis*` raises invalid for any NaN operand, `ucomis*` only for a signalling NaN. |

## 5. Operations — `X86Float/Spec/Ops.lean`

Each operation takes the format `f`, the rounding mode `rm` where it
rounds, and its operands **in instruction order**. `Spec.add f rm a b` is
`addsd` with `a` in the destination register (the first source) and `b` the
second source: `addsd %xmm1, %xmm0` in AT&T syntax with `a` in `xmm0`. It
returns the result bits and the flags, with all exceptions masked and
neither DAZ nor FTZ. The environment layer adds DAZ, FTZ, unmasked
exceptions and sticky accumulation.

Every operation first applies the NaN rules (§4). After that:

### `add`, `sub`
- `∞ + ∞ = ∞`, and `∞ + (−∞)` is invalid. For `sub`, `∞ − ∞` is invalid and
  `∞ − (−∞) = ∞`.
- An infinity with a finite operand gives that infinity. For `sub`, `x − ∞`
  gives `−∞`.
- Finite operands: `round(a ± b)`.
- **Zero sign of an exact zero result** (`sumZeroSign`): if both terms are
  zeros of the same sign, the result has that sign. Otherwise it is `+0`,
  or `−0` under round-down. So `x + (−x)` is `+0`, except under round-down
  where it is `−0`. For `sub`, the second term is `−b`.

### `mul`
- `0 × ∞` (either order) is invalid.
- `∞ × x` is `∞`, with the sign the XOR of the operand signs.
- Finite operands: `round(a · b)`. An exact zero has the XOR sign.

### `div`
- `∞/∞` and `0/0` are invalid.
- `∞/x` is `∞` and `x/∞` is `0`, with the XOR sign.
- `x/0` for finite nonzero `x` is `∞` with the XOR sign, raising
  divide-by-zero.
- Otherwise `round(a / b)`. An exact zero has the XOR sign.

### `sqrt`
- `√(±0) = ±0`, so `√(−0) = −0`.
- `√(+∞) = +∞`.
- `√(−∞)` and `√x` for negative nonzero `x` are invalid.
- For finite positive `x`, let `E = ⌊⌊log₂ x⌋ / 2⌋`, the binade of `√x`,
  and `Q = max(E, emin) − (p − 1)`, the quantum of that binade (fixed in
  the subnormal range). Take the adjacent candidates `lo = m·2^Q` and
  `hi = (m+1)·2^Q` with `lo² ≤ x < hi²`, where `m = isqrt ⌊x/4^Q⌋`
  (`sqrtCandidates`). The result (`sqrtChoose`, `sqrtPos`) depends on the
  mode:
  - nearest: `lo` if `x < ((lo + hi)/2)²`, else `hi`, comparing `x` with
    the square of the midpoint. An exact tie cannot occur for
    representable `x` (a theory-layer theorem);
  - `down` and `towardZero`: `lo`;
  - `up`: `hi` unless exact;
  - `odd`: whichever has an odd significand, unless exact.

  Precision is raised iff `lo² ≠ x`. Overflow cannot occur.
- Underflow uses tininess after rounding: the root is chosen again at the
  unbounded quantum `E − (p − 1)`, and underflow is raised when that
  result is below `2^emin` and the result is inexact.
- For binary16, bfloat16, binary32 and binary64 the root is always normal.
  A subnormal root arises only in formats with `p − 1 ≥ bias`, such as the
  tiny test formats `⟨2,3⟩` and `⟨3,4⟩`. The exhaustive tiny-format oracle
  checks these cases.

### `fma` (single rounding of `x · y + z`)
- NaN priority is `x`, then `y`, then `z`.
- If any operand is a NaN, the result is the propagated NaN (quieted), and
  invalid is raised only if some operand is a signalling NaN.
- `0 × ∞` (either order) with a non-NaN `z` is invalid, giving the default
  NaN. With `z` a NaN the NaN rule above applies: `0 × ∞ + qNaN` returns
  `z` and raises **no** invalid, and `0 × ∞ + sNaN` returns `z` quieted
  with invalid. This is the Intel SDM, Vol. 1 §14.5.2, Table 14-17
  ("Q(z)"; invalid only if `z` is an SNaN). AMD Zen 4 hardware agrees; the
  hardware harness checks this case, flags included.
- An infinite product plus an infinite `z` of the opposite sign is invalid.
- Otherwise an infinite product, or an infinite `z`, gives that infinity.
- Finite: `round(x·y + z)`, rounded once. The zero sign follows the sum rule
  with the product's sign taken as the XOR of the factor signs: two zero
  terms of the same sign keep it; otherwise the result is `+0`, or `−0`
  under round-down.
- **Operand orders.** Intel operands `(a, b, c)` are the destination, second
  and third source:
  - `fmadd132 a b c = fma a c b` (`dest = dest·src3 + src2`);
  - `fmadd213 a b c = fma b a c` (`dest = src2·dest + src3`);
  - `fmadd231 a b c = fma b c a` (`dest = src2·src3 + dest`).

  The NaN priority of each form is the order of its expression. This was
  confirmed on hardware for every combination of quiet and signalling NaNs
  in the three positions.

### `neg`, `abs`
- `neg a = a XOR signMask`, as `xorps` with `0x80000000` (binary32) or
  `0x8000000000000000` (binary64).
- `abs a = a AND NOT signMask`, as `andps` with `0x7FFFFFFF` (binary32) or
  `0x7FFFFFFFFFFFFFFF` (binary64).
- No flags. NaNs are not quieted.
- The packed logical instructions act on all 128 bits of the register. A
  scalar sign-bit operation that uses a mask with zeros in bits 32–127
  (binary32) or 64–127 (binary64) clears them under `andps`, and keeps them
  under `xorps`. Which upper bits survive therefore depends on the mask
  constant the code generator loads. Modelling those bits is the
  instruction semantics' responsibility; this library defines the
  low-lane result.

### Comparisons
- `cmp a b` is the four-way classification: lt, eq, gt or unordered.
  `−0 = +0`, and any NaN gives unordered.
- `ucomi`/`comi` set ZF, PF and CF:

  | result | ZF PF CF |
  |---|---|
  | unordered | 1 1 1 |
  | gt | 0 0 0 |
  | lt | 0 0 1 |
  | eq | 1 0 0 |

  OF, SF and AF are cleared (`Cmp.rflags`). `comi` raises invalid on any
  NaN, `ucomi` only on a signalling NaN. DE is raised when no operand is a
  NaN and some operand is subnormal.
- The IEEE predicates are `eq` (quiet), `lt` and `le` (signalling) and
  `unordered` (quiet), each defined from `cmp`.

### `min`, `max`
- `minss a b` returns `a` if `a < b` (`cmp = lt`), else `b`. So if either
  operand is a NaN, or both are zeros of either signs, the result is `b`,
  unchanged.
- `max` is the same with `gt`.
- Invalid is raised for any NaN operand. DE as for comparisons.

### Conversions between formats (`convert src dst rm`)
- NaNs follow `NaN.convert`.
- Infinities and zeros keep their sign.
- Finite values are rounded. Widening is always exact.
- DE is raised for a subnormal source.

### Integer to float (`ofInt f rm n`)
- `round(n)`; `0` gives `+0`. Only precision (and, for tiny formats,
  overflow) can be raised.
- `cvtsi2ss`/`cvtsi2sd` from 32-bit and 64-bit sources are
  `ofInt` of the signed value. The unsigned sources are `ofInt` of the
  unsigned value.

### Float to integer, with truncation
- **Specification form** `toInt? f lo hi a`: truncation toward zero
  (`truncate`). Returns `none` iff `a` is a NaN or an infinity, or the
  truncated value is outside `[lo, hi]`.
- **x86 form** `cvtt f w a` (`cvttss2si`/`cvttsd2si`, `w ∈ {32, 64}`):
  - if `toInt?` is `some t`: `t` as `w` bits, with precision iff inexact;
  - otherwise the **integer indefinite** value `0x80…0`
    (`intIndefinite w`), with invalid.

  `DE` is never raised. The valid input that truncates to `INT_MIN` gives
  the same bits as the indefinite value; only the invalid flag tells them
  apart.

## 6. Worked bit examples

Each row is also a test: `tests/lean/X86FloatTest/BitExamples.lean` checks
it against the specification (`lake test`) and against the hardware
(`hwdiff`). MXCSR `1F80` is the default (nearest); `3F80` rounds down,
`5F80` rounds up and `7F80` rounds toward zero. Flags are MXCSR bits 0–5,
in hex.

| Instruction | MXCSR | Operands (a, b) | Result | Flags | Why it matters |
|---|---|---|---|---|---|
| `sqrtsd` | 1F80 | `8000000000000000` | `8000000000000000` | 00 | √(−0) = −0 |
| `sqrtss` | 1F80 | `80000000` | `80000000` | 00 | √(−0) = −0 |
| `subsd` | 1F80 | `3FF0…0`, `3FF0…0` | `0000000000000000` | 00 | 1 − 1 = +0 |
| `subsd` | 3F80 | `3FF0…0`, `3FF0…0` | `8000000000000000` | 00 | 1 − 1 = −0 under round-down |
| `subsd` | 5F80 / 7F80 | `3FF0…0`, `3FF0…0` | `0000000000000000` | 00 | +0 when rounding up or toward zero |
| `addsd` | 1F80 | `8000…0`, `0` | `0000000000000000` | 00 | −0 + +0 = +0 |
| `addsd` | 3F80 | `8000…0`, `0` | `8000000000000000` | 00 | … but −0 under round-down |
| `addsd` | 1F80 | `8000…0`, `8000…0` | `8000000000000000` | 00 | −0 + −0 = −0 |
| `mulsd` | 1F80 | `8000000000000001`, `3FD0…0` (0.25) | `8000000000000000` | 32 | a tiny negative result rounds to −0 (DE, UE, PE) |
| `mulsd` | 5F80 | same | `8000000000000000` | 32 | −0 when rounding up too |
| `mulsd` | 3F80 | same | `8000000000000001` | 32 | round-down gives −min subnormal |
| `cvtss2sd` | 1F80 | `7F800001` (SNaN) | `7FF8000020000000` | 01 | quieted; payload widened |
| `cvtss2sd` | 1F80 | `FFA5A5A5` | `FFFCB4B4A0000000` | 01 | sign kept |
| `cvtsd2ss` | 1F80 | `7FF0000000000001` (SNaN) | `7FC00000` | 01 | low payload bits dropped; the quiet bit keeps it a NaN |
| `cvtsd2ss` | 1F80 | `FFF5A5A5A5A5A5A5` | `FFED2D2D` | 01 | payload narrowed |
| `minss` | 1F80 | `3F800000`, `7F800001` | `7F800001` | 01 | second-operand SNaN returned unchanged |
| `minss` | 1F80 | `7F800001`, `3F800000` | `3F800000` | 01 | first-operand NaN: still the second operand |
| `maxss` | 1F80 | `3F800000`, `7F800001` | `7F800001` | 01 | as for min |
| `minss` | 1F80 | `00000000`, `80000000` | `80000000` | 00 | zeros: the second operand |
| `minss` | 1F80 | `80000000`, `00000000` | `00000000` | 00 | (so `min(−0, +0) = +0`) |
| `maxss` | 1F80 | `80000000`, `00000000` | `00000000` | 00 | |
| `maxss` | 1F80 | `00000000`, `80000000` | `80000000` | 00 | |
| `cvttsd2si` (32) | 1F80 | `7FF8000000000000` (NaN) | `80000000` | 01 | indefinite, invalid |
| `cvttsd2si` (32) | 1F80 | `41E0000000000000` (2³¹) | `80000000` | 01 | just above the range |
| `cvttsd2si` (32) | 1F80 | `C1E0000000200000` (−2³¹ − 1) | `80000000` | 01 | just below the range |
| `cvttsd2si` (32) | 1F80 | `C1E00000001FFFFF` | `80000000` | 20 | truncates to `INT_MIN`: valid, precision only |
| `cvttsd2si` (32) | 1F80 | `C1E0000000000000` (−2³¹) | `80000000` | 00 | `INT_MIN` exactly: no flags |
| `cvttsd2si` (32) | 1F80 | `41DFFFFFFFFFFFFF` | `7FFFFFFF` | 20 | `INT_MAX` |
| `cvttsd2si` (64) | 1F80 | `43E0000000000000` (2⁶³) | `8000000000000000` | 01 | indefinite |
| `cvttsd2si` (64) | 1F80 | `C3E0000000000000` (−2⁶³) | `8000000000000000` | 00 | `INT64_MIN`, no flags |
| `cvttsd2si` (64) | 1F80 | `C3E0000000000001` | `8000000000000000` | 01 | below the range |
| `cvtsd2ss` | 1F80 | `380FFFFFF8000000` (2⁻¹²⁶ − 2⁻¹⁵²) | `00800000` | 20 | tininess after rounding: no underflow |
| `mulss` | 1F80 | `00800000`, `3F7FFFFF` | `00800000` | 30 | exactly 2⁻¹²⁶ − 2⁻¹⁵⁰: rounds to 2⁻¹²⁶, but tiny with an unbounded exponent: UE PE |
| `divsd` | 1F80 | `0000000000000001`, `0` | `7FF0000000000000` | 04 | ZE outranks DE |
| `addsd` | 1F80 | `0000000000000001`, `7FF8000000000001` | `7FF8000000000001` | 00 | a QNaN operand suppresses DE |
| `sqrtsd` | 1F80 | `8000000000000001` | `FFF8000000000000` | 01 | invalid outranks DE; default NaN |

## 7. Register-level notes for instruction semantics

- **The rest of the register.** This library's operations are functions
  on the low lane only (`BitVec 32` / `BitVec 64`). What the instruction
  does with the rest of the destination register is the **instruction
  semantics' responsibility**, and it differs between encodings (Intel SDM
  Vol. 2, the Operation sections of `ADDSD` and of
  `VFMADD132SD/VFMADD213SD/VFMADD231SD`; the `ss` forms likewise with bit
  32 in place of bit 64):
  - **Legacy SSE** (`addsd xmm1, xmm2/m64`, likewise `sub mul div sqrt
    min max cvt*` scalar forms): only the low lane is written; bits
    64 to MAXVL−1 (`ss`: 32 to MAXVL−1) of the destination are unmodified.
  - **VEX scalar arithmetic** (`vaddsd xmm1, xmm2, xmm3/m64`, and the other
    three-operand VEX scalar forms): `DEST[63:0]` is the result,
    `DEST[127:64] := SRC1[127:64]`, copied from the *first source* (which
    need not be the old destination), and `DEST[MAXVL−1:128] := 0`.
  - **FMA3 scalar** (`vfmadd132sd xmm1, xmm2, xmm3/m64`, and the `213`/`231`
    forms): the destination is also a source; `DEST[127:64]` keeps the
    destination's own bits (the other elements of the low 128 bits are
    preserved) and `DEST[MAXVL−1:128] := 0`.
- **Comparisons** write RFLAGS: ZF, PF and CF as tabled above, with OF, SF
  and AF cleared.
- **Integer results** of `cvtts*2si` with a 32-bit destination zero-extend
  into the 64-bit register. That too is the instruction semantics' concern.

## 8. Environment — `X86Float/Env.lean`

`Env` is MXCSR:
- rounding control `rc` (`RoundingControl`: nearest, down, up, toward zero;
  bits 13–14);
- `ftz` (bit 15) and `daz` (bit 6);
- the six exception masks (bits 7–12; `true` means masked);
- the six sticky flags (bits 0–5).

`Env.ofMXCSR` and `Env.toMXCSR` convert, and `Env.default` is `0x1F80`.

Every environment-aware operation (`EnvOps.add`, …) returns an `Outcome`:
- `ok result raised`; or
- `fault raised`, for an unmasked exception. **The destination is not
  written** (hardware-confirmed for every exception kind).

`Env.update env o` ORs the raised flags into the sticky flags, so a sequence
of operations is an `Env` transformer.

The rules, in order (`EnvOps.rounded`, `EnvOps.unrounded`):

1. **DAZ.** With DAZ set, each subnormal floating-point source becomes a
   zero of the same sign before anything else, so DE is never raised. This
   covers arithmetic, conversions, comparisons, `min`/`max` and `cvtts*2si`.
   For example, `minsd(+0, denormal)` under DAZ returns `+0`: the zeroed
   second operand.
2. **Pre-computation exceptions.** Invalid, divide-by-zero and denormal are
   computed by the masked specification. If one is raised and unmasked, the
   instruction faults with exactly the pre-computation flags.
3. **The unbounded-exponent result.** Overflow and underflow are judged on
   the result computed as though the exponent range were unbounded. This is
   the same operation evaluated in a format with the destination's
   precision and an exponent range wide enough that the operation neither
   overflows nor underflows: `Format.wide f` for operations on values of
   `f`; `Format.convWide src dst` for a conversion, whose exponent range
   covers both formats (binary64 `2^-1022` converted to a format with a
   narrow exponent range is exact and tiny there, not zero); and
   `Format.intWide f n` for the integer `n`, whose range covers `|n|` (the
   exact `2^32` converted to `tiny33` with overflow unmasked faults with OE
   alone). For binary32 and binary64 these are `Format.wide` of the
   destination, or binary64's exponent range for `cvtsd2ss`
   (`Format.convWide_*`, `Format.intWide_*`). The result is *tiny* when
   that value is nonzero and below `2^emin` in magnitude (tininess after
   rounding).
   - **Overflow unmasked:** fault with the pre-computation flags, OE, and PE
     if the unbounded result is inexact. Example: `mulsd(2^1023, 2)` faults
     with OE only, since it is exact.
   - **Underflow unmasked and tiny:** fault, even when the result is exact,
     with the pre-computation flags, UE, and PE if the unbounded result is
     inexact. FTZ has no effect while underflow is unmasked.
4. **FTZ.** Underflow is masked here. With FTZ set, a tiny result is
   replaced by a zero of the result's sign, raising UE and PE, even when the
   tiny result was exact. Tininess is that of rule 3, the
   *unbounded-exponent* rounded result, not of the result rounded into the
   destination format:
   - a result whose unbounded-exponent rounding reaches the minimum normal
     is not tiny and is not flushed: `cvtsd2ss(2^-126 − 2^-152)` gives
     `0x00800000` with PE only, with or without FTZ;
   - a result whose unbounded-exponent rounding is below `2^emin` is tiny
     and is flushed, even when its rounding into the destination gives the
     minimum normal: `mulss(0x00800000, 0x3F7FFFFF)` is exactly
     `2^-126 − 2^-150`, representable with an unbounded exponent and the
     midpoint between the largest subnormal and `2^-126`. It rounds to
     `0x00800000` with UE and PE without FTZ, and gives `+0` with UE and
     PE under FTZ (both hardware-confirmed, `KatModel`).
5. **Precision unmasked:** if the masked result raises PE, the instruction
   faults with all of that result's flags. For example, a masked overflow
   under unmasked precision faults with OE and PE.
6. Otherwise the result is written with its flags.

`cvtsi2s*` goes through rule 3 too: only PE, and for tiny formats OE, can
arise. Instructions that do not round a floating-point result go through
rules 1, 2, 5 and 6 only: comparisons, `min`/`max` and `cvtts*2si`.

All of this is checked against hardware in every MXCSR setting:
- each of the four rounding-control settings;
- FTZ, DAZ, and FTZ with DAZ;
- each exception unmasked alone, and all exceptions unmasked;
- FTZ with underflow unmasked (MXCSR `0x9780`): FTZ has no effect, and
  `mulsd(2^-1022, 0.5)` traps with UE without writing the destination
  (a known-answer case);

with `hwdiff --model env --envs all`, with no
mismatches on AMD Zen 4.

## 9. Exact scaling and double rounding — `X86Float/Theory/Scaling.lean`, `X86Float/Theory/DoubleRounding.lean`

### `scaleB f rm a k`

`Spec.scaleB f rm a k` is IEEE 754-2019 §5.3.3 `scaleB(a, k)` with SSE
flag conventions:

- for a NaN, the quieted operand (`NaN.quiet a`), with invalid iff `a` is
  signalling;
- for an infinity, `a` unchanged, with no flags;
- otherwise `finite f rm (a·2^k) a.sign` (§2), so zeros keep their sign.
  The flags are those of rounding, plus DE iff `a` is subnormal.

x86 has no scaleB instruction. These results connect it to the
instructions:

| Theorem | Statement |
|---|---|
| `mul_pow2`, `mul_pow2_left` | If `p` encodes `2^k` and `a` is not a NaN, then `mul a p` and `mul p a` are `scaleB a k`, with DE added iff `p` is subnormal. |
| `mul_pow2_nan`, `mul_pow2_left_nan` | For a NaN `a`, `mul a p = mul p a = scaleB a k`: the quieted `a`, with invalid iff `a` is signalling (`Spec.mul`'s NaN rule with one NaN operand). |
| `mul_pow2_of_normal` | If `p` encodes `2^k` and `emin ≤ k`, both orders equal `scaleB a k` exactly, for every `a`. |
| `div_pow2`, `div_pow2_of_normal` | The same for `div a p` and `scaleB a (−j)`. |
| `div_one` | `div a 1 = scaleB a 0`. |
| `scaleB_zero` | `scaleB a 0 = (a, DE iff a subnormal)` for non-NaN `a`. |
| `add_self` | `add a a = scaleB a 1`, for every `a`. |
| `scaleB_exact` | If `a` is finite and `a·2^k` is representable, the result is exactly `a·2^k` with `a`'s sign, and the only possible flag is DE (iff `a` is subnormal). |
| `scaleB_exact_of_normal` | The same, under `2^emin ≤ |a·2^k| ≤ maxFinite`: scaling in the normal range is exact. |
| `round_mul_two_pow` | If `q` and `q·2^k` are in the normal range (`≥ 2^emin` in magnitude, and their rounded magnitudes `≤ maxFinite`), then `round (q·2^k)` is `round q` scaled by `2^k`, with the same flags and sign. |

### Double rounding through round-to-odd

`round_round_odd_of_minQuantumExp`: for well-formed formats `f` (the target)
and `g` (the intermediate) with

- `f.p + 2 ≤ g.p` (two extra bits of precision),
- `g.minQuantumExp + 2 ≤ f.minQuantumExp` (`g`'s smallest quantum is at least
  two bits finer than `f`'s; `g`'s subnormals may supply the spacing, e.g.
  target `⟨3, 5⟩` through `⟨4, 7⟩`), and
- `f.emax + 1 ≤ g.emax`,

and every rounding mode `rm` and rational `q`:

    round f rm (round g .odd q).1.rat = round f rm q

This is equality of the (value, flags) pair, so overflow, underflow (with
x86 tininess after rounding) and precision are also unchanged. The flags of
the intermediate step are not included: a caller that or's them in gets an
extra precision flag exactly when `q` is not representable in `g`. In that
case `q` is not representable in `f` either, so the final precision flag is
set anyway. `binary32` through `binary64` satisfies the hypotheses.
`round_round_odd` is the corollary under the older, stronger lower-range
hypothesis `g.emin + f.p ≤ f.emin` (`f`'s subnormals are normal in `g`).

Nat-level corollaries: `round_odd_nat` shows that, for an integer `n` with
`g.p + s` bits, round-to-odd onto `g` is `(n >> s | sticky) << s`, where
sticky is 1 iff a nonzero bit was dropped. `round_odd_nat_shift1` is the
`s = 1` case, `2·(n/2 | n%2)`.

Round-to-nearest-even does **not** have this property, even with a much
wider intermediate format. `double_rounding_nearest_counterexample`
(`decide +kernel`): for `n = 0x1000001000000001`,
`F64.toF32 (F64.ofInt64 n) = 0x5D800000` but `F32.ofInt64 n = 0x5D800001`.
The intermediate rounding to `binary64` loses the low bit that broke the
tie.

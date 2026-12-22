# Specification of lean-hardware-float

This document states every rule of the specification layer in prose, next to
the Lean definition that implements it, so that the specification can be
audited without reading any proof. The sources are IEEE 754-2019, the
Intel SDM (Vol. 1 §4.8–4.9 and Chapter 11; Vol. 2 instruction pages) for
x86-64, read beside the AMD64 Architecture Programmer's Manual (the APM),
the Arm ARM (DDI 0487) pseudocode for AArch64, and C11 Annex F for
the C views. Where they say nothing, the rule is observed on hardware or
on a library: *Sources, and what was observed*, below, lists every such
rule with the machine and the evidence. Every SSE, SSE2 and FMA3 rule
below has been checked against hardware with `tests/hw` (see
`tests/ORACLES.md`) on an AMD EPYC 9R14 (Zen 4), which agrees with every
rule, including FMA `0 × ∞ + qNaN` (see `fma`). The AArch64 rules have
been checked on a Graviton4 with `tests/hw/a64`, except in settings with a
trap enable set.
No trap enable sticks on that machine, so the driver runs none of them,
including those where no trap is expected, such as `FZ` with `UFE` (§18).

The architecture-neutral definitions (formats, encodings, rounding, the
literal grammar, conversion and printing, and the operations' building
blocks) are in the `IEEEFloat` library, namespace `IEEEFloat`. The x86
definitions are in `X86Float` and the AArch64 ones in `AArch64Float`
(§18 to §20). `import X86Float` also imports the `IEEEFloat` modules it
is built on, and their names stay `IEEEFloat.*`. The paths in the headings
name the files that define the rules. The operations are specified once, generically in an
architecture `Policy`, and the x86 operations are the instances at
`x86Policy` (§16).

## Sources, and what was observed

This section says where each rule of this document comes from. A rule
that a standard or a manual fixes is *specified*. A rule seen on hardware or
on a library, where no permitted source fixes it, is *observed*,
and the table below names the machine and the evidence for each. A rule
that this library defines where no instruction or routine exists is
*chosen*. The tables below are meant to list every rule that is observed
or chosen; a rule that they do not list is specified, and an omission is
a bug in this section.

### Order of authority

1. **IEEE 754-2019** fixes the formats, the values, the rounding of finite
   results, the exceptions and when they are signalled, and the
   sign-bit operations. It leaves some choices to the implementation:
   which NaN a result carries and its payload, the default NaN, whether
   tininess is detected before or after rounding, and what happens on
   trapped exceptions, among others.
2. **The architecture manual** makes those choices for its target. For
   x86-64 (SSE, SSE2, FMA3 and x87) it is the Intel 64 and IA-32
   Architectures Software Developer's Manual (the SDM). For AArch64 it is
   the Arm Architecture Reference Manual for A-profile, DDI 0487 (the Arm
   ARM), its pseudocode first; where the prose permits more than the
   pseudocode does, the specification permits what the prose permits
   (§18, trapped flags in FPSR). For x86-64 the AMD64 Architecture
   Programmer's Manual (the APM) is read beside the SDM: Vol. 1,
   *Application Programming* (24592, rev. 3.25), Chapter 4 for SSE and
   Chapter 6 for x87; Vol. 4, *128-Bit and 256-Bit Media Instructions*
   (26568, rev. 3.27); and Vol. 5, *64-Bit Media and x87 Floating-Point
   Instructions* (26569, rev. 3.16). Every x86 rule below has been checked
   against it. Where the APM states a rule and agrees, it is cited beside
   the SDM; where the SDM is silent or contradicts itself and the APM
   states the rule, the rule is specified; *Where the sources disagree*
   lists the rest.
3. **C11** (§5.2.4.2.2, §6.3.1.4, §6.3.1.5, §7.12 and Annex F) for the C
   views (§15, §17, §19, §26, §28), on top of the architecture model.
   Where C leaves a result unspecified, the C view computes one result,
   which is a chosen rule, and the `…Permitted` predicates accept every
   result C allows.
4. **Observation.** Where the manual says nothing, says it ambiguously or
   contradicts itself, and for binary128, where no manual describes the
   routines at all, the rule is what the hardware or the library does when
   run on inputs. Where the AMD and Intel test machines agree with each other
   against the SDM, the x87 specification follows them; otherwise it
   follows the SDM (PLAN.md, *x87 extended*).
5. **Libraries as black boxes.** glibc (`strtod`, `strtof`, `strtold`,
   `printf`, `fmal`, `sqrtl`) and the libgcc soft-float routines are run
   on inputs and their outputs compared. Their source, tests and notes are
   never read. They are a source of rules only for binary128 (§28), where
   the routines are the only definition there is; everywhere else they
   are oracles. Lean core's `Float` is the subject of §21, not a source.

### Machines

| Name used here | Identification | Software | Used for |
|---|---|---|---|
| AMD EPYC 9R14 | AuthenticAMD, family 0x19, model 0x11, stepping 1 (Zen 4) | Linux 6.12.120-145.219.amzn2023 (the x87 reports; `cwseq.txt` 6.18.65-133.195.amzn2023); `scale.txt`: microcode `0xa10115b`, Linux 6.12.120-145.220.amzn2023, glibc 2.34, GCC 11.5, Lean 4.38.0-rc2 | `tests/hw` (SSE, SSE2, FMA3), `tests/hw/x87`, the benchmarks |
| Intel Xeon 8488C (reports) | GenuineIntel, family 0x6, model 0x8f, stepping 8 (Xeon Platinum 8488C, Sapphire Rapids) | Linux 6.18.65-133.195.amzn2023 | the x87 observation reports in `tests/hw/x87/observations/GenuineIntel-0x6-0x8f/` |
| Intel Xeon 8488C (m7i) | EC2 m7i.large, CPUID leaf 1 EAX `0x000806F8` (family 0x6, model 0x8f, stepping 8) | Amazon Linux 2023, glibc 2.34, GCC 11.5; kernel and microcode not captured for `check.txt`; `scale.txt`: microcode `0x2b000670`, Linux 6.18.65-135.196.amzn2023, glibc 2.34, GCC 11.5, Lean 4.38.0-rc2 | `tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/`: `check.txt` (from `check.c` and `check-sqrtl.c`): x87 NaN ties, the denormal flag of `fstp`, square roots of a negative denormal; `scale.txt`: `fscale`, `fxtract`, `fprem`, `fprem1` (§31) |
| Graviton4 | AWS c8g, Neoverse V2, `MIDR_EL1` `0x410FD4F1`, `fp16` and `bf16` | Amazon Linux 2023, glibc 2.34, the libgcc of GCC 11.5 and of GCC 14.2; kernel not recorded | `tests/hw/a64`, `tests/f128`, the binary128 literal oracles, the C library run of the exact functions (`tests/libm/observations/ARM-0x41-0xd4f/`: kernel 6.18.65-133.195.amzn2023, GCC 11.5, Clang 15.0.7) |
| GitHub-hosted runners | x86-64 (`ubuntu-latest`) and arm64 (`ubuntu-24.04-arm`); the vendor and model are printed in each job's log and not kept in the repository | Ubuntu, the runner's glibc | CI and the nightly jobs, including `tests/hw` and `tests/hw/a64` |

The microcode revision is recorded only in the headers of
`tests/hw/observations/AuthenticAMD-0x19-0x11/fma-upper.txt` and
`tests/hw/x87/observations/AuthenticAMD-0x19-0x11/scale.txt` (AMD EPYC
9R14, `0xa10115b`), and of
`tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt` (Intel
Xeon 8488C, `0x2b000670`). The x86 results
of `tests/hw` (SSE, SSE2 and FMA3) recorded in `STATUS.md` are from the
AMD EPYC 9R14; on Intel they have run only on GitHub-hosted runners, whose
model is not kept.

### Observed rules

The kind is why the rule is observed: the source says nothing (*silent*),
says it in words that admit more than one reading (*ambiguous*),
disagrees with itself (*self-contradictory*), or is contradicted by every
machine run (*contradicted*); for binary128 there is no source (*none*).
The kind is the SDM's; what the APM says on the same point follows it in
the same cell.
Report paths are under `tests/hw/x87/observations/`; the AMD and Intel
reports of the same name in `AuthenticAMD-0x19-0x11/` and
`GenuineIntel-0x6-0x8f/` are identical line for line apart from their
header, so a line number holds for both.

| # | Rule | § | Kind | Machines | Evidence |
|---|---|---|---|---|---|
| 1 | x87: of two NaNs of the same kind with equal significands and opposite signs, the positive one wins, in either order | §23, §25 | silent; the APM says the result is undefined (Vol. 1 Table 6-7, note 4, p. 306) | AMD EPYC 9R14, every arithmetic form; Intel Xeon 8488C (m7i), `fadd` and `fmul` of one quiet pair and `fadd` of one signalling pair, in both orders | AMD: `x87arithdiff` on its 228-value corpus, which holds these pairs (`tests/ORACLES.md`, *x87 arithmetic and comparisons*); the run is recorded there, its report is not kept. Intel: `GenuineIntel-0x6-0x8f-m7i/check.txt`, the six NaN lines |
| 2 | x87: `C1` is 1 when the result is inexact and larger *in magnitude* than the exact value, in every rounding mode, for the masked arithmetic and `fsqrt` at every precision control, the masked `fst`/`fstp` and `fist`/`fistp`, and the value written after the rebias of an unmasked OE or UE to a register | §23, §25, §27 | ambiguous ("rounded up"). The APM uses the same words on its Vol. 5 pages. Its Vol. 1 Table 6-22 (p. 337) sets "C1 = 1 for round up, C1 = 0 for round toward zero", and its `FISTTP` page (p. 262) calls truncation "rounded down"; both read as magnitude, but neither says so | AMD EPYC 9R14; Intel Xeon 8488C (reports) | `c1.txt`, `pc.txt`; `note-3c-c1.txt` items 1 to 3 |
| 3 | x87: `fcomi`, `fcomip`, `fucomi`, `fucomip` leave `C1` unchanged | §25, §27 | contradicted (the Vol. 2 `FCOMI` page says cleared). The APM disagrees with itself: its Vol. 5 `FCOMI` page (p. 238) gives `C1 = 0` only for a stack underflow, its `FUCOMI` page (p. 319) gives `C1 = 0` | AMD EPYC 9R14; Intel Xeon 8488C (reports); GitHub-hosted runners of both vendors | `note-3c-c1.txt` item 5; `scripts/x87-arith-tests.sh vendor` in CI and nightly |
| 4 | x87 precision control single and double: a tiny result is rounded at the fixed quantum `2^(−16382−p+1)`, not on the extended subnormal grid | §27 | silent (the SDM says the rounding is to 24 or 53 bits with the extended exponent range, which is specified; it does not say where a tiny result is rounded). The APM says the same (Vol. 1 §6.3.5, p. 309) and is silent on tiny results | AMD EPYC 9R14; Intel Xeon 8488C (reports) | `pc.txt`, `pcb.txt`; `note-3a-pc.txt` item 1 |
| 5 | x87 unmasked exceptions, which flags are recorded: with IE, ZE or DE unmasked, that flag alone, and a masked lower condition of the same operation is dropped; with OE or UE unmasked and a register destination, OE or UE, with PE when the rebiased rounding is inexact and DE when the operation raised a masked DE | §27 | silent; the APM too (Vol. 1 Table 6-22, pp. 337–338, names the flag of the response and, for OE or UE to a register, PE) | AMD EPYC 9R14; Intel Xeon 8488C (reports) | `unmasked.txt`; `note-3b-unmasked.txt`, "Priority" |
| 6 | x87: an invalid comparison with IE unmasked still writes the unordered codes and does not pop | §25, §27 | contradicted (the `FCOM*` and `FCOMI*` pages say the codes are not set). The APM's Vol. 5 pages do not make the codes depend on the mask; its Vol. 1 Table 6-22 (p. 337) says the destination and `TOP` are not changed, which agrees on the pop | AMD EPYC 9R14; Intel Xeon 8488C (reports) | `unmasked.txt`; `note-3b-unmasked.txt`, "IE unmasked" |
| 7 | x87: `fldcw` that unmasks a set flag sets `ES` and `B` at once. That the exception is then delivered at the next waiting instruction, an `fldcw` included, is specified (the Vol. 2 `FLDCW` page) | §27 | silent. The APM is silent on `ES` and `B` too (Vol. 1 §6.2.2.8, p. 291, says only that `ES` is computed at each instruction boundary), and disagrees with itself on the delivery: its Vol. 5 `FLDCW` page (p. 266) says the next x87 instruction, as the SDM does, while Vol. 1 §6.4.9 (p. 324) says the next *non-control* instruction and lists `FLDCW` as a control instruction | AMD EPYC 9R14 (two machines of that model); Intel Xeon 8488C (reports) | `cwseq.txt`; `note-3d-fldcw.txt` items 1 and 2; item 3 for the delivery (with a fault pending, the next `fldcw` delivers it, with the fault at the `fldcw`, and does not load its word) |
| 8 | binary128 runtime: NaN selection is A64's, for two operands (`+ − × ÷`, libgcc) and for one (`sqrtl`, glibc) | §28 | none | Graviton4; libgcc of GCC 11.5 and 14.2; glibc 2.34 | `tests/f128/obs/calibration.a64-graviton4-gcc11`, `…-gcc14` (vectors named in `calibration.label`), the `nan2` and `nan1` vectors |
| 9 | binary128 `fmal`: a signalling NaN in the order `z, x, y`, a quiet NaN in the order `x, y, z` | §28 | none | Graviton4, glibc 2.34 | as row 8, the `nan3` vectors |
| 10 | binary128 `+ − × ÷` and `fmal`: the default NaN is `0x7FFF_FFFF_…_FFFF` | §28 | none | Graviton4, as row 8 | as row 8 |
| 11 | binary128 `sqrtl`: the default NaN is A64's, `0x7FFF_8000_…_0000` | §28 | none | Graviton4, glibc 2.34 | as row 8 |
| 12 | binary128 `fmal(0, ∞, qNaN)` is the default NaN with invalid | §28 | none | Graviton4, glibc 2.34 | as row 8 |
| 13 | binary128: tininess is detected before rounding, and `IDC` is never raised. (That an exact tiny result raises no underflow is IEEE 754-2019 §7.5, and the recordings agree.) | §28 | none | Graviton4, as row 8 | `tests/f128/obs/tininess.a64-graviton4-gcc11` (GCC 11.5 only), and row 8 |
| 14 | binary128: `FPCR.FZ` and `FPCR.DN` change nothing | §28 | none | Graviton4, as row 8 | the 237 `FZ`/`DN` vectors of row 8 |
| 15 | binary128: NaN conversions to and from binary16, 32 and 64 are A64's `FPConvertNaN` | §28 | none | Graviton4, as row 8 | as row 8 |
| 16 | binary128: a conversion to an integer of a NaN, an infinity, or a value whose truncated integer is out of range gives the bound on the operand's side, NaNs by their sign, with invalid alone. (In range, the truncated value with inexact when it differs, as C11 F.4 permits.) | §28 | none | Graviton4, as row 8 | as row 8 |
| 17 | x87 `fprem`, `fprem1`, partial reduction (`D ≥ 64`): `N = 32 + (D mod 32)` | §31 | silent (the SDM's pseudocode: "an implementation-dependent number between 32 and 63"). The APM states this rule (Vol. 5 `FPREM` and `FPREM1` pages, pp. 282 and 284, *Action*: `N = 32 + (ExpDiff mod 32)`), so for AMD processors it is specified; it is in this table because the SDM leaves `N` to the implementation; the Intel Xeon 8488C (m7i) follows it too. `X87.Ext.fpremNWith` takes `N` as a parameter | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `AuthenticAMD-0x19-0x11/scale.txt` part 2 (lines 110–142, 143–175): 33,600 partial `fprem` and 33,691 partial `fprem1` cases, every one agreeing with the rule, and for each residue of `D mod 32` a case whose result only that `N` reproduces; `GenuineIntel-0x6-0x8f-m7i/scale.txt` part 2, the same lines and counts |
| 18 | x87 `fprem`, `fprem1`: `D` is the difference of the operands' exponents `⌊log₂ \|v\|⌋`, for a denormal or pseudo-denormal operand too, not the difference of the biased exponent fields | §31 | silent (the SDM's `exponent(ST(0))`). The APM too (`Exponent(ST(0))`, the same pages) | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 110 and 143: the 6,899 and 6,847 partial cases with a denormal operand agree; taking `D` between the biased exponent fields throughout (for the cutoff `D < 64`, for `N` and for the shift `D − N`) fails 920 and 915 of them; the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 19 | x87 `fprem`, `fprem1`, complete reduction: `C0`, `C3`, `C1` are bits 2, 1 and 0 of the quotient's magnitude `\|Q\|`, also when `Q` is negative | §31 | ambiguous (the SDM's `LeastSignificantBits(Q)`, of a signed `Q`). The APM is as ambiguous: `Quotient mod 8` (Vol. 5 pp. 282, 284) | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 14–28 (`[qbits]`, `[qbits-tie]`): for example `fprem` of −6 by 1 gives `C0 C3 C1 = 1 1 0` (line 19), `fprem1` of −1.5 by 1 gives `0 1 0` (line 28); the two's complement of the quotient would give `0 1 0` and `1 1 0`; the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 20 | x87 `fprem`, `fprem1`, partial reduction: `C0`, `C3`, `C1` are cleared | §31 | self-contradictory (the pseudocode does not set them; the *FPU Flags Affected* list gives the quotient bits). The APM disagrees with itself: its *Action* clears them (Vol. 5 pp. 282, 284), its condition-code tables (pp. 283, 285) give the quotient bits with no exception | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 32–35 (`[partial-codes]`, codes preset to 1 and to 0), and part 2; the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 21 | x87 `fprem`, `fprem1` with a NaN result (a NaN operand, an infinite dividend, a zero divisor, an unsupported encoding): `C1` and `C2` cleared, `C0` and `C3` left unchanged | §31 | silent. The APM clears `C2` for an infinite dividend or a zero divisor (Vol. 1 Table 6-21, p. 335) and says nothing of `C0`, `C3`, nor of NaN operands | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 36–59 (`[prem-nan]`, codes preset to 1 and to 0); the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 22 | x87 `fxtract`: a NaN gives the NaN, quieted, in both `ST(0)` and `ST(1)`; an unsupported encoding gives the indefinite in both | §31 | silent: the SDM and the APM (Vol. 5 `FXTRACT` pages, pp. 325–326) name the invalid exception only | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 60–65 and 73–78 (`[fxtract]`); the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 23 | x87 `fscale`: `±∞ · 2^(−∞)` and `±0 · 2^(+∞)` give the indefinite with invalid | §31 | self-contradictory (Table 3-36 marks them invalid; the `#IA` list of the same page omits them). The APM is silent: its Vol. 5 `FSCALE` page (p. 295) lists IE for a signalling NaN or an unsupported operand only | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 86–89 and 92–95 (`[fscale]`); the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 24 | x87 `fscale` and `fxtract` leave `C0`, `C2` and `C3` unchanged | §31 | silent (the SDM calls them undefined). The APM too (Vol. 5 pp. 294, 325: `U`) | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 60–97 (preset to 1, and to 0 in the `_p0` lines), and part 3; the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |
| 25 | x87 `fscale`: `C1` is 1 when the result is inexact and larger in magnitude than the exact value, as in row 2 | §31 | ambiguous ("rounded up"). The APM uses the same words (Vol. 5 p. 294) | AMD EPYC 9R14, Intel Xeon 8488C (m7i) | `scale.txt` lines 98–101 (`[fscale-c1]`: a negative tiny result, `C1 = 1` rounding down and to nearest, 0 up and toward zero), and part 3; the same lines of `GenuineIntel-0x6-0x8f-m7i/scale.txt` |

The recordings in `tests/f128/obs/` carry no header naming the machine or
the libraries; the file names and this table are the record. The
x86-64 `__float128` recording (`tests/f128/obs/calibration.x86-64`) is
from a machine whose model is not recorded.

The x87 rules of §23 to §27 that are not in this table come from the SDM
and the APM and were checked on the AMD EPYC 9R14 (`tests/hw/x87`) and,
for §27, on both machines. Among them, the reports confirm several that
the manuals state: `fst`/`fstp` raise no DE for a denormal source (the
Vol. 2 `FST` page, and the APM's Vol. 5 `FST` page, p. 303, which lists
no DE; `unmasked.txt` lines 686 and 752, and `check.txt`); an unmasked OE
or UE on `fst`/`fstp m32fp`/`m64fp` writes nothing, does not pop and
records OE or UE alone (Vol. 1 §8.5.4 to §8.5.6; APM Vol. 1 Tables 6-21
and 6-22, pp. 336–338), and gives `C1 = 0` (`note-3c-c1.txt` item 4;
the APM's `C1` rule in Table 6-22 is for a register destination only);
`fld m32fp`/`m64fp` of a denormal with DE unmasked still pushes the
widened value (the note on the Vol. 2 `FLD` page; `unmasked.txt` lines
3649, 3650, 3654, 3655, `[den32] fld32 cw=037d`: status `f982`, `TOP` 7,
the widened value in `R7`; `note-3b-unmasked.txt`, "DE unmasked"), where
the SDM's general rule, Vol. 1 §8.5.2, and the APM's Vol. 1 Table 6-22
(p. 337) say `TOP` is unchanged (*Where the sources disagree*); the
extended exponent range under precision control (APM Vol. 1 §6.3.5;
`note-3a-pc.txt` item 2); and tininess judged on the result rounded to
the precision control with an unbounded exponent (Vol. 1 §4.9.1.5).

The x87 rules of §31 that are not in this table come from the SDM (read
in its September 2026 edition, 325383-093US) and the APM and were checked
on the AMD EPYC 9R14 and the Intel Xeon 8488C (m7i) (`x87scalediff`). One the SDM leaves open and the
APM states: `fprem1` rounds the quotient to the nearest integer with ties
to even (the SDM's `FPREM1` page, Vol. 2A p. 3-368: "the nearest integer
value"; the APM's Vol. 5 `FPREM1` page, p. 284: "the nearest even
integer"). Both manuals specify that `fxtract` of a zero with ZE masked
stores `−∞` in `ST(1)` and the zero with its sign in `ST(0)` (the SDM's
`FXTRACT` page, Vol. 2A p. 3-420; the APM's Vol. 5 `FXTRACT` page, p. 325,
and Vol. 1 Table 6-21, p. 335). The hardware agrees with both
(`scale.txt` lines 22–28, 66–67).

One rule moved out of this table when the APM was read. `fcomi`,
`fcomip`, `fucomi` and `fucomip` raise DE for a denormal operand compared
with a number, and for a pseudo-denormal one. The SDM contradicts itself
here (Vol. 1 Table C-2 lists DE, the Vol. 2 `FCOMI` page does not). The
APM states it: its Vol. 5 `FCOMI` and `FUCOMI` pages (pp. 238, 320) list
DE for a denormal source operand, and Vol. 1 §6.3.3.3 (p. 304) says a
pseudo-denormal source raises DE. The hardware agrees: for a denormal,
the AMD EPYC 9R14 and the Intel Xeon 8488C (`unmasked.txt` lines 1166,
1186, `[den,one] fcomi` and `fucomi` of `0000:4000000000000001`: status
`…02`); for a pseudo-denormal, the AMD EPYC 9R14 (`x87arithdiff`).

The SSE, SSE2 and FMA3 rules of §2 to §8 come from the SDM and
were checked on the AMD EPYC 9R14 (`tests/hw`), the FMA3 NaN priority of
each form included (Vol. 1 §14.5.1 and Table 14-17). The APM agrees with
each of them that it states, and the sections cite it. For FMA3 it says
only that a signalling NaN source raises IE (the Vol. 4 `VFMADDnnnSD`
and `VFMADDnnnSS` pages, pp. 1052, 1056); it gives neither the NaN
priority of each form nor the result and flags of `0 × ∞ + qNaN`
(Vol. 1 §4.7.5 and those pages are silent), so these rest on the SDM
alone. The A64 rules of
§18 to §20 come from the Arm ARM. They were checked on the Graviton4
(`tests/hw/a64`), and CI runs the same differential suite on the
GitHub-hosted arm64 runner (`ubuntu-24.04-arm`), whose core is not kept
in the repository. The trap outcomes are the exception: no trap enable
sticks on the Graviton4, so they are checked only against the Arm ARM's
rules.

### Behaviour that is observed but not modelled

These are facts about instructions or libraries that the specification
does not adopt. Where a test compares against one of them, it leaves that
part out, and `tests/ORACLES.md` records it.

- F16C and AVX512-BF16 (§14): `vcvtph2ps` raises no DE and ignores DAZ;
  `vcvtneps2bf16` raises no flags and reads a subnormal source as zero.
  AMD Zen 4; the model is not recorded.
- glibc `fmal` on x87 `long double` raises DE where the SDM's priority
  suppresses it, raises invalid for `±0 × ±∞ + qNaN`, and reads
  non-canonical encodings as values; glibc `sqrtl` raises DE for a negative
  denormal. AMD EPYC 9R14. On the Intel Xeon 8488C (m7i), `sqrtl` of the
  negative x87 denormal `8000:0000000000000001` leaves x87 status `0002`
  (DE), and `sqrtf(0x80000001)` leaves MXCSR `0x1F83` (IE and DE), where
  `sqrtss` gives `0x1F81` (IE alone, as the SDM's priority says)
  (`GenuineIntel-0x6-0x8f-m7i/check.txt`).
- The x86-64 `__float128` routines with two NaN operands choose the NaN by
  significand (`__addtf3` and the others), but `fmaf128` does not
  (`calibration.x86-64` line 339: `fmaf128(sA, 1, sC)` gives `sA`
  quieted); their default NaN is `0xFFFF_8000_…_0000` and they detect
  tininess after rounding (§28).
- glibc `strtof128` on x86-64 detects tininess after rounding (§28).

### Chosen rules

Where there is no instruction or routine to follow, or a standard leaves
a value open, the library picks one. These rules are neither specified
nor observed.

- x87 `fma` (and so the C view's `fmal`, §25, §26). The single rounding
  is C11 §7.12.13.1's. The choices are the NaN rule over three operands
  (the x87 rule extended), and `0 × ∞ + qNaN`, which returns the quiet NaN
  without invalid. glibc's `fmal` differs (above).
- binary16 and bfloat16 on x86 (§14): the SSE rules at that format.
- `C.fmin` and `C.fmax` (§15): two quiet NaNs give the first, quieted, and
  the predicates of §17 accept any quiet NaN; two zeros of opposite signs
  give `−0` for `fmin` and `+0` for `fmax` (the bitwise OR and AND), and
  the predicates accept either zero.
- The x86 Annex F conversions to unsigned integers (§15). Invalid for a
  NaN or an out-of-range value is F.4's; the value then, `2^w − 1`, is
  chosen. Inexact for a non-integral value in range, which F.4 leaves
  open, is chosen too.
- `long double` on x87, functions with no instruction (§26): an
  unsupported encoding is read as the instruction rule reads it. glibc
  differs (above).
- `fnclex` keeps `C0` to `C3` (§27), which the SDM and the APM leave undefined.
- `TrapImpl`'s defaults (§18): one of the trap outcomes the Arm ARM
  permits. `Outcome.Permitted` is the specification; the default is the
  outcome `finish` computes when no other implementation is named.
- The printed forms of infinities and NaNs (`inf`, `qnan:0x…`,
  `snan:0x…`, §10), which no standard fixes.

### Where the sources disagree

- SDM Vol. 1 Table C-2 and the Vol. 2 `FCOMI` page, on DE for `fcomi`
  and `fucomi`: the specification follows Table C-2, the APM and the
  hardware (*Observed rules*, after the table).
- SDM Vol. 2 `FCOMI` page and the hardware, on `C1` (row 3), and the
  `FCOM*`/`FCOMI*` pages and the hardware, on the codes of an invalid
  comparison under unmasked IE (row 6): the specification follows the
  hardware. On `C1` the APM's `FCOMI` and `FUCOMI` pages disagree with
  each other (row 3). On the codes the SDM and the APM disagree: the
  APM's Vol. 5 `FCOMI` page (p. 237) sets the flags to unordered for a
  NaN or unsupported operand with no condition on the mask, as the
  hardware does.
- SDM Vol. 2 `FLD` page against SDM Vol. 1 §8.5.2 and APM Vol. 1 Table
  6-22, on `fld m32fp`/`m64fp` of a denormal with DE unmasked. The `FLD`
  page's note says the value is still pushed; the general rule of §8.5.2
  says `TOP` is unchanged, and the APM says the destination and `TOP`
  are unchanged. The specification follows the `FLD` page, as both test
  machines do (*Observed rules*, after the table).
- APM Vol. 5 `FLDCW` page and Vol. 1 §6.4.9, on whether the next `fldcw`
  delivers an exception that an `fldcw` unmasked (row 7): the
  specification follows the SDM and the Vol. 5 page, as both test
  machines do.
- Arm ARM pseudocode (`FPProcessException`) and the prose of §A1.5.9.9,
  on which trapped flags reach FPSR: `Outcome.Permitted` accepts what the
  prose permits (§18).
- SDM and APM, on the upper bits of an FMA3 scalar destination (§7). The
  APM's Vol. 4 `VFMADDnnnSD` and `VFMADDnnnSS` pages (pp. 1049, 1053) say
  that bits 127:64 (`ss`: 127:32) of the destination are cleared; the
  SDM's Operation sections keep them. §7 follows the SDM. On the AMD
  EPYC 9R14 all six forms keep them
  (`tests/hw/observations/AuthenticAMD-0x19-0x11/fma-upper.txt`, from
  `fma-upper.c` in the same directory). This library models the low lane
  only, so no rule depends on it.
- SDM and APM, on `fstp m80fp`. The SDM's Vol. 2 `FST` page excepts a
  double extended destination from `#IA` for a signalling NaN or an
  unsupported source; the APM's Vol. 5 `FST` page (p. 303) lists IE for
  those sources with no exception. The specification follows the SDM:
  `fstp m80fp` copies every encoding and raises nothing, as both test
  machines do (§27).
- APM Vol. 5 `FSCALE` page (p. 294) against APM Vol. 1 §6.4.5 (p. 319)
  and the SDM, on the scale of `fscale`: the page's summary line reads
  `ST(0) ∗ 2^rndint(ST(1))`, while its own description ("the integer
  portion"), Vol. 1 ("truncated to an integer") and the SDM truncate
  toward zero. The specification truncates, as the AMD EPYC 9R14 does
  (§31: `2.5` scales by 4 under every rounding control, `scale.txt` line
  91 and part 3).
- APM Vol. 5 `FPREM1` page (p. 284), on an exponent difference below
  zero. Its *Action* leaves `ST(0)` unchanged and clears `C0 C3 C1` when
  `ExpDiff < 0`, which contradicts its own description (the quotient
  rounded to the nearest even integer) and the SDM's operation, where the
  case `D < 64` covers it. They differ when `1/2 < |ST(0)/ST(1)| < 1`:
  `fprem1` of `0.75` by `1` is `0.75` with the codes cleared by the
  *Action*, and `−0.25` with `C1 = 1` (quotient 1) by the description and
  the SDM. The specification follows the SDM, as the AMD EPYC 9R14 does
  (`scale.txt` lines 29–30, both signs). For `fprem` the two agree (the
  truncated quotient is 0; line 31).
- The x87 NaN tie (row 1) is not a disagreement: the SDM says nothing,
  and the APM leaves the result undefined.

### Differences between machines of one class

So far every machine run within a class agrees: the AMD EPYC 9R14 and the
Intel Xeon 8488C on every x87 report line and on the cases of
`check.txt`, and GCC 11.5 and GCC 14.2 on every vector of the calibration
recording (the tininess recording exists for GCC 11.5 only). On AArch64
only the Graviton4 recorded calibration data; the hosted arm64 runner
runs the differential suite. A rule in the tables above is claimed for
the machines named in its row; that it holds on other implementations of
the architecture is expected but not tested. No two machines of one
class have yet been seen to differ on a rule.

## 1. Formats, encodings, value types and the API — `IEEEFloat/Format.lean`, `IEEEFloat/Spec/Value.lean`, `IEEEFloat/Types.lean`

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
| `Format.toCore`, `Format.ofCore` | Lean core's model format (`Float.Model.Format`) of a well-formed format: `p − 1` stored mantissa bits and `e` exponent bits, so `f.toCore.numBits` is `f.width` by definition (`numBits_toCore`) and `binary64.toCore`, `binary32.toCore` are core's `binary64`, `binary32` by `rfl`. `toCore` is injective, its image is the core formats with at least two stored mantissa bits (`exists_toCore_iff`), and `ofCore` is its inverse there (`ofCore_toCore`, `toCore_ofCore`). A format that is not well-formed is outside the domain of `toCore` (core can still represent its width: `ofCore` sends 2 exponent bits and 1 stored mantissa bit to `⟨2, 2⟩`, which is not well-formed). Such formats are kept, and no theorem about all formats is narrowed. |
| `decode` | A NaN (exponent field all ones, trailing field nonzero) is `nan s m` with the sign and trailing field of the raw bits, since core's `UnpackedFloat` has one payload-free NaN. Every other encoding of a well-formed format is core's `UnpackedFloat.unpack f.toCore`, read as fields (`Value.ofUnpacked`). A format that is not well-formed is read field by field. On every encoding this is the field reading `decodeFields` (`decode_eq_decodeFields`): an all-ones exponent field gives `inf s` (trailing field 0) or `nan s m`, any other gives `finite s be m` with the fields of the bits. `decode`'s own equation lemmas (`decode.eq_1`, `decode.eq_def`, used by `unfold decode` and `simp [decode]`) state the definition above; proofs that want the field reading rewrite with `decode_eq_decodeFields` and unfold `decodeFields`. Keeping the field reading under `decode`'s own equation lemmas would need equation lemmas added by a metaprogram, and its `meta import` of Lean links Lean into every executable. `decode_eq_decodeFields` is also a `@[csimp]` lemma, so compiled code runs the field reading. |
| `Core.ofValue`, `Core.canon` | The projection of a decoded value to core's canonical model: a NaN is `notANumber`, an infinity or zero keeps its sign, a nonzero finite value is `±sig · 2^qexp`. For a well-formed format, `ofValue (decode b)` is core's `unpack` of `b` (`Core.unpack_eq`). `canon` replaces every NaN encoding by core's canonical NaN. |
| `decode`, `encode` | Mutually inverse: `encode (decode b) = b` for every bit pattern, including every NaN payload, and `decode (encode v) = v` for every valid `v` (`IEEEFloat/Spec/Bijection.lean`). For a well-formed format, `encode` of a valid value that is not a NaN is core's `pack` of `ofValue v` (`Core.packValue`; `Core.pack_ofValue` states it for `IsWF`). Otherwise it assembles the fields (`encodeFields`): a NaN keeps its payload, which `pack` would drop; an invalid value is not a core value; and a format that is not well-formed is outside the domain of `toCore`, which requires `IsWF` (core can still represent some such formats, see `Format.ofCore`). `encode_eq_encodeFields` proves `encode` equal to the field assembly on every input; it is the rewrite for proofs that want fields, and as a `@[csimp]` lemma it makes compiled code assemble fields. |
| `Value.cls` | Exactly one of zero, subnormal, normal, infinite, quiet NaN, signalling NaN. A NaN is quiet iff its quiet bit is 1. |
| `Value.toRat?` | A finite value is `(−1)^s · sig · 2^qexp`, where `sig = m` for `be = 0` and `2^(p−1) + m` otherwise, and `qexp = max(be, 1) − bias − (p − 1)`. Both zeros map to `0`. Infinities and NaNs map to `none`. |

Three relations are kept distinct throughout:
- **bit equality**: `=` on `Bits f`;
- **numerical equality**: `Spec.cmp a b = .eq`, where `−0 = +0` and a NaN equals nothing;
- **the ordered comparisons**: `Spec.cmp`, with results `lt`, `eq`, `gt` and `unordered`.

### Value types — `IEEEFloat/Types.lean`

`IEEEFloat.F16`, `BF16`, `F32` and `F64` are structures around the bit pattern as an unsigned integer (field `bits : UInt16`, `UInt16`, `UInt32`, `UInt64`), and `F128` (binary128) is two `UInt64` halves, `lo` (bits 0 to 63) and `hi` (bits 64 to 127); they are shared by both architectures. The x86 API (binary32, binary64, and binary16 and bfloat16 in §14), the AArch64 F16/F32/F64 API and the binary128 `long double` API (§28) take and return them (below); the `IEEEFloat` umbrella imports them.

| Lean | Rule |
|---|---|
| `F64.toBits`, `F64.ofBits` | The boundary with the specification: `toBits x = x.bits.toBitVec : BitVec 64` and `ofBits : BitVec 64 → F64`, inverse by `rfl` (`toBits_ofBits`, `ofBits_toBits`, both `simp`). The `UInt64` side is `x.bits` and the constructor `⟨u⟩`; `toNat_toUInt64` reads the field back from `toBits`. `@[ext]` goes through `toBits`. The same holds for `F16`, `BF16` and `F32` at their widths. For `F128`, `toBits x = x.hi.toBitVec ++ x.lo.toBitVec : BitVec 128`, and `toBits_ofBits` and `ofBits_toBits` are proved rather than `rfl` (`toNat_toBits`: `hi * 2^64 + lo`); compiled `ofBits` takes the two words off the natural number (`F128.ofBits_eq_fast`). |
| constants | There is no `OfNat`: a constant is `F64.ofBits 0x…#64` or `⟨0x…⟩`. |
| `DecidableEq` | Bit equality, not IEEE equality: `+0 ≠ −0`, a NaN equals itself, and two NaNs are equal iff their sign and payload agree. |
| `Hashable`, `Inhabited` | The hash of `bits` (of `lo` and `hi` for `F128`); the default is `+0`. |
| `Repr` | Reads back with no namespace open: `IEEEFloat.F64.ofBits 0x3ff0000000000000#64`, the hex digits padded to the width. |
| `ToString` | The shortest round-trip decimal of a finite value (`toShortestDecimal`, §10, with no suffix), and `[-]inf`, `[-]qnan:0xP`, `[-]snan:0xP` for the others, as `toHexString` prints them. |
| `cls`, `isNaN`, `isSNaN`, `isQNaN`, `isInf`, `isZero`, `isFinite`, `isSubnormal`, `isNormal`, `sign`, `toRat?`, `neg`, `abs` | The architecture-neutral functions, in each type's namespace so that dot notation finds them: the `Bits` definitions (and `Spec.neg`, `Spec.abs`) on `toBits`, each with its equation `…_def` or `toBits_neg`/`toBits_abs`, by `rfl`. `isNormal x` is `x.cls == .normal`. Compiled code runs `F64.Fast.*` (`@[csimp]`, `…_eq_fast`): the `UInt64` kernels of `IEEEFloat.Fast` (`isNaNU`, `clsU`, `toRatU`, …) on the field, and `neg`/`abs` as an `xor`/`and` of the sign bit; `F128.Fast.*` reads the exponent and sign from `hi` and the fraction from both halves. `scripts/audit.sh` checks that a downstream caller reaches no generic decoder (`ValueTypesCsimpCheck.lean`). |

There are no arithmetic or order instances (`Add`, `Mul`, `LT`, `LE`, `Ord`), since those are operations of an architecture.

### The x86 binary32 and binary64 API — `X86Float/API.lean`, `X86Float/APIEnv.lean`

The operations of x86 on `F32` and `F64` are in `X86Float.F32` and `X86Float.F64`. The architecture-neutral functions above are not repeated there: `x.isNaN` is `IEEEFloat.F64.isNaN x`. Each operation has up to three forms, named by suffix:

| Form | Example | Meaning |
|---|---|---|
| `op` | `F64.add a b : F64` | The default environment (MXCSR `0x1F80`: round to nearest even, all exceptions masked), value only. |
| `opWith` | `F64.addWith rm a b : F64 × Flags` | The operation in rounding mode `rm`, with the flags it raises. An operation that does not round takes no mode: `minWith`, `maxWith`, `cvtt32With`, `cvtt64With`, `F32.toF64With`, and the exact `F64.ofInt32With`, `F64.ofUInt32With`. |
| `opEnv` | `F64.addEnv env a b : Outcome F64` | The whole MXCSR `env` (§8): rounding control, FTZ, DAZ and the masks, with a fault for an unmasked exception. |

The definitions are in `X86Float/API/Basic.lean` and `X86Float/APIEnv/Basic.lean`; `X86Float/API.lean` and `X86Float/APIEnv.lean` import them with their `@[csimp]` hooks (`X86Float/Fast/Csimp.lean`, `X86Float/Fast/Env.lean`), so code that imports only `X86Float.API` or `X86Float.APIEnv` compiles to the fast implementation.

Integer operands and results are core's `Int32`, `Int64`, `UInt32` and `UInt64` (`ofInt32`, `cvtt32 : F64 → Int32`, `toUInt64? : F64 → Option UInt64`, `cmpRflags : F64 → F64 → UInt64`); 128-bit integers are `BitVec 128` (`ofInt128`, `ofUInt128`). A comparison returns `Spec.Cmp` (`cmp`), `Spec.Cmp × Flags` (`ucomi`, `comi`) or `Bool` (`eq`, `lt`, `le`, `unordered`). The operand order is the instruction's: `F64.add a b` is `addsd` with `a` in the destination. Every operation is by definition the specification on `toBits` (`F64.addWith rm a b = F64.lift (Spec.add x86Policy binary64 rm a.toBits b.toBits)`, where `IEEEFloat.F64.lift (r, fl) = (F64.ofBits r, fl)`, in `IEEEFloat/Types.lean` and shared with the AArch64 API), so a proof unfolds it to `Spec`; compiled code runs the `@[csimp]` replacements of §22 and the fast implementation, which read the `UInt64` field. The `opEnv` forms on `BitVec` are `X86Float.EnvOps` (§8); `Outcome.map` carries their results to the value types. The C view (§15), the literal entry points (§9), the core bridge (§21) and the consumer sequences (§12) use the same types.

### The AArch64 API — `AArch64Float/API.lean`, `AArch64Float/Theory/APIEnv.lean`

The A64 operations on `F16`, `F32` and `F64` are in `AArch64Float.F16`, `AArch64Float.F32` and `AArch64Float.F64`, with the same three forms:

| Form | Example | Meaning |
|---|---|---|
| `op` | `F64.add a b : F64` | FPCR = 0 (round to nearest even, no flushing, `DN` and `AHP` clear, no trap enabled), value only. |
| `opWith` | `F64.addWith rm a b : F64 × Flags` | FPCR = 0 except that the operation rounds in `rm`, with the flags it raises. An operation that does not round takes no mode: `minWith`, `maxWith`, `minnmWith`, `maxnmWith`, `cmpWith`, `cmpeWith`, `eqWith`, `ltWith`, `leWith`, `unorderedWith`, the `cvt…32With`/`cvt…64With` conversions to integers (whose rounding is the instruction's) the exact widenings `F16.toF32With`, `F16.toF64With`, `F32.toF64With`, and the exact `F64.ofInt32With`, `F64.ofUInt32With`. |
| `opEnv` | `F64.addEnv env a b impl : Outcome F64` | The whole FPCR `env` (§18): rounding mode, `FZ`, `FZ16`, `DN`, `AHP` and the trap enables, with the trapped-exception outcome (`TrapImpl`, default `{}`). |

Integer operands and results are `Int32`, `Int64`, `UInt32` and `UInt64` (`ofInt32`, `cvtzs32 : F64 → Int32`, `cvtzu64 : F64 → UInt64`); 128-bit integers are `BitVec 128` (`F32.ofInt128`, `F64.ofUInt128`). `cmp`/`cmpe` return the `NZCV` nibble as `BitVec 4`, and `eq`, `lt`, `le`, `unordered` a `Bool`. `F32.toBF16` returns `BF16`. Every `opWith` is by definition the generic specification at `aarch64Policy Env.default` on `toBits` (`F64.addWith rm a b = F64.lift (IEEEFloat.Spec.add (aarch64Policy Env.default) binary64 rm a.toBits b.toBits)`), `op` is `(opWith .nearestEven …).1`, and `opEnv` is `(EnvOps.… impl binary64 env a.toBits b.toBits).map F64.ofBits`. `Theory/APIEnv.lean` proves `opEnv Env.default … = .ok (op …) (opWith .nearestEven …).2` (`F64.addEnv_default`, …), and `Theory/Untrapped.lean` that with no trap enabled `opEnv env` is the instruction of `AArch64Float.Spec` in `env` (`F64.addEnv_noTraps`, …). The architecture-neutral functions (`isNaN`, `neg`, `abs`, …) are the value types' own. Compiled code runs the `@[csimp]` replacements of §22: the native path in the default environment and otherwise `AArch64Float.Fast` on the `bits` field.

## 2. Rounding — `IEEEFloat/Spec/Round.lean`

`round f rm q : Value f × Flags` rounds a rational.

- **Modes** (`RoundingMode`): `nearestEven` (SSE `RC=00`), `down` (`RC=01`),
  `up` (`RC=10`), `towardZero` (`RC=11`), `nearestAway`, and `odd`
  (round to odd, used internally by the theory).
- **Binade and quantum.** For `q ≠ 0`, let `E = ⌊log₂ |q|⌋` (`floorLog2`) and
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
  exponent range has magnitude `< 2^emin`. The APM says the same: its
  underflow test compares *Resultround*, the result rounded with an
  unbounded exponent, with the smallest normal (Vol. 1 §4.10.2.2 and
  §4.10.2.7, pp. 220–222). With underflow masked, the
  underflow flag is raised iff the result is tiny **and** inexact.
  Hardware: `cvtsd2ss(2^−126 − 2^−152)` gives the minimum normal with only
  the precision flag; tininess before rounding would also have raised
  underflow.
- **Precision** is raised iff the result differs from `q`, including on
  overflow.
- **Zero.** `round` of `0` is `+0`. The sign of an *exact* zero result is
  stated by each operation in §5 (IEEE 754-2019 §6.3). A nonzero `q` that rounds to zero keeps
  the sign of `q`.
- `roundBits` is `round` followed by `encode`.

The acceptance criteria for `round` (characterisation and uniqueness for
each mode, without reference to the definition) are in the theory layer.

## 3. Flags — `Flags`

There are six flags, in MXCSR bit order: invalid (IE, bit 0), denormal
operand (DE, 1), divide-by-zero (ZE, 2), overflow (OE, 3), underflow (UE, 4)
and precision (PE, 5). `Flags.toNat` gives the MXCSR bits (`IEEEFloat.Flags.toNat`, in field order).

**Exception priority** (SDM Vol. 1 §4.9.2; APM Vol. 1 §4.10.3, Table
4-13, p. 223, the same order), highest first:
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
- the truncating conversions `cvtts*2si` never raise DE (the APM's Vol. 4
  `CVTTSD2SI` and `CVTTSS2SI` pages list IE and PE only);
- `cvtsi2s*` has no floating-point operand.

## 4. NaN rules, by instruction family — `X86Float/Spec/NaN.lean`

The source is the Intel SDM, Vol. 1 §4.8.3.5 and Table 4-7, for FMA3
Vol. 1 §14.5.1 and Table 14-17, and for `min`, `max` and the comparisons
their Vol. 2 pages. The APM agrees: Vol. 1 Table 4-5 (p. 128; with two
NaNs, the first operand, quieted), Tables 4-6 and 4-7 (pp. 129–130, the
default NaN), Tables 4-12 and 4-15 (pp. 221, 226–227, invalid and the
masked results), and the Vol. 4 pages of `MINSS`, `MAXSS`, `COMISS` and
`UCOMISS` and their `sd` forms. It does not give the payload rule of the
conversions (Table 4-5 says only that a signalling NaN is quieted), the
FMA3 NaN priority of each form, or the result and flags of
`0 × ∞ + qNaN`; those rest on the SDM. For FMA3 it says only that a
signalling NaN source raises IE.

| Family | Rule (Lean) |
|---|---|
| Arithmetic: `add sub mul div sqrt fma` | `NaN.propagate`: the result is the **first** NaN operand, quieted: its quiet bit is set and its sign and payload are kept. Operand order is first source (the destination register), then second source. For FMA3 it is the order of the form's expression: first factor, second factor, addend. Invalid is raised iff some operand is a signalling NaN. |
| Invalid operation without NaN operands | `NaN.invalid`: the **default NaN** (*QNaN floating-point indefinite*: sign 1, quiet bit set, payload 0; binary64 `0xFFF8000000000000`, binary32 `0xFFC00000`), with invalid. |
| Conversions `cvtss2sd`, `cvtsd2ss` | `NaN.convert`: the sign is kept. The fraction is shifted to the destination width: widening appends zero bits, narrowing drops the low bits. Then the quiet bit is set. Invalid iff the source is a signalling NaN. |
| Sign-bit operations `neg`, `abs` | `Spec.neg`, `Spec.abs`: change the sign bit only. No quieting and no flags. |
| `min`, `max` | `SSE.min`, `SSE.max`: when either operand is a NaN, the **second** operand is returned **unchanged**, signalling NaNs included. Invalid is raised for any NaN operand, quiet or signalling. |
| Comparisons | No NaN results. `comis*` raises invalid for any NaN operand, `ucomis*` only for a signalling NaN. |

## 5. Operations — `X86Float/Spec/Ops.lean`, `IEEEFloat/Spec/Generic.lean`

Each operation is the generic operation of §16 at `x86Policy`, and takes
the policy, the format `f`, the rounding mode `rm` where it rounds, and the
operands **in instruction order**. `Spec.add x86Policy f rm a b` is
`addsd` with `a` in the destination register (the first source) and `b` the
second source: `addsd %xmm1, %xmm0` in AT&T syntax with `a` in `xmm0`. It
returns the result bits and the flags, with all exceptions masked and
neither DAZ nor FTZ. The environment layer adds DAZ, FTZ, unmasked
exceptions and sticky accumulation.

The rules below are the x86 instance; `SSE.add_eq_cases` and the rest
state each as one case split, by `rfl`. The x86-only operations (`SSE.min`,
`SSE.max`, the FMA3 forms `SSE.fmadd132` and the rest, the RFLAGS encoding
`SSE.rflags`) are in namespace `X86Float.SSE`, with the theorems about the
x86 instance.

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

  The APM's Vol. 4 `VFMADDnnnSD` page (p. 1049) gives the same three
  expressions.

  The NaN priority of each form is the order of its expression, the
  multiplicand, multiplier and addend of SDM Vol. 1 §14.5.1, in the
  priority of Table 14-17. It was confirmed on the AMD EPYC 9R14 for
  every combination of quiet and signalling NaNs in the three positions.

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
- `ucomi`/`comi` are `Spec.compare x86Policy f false` and
  `Spec.compare x86Policy f true` (`SSE.compare_quiet`,
  `SSE.compare_signaling`). They set ZF, PF and CF:

  | result | ZF PF CF |
  |---|---|
  | unordered | 1 1 1 |
  | gt | 0 0 0 |
  | lt | 0 0 1 |
  | eq | 1 0 0 |

  OF, SF and AF are cleared (`SSE.rflags`). `comi` raises invalid on any
  NaN, `ucomi` only on a signalling NaN. The APM agrees: the flags on its
  Vol. 4 `COMISD` and `UCOMISD` pages (pp. 97, 791), invalid for any NaN
  under `comi` in Vol. 1 Table 4-12 (p. 221), invalid only for a
  signalling NaN under `ucomi` on the `UCOMISD` page, and the unordered
  result when invalid is raised in Table 4-15 (p. 227). DE is raised when no operand is a
  NaN and some operand is subnormal.
- The IEEE predicates are `eq` (quiet), `lt` and `le` (signalling) and
  `unordered` (quiet), each defined from `cmp`.
- **Comparison with a predicate argument** (API layer, `IEEEFloat/CmpPred.lean`,
  `X86Float/CmpPred.lean`, `AArch64Float/CmpPred.lean`; not a specification
  definition). `IEEEFloat.CmpPred` names the 12 predicates of IEEE 754-2019
  §5.11 (Tables 5.1 to 5.3). With the signalling choice of the
  flag-returning forms they give the 22 comparison operations of §5.11
  (`CmpPred.ieeeName p signaling`):

  | `CmpPred` | §5.11 | quiet (`signaling = false`) | signalling (`signaling = true`) |
  |---|---|---|---|
  | `eq` | `=` | `compareQuietEqual` | `compareSignalingEqual` |
  | `ne` | `?<>`, `NOT(=)` | `compareQuietNotEqual` | `compareSignalingNotEqual` |
  | `lt` | `<` | `compareQuietLess` | `compareSignalingLess` |
  | `le` | `<=` | `compareQuietLessEqual` | `compareSignalingLessEqual` |
  | `gt` | `>` | `compareQuietGreater` | `compareSignalingGreater` |
  | `ge` | `>=` | `compareQuietGreaterEqual` | `compareSignalingGreaterEqual` |
  | `ult` | `?<`, `NOT(>=)` | `compareQuietLessUnordered` | `compareSignalingLessUnordered` |
  | `ule` | `?<=`, `NOT(>)` | `compareQuietNotGreater` | `compareSignalingNotGreater` |
  | `ugt` | `?>`, `NOT(<=)` | `compareQuietGreaterUnordered` | `compareSignalingGreaterUnordered` |
  | `uge` | `?>=`, `NOT(<)` | `compareQuietNotLess` | `compareSignalingNotLess` |
  | `unordered` | `?` | `compareQuietUnordered` | (none; the quiet operation) |
  | `ordered` | `<=>`, `NOT(?)` | `compareQuietOrdered` | (none; the quiet operation) |

  `CmpPred.holds p c` is the truth table on the four-way result; unordered
  operands make the ordered predicates (`eq lt le gt ge ordered`) false and
  the others true (`holds_unordered`). `CmpPred.spec P f p a b` is the
  predicate defined from `Spec.eq`, `Spec.lt`, `Spec.le` and
  `Spec.unordered` (for example `ge a b` is `le b a` and `ult a b` is
  `unordered a b || lt a b`), and `spec_eq_holds` shows it is `holds` of the
  relation `Spec.compare` computes.
  `F32/F64.cmpPred p a b` (x86, also `C.Double/C.Single.cmpPred`) and
  `F16/F32/F64.cmpPred p a b` (A64, default environment; also the C view)
  are one `cmp` and the table, proved equal to `CmpPred.spec` at the
  architecture's policy (`cmpPred_eq_spec`), with one equation per
  predicate (`cmpPred_eq` … `cmpPred_uge`), `cmpPred_of_isNaN`,
  `cmpPred_not`, `cmpPred_swap` and `cmpPred_ge_iff`. The quiet and
  signalling operations differ only in the flags:
  `cmpPredWith signaling p a b` returns the result with the flags of
  `ucomi` (quiet) or `comi` (signalling) on x86, or of `fcmp`/`fcmpe` on
  A64; `cmpPredEnv env signaling` takes the whole FPCR. For `unordered`
  and `ordered`, which §5.11 defines only in the quiet form, `signaling` has
  no effect: the flags are those of the quiet operation
  (`CmpPred.signals p signaling = signaling && p.hasSignaling`).
  `cmpPredWith_eq_spec` states it as `CmpPred.spec` and the flags of
  `Spec.compare P f (p.signals signaling)`.

### `min`, `max`
- `minss a b` returns `a` if `a < b` (`cmp = lt`), else `b`. So if either
  operand is a NaN, or both are zeros of either signs, the result is `b`,
  unchanged.
- `max` is the same with `gt`.
- Invalid is raised for any NaN operand. DE as for comparisons.
- The APM's Vol. 4 `MINSS`, `MAXSS` and `sd` pages say the same: two
  zeros, or a NaN operand, give the second source.

### Conversions between formats (`Spec.convert x86Policy rm src dst a`)
- NaNs follow `NaN.convert`.
- Infinities and zeros keep their sign.
- Finite values are rounded. Widening is always exact.
- DE is raised for a subnormal source.

### Integer to float (`Spec.ofInt x86Policy f rm n`)
- `round(n)`; `0` gives `+0`. Only precision (and, for tiny formats,
  overflow) can be raised.
- `cvtsi2ss`/`cvtsi2sd` from 32-bit and 64-bit sources are
  `ofInt` of the signed value. The unsigned sources are `ofInt` of the
  unsigned value.
- `F32`/`F64` `ofInt128With rm`/`ofUInt128With rm` (and `ofInt128`,
  `ofUInt128`) are `ofInt` of a 128-bit integer (C `__int128`, `unsigned
  __int128`). No x86-64 instruction converts one; these are the IEEE 754
  conversion at the same specification. Compiled, every magnitude runs the
  fast kernel: below `2^64` directly, above it after a round-to-odd
  compression to 63 bits, `⌊m / 2^s⌋` with a sticky bit for
  `s = log2 m - 62` (`IEEEFloat.Fast.ofNatMagW`, proved equal to the
  reference rounding for every policy, `ofNatMagW_spec`). Neither the
  rational specification nor the reference runs.
- **Overflow under round to nearest even**
  (`IEEEFloat/Theory/IntOverflow.lean`): for every policy without output
  flushing, `ofInt n` is finite exactly when `|n|` is below
  `overflowThreshold = maxFinite + 2^(emax - p)`, the midpoint between the
  largest finite value and `2^(emax+1)` (`ofInt_nearestEven_isFinite_iff`),
  and is the infinity of `n`'s sign from there on
  (`ofInt_nearestEven_eq_inf`). An integer strictly between `maxFinite` and
  the threshold gives `maxFinite` (`ofInt_nearestEven_eq_maxFinite`). The
  threshold is `2^128 - 2^103` for binary32 (`binary32_overflowThreshold`)
  and `2^1024 - 2^970` for binary64.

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
  apart. The APM agrees (Vol. 4 `CVTTSD2SI` page, p. 146; Vol. 1 Table
  4-7).

## 6. Worked bit examples

Each row is also a test: `tests/HardwareFloatTest/BitExamples.lean` checks
it against the specification (`lake -d tests test`) and against the hardware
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
| `roundsd` imm 0 | 1F80 | `4004000000000000` (2.5) | `4000000000000000` | 20 | ties to even |
| `roundsd` imm 0 | 1F80 | `400C000000000000` (3.5) | `4010000000000000` | 20 | |
| `roundsd` imm 8 | 1F80 | `4004000000000000` | `4000000000000000` | 00 | `imm[3]` suppresses PE |
| `roundsd` imm 1 | 1F80 | `BFE0000000000000` (−0.5) | `BFF0000000000000` | 20 | down |
| `roundsd` imm 2 | 1F80 | `BFE0000000000000` | `8000000000000000` | 20 | up: the zero keeps the sign |
| `roundsd` imm 3 | 1F80 | `3FE8000000000000` (0.75) | `0000000000000000` | 20 | toward zero |
| `roundsd` imm 0 | 1F80 | `0000000000000001` | `0000000000000000` | 20 | a denormal operand raises no DE |
| `roundsd` imm 0 | 1F80 | `7FF0000000000001` (SNaN) | `7FF8000000000001` | 01 | quieted |
| `roundsd` imm 4 | 3F80 | `3FF8000000000000` (1.5) | `3FF0000000000000` | 20 | `imm[2]`: the mode of `MXCSR.RC` |
| `roundsd` imm 14 | 5F80 | `3FF4000000000000` (1.25) | `4000000000000000` | 20 | `imm[7:4]` ignored |
| `roundss` imm 0A | 1F80 | `3FA00000` (1.25) | `40000000` | 00 | up, PE suppressed |
| `cvtsd2si` (32) | 1F80 | `4004000000000000` (2.5) | `00000002` | 20 | rounds by `MXCSR.RC` |
| `cvtsd2si` (64) | 3F80 | `C004000000000000` (−2.5) | `FFFFFFFFFFFFFFFD` | 20 | −3 under round-down |
| `cvtss2si` (32) | 1F80 | `7FC00000` (NaN) | `80000000` | 01 | indefinite, invalid |

## 7. Register-level notes for instruction semantics

- **The rest of the register.** This library's operations are functions
  on the low lane only (`F32` / `F64`). What the instruction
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
    preserved) and `DEST[MAXVL−1:128] := 0`. The APM's `VFMADDnnnSD`
    and `VFMADDnnnSS` pages say instead that these bits are cleared
    (*Where the sources disagree*).

  The APM's Vol. 4 pages agree on the legacy SSE and VEX forms (for
  example `ADDSD`, p. 31).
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
The source of the rules below is the Intel SDM, Vol. 1 §11.5, and §10.2.3
for MXCSR. The APM agrees on each rule it states: MXCSR, DAZ and FZ in
Vol. 1 §4.2.2 (pp. 115–118), the underflow test in §4.10.2.7, the
priority and the two steps (pre- and post-computation) in §4.10.3, the
masked results in Table 4-15 (pp. 226–227), and that an unmasked
exception writes no result in §4.10.4.2 (p. 228).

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
   (`IEEEFloat.Format.convWide_*`, `IEEEFloat.Format.intWide_*`). The result is *tiny* when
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

All of this is checked against hardware in 15 MXCSR settings:
- each of the four rounding-control settings;
- FTZ, DAZ, and FTZ with DAZ;
- each exception unmasked alone, and all exceptions unmasked;
- FTZ with underflow unmasked (MXCSR `0x9780`): FTZ has no effect, and
  `mulsd(2^-1022, 0.5)` traps with UE without writing the destination
  (a known-answer case);

with `hwdiff --model env --envs all`, with no
mismatches on AMD Zen 4.

## 9. Literals — `IEEEFloat/Literal/`, `X86Float/Literal/`

### Accepted language (`Grammar.FloatingConstant`, `parseCFloat`)

`parseCFloat s` accepts exactly the C11 floating constants (6.4.4.2), with
every suffix. `IEEEFloat/Literal/Grammar.lean` states the
grammar as an attribute grammar over `List Char`, and
`parseCFloat_ok_iff` proves the parser accepts exactly those strings and
returns their attributes.

| Production | Accepted form |
|---|---|
| decimal, with a fraction | `digits? . digits` or `digits .`, then optionally `e`/`E`, optional `+`/`-`, decimal digits |
| decimal, without a fraction | `digits`, then a **required** exponent `e`/`E` `[+-]` digits (`1e5` is valid, `1` is not) |
| hexadecimal | `0x`/`0X`, then hex digits with an optional `.` fraction (at least one digit), then a **required** binary exponent `p`/`P` `[+-]` *decimal* digits |
| suffix | none (`CType.double`), `f`/`F` (`CType.float`) or `l`/`L` (`CType.longDouble`). The typed entry points (`F64.ofCLiteral?`, `X87.Ext.ofCLiteral?`, `F128.ofCLiteral?` and their siblings) check the type and report any other with `ParseError.wrongType expected got`; `X86Float.ofCLiteral`, whose result is a `double` or a `float`, reports an `l`/`L` constant with `ParseError.longDouble` |

Other rules:
- There is no leading sign: C applies unary minus separately.
  `parseSigned` is a convenience entry point that accepts one optional
  `+` or `-` first (`parseSigned_ok_iff`).
- The whole input must be consumed. There is no whitespace skipping, and
  `inf` and `nan` are not constants.
- Only the ASCII characters above are recognised, so the parser does not
  depend on a locale.
- The result is `CLiteral ⟨kind, mant, exp, type⟩`, holding the exact value
  `mant · 10^exp` (decimal) or `mant · 2^exp` (hex). `mant` is all the
  significand digits read as one numeral. `exp` is the written exponent
  minus the number of fraction digits, times 4 for hex
  (`Grammar.numeral_append`). The parser never rounds.

### Conversion (`ofDecimal`, `ofHex`)

| Lean | Rule |
|---|---|
| `ofDecimal f rm m e` | `roundBits f rm (m · 10^e)`: one correct rounding of the exact rational, with the flags of §2–3. `m = 0` gives `+0` with no flags. |
| `ofHex f rm m e` | `roundBits f rm (m · 2^e)`. |
| `CLiteral.toBits f rm l` | `ofDecimal` or `ofHex`, by the literal's kind. |
| `ofCLiteral s` / `ofCLiteralWith rm s` | Parse, then round to the type the suffix selects: `CValue.double` (binary64) or `CValue.float` (binary32). An `f`-suffixed constant is rounded **directly** from its exact value to binary32, never through binary64. The default mode is nearest-even. |
| `F64.ofCLiteral?`, `F32.ofCLiteral?` (and `…With?`) | Accept only constants of their own type. A constant of another type gives `ParseError.wrongType`. |
| `F64.ofSignedLiteral?`, `F32.ofSignedLiteral?` | `parseSigned`, then nearest-even rounding of the magnitude. A leading `-` then flips the sign bit, which is C's unary minus. |

Overflow (`OE`+`PE`, ±∞ or ±max finite by direction) and underflow
(`UE`+`PE` when the result is tiny and inexact) follow §2. Tininess is
detected after rounding. A positive value below half the smallest
subnormal gives `+0`, except under `up` (and `odd`), where it gives the
smallest subnormal.

### Implementation

Compiled code runs the following through `@[csimp]`. Every piece is proved
equal to the specification for every format, mode, significand and
exponent; no step uses host floating point.

**Bounded scan** (`IEEEFloat/Literal/Bounded.lean`). The core string-to-bits entry `IEEEFloat.Literal.parseToBits f
rm s` (the exact `parseCFloat` then `CLiteral.toBits`) compiles to this path:
`parseToBitsImpl` (`parseToBits_eq_impl`) under an import of
`IEEEFloat/Literal/Bounded.lean` without `IEEEFloat/Literal/Clinger.lean`,
and with it the same scan with the Clinger multiplication or division
(`LitConv.parseToBitsFast`, `parseToBits_eq_fast`). The
decimal conversion is `LitConv.decDigitsWith conv` with the final rounding
`conv` a parameter (`decDigits` is it at `ofDecimal`, `decDigitsWith_eq`);
`IEEEFloat/Literal/Clinger.lean` instantiates it with the Clinger
`ofDecimalFast` (`LitConv.DLit.toBitsFast`, `parseToBitsFast`, with
`@[csimp]` from `DLit.toBits` and `parseToBits`), and the x86 string
parsers call it; `scripts/audit.sh` checks their compiled call graph. The public converters
(`ofCLiteralWith`, `F64/F32.ofCLiteralWith?`, `F64/F32.ofSignedLiteral?`)
run `…Impl` versions (`ofCLiteralWith_eq_impl`, …). These parse with
`parseCFloatDs`, which keeps the significand as its digit characters
(`Parse.chars_eq_ds`), and convert with `LitConv.decDigits` /
`LitConv.hexDigits` (`decDigits_eq`, `hexDigits_eq`). Only the digits
that can affect the rounding are read into an integer:
- **Hex.** After leading zeros, keep `⌊p/4⌋ + 2` digits (15 for binary64)
  and replace the rest by one sticky bit (`ofHex_fold`). The value's binade
  `E` is at least `e + 4(n−1)`, so every rounding boundary, a multiple of
  `2^(E−p)`, is a multiple of the dropped unit.
- **Decimal.** With `n` significant digits and `D = e + n`, the value is in
  `[10^(D−1), 10^D)`. If `8^(D−1) ≥ 2^(emax+1)` it overflows. If
  `10^(−D) ≥ 2^(p−emin)` it is tiny: this is tested first with `8^(−D)`,
  then exactly. Otherwise `D` is bounded, and `2^L ≤ 10^(D−1)` is computed
  exactly (`lowExp`). The first `K = D − min(0, L − p)` digits are kept and
  the rest become a sticky digit (`ofDecimal_fold`). The largest `K` is 807
  for binary64 (at `D = −323`) and 132 for binary32. Significands of at most
  19 digits skip all of this.

**Clinger fast path** (`IEEEFloat/Literal/Clinger.lean`). `ofDecimal` runs
as `ofDecimalFast`. For binary64, `0 < m < 2^53` and `|e| ≤ 22`, both `m`
and `10^|e|` are exact binary64 values. The result is then a single
multiplication or division at the reference policy `C.refPolicy`, run by the
64/128-bit kernels `Fast.mulUP` / `Fast.divUP` (`mulBits_eq`, `divBits_eq`),
of `Fast.ofIntUP m` and a table entry for `10^|e|`. binary32 works the same
way, with `m < 2^24` and `|e| ≤ 10`. The operands and the result are normal,
so the policy does not matter. One rounding of an exact product or quotient
is one rounding of `m · 10^e`, flags included (`mul_exactBits`,
`div_exactBits`). Hence `clinger_eq` holds, and
`clinger_eq_ofDecimalImpl`: the fast path equals the exact fallback.

**Exact fallback** (`LitConv.ofDecimalImpl`, `LitConv.ofHexImpl`;
`ofDecimalImpl_eq`, `ofHexImpl_eq`). This uses only `Nat` arithmetic:
- **Exact quotient.** `LitConv.roundQ f rm neg n d k` rounds
  `±n/d · 2^k` by shifts and one division with remainder
  (`roundQ_eq_round`). A decimal is `m·5^e · 2^e` or `m/5^t · 2^(-t)`.
  If `m < 2^64` and `|e| ≤ 27`, the conversion skips the estimates below
  and goes straight to the exact quotient.
- **Short cuts.** The magnitude is estimated from `⌊log₂ m⌋` and the
  written exponent, using `8^t ≤ 10^t`. If the estimate shows the value is
  at least `2^(emax+1)`, the result is an overflow (`round_of_huge`). If it
  shows the value is below `2^(emin−p)`, the result is the tiny result
  (`round_of_tiny`). Neither builds `10^e`, so `1e999999999999` and
  `1e-999999999999` are immediate. After the cheap test, the remaining
  `|e|` is bounded by the size of `m`.
- **Sticky folding.** If the value is at least `2^Elow`, every rounding
  boundary of its binade lies on the grid `2^(E−p)·ℤ`, which is made of
  multiples of `10^s` for `s = min(0, Elow − p)`. The digits below `10^s`
  are therefore replaced by a single sticky digit (`round_eq_of_cell`,
  `ofDecimal_fold`).
- **Degenerate formats** (not `Format.WF`) round the exact rational
  directly, with no short cuts.

**In the core.** The exact fallback and its `@[csimp]` lemma
(`ofDecimal_eq_ofDecimalImpl`, `IEEEFloat/Literal/ConvertCorrect.lean`) are
in `IEEEFloat`, and `IEEEFloat.CLiteral.toBits` is defined after it, so a
program that imports only the core converts `1e10000000` or
`0x1p-100000000` without building the exact rational
(`tests/HardwareFloatTest/ModuleRuntimeCore.lean`; `lake -d tests exe unittests`
times such literals). `IEEEFloat/Literal/Clinger.lean`, also in `import
IEEEFloat`, adds the Clinger fast path on top (`toBits_eq_toBitsFast`, a
later `@[csimp]` that takes precedence).

### `strtod`, `strtof`, `strtold` — `IEEEFloat/Literal/Strtod.lean`, `X86Float/C/Strtod.lean`, `AArch64Float/C/Strtod.lean`

`Strtod.toBits t f rm s` is C11 7.22.1.3 on the string `s`, result format
`f`, rounding direction `rm`, tininess rule `t`.  It returns a
`Strtod.Result`: the value, the flags, `consumed` (`endptr - nptr`) and
`erange`, whether the call stores `ERANGE` in `errno`.  When `erange` is
`false` the call does not store to `errno`, so a caller modelling C keeps
the value `errno` had before (C11 7.5p3: no library function sets it to
zero).  This is a separate grammar from
`parseCFloat`, which is unchanged.

- **Subject sequence.** Leading white space (`isSpace`: space, `\t`, `\n`,
  `\v`, `\f`, `\r`; 7.4.1.10) is skipped, then the longest prefix of the
  expected form (`SignedExpected`) is taken: an optional sign, then a
  decimal significand with an optional `.` and optional exponent part, `0x`/`0X`
  and a hexadecimal significand with an optional binary exponent part, `INF`
  or `INFINITY`, or `NAN` or `NAN(n-char-sequence_opt)`, letters in any case.
  `1e+` reads as `1`, `0x.p1` as `0`, `infinit` as `inf`, `nan(1` as `nan`.
  With no subject sequence the result is `+0` and nothing is consumed.
- **Value.** A number is rounded once from its exact value (Annex F.5); a
  minus sign negates before rounding, so `-0` gives `-0` and directed modes
  round the magnitude in the swapped direction.  Flags are those of the
  rounding.  An infinity raises nothing; a NaN is quiet and raises nothing.
- **`NAN(n-char-sequence)`** (implementation-defined, 7.22.1.3p4).  If the
  sequence is a whole `strtoull` base-0 subject (decimal, octal after `0`,
  hexadecimal after `0x`), its value, saturated at `2^64 − 1`, modulo
  `2^(p−1)`, is the trailing significand field, with the quiet bit then
  set; any other sequence, and `NAN` alone, give the default quiet
  payload.  The NaN takes the subject's sign.  This matches glibc 2.34 on
  x86-64, observed as a black box.
- **`ERANGE`** is stored exactly when the rounding raises overflow or
  underflow (7.22.1.3p10 leaves underflow implementation-defined): an exact
  subnormal such as `0x1p-1074` sets neither.
- **End pointer.** `consumed` counts characters; white space and subject
  sequences are ASCII, so it is also the byte count of a UTF-8 string.

The C views fix the formats and the tininess rule:
`X86Float.C.strtod`/`strtof`/`strtold` give `F64`, `F32` and the x87
`X87.Ext` (tininess after rounding, Intel SDM Vol. 1 §4.9.1.5), and
`AArch64Float.C.strtod`/`strtof`/`strtold` give `F64`, `F32` and `F128`
(tininess before rounding).  Each has a `…With rm` form; the plain one rounds
to nearest.  Compiled code runs `Strtod.toBitsImpl`, which converts the
magnitude through the Clinger fast path of `DLit.toBits` or, with tininess
before rounding, `DLit.toBitsBeforeFast` (`toBits_eq_impl`,
`convert_eq_impl`, from `roundBitsWith_neg`).  The exponent is read exactly,
with `Parse.numeralFast` (`expOpt_eq_fast`); a NaN payload saturates at
`2^64 − 1` as it is read (`payloadOf_eq_impl`).  Neither costs quadratic
work in the number of digits.

## 10. Printing — `IEEEFloat/Literal/HexPrint.lean`, `IEEEFloat/Literal/Shortest.lean`, `IEEEFloat/Literal/Printf.lean`

Both printers work for every format; the theorems assume `Format.WF`.
A printed literal is *read* as C reads a signed constant
(`Literal.readSigned`): the magnitude is rounded to nearest-even (this is
`ofDecimal`/`ofHex` in `nearestEven`, `readSigned_false_decimal`), then a
leading `-` flips the sign bit (`Spec.neg`). So `-0e0` and `-0x0p+0` read
as `−0`. The rounding facts used are in `IEEEFloat/Theory/RoundInterval.lean`
(below).

### Hex printing — `toHexString f b (suffix := false)`

Output grammar (`s` is `-` iff the sign bit is set, otherwise empty;
hex digits are lower case):

| Class | Form | Example (binary64) |
|---|---|---|
| normal | `s0x1.HHHp±D`, or `s0x1p±D` if the fraction is 0 | `0x1.8p+1` = 3 |
| subnormal | `s0x0.HHHp±D` with `D = emin` | `0x0.0000000000001p-1022` |
| zero | `s0x0p+0` | `-0x0p+0` |
| infinity | `sinf` | `-inf` |
| quiet NaN | `sqnan:0xP` | `-qnan:0x0` (the default NaN) |
| signalling NaN | `ssnan:0xP` | `snan:0x1` |

`HHH` is the trailing significand field, left-aligned to `⌈(p−1)/4⌉` hex
digits (binary32's 23 bits print as 6 digits, as C's `%a` does for a float
promoted to double), with trailing zero digits removed. `D` is the unbiased
exponent in decimal, always signed. `P` is the NaN payload (the trailing
significand without the quiet bit), in hex without leading zeros. The
finite forms match glibc's `%a` for binary64. With `suffix := true` a
finite output gets C's `f` suffix (for binary32, so that it is a C `float`
constant); infinities and NaNs never do.

| Theorem | Statement |
|---|---|
| `toRat?_eq_hexNum_value`, `hexStringValue_toHexString` | The exact value of the printed finite string is `toRat? b`. |
| `readSigned_toHexNum` | Reading it back gives `b`, including `−0`. |
| `roundBits_toHexNum_value` | For nonzero finite `b`, `roundBits f .nearestEven` of the signed value is `b`. |
| `parseHexOutput_toHexString` | `parseHexOutput f (toHexString f b) = some b` for **every** bit pattern, including every NaN payload. |

`parseHexOutput` accepts the forms above, with any number of fraction
digits up to `⌈(p−1)/4⌉`. A finite string must name a value of the format
in the canonical binade: leading digit `1` with `1 ≤ D + bias < 2^e − 1`,
or leading digit `0` with `D = emin` (subnormal) or a zero fraction and
`D = 0`.

### Shortest decimal printing — `toShortestDecimal f b (suffix := false)`

For a finite `b`, `toShortestDec b = ⟨neg, m, e⟩` denotes
`(−1)^neg · m · 10^e`, where `neg` is the sign bit. The string is

```
[-] d [ . ddd ] e [-] X [f]
```

`d ddd` are the decimal digits of `m` (first digit nonzero unless `m = 0`),
`X = e + (number of digits of m) − 1` in decimal, `-` only for a negative
`X`, and `f` iff `suffix` is set (meant for binary32 constants). Examples:
`1e0`, `5e-324`, `-0e0`, `1.7976931348623157e308`, `1e-1f`. An infinity
or a NaN has no decimal: it prints as `toHexString` prints it, `[-]inf`,
`[-]qnan:0xP` or `[-]snan:0xP`, with no suffix
(`toShortestDecimal_of_not_finite`), so binary32 `0x7f800000` gives `inf`,
not the largest finite value. This is the form of the value types'
`ToString` (`Literal.toValueChars_eq`) and of the x87 and binary128
printers, and `parseHexOutput` reads it back
(`parseHexOutput_toShortestDecimal_of_not_finite`).

The decimal is chosen as follows. Let `x = |b|` and `I` its rounding
interval. For `k = 1, 2, …`, look at the two neighbours
`d·10^n ≤ x < (d+1)·10^n` of `x` on the `k`-digit grid of `x`'s decade
(`n = ⌊log₁₀ x⌋ − k + 1`). Stop at the first `k` where one of them is in
`I`, and take the one closer to `x`. **Exact ties go to the even multiplier**
(`d` or `d+1`, whichever is even). Then remove trailing zeros. The search
uses exact rational arithmetic, and it always stops by `n = min(qexp, 0)`,
where `x` itself is on the grid.

| Theorem | Statement (for finite `b`, `x = magnitude b = |toRat? b|`) |
|---|---|
| `readSigned_toShortestDec` | Round trip: `readSigned f neg (m·10^e) = b`, both zeros included. |
| `roundBits_toShortestDec` | For nonzero `b`: `roundBits f .nearestEven (signed value) = b`. |
| `toShortestDec_minimal` | If `readSigned f b.sign (m'·10^e') = b`, then `numDigits 10 m ≤ numDigits 10 m'`. |
| `toShortestDec_closest` | If `numDigits 10 m' ≤ numDigits 10 m` and `m'·10^e'` reads back as `b`, then `|m·10^e − x| ≤ |m'·10^e' − x|`. If the two distances are equal and the values differ, then `m·10^e = c · 10^(⌊log₁₀ x⌋ − k + 1)` for an even `c`, where `k = numDigits 10 m`. |
| `toShortestDec_m` | `m = 0` iff `b` is a zero; otherwise `m` has no trailing zero. |
| `parseDecimalOutput_toShortestDecimal`, `readDecimalString_toShortestDecimal` | The string of a finite `b` parses back to `⟨neg, m, e⟩` and the suffix flag, and reads back as `b`. |
| `toShortestDecimal_of_finite`, `toShortestDecimal_of_not_finite` | A finite `b` prints as `(toShortestDec b).render suffix`; an infinity or NaN as `toHexString f b`. |

### `printf` conversions — `IEEEFloat/Literal/Printf.lean`, `X86Float/C/Printf.lean`, `AArch64Float/C/Printf.lean`

`Printf.format h cs rm x` is the text of the C11 7.21.6.1 conversion
`cs : Printf.ConvSpec` (flags `-`, `+`, space, `#`, `0`; field width;
precision; `%a %A %e %E %f %F %g %G`) for `x : Printf.Num` (a finite
`±m·2^q`, an infinity or a NaN, each with its sign bit) in the rounding
direction `rm`, with `%a` in the layout `h`.  `ConvSpec.parse?` reads
`%[flags][width][.precision][l|L]conv`.

- **Rounding** (Annex F.5).  Every conversion is correctly rounded in
  `rm`: the printed digits are `roundQ rm neg N D`, the exact quotient
  rounded by `roundToInt`; compiled code runs `Ref.roundDiv`
  (`roundQ_eq_impl`).  `%e` takes its exponent from `floorLog10 N D`, the
  `X` with `10^X ≤ N/D < 10^(X+1)` (`floorLog10_spec`; compiled through
  `floorLog10Fast`, `floorLog10_eq_fast`), and moves to `X + 1` when the
  rounding carries.
- **`%g`** uses `%f` at precision `P − 1 − X` when `P > X ≥ −4` (with `X`
  the exponent `%e` prints at precision `P − 1`, `P = 1` for precision 0),
  else `%e` at `P − 1`; without `#` trailing zeros and a bare point are
  removed.
- **`%a`** without a precision prints the exact hexadecimal digits with
  trailing zeros removed; with one, it rounds in `rm` from the exact value.
  A `Num` with more bits than the layout's digits hold gets more fraction
  digits (`HexForm.parts`, `parts_exact`), so the generic `format` never
  drops bits before rounding; for the C views the layout always holds them.  `HexForm.ieee f`:
  `0x1.…` for a normal number of `f` (the trailing field in whole
  hexadecimal digits), `0x0.…p` with exponent `f.emin` for a subnormal,
  `0x0p+0` for zero; a carry out of the leading digit is kept (`%.0a` of
  `1.5` is `0x2p+0`).  `HexForm.x87`: the 64-bit significand as 16
  hexadecimal digits (`1.0` is `0x8p-3`, a denormal has exponent `-16385`);
  a carry is renormalised (`%.0La` of `0xf.8p-3` is `0x1p+1`).
- **Sign and padding.**  `-` when the sign bit is set (also for `-0` and
  NaNs), else `+` under `+`, else a space under ` `.  Width pads with
  spaces on the left, on the right under `-`, and with zeros after the sign
  and `0x` under `0` for finite numbers.
- **Infinities and NaNs** print `inf`/`nan` (`INF`/`NAN` for upper-case
  conversions), without a payload, padded with spaces even under `0`.

The C views: `X86Float.C.formatDouble`, `formatFloat` (a `float` is printed
as the `double` it promotes to) and `formatLongDouble` (x87: an unsupported
encoding prints as a NaN with its sign bit, a pseudo-denormal as its
value); `AArch64Float.C.formatDouble`, `formatFloat` and `formatLongDouble`
(binary128, `HexForm.ieee Format.binary128`).  Each has a `…With rm` form;
the plain ones round to nearest.  These implementation-defined choices are
those of glibc 2.34 on x86-64, observed as a black box.  The views are
exported by the narrow imports `X86Float.C` and `AArch64Float.C` too.  They
model the text only: `formatFloat` assumes the standard IEEE promotion to
`double` (with `MXCSR.DAZ` or `FPCR.FZ` set the hardware promotes a
subnormal `float` to zero first), and no floating-point exceptions are
returned (the promotion of a signalling NaN `float` raises invalid, IEEE
754-2019 §7.2).

### Printers through the public parser — `IEEEFloat/Literal/Bridge.lean`, `X86Float/Literal/Bridge.lean`

The format-generic statements are in `IEEEFloat.Literal.Bridge`;
`X86Float/Literal/Bridge.lean` states the `F64`/`F32` corollaries.

The theorems above use the printers' own output parsers. These state the
same facts for the public C parser. `Literal.Bridge.signedLiteral f ty` is
`F64/F32.ofSignedLiteral?` for any format and C type (`F64.ofSignedLiteral?_eq`,
`F32.ofSignedLiteral?_eq`). `signedLiteral_ok_iff` says what it returns:
`parseSigned` accepts the string with the right type, and the result is
`readSigned f neg l.value`.

*Significant digits of a string.* `Literal.Bridge.decimalLiteral? s` is the sign
and literal `parseSigned` reads from `s` if it is an optionally signed
**decimal** constant (any suffix the parser accepts), else `none`.
`Literal.Bridge.sigDigits s` is the number of digits of that literal's significand
— integer and fraction digits together, not the exponent — with leading and
trailing zeros removed, and at least 1. Examples: `0.0120e5` and `-12.`
have 2, `100e-3` has 1, `0.0` has 1. Other strings have 0.
`Literal.Bridge.decimalMagnitude s` is the exact value of the literal without its
sign. For the printer's own string these are `numDigits 10 m` and
`m · 10^e` (`sigDigits_toShortestDecimal`,
`decimalMagnitude_toShortestDecimal`).

| Theorem | Statement (finite `b : F64` or `F32`: `b.isFinite`) |
|---|---|
| `F64.ofSignedLiteral?_toShortestDecimal` | `∃ fl, F64.ofSignedLiteral? (toShortestDecimal F64.fmt b.toBits) = .ok (b, fl)`, both zeros included. |
| `F32.ofSignedLiteral?_toShortestDecimal` | The same for `F32.ofSignedLiteral? (toShortestDecimal F32.fmt b.toBits (suffix := true))`. |
| `F64.ofSignedLiteral?_toHexString` | `∃ fl, F64.ofSignedLiteral? (toHexString F64.fmt b.toBits) = .ok (b, fl)`. |
| `F32.ofSignedLiteral?_toHexString` | The same for `F32.ofSignedLiteral? (toHexString F32.fmt b.toBits (suffix := true))`. |
| `F64/F32.sigDigits_toShortestDecimal_le` | If `ofSignedLiteral? s = .ok (b, fl)` and `s` is decimal (`(decimalLiteral? s).isSome`), then `sigDigits (output) ≤ sigDigits s`. |
| `F64/F32.toShortestDecimal_closest` | If moreover `sigDigits s ≤ sigDigits (output)`, then `absDiff (decimalMagnitude output) x ≤ absDiff (decimalMagnitude s) x`, with `x = magnitude b.toBits`. If the distances are equal and the values differ, the output's magnitude is `c · 10^(⌊log₁₀ x⌋ − k + 1)` for an even `c`, where `k = sigDigits (output)`. |

The format-generic forms are `signedLiteral_toShortestDecimal`,
`signedLiteral_toHexString`, `sigDigits_toShortestDecimal_le` and
`toShortestDecimal_closest` in `Literal.Bridge`. A string accepted by the
public parser has the sign of its result, also for zeros.

### Rounding intervals — `IEEEFloat/Theory/RoundInterval.lean`

For a positive nonzero finite value `v = M · 2^Q` (`M = v.sig`,
`Q = v.qexp`), `Value.roundLo`/`roundHi`/`roundClosed` give the interval of
rationals that round (nearest-even) to `v`:

- upper end `(M + ½)·2^Q`. For the largest finite value this is the
  overflow threshold;
- lower end `(M − ½)·2^Q`, or `(M − ¼)·2^Q` at the bottom of a normal
  binade other than the lowest (`be ≥ 2`, `m = 0`), where the next value
  down is only half an ulp away;
- both ends are included iff `M` is even.

`round_ne_eq_iff` / `roundBits_ne_eq_iff` prove that `q` rounds to `v`
iff `q` is in this interval. Supporting results: the specification of
`floorLog2` (`floorLog2_spec`, `floorLog2_eq_of_bounds`) and of `roundToInt .nearestEven`
(`roundToInt_ne_eq_iff`); the binade condition `qOf_eq_iff`;
`round_ne_valid` (nearest-even rounding always produces a valid value);
`round_ne_neg`/`roundBits_ne_neg` (rounding commutes with negation for
`q ≠ 0`); and `roundBits_exact` (a representable value rounds to itself).

**Performance.** Measured in compiled code (`lake -d tests exe litbench`, the
public `toShortestDecimal` and `toHexString` including rendering, one value
at a time, on AMD EPYC 9R14): a worst case of about 170 µs for binary64
(every power of two, the binade and subnormal edges, random bit patterns)
and 35 µs for binary32 shortest printing, and under 3 µs for hex printing.
Literal conversion (`F64/F32.ofCLiteral?`, after the bounded and Clinger
paths of §9) takes at most about 110 µs for a 1000-character binary64
constant, 50 µs for binary32, and a few µs for typical constants.
All are below the 1 ms target; the stored per-category worst cases are
`tests/lit-bench-baseline.txt`. CI fails above 2 ms (runner noise), the
nightly benchmark above 1 ms.

## 11. Exact scaling and double rounding — `X86Float/Theory/Scaling.lean`, `X86Float/Theory/DoubleRounding.lean`

### `scaleB f rm a k`

`SSE.scaleB f rm a k` is IEEE 754-2019 §5.3.3 `scaleB(a, k)` with SSE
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
`round_round_odd` is the corollary under the stronger lower-range
hypothesis `g.emin + f.p ≤ f.emin` (`f`'s subnormals are normal in `g`).

Nat-level corollaries: `round_odd_nat` shows that, for an integer `n` with
`g.p + s` bits, round-to-odd onto `g` is `(n >> s | sticky) << s`, where
sticky is 1 iff a nonzero bit was dropped. `round_odd_nat_shift1` is the
`s = 1` case, `2·(n/2 | n%2)`, which is the halving step of the uint64
sequences (§12).

Round-to-nearest-even does **not** have this property, even with a much
wider intermediate format. `double_rounding_nearest_counterexample`
(`decide +kernel`): for `n = 0x1000001000000001`,
`F64.toF32 (F64.ofInt64 n) = 0x5D800000` but `F32.ofInt64 n = 0x5D800001`.
The intermediate rounding to `binary64` loses the low bit that broke the
tie.

## 12. Consumer sequences — `X86Float/Consumer/`

These are multi-instruction sequences that compilers and runtimes use for
operations x86-64 SSE has no single instruction for. Each one is written in
Lean as a composition of the specification's instructions, which keeps it
close to the assembly. Each is proved equal to the specification of the
operation it implements. The missing instructions (`andpd`, `orpd`,
`xorpd`, `andnpd`, `cmpunordsd` and the `ps`/`ss` forms) are small
definitions in `X86Float.Consumer` (`Consumer/Basic.lean`), on the `UInt64` and `UInt32` words, so the compiled sequences never build a `BitVec`. The assembly is
in `tests/hw/seq.S`, and `seqdiff` (§13) checks it against hardware.

| Sequence (Lean) | Instructions | Proved |
|---|---|---|
| `u64ToF64With rm n`, `u64ToF32With rm n` (uint64 → double/float) | top bit clear: `cvtsi2sdq`. Top bit set: `h = (n >> 1) \| (n & 1)`; `cvtsi2sdq h`; `addsd x, x` | `u64ToF64With_eq`, `u64ToF32With_eq`: equal to `F64.ofUInt64With rm n` / `F32.ofUInt64With rm n`, **values and all flags, in every rounding mode**. Halving with a sticky bit is a round-to-odd step onto a 63-bit format (`round_odd_nat_shift1`). The conversion then rounds once more (`round_round_odd`), and doubling is exact (`round_mul_two_pow`). |
| `u32ToF64With`, `u32ToF32With` (uint32 → double/float) | zero-extend, then `cvtsi2sdq`/`cvtsi2ssq` | equal to `F64.ofUInt32With n` (exact, in every mode: `finite_mode`) / `F32.ofUInt32With rm n`, values and flags. The double result is exact with no flags (`u32ToF64With_exact`). |
| `f64ToU64With rm x`, `f32ToU64With rm x` (double/float → uint64, truncating) | `comisd x, 2^63`; if below or unordered, `cvttsd2si`; else `subsd 2^63`, `cvttsd2si`, flip bit 63 | `f64ToU64With_of_toUInt64?`: if `F64.toUInt64? x = some u`, the result is `u` and invalid is not raised. This covers every operand in `[0, 2^64)` after truncation, including `(−1, 0)`. The subtraction is exact in this range. `f64ToU64With_nan`: a NaN gives `0x8000000000000000` with invalid. For other out-of-range operands (negative ≤ −1, ≥ 2^64, ±∞) the result is the sequence's own value, with the flags shown in the `decide` examples: `−1.0` gives `0xFFFFFFFFFFFFFFFF` with **no** flag, and `2^64` or `+∞` gives `0` with invalid. Like C, the sequence does not detect negative operands. **Domain of validity:** the sequence implements the ordinary-C conversion (`toUInt64?`, undefined outside its domain) only. It is *not* an Annex F conversion (`C.Double.toUInt64AnnexF`, §15), which must raise invalid for every out-of-range operand, e.g. `−1.0`. |
| `f32ToI32ViaF64 x`, `f32ToI64ViaF64 x` (float → int through double) | `cvtss2sd`, `cvttsd2si` | `f32ToI32ViaF64_eq`: the result bits are those of `cvttss2si` (`F32.cvtt32With`). The flags are those of `cvttss2si` plus **DE iff `x` is subnormal** (raised by `cvtss2sd`), and that is the only difference. A signalling NaN gives invalid on both paths, and the integer indefinite value on both. `f32ToI32ViaF64_denormal_example` shows the difference. **Contract: result-only equality** (`f32ToI32ViaF64_result_only`, `f32ToI64ViaF64_result_only`). The sequence may replace `cvttss2si` where only the integer is observed, or where the input is known not to be subnormal (`f32ToI32ViaF64_snd_of_not_subnormal`); it is not flag-equivalent when MXCSR is observable (`f32ToI32ViaF64_flags_ne`: every subnormal input adds DE). Where flags must be preserved, use `cvttss2si`. |
| `fabsF64`, `fnegF64`, `fabsF32`, `fnegF32` | `andpd 0x7FF…F`, `xorpd 0x800…0` | equal to `F64.abs`/`F64.neg` (§5) and to `C.Double.fabs`/`C.Double.neg`, for every bit pattern including NaNs. No flags are raised. |
| `fminF64`, `fmaxF64`, `fminF32`, `fmaxF32` (C `fmin`/`fmax`) | two `cmpunordsd` masks `ma`, `mb` and `m = ma \| mb`; quiet `a` with `andpd`/`orpd`; a mask select (`andpd`/`andnpd`/`orpd`) of the NaN result `x = mb ? a' : b`; `a0 = ~m & a`, `b0 = ~m & b` (`andnpd`: `+0` if either argument is a NaN, so **no NaN reaches `minsd`**); `minsd a0, b0` and `minsd b0, a0`, combined with `orpd` (`fmax`: `maxsd`, `andpd`); the result `m ? x : r` | `fminF64_eq` etc.: equal to `C.Double.fmin`/`fmax`, `C.Single.fmin`/`fmax` **exactly**, NaN payloads and signalling NaNs included. Proved generically as `fminSeq_eq`/`fmaxSeq_eq`. **Flags** (`fminSeqFlags_eq`, `fmaxSeqFlags_eq`): exactly invalid iff an argument is a signalling NaN (raised by `cmpunord`, a quiet predicate) and DE iff an argument is subnormal; so they meet the C contract `C.MinMaxFlagsOK` (`fminSeq_annexF`): two quiet NaNs raise nothing. |

## 13. Consumer sequences on hardware — `lake -d tests exe seqdiff`

`tests/hw/seq.S` implements each sequence in §12 as one driver stub
(`seq_*`). The stubs are linked into the same driver as the
single-instruction stubs, and the whole sequence runs under the loaded
MXCSR. `lake -d tests exe seqdiff [--n N] [--seed S]`
(`tests/HardwareFloatTest/SeqDiff.lean`) runs the edge corpus (all pairs,
for `fmin`/`fmax`) and `N` random inputs per sequence, in the four masked
rounding-control settings. It checks:

1. hardware against the Lean sequence: result bits and all six sticky
   flags. For `fmin`/`fmax` the modelled flags are `fminSeqFlags`/`fmaxSeqFlags`,
   the union of the `Spec.unordered x86Policy` and `SSE.min`/`SSE.max` flags of the
   instructions;
2. the Lean sequence against the operation it is proved equal to, as far as
   that operation determines the outcome. This re-checks the theorem at run
   time;
3. for `fmin`/`fmax`, the hardware flags against the C exception contract
   `C.MinMaxFlagsOK` (§15), independently of the Lean sequence.

`scripts/hw-tests.sh` runs it (5,000 random inputs per sequence in `ci`,
140,000 in `nightly`).

## 14. Secondary formats: binary16 and bfloat16 — `X86Float/APIHalf.lean` (`APIHalf/Basic.lean`, the hooks in `Fast/CsimpHalf.lean`)

The specification is generic in the format, so binary16 and bfloat16 need
no rules of their own: §1–§5 apply at `Format.binary16 = ⟨5, 11⟩` and
`Format.bfloat16 = ⟨8, 8⟩`. The namespaces `X86Float.F16` and `X86Float.BF16`
expose them on the value types `IEEEFloat.F16` and `IEEEFloat.BF16`, with the
names of `F32`/`F64`: `addWith rm a b : F16 × Flags` returns the result and
the flags, and `add a b : F16` is the nearest-even result. Every function is
definitionally the `Spec` operation at that format on `toBits`. Compiled
code runs the fast implementation `X86Float.Fast.F16`/`BF16`
(`X86Float/Fast/Half.lean`) through proved `@[csimp]` hooks: the
format-generic `UInt64` operations that binary32 and binary64 run (`addS`,
`sqrtSN`, `fmaU`, `convertU`, `cmpU`, …), at these formats, with every
operand handled in integer code. `scripts/audit.sh` checks that a caller
under `import X86Float.APIHalf` reaches each function's hook target and no
rational code (`HardwareFloatTest/HalfCsimpCheck.lean`). The conversions with binary32 and binary64
(`toF32With`, `ofF64With`, …) take and return `IEEEFloat.F32`/`F64`, and the
integer conversions `Int32`, `Int64`, `UInt32` and `UInt64`.

| | binary16 (`F16`) | bfloat16 (`BF16`) |
|---|---|---|
| `⟨e, p⟩`, bias, `emin`, `emax` | `⟨5, 11⟩`, 15, −14, 15 | `⟨8, 8⟩`, 127, −126, 127 |
| largest finite | `7BFF` = 65504 | `7F7F` = (2 − 2⁻⁷)·2¹²⁷ |
| smallest normal | `0400` = 2⁻¹⁴ | `0080` = 2⁻¹²⁶ |
| smallest subnormal | `0001` = 2⁻²⁴ | `0001` = 2⁻¹³³ |
| `+∞`, default NaN, quiet bit | `7C00`, `FE00`, `0200` | `7F80`, `FFC0`, `0040` |

The two default NaNs are the APM's indefinite values for these formats
(Vol. 1 Table 4-7, p. 130).

Operations: `add sub mul div sqrt fma` (with `…With rm`), `min max` (SSE
operand forwarding), `cmp ucomi comi cmpRflags` (`cmpRflags : UInt64`), the
IEEE predicates `eq lt le unordered`, `defaultNaN`, and conversions.
Classification, `sign`, `toRat?`, `neg` and `abs` are the value types' own
(`x.isNaN`, `x.neg`):

- `toF32With`, `toF64With`: exact widening (`Spec.convert`). NaNs follow
  `NaN.convert`: quiet bit set, payload shifted left. For bfloat16,
  widening to binary32 is exactly `a <<< 16`, with the quiet bit set for a
  NaN. DE is raised for a subnormal source.
- `ofF32With rm`, `ofF64With rm`: one rounding from the source (binary64
  to binary16 is **not** binary64 → binary32 → binary16). NaNs keep the
  sign and the top fraction bits, and are quieted. Flags as in §2–§3.

- `ofInt32With rm`, `ofInt64With rm`, `ofUInt32With rm`, `ofUInt64With rm`
  (and the nearest-even `ofInt32`, …): integer to float, `Spec.ofInt` at
  this format, rounded in mode `rm` with the flags of §2–§3 (binary16
  overflows from 65520 upward in nearest-even);
- `toInt32?`, `toInt64?`, `toUInt32?`, `toUInt64?`: the specification form
  of float to integer, `Spec.toInt?` (truncation; `none` for a NaN, an
  infinity or an out-of-range truncated value), as for `F32`/`F64`.

There is no x86 instruction behind the integer conversions at these
widths. The x86 form `cvtt` (integer indefinite value) is not exposed,
since it is defined by `cvttss2si`/`cvttsd2si` (`Spec.toInt x86Policy f .towardZero true w`
is generic).
`EnvOps` is generic as well, but its rules (DAZ, FTZ, faults) are only
hardware-checked for binary32 and binary64.

**Relation to x86 instructions.** x86-64 has no SSE arithmetic in these
formats. The definitions above are what the SSE rules give at this format,
not a model of the F16C, AVX512-FP16 or AVX512-BF16 instructions. The
tests (`tests/half`, `tests/ORACLES.md`) establish these facts, on AMD
Zen 4:

- **binary16 arithmetic** equals the binary32 SSE instruction (`addss`,
  `subss`, `mulss`, `divss`, `sqrtss`) on the operands widened by
  `vcvtph2ps`, rounded to odd at 24 bits, then narrowed by `vcvtps2ph` with
  the same rounding mode, with DE added by the priority rule of §3. This
  holds for every operand pair, in every SSE rounding mode, bits and all
  six flags.
- **`vcvtps2ph`** (rounding immediate 0–3) is `F16.ofF32With` on all 2³²
  inputs in each mode, bits and all six flags (including DE for a binary32
  subnormal source, and tininess after rounding). It ignores FTZ; with DAZ
  a subnormal source becomes zero.
- **`vcvtph2ps`** gives the bits of `F16.toF32With` and its invalid flag,
  but **raises no DE** for a subnormal source, while `toF32With` does
  (the SSE conversion rule). It ignores DAZ.
- **`vcvtneps2bf16`** gives the bits of `BF16.ofF32With .nearestEven` for
  every normal, infinite and NaN source. It raises no flags, ignores
  MXCSR, and treats subnormal sources as zero.
- **`min`, `max`, `ucomi`, `comi`, `eq`, `lt`, `le`, `unordered`** equal
  `minss`, `maxss`, `ucomiss`, `comiss` and `cmpss` (predicates `EQ_OQ`,
  `LT_OS`, `LE_OS`, `UNORD_Q`) on the operands widened exactly to binary32
  (a binary16 signalling NaN kept signalling), with `min`/`max` returning
  the operand the instruction returns: result and flags, with DE from the
  instruction for bfloat16 and by the rule of §3 for binary16. Checked on
  2²² random pairs per op in CI. The exhaustive sweeps, run by hand, are
  set up to cover every pair; the slices that have run are recorded in
  `STATUS.md`, and not all have.

### Bit examples

Each row is a theorem in `tests/HardwareFloatTest/HalfExamples.lean`
(namespace `HardwareFloatTest.HalfExamples`, compiled by `lake -d tests test`), checked by
the kernel with `decide +kernel`. The
arithmetic and format-conversion rows also agree with the independent
oracle of `tests/half`; the integer-conversion rows are the generic
`Spec.ofInt`/`Spec.toInt?`, tested at every format by the tiny-format and
binary32/binary64 harnesses. Flags are MXCSR bits 0–5, in hex.

| Operation | Operands | Result | Flags | Why it matters |
|---|---|---|---|---|
| `F16.addWith .nearestEven` | `3C00`, `3C00` | `4000` | 00 | 1 + 1 = 2 |
| `F16.addWith .nearestEven` | `7BFF`, `4C00` | `7C00` | 28 | 65504 + 16 is halfway to 2¹⁶: overflow |
| `F16.addWith .towardZero` | `7BFF`, `4C00` | `7BFF` | 20 | truncates to the largest finite value, without overflow |
| `F16.mulWith .nearestEven` | `0001`, `3800` | `0000` | 32 | half the smallest subnormal ties to +0 (DE, UE, PE) |
| `F16.subWith .down` | `3C00`, `3C00` | `8000` | 00 | 1 − 1 = −0 under round-down |
| `F16.sqrtWith .nearestEven` | `8000` | `8000` | 00 | √(−0) = −0 |
| `F16.divWith .nearestEven` | `0000`, `0000` | `FE00` | 01 | the default NaN |
| `F16.divWith .nearestEven` | `3C00`, `0000` | `7C00` | 04 | divide-by-zero |
| `F16.ofF32With .nearestEven` | `387FE000` (2⁻¹⁴ − 2⁻²⁵) | `0400` | 30 | rounds to the smallest normal, but tiny after rounding |
| `F16.ofF64With .nearestEven` | `3FF0020000000000` (1 + 2⁻¹¹) | `3C00` | 20 | one rounding: the tie goes to even |
| `F16.toF32With` | `7C01` (SNaN) | `7FC02000` | 01 | quieted, payload widened |
| `F16.toF64With` | `0001` | `3E70000000000000` | 02 | exact, DE for the subnormal source |
| `BF16.divWith .nearestEven` | `3F80`, `4040` | `3EAB` | 20 | 1/3 |
| `BF16.sqrtWith .nearestEven` | `4000` | `3FB5` | 20 | √2 |
| `BF16.addWith .nearestEven` | `7F7F`, `7F7F` | `7F80` | 28 | overflow |
| `BF16.mulWith .nearestEven` | `0081`, `3F00` | `0040` | 30 | a subnormal tie rounds to even (UE, PE; no subnormal operand) |
| `BF16.ofF32With .nearestEven` | `3F808000` | `3F80` | 20 | 1 + 2⁻⁸: ties to even |
| `BF16.ofF32With .nearestEven` | `3F818000` | `3F82` | 20 | 1 + 3·2⁻⁸: ties to even, upward |
| `BF16.ofF32With .nearestEven` | `7F800001` (SNaN) | `7FC0` | 01 | quieted; the low payload bits are dropped |
| `BF16.toF32With` | `0001` | `00010000` | 02 | widening is `a <<< 16`; DE for a subnormal |
| `F16.ofInt32With .nearestEven` | `1` | `3C00` | 00 | integer to float |
| `F16.ofInt32With .nearestEven` | `-2049` | `E800` | 20 | ties to even |
| `F16.ofUInt64With .nearestEven` | `65520` | `7C00` | 28 | overflow (toward zero: `7BFF`, 20) |
| `F16.toInt32?` | `7C00` | `none` | | infinity |
| `F16.toInt32?` | `C100` (−2.5) | `some (-2)` | | truncation |
| `F16.toUInt32?` | `BC00` (−1) | `none` | | out of range |
| `BF16.ofInt32With .nearestEven` | `1` | `3F80` | 00 | integer to float |
| `BF16.ofUInt32With .nearestEven` | `257` | `4380` | 20 | ties to even |
| `BF16.ofUInt64` | `2⁶⁴ − 1` | `5F80` | | rounds to 2⁶⁴ |
| `BF16.toUInt32?` | `BF00` (−0.5) | `some 0` | | truncates into range |
| `BF16.toInt32?`, `BF16.toInt64?` | `4F00` (2³¹) | `none`, `some 2³¹` | | the `Int32` range |
| `BF16.toUInt64?` | `5F80` (2⁶⁴) | `none` | | the `UInt64` range |

## 15. The C view — `IEEEFloat/C/Basic.lean`, `IEEEFloat/C/Types.lean`, `X86Float/C/Basic.lean`, `X86Float/C.lean`

`C.Double` (`double`, binary64) and `C.Single` (`float`, binary32) give the
operations a C11 Annex F semantics needs, in the default environment with
`FLT_EVAL_METHOD == 0`. The arithmetic operators and `sqrt` are the x86
operations.

The part that is the same on every target is defined once, in
`IEEEFloat.C`: the categories `FpCategory` (with the glibc `FP_*` values,
`FpCategory.toInt`), the format-generic `fpclassify`, `signbit`, `isnan`,
`isinf`, `isfinite`, `isnormal`, `copysign`, `fmin`, `fmax` and
`MinMaxFlagsOK` on bit patterns (`IEEEFloat/C/Basic.lean`), and, on the
value types, `IEEEFloat.C.Double`/`IEEEFloat.C.Single` with `neg`, `fabs`,
`copysign`, the classification, the ordinary-C conversions `toInt32?` …
`toUInt64?` and the two stricter `unsigned __int128` domain predicates
(`IEEEFloat/C/Types.lean`, each with its `@[csimp]` hook to code on the
field). Both architectures' views use them; `X86Float.C.Double`/`Single`
and `AArch64Float.C.Double`/`Single` hold only the operations that depend
on the target.

The definitions are in `X86Float/C/Basic.lean` and are written over the
specification; their `@[csimp]` hooks (`X86Float/C/Fast.lean`) run the
native or integer implementation, and `X86Float.C` re-exports them, so code
that imports `X86Float` or only `X86Float.C` is compiled through them. The
audit (`HardwareFloatTest/CViewCsimpCheck.lean`) walks the compiled code of probe
callers of every entry point under `import X86Float`, `X86Float.C` and
`X86Float.C.Fast` and allows no rational code below them: there is no
reference fallback.

### `fmin`, `fmax`

Result bits (`C.fmin`, `C.fmax`): a single NaN argument loses (the other
argument is returned unchanged); two NaNs give the first argument quieted;
two zeros give `a | b` for `fmin` (so `fmin(−0, +0) = −0`) and `a & b` for
`fmax`; otherwise the numerically smaller (larger) argument. Signalling NaNs
are treated as quiet. This differs from `minsd`/`maxsd` (§5).

Exceptions (`C.MinMaxFlagsOK a b fl`): invalid only if an argument is a
signalling NaN, and never divide-by-zero, overflow, underflow or inexact.
C11 F.10.9.2–3 specify no exception for `fmin`/`fmax`, so quiet NaN
arguments must not raise invalid; signalling NaNs are outside C11 Annex F
(F.2.1), and IEEE 754 `minNum` (as C23 `fmin`) signals invalid for them.
The x86 denormal-operand flag DE is not a C exception and is unconstrained.
The consumer sequences (§12) raise invalid exactly for a signalling NaN.

### Float to integer: two views

* Ordinary C (6.3.1.4): `toInt32? toInt64? toUInt32? toUInt64?` truncate and
  return `none` (undefined behaviour) for a NaN, an infinity or an
  out-of-range value.
* Annex F (F.4): `toInt32AnnexF toInt64AnnexF` (the x86 `cvtt` result and
  flags: the integer indefinite value `0x80…0` and invalid out of range), and
  `toUInt32AnnexF toUInt64AnnexF` (`C.toUIntAnnexF w`): out of range —
  including every value `≤ −1` — or NaN raises invalid, with the unspecified
  value `2^w − 1`; otherwise the truncated value, with inexact if it is not
  integral. No SSE instruction implements the unsigned ones, which are
  defined on the specification and compiled to the integer kernel
  `IEEEFloat.Fast.toUIntAnnexFU` (`toUIntAnnexFU_eq`). Each agrees with the ordinary-C conversion
  where that is defined (`toUInt64AnnexF_of_toUInt64?`), and raises invalid
  exactly where it is `none` (`toUInt64AnnexF_invalid`).

Which consumer sequence is valid where: `f64ToU64With`/`f32ToU64With` (§12)
are proved only on the domain of `toUInt64?` and so implement the ordinary-C
conversion; outside it they can return a value without invalid (`−1.0` gives
`0xFFFFFFFFFFFFFFFF` and no flag), so they do not implement the Annex F
conversion. `cvttsd2si`/`cvttss2si` implement both signed views.

### 128-bit integer to float — `X86Float/C/Int128.lean`

`C.Double.ofInt128`, `C.Double.ofUInt128`, `C.Single.ofInt128` and
`C.Single.ofUInt128` are `(double) n` and `(float) n` for `__int128` and
`unsigned __int128`: the API's `ofInt128`/`ofUInt128`, correctly rounded to
nearest even. GCC and Clang implement them with runtime helpers
(`__floatuntisf` and the like); the C view is the IEEE conversion itself.

* `Single.ofUInt128_finite_iff n : isfinite (ofUInt128 n) = true ↔ n.toNat < 2^128 - 2^103`;
* `Single.ofUInt128_eq_inf`: from `2^128 - 2^103` on, the result is `+∞`
  (`0x7F800000`), with overflow and inexact;
* `Single.ofUInt128_eq_fltMax`: strictly between `FLT_MAX = 2^128 - 2^104`
  and `2^128 - 2^103` the result is `FLT_MAX` (`0x7F7FFFFF`), with inexact
  only. `FLT_MAX + 1` is one of these;
* `Single.ofInt128_finite`, `Double.ofInt128_finite`,
  `Double.ofUInt128_finite`: the other three never overflow
  (`|n| ≤ 2^127 < FLT_MAX`, and `2^128 < DBL_MAX`).

**The domain (C11 6.3.1.4p2): every value is in range.** C11 makes the
conversion undefined if "the value being converted is outside the range of
values that can be represented". The C view treats every `__int128` and
`unsigned __int128` value as in range, so the conversion is always defined
and there is no `ofUInt128Defined`. C11 5.2.4.2.2p5 extends a type's
range to all positive (negative) reals when positive (negative) infinity is
representable, and F.1 says that with IEC 60559 formats "all real numbers
lie within the range of representable values". GCC and Clang agree: the
result is `+∞` from `2^128 - 2^103` on, and their undefined-behaviour
sanitizers do not check integer-to-float conversions. Two stricter readings
are provided as predicates, for consumers whose own C profile adopts one:

* `Single.ofUInt128InRange n`: `n ≤ FLT_MAX` (the range read as
  `[-FLT_MAX, FLT_MAX]`; `FLT_MAX + 1` would be undefined although it
  rounds to `FLT_MAX`);
* `Single.ofUInt128RoundsFinite n`: `n < 2^128 - 2^103` (the values that
  round to a finite `float`), which is `isfinite (ofUInt128 n)`
  (`Single.ofUInt128RoundsFinite_iff`).

The first implies the second (`ofUInt128RoundsFinite_of_inRange`), and they
differ exactly on `(FLT_MAX, 2^128 - 2^103)`
(`ofUInt128_readings_differ_iff`). Both are
`IEEEFloat.C.Int128.toFloatInRange` and `toFloatRoundsFinite`
(`IEEEFloat/C/Basic.lean`), shared with the AArch64 C view.

### `NaNRel`

`C.NaNRel a b`: `a` and `b` are bit-equal, or both NaNs (any sign, payload
and kind). It is an equivalence. Its soundness is **conditional**: a C
interpreter that computes up to `NaNRel` is sound for every target for the
operations that respect it, as proved in `X86Float/C/NaNRel.lean`
(arithmetic, conversions between formats, `fmin`/`fmax`, `neg`, `fabs`, x86
`min`/`max` on result bits; comparisons and both float-to-integer views
exactly). It is *not* sound for these observations, which read what the
relation forgets:

* `signbit`, and `copysign(x, y)` with a NaN `y`: the sign of a NaN
  (`nanRel_signbit_counterexample`, `nanRel_copysign_counterexample`);
* the invalid flag, where a signalling and a quiet NaN differ: arithmetic,
  conversions, `ucomi`/`eq`/`unordered`, and the `fmin`/`fmax` contract
  (`nanRel_add_flags_counterexample`, `nanRel_ucomi_flags_counterexample`).

An interpreter that discards NaN signs or kinds must treat these as
nondeterministic, not evaluate them.

## 16. Policies — `IEEEFloat/Policy.lean`, `IEEEFloat/Spec/Generic.lean`

The operations are specified once, in `IEEEFloat.Spec`, with an
architecture `Policy` as the first argument: `add P f rm a b`, `sub`, `mul`,
`div`, `sqrt`, `fma P f rm x y z`, `convert P rm src dst a`, `ofInt P f rm n`
and `toInt P f rm signed w a`. Each unpacks its operands, selects a NaN
result or handles the special values, and otherwise rounds the exact
rational result; every architecture choice is a policy field.

| Field | Meaning | `x86Policy` |
|---|---|---|
| `nan : NaNRules` | `nan1`/`nan2`/`nan3`: the NaN result and flags of an operation with one, two or three operands (expression order) when some operand is a NaN, else `none`; `defaultNaN f`; `convert src dst`, the NaN result of a conversion. A default-NaN mode (A64 `FPCR.DN`) is a choice of NaN rules. | §4: `NaN.propagate`, `NaN.default`, `NaN.convert` |
| `fmaZeroInfQNaN` | `true`: `±0 × ±∞ + qNaN` with non-NaN factors is the default NaN with invalid; `false`: the NaN rules decide. | `false` (SDM Vol. 1 Table 14-17) |
| `tininess` | `beforeRounding` or `afterRounding` (IEEE 754-2019 §7.5). | `afterRounding` |
| `denormalOperand` | an unflushed subnormal operand raises the denormal flag. | `true` (`DE`) |
| `flushInput f` | `none`, or the flags raised when a subnormal operand of format `f` is replaced by the zero of its sign; applied before NaN selection and special values. | `none` |
| `flushOutput f` | `none`, or the flags raised, instead of underflow and precision, when a tiny nonzero result of format `f` is replaced by the zero of its sign. | `none` |
| `exactTinyUnderflow` | `true`: a nonzero tiny result raises underflow even when exact (the condition IEEE 754-2019 §7.5 signals under trapped underflow; A64 `FPCR.UFE`). Independent of `flushOutput`. `Policy.isTiny f rm q` is the tininess condition itself. | `false` (masked underflow) |
| `convertHook rm src dst a` | `none`, or a result that replaces the generic conversion for this operand, consulted before input flushing. Expresses A64 alternative half precision (`FPCR.AHP`): an AHP source with exponent field 31 is the finite `±(1 + m/2^10) · 2^16`; converting to AHP, an infinity or NaN is an invalid result and a finite overflow is the largest magnitude with invalid. | `none` |
| `intInvalid signed w a` | float to `w`-bit integer of a NaN, an infinity or an out-of-range input. | the integer indefinite, invalid |

Rounding is generic in the tininess rule: `roundWith t f rm q` has the value
of `round f rm q` and raises underflow exactly when the result is inexact,
not an overflow, and tiny under `t` (`roundWith_eq`); `isTinyBefore f q` is
`|q| < 2^emin`, and `roundWith .afterRounding = round` by `rfl`, so `round`
is the after-rounding instance. `Ref.roundWith` computes
it on `±n/d · 2^k` (`Ref.roundWith_eq`; before rounding, tiny is
`log2 n d k < emin`; `Ref.tinyWith_eq`). Flushing is per format because
architectures control it per format (A64 `FZ` for single and double, `FZ16`
for half); a policy is a value, so an architecture with control bits in a
register (A64 FPCR: `FZ`, `FZ16`, `DN`, `AHP`, and `UFE` through
`exactTinyUnderflow`) defines its policy as a function of that register, and
an instruction with its own unpacking rules uses a modified policy.

The fast rounding core is generic too (`IEEEFloat/Fast/CoreWith.lean`):
`Fast.roundCoreWith C t et fl` rounds `±c · 2^j` in fixed width under
tininess rule `t`, exact-tiny underflow `et` and output flushing `fl`, and
`roundCoreWith_eq` proves it equal to `Policy.roundBits` for every policy
(its fixed-width tininess test `tinyCore` equals `Ref.tinyWith`,
`tinyCore_eq`). With tininess after rounding, no exact-tiny underflow and no
flushing it is `roundCore` by definition (`roundCoreWith_afterRounding`), and
`X86Float.roundCoreWith_x86Policy` states this at `x86Policy`, whose fast
operations call `roundCore`.

x86's DAZ and FTZ stay in the environment layer (§8, `X86Float.EnvOps`),
unchanged: the masked specification has neither, and FTZ interacts with
unmasked underflow, which only the environment models. `x86Policy` has no
flushing.

**Policy independence** (`IEEEFloat/Theory/PolicyIndependence.lean`). If
`P.EqExceptNaN Q` (the policies differ at most in their NaN rules), both NaN
rules are `Lawful` (no NaN result without a NaN operand; the default NaN is
a NaN) and the format is well formed, then on non-NaN operands whose result
under `P` is not a NaN, `add`, `sub`, `mul`, `div`, `sqrt` and `fma` give the
same bits and flags under `Q` (`add_indep`, …); `convert` on a non-NaN
operand, `ofInt` and `toInt` always do (`convert_indep`, `ofInt_indep`,
`toInt_indep`). The x86 NaN rules are lawful (`x86Policy_nan_lawful`,
`X86Float/Theory/Policy.lean`), so these apply to x86: `add_x86_indep`,
`sub_x86_indep`, `mul_x86_indep`, `div_x86_indep`, `sqrt_x86_indep`,
`fma_x86_indep` and `convert_x86_indep` state that replacing the x86 NaN
rules by any lawful ones changes none of these results.

**Comparisons** (`IEEEFloat/Spec/Generic.lean`). `Spec.compare P f
signaling a b` unpacks both operands under the policy (so with input
flushing a subnormal compares as a zero of its sign, raising the flush
flags), compares them (`cmp`) and raises `cmpFlags`: invalid for a
signalling NaN, or for any NaN if `signaling`, and the policy's denormal
flag for an ordered pair with a subnormal. `Spec.eq`, `lt`, `le` and
`unordered` are IEEE `compareQuietEqual`, `compareSignalingLess`,
`compareSignalingLessEqual` and `compareQuietUnordered` on it. The x86
`ucomi`/`comi` are `compare x86Policy` (quiet and signalling;
`SSE.compare_quiet`, `SSE.compare_signaling` state their flags), and
`SSE.eq_cmp` and the rest unfold the predicates at `x86Policy`, by `rfl`;
the RFLAGS encoding and `min`/`max` stay x86's (`X86Float.SSE`).

**minimum and maximum** (`IEEEFloat/Spec/Generic.lean`). IEEE 754-2019 §9.6:
`Spec.minimum P f a b` is the lesser operand, with `−0 < +0`, and a NaN if
either operand is one; `Spec.minimumNumber` returns the number when exactly
one operand is a NaN, and a NaN only when both are. `maximum` and
`maximumNumber` are the duals. Operands are unpacked under the policy; a
NaN result and its flags come from the policy's NaN processing
(`P.nan.nan2`), and the one-NaN case of the `…Number` forms raises invalid
for a signalling NaN only. Two operands that are not NaNs raise the policy's
denormal flag if one of them is subnormal, as the ordered comparisons do
(`Spec.minMax754_flags`, `Spec.minMaxNumber754_flags`). Both share the selection `Spec.minMaxSel`: for
two zeros the one of the right sign, otherwise by `cmp` (equal nonzero
operands have the same encoding). These are neither x86 `minsd`/`maxsd`
(`a < b ? a : b`, the second operand on a NaN or two zeros) nor C
`fmin`/`fmax` (IEEE 754-2008 `minNum`, under which a signalling NaN gives
a NaN); A64 `fmin`/`fmax` are `minimum`/`maximum`, and `fminnm`/`fmaxnm`
agree with the `…Number` forms on operands that are not signalling NaNs
(§21).

**Reference operations under a policy** (`IEEEFloat/Ref/Generic.lean`).
`IEEEFloat.Ref.add P f rm a b` … `ofInt P` are the integer-arithmetic
reference operations, with `Ref.toInt P f rm signed w a` (float to a `w`-bit
integer, `Ref.toInt_eq_spec` to `Spec.toInt`; the x86 `cvtt` is it at
`x86Policy`, toward zero, signed), under any policy (integer rounding with
the policy's tininess, exact-tiny underflow and output flushing), proved
equal to the generic specification for every policy (`Ref.add_eq_spec` and
the rest; `div_eq_spec` and `sqrt_eq_spec` assume that the NaN rules return
a result whenever an operand is a NaN, `P.nan.nan2 a b = none → b.isNaN =
false` and `P.nan.nan1 a = none → a.isNaN = false`; at `x86Policy` they hold,
`SSE.ref_div_eq_spec`, `SSE.ref_sqrt_eq_spec`). The x86 reference
implementation is `IEEEFloat.Ref.add x86Policy` and the rest.

**Result bits** (`IEEEFloat/Theory/PolicyBits.lean`). The denormal-operand
flag, exact-tiny underflow and `intInvalid` affect only flags or integer
results, and `fmaZeroInfQNaN` only operations with a NaN operand, so the
bits need less than `EqExceptNaN`: if `P.SameRounding Q` (the same input
and output flushing and conversion hook, and the same tininess rule for
every format with output flushing; without flushing tininess affects only
the underflow flag) and both NaN rules are lawful, then on non-NaN operands
whose result under `P` is not a NaN, `add`, …, `fma` give the same result
bits under `Q` (`Spec.add_bits`, …, `fma_bits`), and `convert` does on
every non-NaN operand (`convert_bits`).

**The x86 instance.** Each x86 operation is the generic one at
`x86Policy`. `SSE.add_eq_cases` and the rest
(`X86Float/Spec/Ops.lean`) unfold it, by `rfl`, to one case split with the
x86 NaN rules, `Spec.finite`, `Spec.sqrtPos` and `Spec.toInt?`; the x86
reference implementation is the generic one at `x86Policy` too
(`SSE.ref_add_eq_cases`, …). The hardware differential tests and the oracle
tests pin the result bits and flags.

## 17. The C contract in the core — `IEEEFloat/C/Permitted.lean`

The Annex F permitted-result predicates of §15 are architecture-neutral and
compare a result with a **target-independent reference**, never with the
target's own result: `IEEEFloat.C.BinOp.Permitted` (`+ - * /`, `fmin`,
`fmax`), `UnOp.Permitted` (`sqrt`, `-x`, `fabs`), `FmaPermitted`,
`ConvertPermitted`, `CopysignPermitted` and `ToIntPermitted`. The
reference (`BinOp.ref`, `UnOp.ref`, `fmaRef`, `convertRef`) is the generic
specification at `refPolicy` (no flushing, tininess after rounding, no
denormal flag, NaN rules `refNaN` that return a quiet NaN of the first NaN
operand's sign), rounding to nearest, and the C definitions `C.fmin`,
`C.fmax`, `C.copysign` (`IEEEFloat/C/Basic.lean`; `fmin`/`fmax`: a single
NaN argument loses, two NaNs give the first quieted, two zeros the bitwise
OR/AND), `Spec.neg` and `Spec.abs`. Only *whether* a reference result is a
NaN matters when it is one, and every lawful policy agrees on that. The
rules, in order: exactly the sign-bit result for `-x`, `fabs` and
`copysign`, and the operand itself for a same-format conversion, signalling
NaNs included (these are bit operations, IEEE 754-2019 §5.5.1, and C11
6.5.4p6, F.3, F.10.8.1); anything for a signalling-NaN operand of any other
operation (C11 F.2.1); either zero for an `fmin`/`fmax` zero tie; otherwise any quiet NaN if the reference is a NaN and exactly the
reference if not (`QuietRel`). `ToIntPermitted signed w a r fl` is the
conversion `(T)a`: truncation; for a finite `a` with its integral part in
range, `r` is that integer and invalid is not raised; otherwise invalid is
raised and `r` is unspecified; an integral operand in range raises no
exception (inexact included, F.4), inexact is unconstrained for a
non-integral one, the denormal flag is unconstrained, and divide-by-zero,
overflow and underflow are not raised.
The generic `…PermittedBy expected` forms are the building blocks, with
`…permitted_iff_ref` the explicit forms; all the predicates are decidable.

`IEEEFloat/C/Conformance.lean` is how an architecture proves its results
permitted: an evaluation that is a NaN exactly when the reference is and
equal to it otherwise (`Agree`), and that returns no signalling NaN, is
permitted (`BinOp.permitted_of_agree` and the rest). For a policy `P` with
lawful NaN rules and `P.SameRounding refPolicy` whose NaN operands give NaN
results, `add_agree`, …, `fma_agree`, `convert_agree` give the agreement
from §16's `…_bits`. `toInt_permitted` covers a policy's truncating
float-to-integer conversion when it does not flush inputs and its
`intInvalid` raises invalid and none of divide-by-zero, overflow and
underflow.

At x86 (`X86Float/C/Permitted.lean`), `BinOp.eval`, `UnOp.eval`, `fmaEval`
and `convertEval` are the x86 results; `eval_agree` proves them in
agreement with the reference (`x86Policy_sameRounding`), `eval_permitted`
(`convertEval_permitted` for distinct formats, `convertEval_permitted_self`
for a same-format conversion of a non-signalling operand)
and `Double/Single.x86_permitted` that they are permitted,
`Double/Single.annexF_permitted` the same of `copysign`, `toInt32AnnexF`,
`toInt64AnnexF`, `toUInt32AnnexF` and `toUInt64AnnexF`, and `permitted_iff`
the explicit forms in terms of the x86 results. Negative tests there check
that the raw `minsd 1.0, qNaN` result (the NaN) is not a permitted
`fmin(1.0, qNaN)`, that an evaluation of `-x` that does not flip the sign
is rejected, and that a NaN conversion to an integer without invalid is
rejected.
The RFLAGS encoding of the x86 comparisons (`SSE.rflags`) is
x86-specific and lives in `X86Float`; `Flags.toNat`/`ofNat` pack the flags
as bits 0–5 in field order, the MXCSR and x87 status word layout.

## 18. AArch64 — `AArch64Float/`

The A64 scalar floating-point instructions (`import AArch64Float`, namespace
`AArch64Float`), from the Arm Architecture Reference Manual for A-profile
(DDI 0487) and its pseudocode (`FPUnpackBase`, `FPProcessNaNs`,
`FPProcessNaNs3`, `FPRoundBase`, `FPMulAdd`, `FPMin`/`FPMax`,
`FPMinNum`/`FPMaxNum`, `FPCompare`, `FPToFixed`, `FixedToFP`, `FPConvert`,
`FPConvertBF`), with `FPCR.AH = FIZ = NEP = 0`. Every operation is the
core's generic operation (§16) at the policy `aarch64Policy env`, or is
built from the same pieces. The driver self-check of `tests/hw/a64` (89
known answers, confirmed on a Graviton4, Neoverse V2, except the four
cases that set a trap enable, which that machine cannot run) is a test of this
specification (`lake -d tests test`, block `a64-kat`).

### The environment — `AArch64Float/Env.lean`

| Lean | Rule |
|---|---|
| `Env` | The modelled FPCR: `rmode : RMode` (`rn rp rm rz`, bits 23:22), `fz` (24), `fz16` (19), `dn` (25), `ahp` (26), and the trap enables `ioe dze ofe ufe ixe` (8–12) and `ide` (15). Every field defaults to 0. |
| `Env.default` | FPCR = 0: round to nearest even, no flushing, NaN propagation, IEEE half precision, no traps. |
| `Env.ofFPCR`, `Env.toFPCR`, `Env.ofFPCR?` | The bit layout. `ofFPCR` ignores bits outside `modelledMask` (`0x07C89F00`); `ofFPCR?` rejects them (so `AH`, `FIZ`, `NEP`); `ofFPCR_toFPCR`. |
| `Env.mode` | `RMode` as a rounding mode: `rn` nearestEven, `rp` up, `rm` down, `rz` towardZero. |
| `fpsrOfFlags`, `flagsOfFPSR` | The FPSR cumulative flags: `IOC` 0 (`invalid`), `DZC` 1 (`divByZero`), `OFC` 2 (`overflow`), `UFC` 3 (`underflow`), `IXC` 4 (`precision`), `IDC` 7 (`denormal`). |

### The policy — `AArch64Float/Policy.lean`

| `aarch64Policy env` field | A64 rule |
|---|---|
| `nan` (`nanRules env.dn`) | `selectNaN`: the first signalling NaN in operand order, else the first quiet NaN; quieted (sign and payload kept), or the default NaN when `DN = 1`. Invalid iff some operand is signalling. Two operands: `a`, `b`. Fused (`nan3 x y z`, the generic `x * y + z` = `Vn · Vm + Va`): the search order is `Va, Vn, Vm`, so a quiet addend loses to a signalling factor. Conversions: `convertNaN` (below). |
| `nan.defaultNaN` | `defaultNaN f`: sign 0, quiet bit, payload 0 (`0x7E00`, `0x7FC00000`, `0x7FF8000000000000`). |
| `fmaZeroInfQNaN` | `true`: `±0 × ±∞ + qNaN` (non-NaN factors, after input flushing) is the default NaN with invalid. A signalling addend follows NaN selection. |
| `tininess` | `beforeRounding`: tiny when the exact result is nonzero and below `2^emin`. |
| `denormalOperand` | `false`: A64 has no denormal-operand flag. |
| `flushInput` | half (`binary16`): under `FZ16`, a subnormal operand is the zero of its sign, no flag. Any other format: under `FZ`, likewise, raising `IDC`. Applied before NaN selection and special values, so `fdiv(1, 2^-149)` under `FZ` is `+∞` with `IDC DZC`. |
| `flushOutput` | half under `FZ16`, other formats under `FZ`: a nonzero result tiny before rounding is the zero of its sign, raising `UFC` only (no `IXC`), even when exact. |
| `exactTinyUnderflow` | `UFE`: `FPRoundBase` signals underflow when tiny and (inexact or `UFE = 1`). |
| `convertHook` | under `AHP`, `ahpHook` (below); otherwise none. |
| `intInvalid` | `saturate`: a NaN gives 0; any other input (an infinity, or one whose *rounded* integer is out of range) gives the bound on its side (`INT_MIN`/`INT_MAX`, or `0`/`UINT_MAX`); invalid. |

`fcvtPolicy env` is `aarch64Policy { env with fz16 := false }`: `fcvt`
unpacks and rounds with `FPUnpackCV` and `FPRoundCV`, which ignore `FZ16`.
Flushing is chosen by format, and every format other than `binary16`
(single, double, bfloat16, the tiny test formats) follows `FZ`.

### The instructions — `AArch64Float/Spec/Ops.lean`

Each `Spec.<op> f env …` returns the result bits and the flags raised,
with the trap enables ignored. `IDC` comes only from input flushing.

- **`fadd fsub fmul fdiv fsqrt`**: the generic `add sub mul div sqrt`
  (§5, §16) in `env.mode`. In particular `x − x` is `−0` in RM only;
  `fsqrt(−0) = −0`; `fsqrt` of a negative nonzero value is the default NaN
  with `IOC`; `x/0` (finite nonzero `x`) is `±∞` with `DZC`.
- **`fnmul a b`**: `fmul`, then the sign bit flipped. The product is
  rounded first, so in RP `fnmul(1 + 2^-23, 1 + 2^-23)` is `−(1 + 3·2^-23)`
  (`0xBF800003`), not the RP rounding of the negative product. A NaN
  result is negated after NaN processing, so under `DN` it is
  `0xFFC00000`.
- **`fmadd n m a`** is `Va + Vn · Vm` with one rounding (`FPMulAdd`): the
  generic `fma` with `x, y, z = Vn, Vm, Va`. The sign changes come first,
  before NaN selection: `fmsub` negates `Vn`, `fnmadd` negates `Va` and
  `Vn`, `fnmsub` negates `Va`. So `fmsub` of a quiet NaN `Vn` returns it
  with its sign flipped.
- **`fneg fabs`**: the sign bit only (`Spec.neg`, `Spec.abs`), no flags,
  for every operand, NaNs included, and under `DN`.
- **`fmin fmax`** (`minMax`): unpack (flush); NaN selection; otherwise the
  smaller (larger) value by numerical order with `−0 < +0` (a zero result
  has sign `s₁ ∨ s₂` for min, `s₁ ∧ s₂` for max); an infinity as is; any
  other value goes through rounding (`Policy.finite`), so an exact
  subnormal result raises underflow under `UFE`.
- **`fminnm fmaxnm`** (`minMaxNum`): if exactly one operand is a quiet NaN,
  it is replaced by `+∞` (min) or `−∞` (max), then `fmin`/`fmax`. So the
  other operand is *selected*, still subject to flushing: `fminnm(qNaN,
  +subnormal)` under `FZ` is `+0` with `IDC`. Signalling NaNs, and two
  quiet NaNs, follow NaN selection.
- **`fcmp fcmpe`** (`compare`): the core comparison
  `IEEEFloat.Spec.compare (aarch64Policy env) f signalNaNs` (§16; A64 has
  no denormal-operand flag) as the `NZCV` of the unpacked (flushed)
  operands, a `BitVec 4` (`N = 8`): less `1000`, equal `0110`, greater
  `0010`, unordered `0011`. `fcmp` raises `IOC` only for a signalling NaN,
  `fcmpe` for any NaN. Under `FZ`, `fcmp(+subnormal, +0)` is equal with
  `IDC`.
- **`fcvt src dst`**: the generic `convert` at `fcvtPolicy env`:
  - unpack the source (a single or double source under `FZ`, with `IDC`;
    a half source never);
  - a NaN: `convertNaN`, invalid iff signalling (also under `DN`); under
    `DN` the default NaN, otherwise the sign kept, the payload shifted
    (widening appends zeros, narrowing drops the low bits) and quieted;
  - infinities and zeros keep their sign;
  - finite values are rounded in `env.mode`, a single or double result
    flushed under `FZ` (`UFC`), a half result never.
- **AHP** (`ahpHook`, under `AHP = 1`, conversions only):
  - to half (`toAHP`): after unpacking, any NaN gives the zero of its sign
    with `IOC`, regardless of `DN`; an infinity gives `sign : Ones(15)`
    (`0x7FFF`/`0xFFFF`) with `IOC`; a finite value is rounded with exponent
    field 31 an ordinary binade (largest magnitude 131008), and a result of
    magnitude `2^17` or more gives `sign : Ones(15)` with `IOC` and no
    `OFC` or `IXC`, in every mode; below `2^-14` the rounding is IEEE
    half's (no `FZ16` flushing);
  - from half (`fromAHPTop`): exponent field 31 is the finite
    `±2^16 · (1 + m/2^10)`, converted exactly; any other half is converted
    as IEEE half.
  - The hook takes the rounding mode the conversion is performed in (the
    core's `convertHook rm`); `fcvt` rounds in `env.mode`.
- **`bfcvt`**: the generic `convert` from binary32 to bfloat16 at
  `aarch64Policy env`: rounded in `env.mode`, `FZ` for input and output
  flushing (not `FZ16`, not `AHP`), NaNs by `convertNaN` (`DN`), invalid
  for a signalling NaN. Its FPCR interactions are proved in §20.
- **`scvtf ucvtf`** from a `w`-bit register (`W` = 32, `X` = 64): the
  signed or unsigned integer, rounded once in `env.mode` (`Spec.ofInt`);
  zero is `+0`.
- **`toFixed rm signed w`** (`FPToFixed` with no fraction bits) and the ten
  named forms `fcvtzs fcvtzu` (toward zero), `fcvtns fcvtnu` (nearest,
  ties to even), `fcvtas fcvtau` (nearest, ties away), `fcvtms fcvtmu`
  (toward −∞), `fcvtps fcvtpu` (toward +∞): unpack the source (single,
  double: `FZ` with `IDC`; half: `FZ16`, no `IDC`), round to an integer in
  the *instruction's* mode, then range-check the *rounded* integer. In
  range: that integer, `IXC` if it differs from the value. Otherwise
  `saturate`, `IOC` only. So `fcvtzu(−0.5)` is `0` with `IXC`, and
  `fcvtnu(2^32 − 0.5)` to `W` rounds to `2^32` and saturates to
  `0xFFFFFFFF` with `IOC` and no `IXC`. Under `FZ`, `fcvtpu` of a positive
  single subnormal is `0` (with `IDC`), not 1.

### Trapped exceptions — `AArch64Float/EnvOps.lean`

Trapping is optional; on an implementation without it the enables read as
0. `EnvOps.<op> impl f env …` gives an `Outcome`: `ok result raised`, or
`trap reported fpsr` (the destination, or `NZCV`, unchanged). The
*trappable* exceptions are the flags raised, except the `UFC` of an output
flush, which never traps (`FPRoundBase` sets it directly; so `FZ` with
`UFE` flushes and raises `UFC` without trapping). If an enabled exception is
trappable, a trap is taken. `Outcome.Permitted env flushed r` is the set of
permitted outcomes: the trap reports a syndrome containing the first
enabled trappable exception in pseudocode order (input denormal, invalid,
divide-by-zero, underflow, overflow, inexact) and only enabled trappable
exceptions (DDI 0487 §A1.5.9.9: the syndrome bit of an untrapped exception
is 0, so an untrapped `IXC` beside a trapped overflow, or the `UFC` of a
flush, is never reported); FPSR receives a subset of the flags raised,
untrapped ones and, on an implementation that does not restore FPSR,
trapped ones too. These choices are IMPLEMENTATION DEFINED
(`FPProcessException`, §A1.5.9.9), and `TrapImpl` names them
(`reportAll`, `writeUntrapped`, `restoreFPSR`); `finish` is the outcome of
one implementation, and `finish_permitted` proves it permitted. The
untrapped flags `finish` writes are those raised minus the enabled
trappable exceptions, so the `UFC` of an output flush is written even under
`UFE`: with `FZ`, `IDE` and `UFE`, `fmadd_s(0x00800000, 0x3f000000,
0x00000001)` (flushed addend and result) traps on input denormal with
`UFC` in FPSR. Under
`Env.default` nothing traps (`EnvOps.finish_default`,
`Outcome.permitted_default`). Trap cases have
not been run on hardware: Graviton4 supports no trap enable.

Letting trapped flags reach FPSR is deliberate. The pseudocode of
`FPProcessException` (A64 ISA, 2023-12) writes FPSR only for untrapped
exceptions. The prose of DDI 0487 M.d §A1.5.9.9 says that on an implementation
that does not restore FPSR after a trap, it is CONSTRAINED UNPREDICTABLE which
trapped exception bits, if any, are set. `Outcome.Permitted` follows the prose
and accepts any subset of the raised flags. `finish` with
`restoreFPSR := false` is one permitted choice: it sets all the enabled
trappable flags. Testing one implementation could characterise it, but could
not justify ruling out outcomes the prose permits.

### The API — `AArch64Float/API.lean`

`AArch64Float.F16`, `F32`, `F64` on the value types `IEEEFloat.F16`, `F32`, `F64` (§1):
`add sub mul div sqrt nmul min max minnm maxnm madd msub nmadd nmsub`,
`cmp cmpe` (`NZCV`), the IEEE predicates `eq lt le unordered` (with the `fcmp` or `fcmpe` flags), `cmpPred`, `cmpPredWith` and `cmpPredEnv` (the comparison with a predicate argument of §5; `AArch64Float/CmpPred.lean`), the conversions `toF16 toF32 toF64` (`fcvt`),
`F32.toBF16` (`bfcvt`), `ofInt32 ofInt64 ofUInt32 ofUInt64` (`scvtf`/`ucvtf`
from `W`/`X`), `F32`/`F64` `ofInt128 ofUInt128` (a 128-bit integer, rounded
as `scvtf`/`ucvtf` round; no A64 instruction converts one), and `cvt<k>32`/`cvt<k>64` for `k` in `zs zu ns nu as au ms mu
ps pu` (`fcvt<k>` to `W`/`X`). `fneg` and `fabs` are the value types'
`neg` and `abs`. Each `op` is the default-environment projection,
`opWith rm` returns `(result, flags)` in rounding mode `rm` (no `rm` for an
operation that does not round), and `opEnv env … impl` the `Outcome` (§1);
`opEnv_default` (`AArch64Float/Theory/APIEnv.lean`) states that under
`Env.default` the outcome is `ok (op …) (opWith .nearestEven …).2`. The API
is defined as the specification (`AArch64Float/API/Basic.lean`) and runs
the fast implementation below through proved `@[csimp]` lemmas
(`AArch64Float/Fast/Csimp.lean`); `AArch64Float/API.lean` imports both, so code
that imports only `AArch64Float.API` compiles to the fast implementation.

### Literals — `AArch64Float/Literal/API.lean`

`AArch64Float.F64.ofCLiteral? s` and `F32.ofCLiteral? s` (and `…With? rm`,
`ofSignedLiteral?`) are the x86 entry points of §9 with tininess detected
before rounding, as for the A64 arithmetic:
`roundBitsWith (aarch64Policy .default).tininess f rm` of the exact value
of a constant of their own type, `ParseError.wrongType` for any other. The
result is rounded, not exact (`1.1f` raises inexact). Its bits and every
flag but underflow equal those of the x86 parser at the same width
(`X86Float.F64.ofCLiteral?` for binary64, `X86Float.F32.ofCLiteral?` for
binary32); underflow can also be raised for an inexact result of magnitude
`2^emin` whose exact value is below it (`roundBitsWith_eq`).
Translation-time conversion reads no FPCR. Both widths are one parser at
the width's format and C type. Compiled code runs
`LitConv.DLit.toBitsBeforeFast` (`IEEEFloat/Literal/Clinger.lean`): the
Clinger fast path of §9 where it applies, the bounded exact conversion
otherwise, then the underflow flag recomputed before rounding
(`DLit.toBitsBeforeFast_eq`, `DLit.toBitsBefore_eq`); `scripts/audit.sh`
checks that the compiled parsers reach `ofDecimalFast`. The printers'
round trips, minimality and closeness through these parsers are stated as
for x86 (`F64.ofSignedLiteral?_toShortestDecimal`,
`F64.sigDigits_toShortestDecimal_le`, …), through
`F64.ofSignedLiteral?_ok_iff`: the A64 parser returns the bits of the
generic `Literal.Bridge.signedLiteral`. `lake -d tests exe littest` checks them
against the x86 parsers on its corpus.

### The reference implementation — `AArch64Float/Ref/Ops.lean`

`AArch64Float.Ref.fadd` … `fcvtpu` compute every instruction in integer
arithmetic: the arithmetic, `fsqrt`, the fused forms, `fcvt`, `scvtf`/`ucvtf`
and `toFixed` are the core's generic reference operations (§16,
`IEEEFloat.Ref.add` …, `Ref.convert`, `Ref.ofInt`, `Ref.toInt`) at
`aarch64Policy env` (`fcvtPolicy env` for `fcvt`); `fmin`/`fmax`/`fminnm`/
`fmaxnm` and `fcmp`/`fcmpe` use the integer comparison `IEEEFloat.Ref.cmp`
and the integer rounding of the flushed operand. Each is proved equal to
the specification (`Ref.fadd_eq_spec` …), and `Ref.EnvOps.*` (the
trapped-exception outcomes over `Ref`) to `EnvOps.*`
(`Ref.EnvOps.fadd_eq_spec` …). The alternative half
format of `fcvt` under `AHP` runs in integer arithmetic too
(`AArch64Float/Ref/AHP.lean`): `Ref.toAHPInt` (the tininess test by
`IEEEFloat.Ref.log2`, the tiny branch by `Ref.roundBitsP`, the normal
range by `Ref.roundWith` at `ahpRoundFmt`) and `Ref.fromAHPTopInt` (the
exact `±(1024 + m) · 2^6`, rounded by `Ref.roundBitsP`) form
`Ref.ahpHookInt`, proved equal to `ahpHook` (`Ref.ahpHookInt_eq`, and
function-level `Ref.ahpHookInt_eq_spec`), and `@[csimp]` lemmas replace `ahpHook`,
`aarch64Policy` and `fcvtPolicy` in compiled code by their integer forms
(`Ref.aarch64PolicyInt`, `Ref.fcvtPolicyInt`), so the definitions are
unchanged. `scripts/audit.sh` checks the compiled code
(`tests/HardwareFloatTest/A64AHPCheck.lean`): no compiled `Ref` or `Fast`
function (`Fast.F64.*` and the rest included) reaches the rational hook or policies, and
`Ref.fcvt` reaches the integer ones.

### The fast implementation — `AArch64Float/Fast/Basic.lean`, `Fast/Values.lean`, `Fast/API.lean`, `Fast/Csimp.lean`

`AArch64Float.Fast.faddU f env rm` … `toFixedU` are the A64 instructions on
encodings held in `UInt64` words, under the FPCR `env` and in rounding mode
`rm`, with the core's policy-generic kernels (§16) instantiated at the A64
policy, for every format the kernels handle (`IEEEFloat.Fast.Good f`:
`2 ≤ e ≤ 11` and `3 ≤ p ≤ 53`, for example binary16, binary32, binary64 and
bfloat16). The x86 kernels are the same core kernels at the x86 rounding
choices, so the two architectures share one implementation of each
algorithm:

- the kernels take the policy's rounding choices as arguments
  (`roundCoreWith C t et fl`: the tininess rule, exact-tiny underflow, the
  output flush and its flags) and a denormal-flag switch: `addFinW`,
  `mulFinW`, `divFinW`, `sqrtFinW`, `fmaFinW`, `convertFinW`, `ofMagW`,
  `toIntFinW`; each is proved equal to the policy's integer rounding
  (`Ref.roundBitsP P`, `Ref.finiteIntP P`) of the exact result;
- the whole operations `addUP P`, `mulUP P`, `divUP P`, `sqrtUP P`,
  `fmaUP P`, `convertUP P`, `ofIntUP P`, `toIntUP P` take the kernel when
  the operands are finite and nonzero and input flushing leaves them alone
  (`fastGuard1/2/3`; for `fsqrt` also a positive operand whose root is
  normal; for `fcvt` a conversion the policy's hook does not take, so
  `AHP` conversions use `Ref`), and the reference operation at `P`
  otherwise; `addUP_eq` … `toIntUP_eq` prove them equal to
  `Ref.add P` … `Ref.toInt P` for every policy with lawful NaN rules;
- integer to float has no reference fallback for large magnitudes: from
  `2^64` on, `ofIntWP P` compresses the magnitude to 63 bits with a sticky
  bit (`ofNatMagW`), so the 128-bit conversions run the kernel too;
- the A64 layer adds the A64 cases that never reach a kernel: NaN
  operands (`withNaN1/2/3`: `FPProcessNaNs` on the `UInt64` images, the
  first signalling NaN, else the first quiet NaN, in the order `Va, Vn,
  Vm` for the fused forms, quieted or the default NaN under `DN`; not for
  `0 × ∞ + qNaN`, which is invalid), the square root of a negative
  operand, `fmin`/`fmax`/`fminnm`/`fmaxnm` on finite operands, zeros
  included (the integer comparison of the encodings `cmpU`, then the sign
  rule for a selected zero or the rounding of a selected nonzero operand) and
  `fcmp`/`fcmpe` (`cmpU`, with the invalid rule on the encodings) when
  input flushing leaves the operands alone;
- `fcvt` uses `fcvtPolicy env` (`FZ16` ignored); `bfcvt` is `convertUP`
  from binary32 to bfloat16; `toFixed` takes `toIntUP` for widths up to 64.

`Fast.faddU_spec` … prove each equal to the specification on the word of
an encoding (`outB f (faddU f env rm (toU a) (toU b)) = IEEEFloat.Spec.add
(aarch64Policy env) f rm a b`). `AArch64Float.Fast.F16`, `Fast.F32` and
`Fast.F64` (`AArch64Float/Fast/API.lean`) mirror every API function: each
reads the `bits` of its operands, runs the word kernel, and builds its
result from the kernel's word (`Fast/Values.lean`: `w16`, `v16`, `out16`,
…), and an `opEnv` form passes the kernel's result to `finishU` (`ok` when
no trap is enabled, otherwise `finish`). An operation runs a kernel's word
path when its guard holds, then the NaN path, and otherwise the kernel's
fallback, the reference at `a64PN env` (`a64P env`, not inlined): the word
and NaN paths read only fields of `a64P env`, so an `opEnv` form builds the
policy record only for the reference. The word paths read the FPCR bits
directly: the flush bit of the format (`flushBit`, `keepU`, `flushOutU`),
`AHP` with the formats for `fcvt` (`ahpOff`), and `toFixedU` rounds the
magnitude once for both the range check and the result. A kernel's
word path builds no `BitVec` or `Nat` for an operand or a result; its
fallback to the reference rebuilds the operands it leaves to `Ref` as
`BitVec`s (for example a zero or infinite operand of `addUP`, or a
subnormal operand of `fpCompareU` under input flushing), and
`ofUInt64With`/`ofUInt64Env` pass their operand to `ofIntU` as an `Int`,
a big `Nat` from `2^63` up. `AArch64Float/Fast/Csimp.lean`
proves each API function equal to its mirror (`@[csimp] theorem
F32.add_eq_fast` …, 430 hooks), so compiled code runs `Fast` while the
definitions (and `decide +kernel`) stay the specification. Both files are
generated from `API.lean` by `scripts/gen-a64-fast-api.py` (`--check` in
CI). The mirrors reuse the API's names, on both architectures: with both
`AArch64Float` and `AArch64Float.Fast` open (or `X86Float` and
`X86Float.Fast`), `F64.add` is ambiguous between `F64.add` and
`Fast.F64.add`, and must be qualified (the namespaces are listed in §22).

Throughput (`bench a64`, compiled API, FPCR = 0, random operands with
special values; targets in `tests/bench-a64-baseline.txt`, checked by the
arm64 CI job) is at least 10^6 operations per second for `add mul div
sqrt fma` in each of binary16, binary32 and binary64.

Testing (`tests/ORACLES.md`): `lake -d tests test` block `a64-ref` (spec, ref and
the compiled API on every op), the hardware harness `a64hwdiff` against
real A64 instructions (on Graviton4, 10^7 random inputs per op in
FPCR = 0, plus the 64 non-trap FPCR settings: each `RMode` with each
combination of `FZ`, `FZ16`, `DN`, `AHP`), Berkeley TestFloat with
tininess before rounding (`testfloat --arch a64`), and the
reference-library cross-check (`refcheck --arch a64`).

### Theory — `AArch64Float/Theory/Policy.lean`

`nanRules_lawful`: the A64 NaN rules (either `DN`) are lawful, so the
policy-independence theorems (§16) apply: `fadd_indep`, `fsub_indep`,
`fmul_indep`, `fdiv_indep`, `fsqrt_indep`, `fmadd_indep` (any lawful NaN
rules give the same result on non-NaN operands whose A64 result is not a
NaN), and as instances `fadd_dn_indep`, `fmadd_dn_indep` (`DN` changes no
such result); they take format well-formedness as the instance
`[f.IsWF]`.

The generic reference operations (§16) at the A64 policy are the
instructions: `fadd_eq_ref`, `fsub_eq_ref`, `fmul_eq_ref`, `fdiv_eq_ref`,
`fsqrt_eq_ref`, `fmadd_eq_ref`, `fcvt_eq_ref`, `scvtf_eq_ref`, `toFixed_eq_ref` (`fcvtzs` … `fcvtpu` are `toFixed`, so `Ref.toInt`) (for `fdiv`
and `fsqrt` the side conditions of `Ref.div_eq_spec`/`sqrt_eq_spec` hold by
`nan2_none_right`/`nan1_none`). The IEEE predicates are the core `eq lt le
unordered` at `aarch64Policy env`, and `eq_fcmp`, `lt_fcmpe`, `le_fcmpe`,
`unordered_fcmp` read them off `fcmp`/`fcmpe`.

Towards the C view (§17): with `FZ`, `FZ16` and `AHP` clear,
`aarch64Policy_sameRounding` gives `SameRounding` with
`IEEEFloat.C.refPolicy`, and `fcvtzs_permitted`/`fcvtzu_permitted` (with
`FZ`/`FZ16` clear) are `ToIntPermitted` by `C.toInt_permitted`.

The A64 corollaries (`AArch64Float/Theory/`):

- `Theory.Unpack`: input flushing (`flushes`, `unpacked`, `unpackFlags`):
  `FZ16` flushes half precision without a flag, `FZ` the other formats
  with `IDC`; flushing turns a subnormal into the zero of its sign
  (`unpacked_of_isSubnormal`) and keeps every other input; NaN selection in the
  order `Va, Vn, Vm` (`selectNaN_one/two/three`) and the default NaN
  (`defaultNaN_spec`: sign 0, quiet).
- `Theory.Compare`: `fcmp_eq`/`fcmpe_eq`: `NZCV` of `cmp` on the unpacked
  operands (less 1000, equal 0110, greater 0010, unordered 0011), invalid
  on a signalling NaN (`fcmp`) or any NaN (`fcmpe`), `IDC` on a flushed
  subnormal; the individual `NZCV` bits, swapping the operands, and the
  IEEE predicates `eq lt le unordered` read off `cmp` and off
  `fcmp`/`fcmpe`; e.g. a subnormal against zero under `FZ` gives 0110 with
  `IDC` (`F32/F64.cmpEnv_subnormal_zero_fz`, by `decide +kernel`).
- `Theory.ToInt`: `toFixed_eq`: on the unpacked operand, `toFixed` is the
  specification's rounding to an integer (`toIntRound?`) when that is in
  range, with the precision flag when inexact; otherwise it saturates at
  the bound with invalid, and gives 0 with invalid for a NaN
  (`toFixed_of_isNaN`, `toFixed_of_lt_lo`, `toFixed_of_hi_lt`,
  `toFixed_invalid_iff`, `toFixed_precision_iff`); `fcvt_eq_toFixed`:
  `fcvt{n,a,p,m,z}{s,u}` in their rounding modes; `fcvtpu` of a positive
  subnormal is 0 under `FZ` for single and double, and for half under
  `FZ16`, not `FZ` (`fcvtpu_subnormal_fz`, `_fz16`).
- `Theory.ClassTables`: for `fadd fsub fmul fdiv fsqrt fmadd` (and the
  negated fused forms), `fcvt` (`AHP` clear) and the `fmin` family, the
  whole special-value cascade (`fadd_table` …) and one lemma per row: the
  result class and payload source for signalling and quiet NaN, infinite
  and zero operands, and the finite case as the policy's rounding.
- `Theory.Identities`: sign laws (`fneg_fneg`, `fabs_fneg`, …),
  commutativity of `fadd`/`fmul` when an operand is not a NaN and always
  under `DN` (`fadd_comm_of_dn`), and `fsub_eq_fadd_fneg`.

The policy-independent parts live in `IEEEFloat.Theory.Compare`,
`BitFields` and `ToInt`.

### The environment theorems — `AArch64Float/Theory/Env.lean`, `Theory/Untrapped.lean`

The counterpart of the x86 environment theorems (§8), for FPCR and FPSR:

* **Cumulative flags.** An outcome joins its flags to FPSR and clears
  none (`Outcome.fpsr_eq`, `fpsr_mono`, `raised_sub`); along a sequence,
  FPSR is the starting flags joined with every instruction's flags, in
  any order (`fpsrRun_eq`, `fpsrRun_mono`, `fpsrRun_append`,
  `fpsrRun_swap`); in the bit layout this is a bitwise OR
  (`flagsOfFPSR_or_fpsrOfFlags`).
* **What each instruction reads of FPCR.** `Env.AgreeAt f e₁ e₂` (the same
  `RMode`, `DN`, `UFE`, and `FZ16` for half, `FZ` otherwise): the
  arithmetic, fused and min/max instructions at `f` give the same result
  and flags under agreeing environments (`fadd_agree` … `fmaxnm_agree`),
  so `AHP` and the trap enables other than `UFE` never matter to them,
  `FZ16` does not affect single or double, and `FZ` does not affect half
  arithmetic (`Env.agreeAt_ahp`, `agreeAt_traps`, `agreeAt_fz16`,
  `agreeAt_fz_half`); `fcmp`/`fcmpe` and `toFixed` read only the flush
  bit (`fcmp_flush`, `toFixed_flush`), `scvtf`/`ucvtf` only `RMode`
  (`scvtf_rmode`, `ucvtf_rmode`); `fcvt` ignores `FZ16` (`fcvt_fz16`) and
  reads `AHP` only with a half side (`fcvt_ahp_irrel`); `bfcvt` ignores
  `FZ16` and `AHP` (`bfcvt_agree`).
* **`UFE`** changes no result bits (`fadd_ufe_bits` … `minMax_ufe_bits`,
  `fcvt_ufe_bits` with `AHP` clear).
* **`DN`** changes no result that is not a NaN (`fsub_dn_indep` …), and
  under `DN` every NaN result of the arithmetic, fused, min/max,
  `fcvt` (`AHP` clear) and `bfcvt` instructions is the default NaN
  (`fadd_dn_isNaN` … `fcvt_dn_isNaN`, `bfcvt_dn_isNaN`; `fnmul_dn_isNaN`:
  its negation).
* **`FZ`, `FZ16`.** `flushInput_eq`, `flushOutput_eq`; unpacking is the
  continuation on the flushed operands (`flushOp`) with the flushing
  flags (`flushFlags`) added (`unpack1_flush`, `unpack2_flush`,
  `unpack3_flush`); under the flush bit a subnormal operand acts as the
  zero of its sign (`fadd_flush`, `fmul_flush`, `fdiv_flush`,
  `fsqrt_flush`, `fmadd_flush`, `fpCompare_flush_operands`,
  `toFixed_flush_operand`), raising `IDC` for single and double
  (`fadd_idc`, `fsqrt_idc`, `fmadd_idc`) and nothing for half
  (`flushFlags_half`); output flushing gives the zero of the sign with
  `UFC` alone for a nonzero result tiny before rounding
  (`round_flush_tiny`), and otherwise the unflushed rounding
  (`round_flush_not_tiny`, `round_noFlush`).
* **`AHP`.** `fcvt_ahp_to`, `fcvt_ahp_top` (the conversions are `toAHP`,
  `fromAHPTop`); to half, a NaN gives the zero of its sign with `IOC`
  under either `DN` (`fcvt_ahp_nan`), an infinity `±0x7FFF` with `IOC`
  (`fcvt_ahp_inf`), a zero the zero (`fcvt_ahp_zero`), and a finite value
  whose rounding (AHP precision, unbounded exponent) reaches the `2^17`
  binade `±0x7FFF` with `IOC` alone, no `OFC` or `IXC`
  (`fcvt_ahp_overflow`); `DN` does not
  affect them (`fcvt_ahp_dn_to`, `fcvt_ahp_dn_top`); no half converts to
  a NaN (`fcvt_ahp_from_not_isNaN`).
* **Traps.** With no enable set every outcome completes
  (`finish_noTraps`; `Env.untrapped env`, the FPCR as seen where no enable
  sticks: `finish_untrapped`), and every API `opEnv` is `.ok` of `opWith`
  (`F64.addEnv_noTraps` …, `Theory/Untrapped.lean`); a trap is taken iff an
  enabled trappable exception is raised (`finish_isTrap_iff`), leaves no
  result (`finish_result?`), reports the first in the pseudocode's order
  (`finish_reported_first`), and the `UFC` of an output flush never traps
  (`finish_flush_underflow`).
* **The default environment.** `Env.ofFPCR_zero`, `Env.toFPCR_default`,
  no flushing and no conversion hook (`flushInput_default`,
  `unpack2_default`, `convertHook_default`, `fcvtPolicy_default`).

### Register effects

A successful write to a SIMD&FP register puts the scalar in the low lane
and clears the rest of the vector register (unlike legacy SSE); a `W`
write zero-extends to 64 bits; `fcmp`/`fcmpe` write only `NZCV` and FPSR.
These are the instruction semantics' responsibility.

### Bit examples

Each is a test (`lake -d tests test`, block `a64-examples`,
`tests/HardwareFloatTest/A64Examples.lean`). Inputs are as the driver
takes them: `fmadd n m a`; FPCR `0` unless stated. Flags are FPSR bits
(`IOC 01`, `DZC 02`, `OFC 04`, `UFC 08`, `IXC 10`, `IDC 80`).

| Case | Instruction, inputs | Result | Flags |
|---|---|---|---|
| a signalling second operand beats a quiet first | `fadd_s 7FC00002 7F800001` | `7FC00001` | `IOC` |
| two signalling NaNs: the first, quieted | `fadd_d 7FF0000000000001 7FF0000000000002` | `7FF8000000000001` | `IOC` |
| fused, quiet NaNs: `Va` first | `fmadd_s 7FC00001 7FC00002 7FC00003` | `7FC00003` | — |
| fused: a signalling `Vn` beats a quiet `Va` | `fmadd_s 7F800001 3F800000 7FC00003` | `7FC00001` | `IOC` |
| the default NaN has sign 0 | `fdiv_s 0 0` | `7FC00000` | `IOC` |
| `DN`: a signalling NaN gives the default NaN | `fadd_s 7F800001 3F800000`, `DN` | `7FC00000` | `IOC` |
| `DN`: `fneg` changes only the sign | `fneg_s 7F800001`, `DN` | `FF800001` | — |
| `DN`: `fnmul` negates after NaN processing | `fnmul_s 7FC00002 3F800000`, `DN` | `FFC00000` | — |
| `0 × ∞ + qNaN` (x86: `7FC00003`, no flags) | `fmadd_s 0 7F800000 7FC00003` | `7FC00000` | `IOC` |
| `0 × ∞ + sNaN` | `fmadd_s 0 7F800000 7F800003` | `7FC00003` | `IOC` |
| `fmin(qNaN, 1)` | `fmin_s 7FC00002 3F800000` | `7FC00002` | — |
| `fminnm(qNaN, 1)` | `fminnm_s 7FC00002 3F800000` | `3F800000` | — |
| `fminnm(sNaN, 1)` | `fminnm_s 7F800001 3F800000` | `7FC00001` | `IOC` |
| `fmin(−0, +0)`, `fmax(+0, −0)` | `fmin_s 80000000 0`, `fmax_s 0 80000000` | `80000000`, `0` | — |
| `FZ`: `fmin(+subnormal, −0)` | `fmin_s 1 80000000`, `FZ` | `80000000` | `IDC` |
| `FZ`: `fminnm(qNaN, +subnormal)` | `fminnm_s 7FC00000 1`, `FZ` | `0` | `IDC` |
| `fminnm(qNaN, +subnormal)` | `fminnm_s 7FC00000 1` | `1` | — |
| `fcvtzs` to `W` of `2^31`, `−2^31 − 1`, `−2^31` | `fcvtzs_d2w 41E0000000000000`, `C1E0000000200000`, `C1E0000000000000` | `7FFFFFFF`, `80000000`, `80000000` | `IOC`, `IOC`, — |
| `fcvtzu` to `W` of `2^32`; to `X` of `−1` | `fcvtzu_d2w 41F0000000000000`, `fcvtzu_d2x BFF0000000000000` | `FFFFFFFF`, `0` | `IOC`, `IOC` |
| `fcvtzs` to `X` of `2^63`, `−2^63`, NaN | `fcvtzs_d2x 43E0000000000000`, `C3E0000000000000`, `7FF8000000000000` | `7FFFFFFFFFFFFFFF`, `8000000000000000`, `0` | `IOC`, —, `IOC` |
| `fcvtzu(−0.5)` | `fcvtzu_s2w BF000000` | `0` | `IXC` |
| `fcvtpu(2^32 − 0.5)` rounds to `2^32` | `fcvtpu_d2w 41EFFFFFFFF00000` | `FFFFFFFF` | `IOC` |
| `FZ`: `fcvtpu(+subnormal)` is 0, not 1 | `fcvtpu_s2w 1`, `FZ` | `0` | `IDC` |
| tininess before rounding: `2^-126 · (1 − 2^-24)` | `fmul_s 00800000 3F7FFFFF` | `00800000` | `UFC IXC` |
| tininess before rounding (x86 `cvtsd2ss`: `PE` only) | `fcvt_d2s 380FFFFFF8000000` | `00800000` | `UFC IXC` |
| `FZ`: a tiny product is flushed, no `IXC` | `fmul_s 0D800001 30800000`, `FZ` | `0` | `UFC` |
| `FZ`: an exact tiny result is flushed too | `fmul_s 00800000 3F000000`, `FZ` | `0` | `UFC` |
| the same without `FZ` | `fmul_s 00800000 3F000000` | `00400000` | — |
| `AHP`: a quiet NaN to half | `fcvt_s2h 7FC00000`, `AHP` | `0000` | `IOC` |
| `AHP`: `+∞` to half | `fcvt_s2h 7F800000`, `AHP` | `7FFF` | `IOC` |
| `AHP`: `2^16` is finite (exponent field 31) | `fcvt_s2h 47800000`, `AHP` | `7C00` | — |
| IEEE half: `2^16` overflows | `fcvt_s2h 47800000` | `7C00` | `OFC IXC` |
| `AHP`: `2^17` is out of range | `fcvt_s2h 48000000`, `AHP` | `7FFF` | `IOC` |
| `AHP`: half `7FFF` is 131008 | `fcvt_h2s 7FFF`, `AHP` | `47FFE000` | — |
| `fcvt` ignores `FZ16` (both directions) | `fcvt_h2s 1`, `fcvt_s2h 33800000`, `FZ16` | `33800000`, `0001` | — |
| `FZ16` flushes half arithmetic, no `IDC` | `fadd_h 1 0`, `FZ16` | `0` | — |

## 19. The AArch64 C view — `AArch64Float/C.lean` (`C/Basic.lean`, `cmpPred` in `CmpPred.lean`), `IEEEFloat/C/Types.lean`, `AArch64Float/C/`, `AArch64Float/Consumer.lean`

`AArch64Float.C.Double`/`Single` mirror the x86 view (§15) on the A64
instructions at FPCR = 0 (`Env.default`: round to nearest even, no
flushing, `DN = 0`, IEEE half, no traps), each operation one instruction or
a bit operation: `+ - * /`, `sqrt`, `fma` are `fadd fsub fmul fdiv fsqrt
fmadd` (`fma(x, y, z)` is `fmadd` with `n = x`, `m = y`, `a = z`); `-x`,
`fabs` are `fneg`, `fabs`; `fmin`/`fmax` are `fminnm`/`fmaxnm`; `copysign`
and the classification macros are bit operations; `== !=` are the quiet
and `< <= > >=` the signalling IEEE predicates (`fcmp`/`fcmpe` flags);
`(float)`/`(double)` are `fcvt`; integer to floating is `scvtf`/`ucvtf`
from `W` or `X`, and for `__int128` and `unsigned __int128` (`ofInt128`,
`ofUInt128`, which no instruction implements) the same rounding of the
128-bit value, always defined, with the overflow theorems and the two
stricter domain predicates of the x86 view (`AArch64Float/C/Int128.lean`;
§15). Floating to integer keeps C's two views apart:
`toInt32?` … `toUInt64?` are `Spec.toInt?` (`none` where 6.3.1.4 leaves
the conversion undefined), and `toInt32AnnexF` … `toUInt64AnnexF` are
`fcvtzs`/`fcvtzu` (F.4: invalid and an unspecified value).

Where it differs from x86 (`AArch64Float/Consumer.lean`, and side by side
in `tests/HardwareFloatTest/A64CView.lean`):

* `fmin`/`fmax` are single instructions (IEEE 754-2008 `minNum`/`maxNum`),
  equal to the target-neutral `IEEEFloat.C.fmin`/`fmax` (§17) on every
  pair of non-signalling operands; a signalling NaN gives that NaN
  quieted with invalid, where x86's view returns the other operand (both
  are permitted: F.2.1);
* the Annex F conversions saturate: a NaN gives 0, any other out-of-range
  operand the bound on its side, with invalid (x86: the integer indefinite
  `0x80…0` for a signed conversion, all ones, `UINT_MAX`, for an unsigned
  one); `(uint64_t)` needs no sequence;
* the default NaN is `+qNaN` (`0x7FF8000000000000`; x86 `0xFFF8…`), and
  `fma(0, ∞, qNaN)` is the default NaN with invalid (x86: the quiet NaN
  operand).

### Permitted results — `AArch64Float/C/Permitted.lean`

`binEval env f op`, `unEval`, `fmaEval`, `convertEval` are the A64
instruction of each C operation in an environment `env`. By the
conformance theorems of §17 (`Agree` with the reference, no signalling-NaN
result), with `arithPolicy env` (the A64 policy without flushing and with
the reference's conversion hook, `SameRounding refPolicy` in every
environment) standing in for the A64 policy in a format it does not flush
(`add_arithPolicy`, …). The hypotheses are those each instruction reads;
`NoFlush env f` is the flush control of the format: `FZ16 = 0` for half,
`FZ = 0` for single and double (`noFlush_binary64`, …):

| Theorem | FPCR hypotheses |
|---|---|
| `fneg_permitted`, `fabs_permitted` | none |
| `fminnm_permitted`, `fmaxnm_permitted` (`fmin`, `fmax`) | `NoFlush env f` (any `RMode`) |
| `binEval_permitted` (`+ - * /`, `fmin`, `fmax`) | `RMode = RN`, `NoFlush env f` |
| `unEval_permitted` (`sqrt`, `-x`, `fabs`), `fmaEval_permitted` | `RMode = RN`, `NoFlush env f` |
| `convertEval_permitted` (`fcvt`, distinct formats) | `RMode = RN`, `FZ = 0`, `AHP = 0` |
| `convertEval_permitted_of_ne_half` (`fcvt` between single and double) | `RMode = RN`, `FZ = 0` |
| `convertEval_permitted_widen` (`fcvt` single to double, exact) | `FZ = 0` |
| `fcvtzs_permitted`, `fcvtzu_permitted` (`AArch64Float/Theory/Policy.lean`) | `FZ = 0`, `FZ16 = 0` |

`fcvt` ignores `FZ16`; between single and double it does not read `AHP`
(`fcvt_ahp`), and single to double is exact, so the reference gives the
same result in every rounding mode (`ref_convert_widen`).
`DN`, the trap enables and `UFE` are free: the default NaN is quiet and
any quiet NaN is permitted where the reference is a NaN; the `Spec`
results do not depend on the trap enables (trapping is in `EnvOps`), and
`UFE` changes only flags. Outside the hypotheses the contract fails on
concrete operands: `fz_not_permitted` (`FZ` flushes a subnormal operand of
`fadd`), `fz16_not_permitted`, `rmode_not_permitted` (`RP` rounds
`1 + 2⁻²⁴` up), `ahp_not_permitted` (`AHP` turns a quiet NaN into `+0`).
Same-format conversions are excluded: the C contract requires the identity
there, and the `fcvt` model quiets a NaN (or, with `DN`, replaces it).
`Double.a64_permitted`/`Single.a64_permitted` are the instances at FPCR =
0, and `annexF_permitted` covers `copysign` and the four Annex F
conversions to integers. `Double.BinPermitted`, `UnPermitted`,
`FmaPermitted`, `ToFloatPermitted` (and `Single.…`) are the decidable
format-specialised predicates.

The NaN facts of the A64 policy used here are in `AArch64Float/Theory/QuietNaN.lean`:
no A64 arithmetic result, `fmin`/`fmax`/`fminnm`/`fmaxnm` result or (with
`AHP = 0`) conversion result is a signalling NaN (`add_isSNaN`, …,
`convert_isSNaN`, any `env`), and a NaN operand gives a NaN result
(`add_isNaN`, …, `convert_isNaN`). With `AHP = 1` the half encodings are
not IEEE, so a converted value can read as a signalling NaN.

### `fminnm`, `fmaxnm` — `AArch64Float/C/MinMax.lean`

Without flushing (`flushInput`/`flushOutput` of the policy `none`, that
is `FZ = 0` and, for binary16, `FZ16 = 0`), in every rounding mode and
whatever `UFE`: on operands that are not signalling NaNs,
`(fminnm a b).1 = IEEEFloat.C.fmin a b` when `DN = 0` (`fminnm_fst`; the
same for `fmaxnm`); under `DN = 1` only two quiet NaNs differ (the default
NaN instead of the first quieted), so the result is equal when not both
are NaNs (`fminnm_fst_of_not_nan`) and `Agree`s with C `fmin` always
(`fminnm_agree`). A selected operand passes `FPMin`'s rounding unchanged
since it is representable (`finite_pass`). With `UFE = 0` the flags are
exactly `{ invalid := a.isSNaN || b.isSNaN }` (`fminnm_snd`, any `DN`).

### Consumer facts — `AArch64Float/Consumer.lean`

The single-instruction facts a consumer of the AArch64 view needs:

* `scvtf_ref`/`ucvtf_ref`: in every environment, the result **and the
  flags** are the reference conversion
  `IEEEFloat.Spec.ofInt refPolicy f env.mode n` of the integer (a nonzero
  integer has magnitude at least `1 ≥ 2^emin`, so it is never tiny in
  either tininess rule, `int_isTiny`/`int_isTinyBefore`, and neither
  flushing nor `UFE` applies); `Double.ofInt32_eq` … `Single.ofUInt64_eq`
  at FPCR = 0;
* `toFixed_of_toInt?`: without input flushing, a truncating conversion of
  an operand whose integral part is in range returns it with only inexact;
  `toFixed_of_toInt?_none`: otherwise it is `saturate` (invalid);
  `Double.toUInt64AnnexF_of_toUInt64?` (`(toUInt64AnnexF a).1 = u.toBitVec`,
  no invalid, whenever `toUInt64? a = some u`) and `…_of_none` (the
  saturated value with invalid otherwise), for every width, signedness and
  source format;
* `fminnm_eq_fmin`, `fmaxnm_eq_fmax`, `fminnm_flags`, `fmaxnm_flags`
  (`MinMaxFlagsOK`), `Double.fmin_eq` …;
* `eq_ref`, `lt_ref`, `le_ref`, `unordered_ref`: without input flushing,
  the A64 IEEE predicates are the reference ones, flags included.

### The NaN relation — `AArch64Float/C/NaNRel.lean`

`IEEEFloat.C.NaNRel` (`IEEEFloat/C/NaNRel.lean`; bit-equal, or both NaNs,
with its target-independent facts: `refl`, `symm`, `trans`, `map₁`–`map₃`,
`cmp`, `toInt?`) is respected by
`fadd fsub fmul fdiv fsqrt fmadd fneg fabs` in every environment
(`C.NaNRel.fadd`, …), by `fcvt` with `AHP = 0`, by the comparisons and the
Annex F conversions to integers without input flushing, and by
`fminnm`/`fmaxnm` under `NoFlush` **on non-signalling operands only**:
`fminnm(sNaN, 1)` is a quiet NaN but `fminnm(qNaN, 1) = 1`
(`nanRel_fminnm_counterexample`).

The C view is compiled with the `@[csimp]` hooks of `AArch64Float/Fast/Csimp.lean`
visible, so its wrappers reach the fast implementation
(`AArch64Float.Fast.F64` and the rest, `AArch64Float.Fast`); `tests/HardwareFloatTest/A64CsimpCheck.lean`, run by
the audit, checks this on the compiled IR.

Testing: the elaboration-time examples and negative tests of
`tests/HardwareFloatTest/A64CView.lean` (a wrapping or saturating cast
without invalid, an `fmin` returning the NaN of a number and a quiet NaN,
the FPCR counterexamples are rejected), `A64CModuleUse.lean` (a
downstream `module`: `rfl`, `decide +kernel`, `#guard`, the theorems) and
`A64CNarrowImport.lean` (only the C-view modules imported), and the
compiled `lake -d tests test` block `a64-c`: the C view's compiled results against
the contract on special and random operands, and `ofInt32`, `ofInt64`,
`ofUInt32`, `ofUInt64` (and the API forms in five environments, with
flags) against `IEEEFloat.Spec.ofInt refPolicy` on high-bit unsigned
inputs and values that need rounding (fault line `a64-c`; `nan` acts
only on `-x` and `fabs`, which must keep a NaN payload: elsewhere the
contract permits any quiet NaN). `A64CsimpCheck` takes the 50 wrappers from
a fixed list, so a wrapper rewritten to call the specification fails it.

## 20. AArch64 `bfcvt` and the FPCR — `AArch64Float/Theory/BFCvt.lean`

`bfcvt Hd, Sn` (`FEAT_BF16`) is `FPConvertBF(op, FPCR)` of the Arm ARM
(DDI 0487), with `FPCR.AH = 0`. The pseudocode unpacks the single-precision
operand (`FPUnpack`, so `FZ` flushes a subnormal to a zero of its sign with
`IDC`), returns for a NaN the top 16 bits of `FPConvertNaN(op, 32)` (the
quieted NaN, low payload bits dropped) or under `DN` the default NaN, with
invalid for a signalling NaN, returns zeros and infinities with their sign,
and otherwise rounds with `FPRoundBF`, which is `FPRoundBase` with
`isbfloat16` (`N = 32`, `minimum_exp = -126`, `E = 8`, `F = 7`): the
`RMode` direction, `FZ` output flushing (`N = 32`, so `FZ`, not `FZ16`),
underflow when tiny before rounding and inexact or `UFE = 1`, overflow by
direction (`FPInfinity` or `FPMaxNormal` of single precision, whose top
half is `0x7F7F`). Every exception goes through `FPProcessException`, so the
trap enables apply. It reads neither `FZ16` nor `AHP`. The specification
(`Spec.bfcvt`, §18: the generic `convert` from binary32 to bfloat16 at
`aarch64Policy env`; `EnvOps.bfcvt` with traps) has exactly these
interactions:

| FPCR control | effect on `bfcvt` | theorem |
|---|---|---|
| `RMode` | the rounding direction of every finite nonzero operand that is not flushed: the result is `IEEEFloat.round bfloat16 env.mode`, with its overflow and inexact flags | `Spec.bfcvt_finite`, `Spec.bfcvt_eq_cases` |
| `FZ` | a subnormal operand gives the zero of its sign with `IDC` only; no other operand is affected; output flushing never applies, so no `UFC` is raised under `FZ` | `Spec.bfcvt_fz_subnormal`, `Spec.bfcvt_fz_of_not_subnormal`, `Spec.bfcvt_underflow_fz` |
| `DN` | a NaN gives the default NaN `0x7FC0` (invalid iff signalling); non-NaN operands are not affected | `Spec.bfcvt_nan_dn`, `Spec.bfcvt_nan`, `Spec.bfcvt_dn_of_not_isNaN` |
| `UFE` | an exact subnormal operand (low 16 bits zero) raises underflow (and traps) | `Spec.bfcvt_underflow` |
| `IOE OFE IXE IDE` | trap their exception; every flag `bfcvt` raises is trappable | `EnvOps.bfcvt_eq_finish`, `EnvOps.bfcvt_ok` |
| `FZ16`, `AHP`, `DZE` | none | `Spec.bfcvt_fz16`, `Spec.bfcvt_ahp`, `Spec.bfcvt_trapEnables`, `EnvOps.bfcvt_fz16`, `EnvOps.bfcvt_ahp` |

`Spec.bfcvt_congr` states the first five rows together: the result and
flags depend on the FPCR only through `RMode`, `FZ`, `DN` and `UFE`
(`EnvOps.bfcvt_congr`: `RMode`, `FZ`, `DN` and the trap enables).

Output flushing cannot occur because binary32 and bfloat16 have the same
`emin = -126`: a binary32 operand that is not subnormal is at least
`2^-126` in magnitude, so it is not tiny before rounding, and the subnormal
ones are flushed on input. The flags (`Spec.bfcvt_invalid`,
`bfcvt_divByZero`, `bfcvt_denormal`, `bfcvt_underflow`): invalid iff the
operand is a signalling NaN; never divide by zero; `IDC` iff `FZ` and a
subnormal operand; underflow iff `FZ = 0`, the operand is subnormal (the
only operands tiny before rounding) and the result is inexact or
`UFE = 1`. A subnormal operand that rounds up to `2^-126` still raises
underflow (tininess before rounding; x86 detects it after).

Bit examples (all checked by `decide +kernel` in
`AArch64Float.BFCvt.Examples`, and by the oracle of the exhaustive tests):

| FPCR | `Sn` | `Hd` | FPSR | note |
|---|---|---|---|---|
| RN | `3F808000` | `3F80` | IXC | `1 + 2^-8` is a tie: even |
| RP | `3F800001` | `3F81` | IXC | up |
| RM | `BF800001` | `BF81` | IXC | toward −∞ |
| RZ | `3F81FFFF` | `3F81` | IXC | truncation |
| RN | `7F7FFFFF` | `7F80` | OFC IXC | overflow to ∞ |
| RZ | `7F7FFFFF` | `7F7F` | IXC | the largest bfloat16, no overflow |
| RN | `007F8000` | `0080` | UFC IXC | tiny before rounding, rounds up to `2^-126` |
| FZ | `807FFFFF` | `8000` | IDC | input flush, no UFC, no IXC |
| FZ16, AHP | `00010000` | `0001` | — | ignored: an exact subnormal |
| DN | `FF810000` | `7FC0` | IOC | default NaN |
| UFE | `00010000` | unwritten | trap: underflow | exact tiny result |
| FZ, IDE | `00000001` | unwritten | trap: input denormal | |
| OFE | `7F7FFFFF` | unwritten | trap: overflow; IXC written | |

Testing (tests/ORACLES.md, *A64 bfcvt*): an independent oracle
(`tests/HardwareFloatTest/A64BFOracle.lean`, the pseudocode transcribed
on natural numbers, no library code), against which `lake -d tests test` block
`a64-bfcvt` checks the API, `Ref` and `Spec` on structured, edge and random
operands in 32 control settings and 13 trap settings;
`scripts/a64-bfcvt-tests.sh nightly`, run locally, checks all 2^32 operands in every `RMode` and with
the trap enables, and every zero, subnormal, infinity and NaN under each
control; and `scripts/a64-bfcvt-hw.sh` checks the hardware against the
oracle in the same settings.

## 21. Lean core's `Float` and `Float32` — `IEEEFloat/Core/`, `X86Float/LeanFloat*.lean`, `AArch64Float/LeanFloat*.lean`

Lean core defines `Float` and `Float32` arithmetic through a logical model,
`Float.Model` and `Float32.Model`: an encoding with a single canonical NaN,
read as an `UnpackedFloat` (zero, infinity, NaN, or a finite `m · 2^e`),
operated on and rounded to nearest even, and packed again. The bridge proves,
with no axioms beyond Lean's standard ones, that this model agrees with this
library's operations up to NaN canonicalisation.

`Core.canon` maps every NaN encoding to core's canonical NaN (quiet, sign 0,
payload 0: `0x7FF8000000000000`, `0x7FC00000`) and leaves every other encoding
alone. The layers:

* **Formats and encodings** (§1, `Spec/Value.lean`). These are part of
  the specification layer. `Format.toCore` sends a
  well-formed format to core's `Float.Model.Format` with the same widths
  (`binary64.toCore` is `Float.Model.Format.binary64` by `rfl`, and the same for
  `binary32`). `decode` reads every non-NaN encoding through core's
  `unpack`, and `encode` writes every valid non-NaN value through core's
  `pack`; NaNs keep their payload through the field reading and assembly.
  `Core.ofValue` reads a decoded `Value` as an `UnpackedFloat`.
  For a well-formed format (`IsWF`): `unpack_eq`, core's `unpack` is
  `ofValue ∘ decode` on every encoding; `pack_ofValue`, core's `pack` of
  `ofValue v` is `encode v` for every valid non-NaN `v`; `pack_zero_eq`,
  `pack_infinity_eq`, `pack_notANumber_eq` (`Spec/Value.lean`) and
  `pack_finite_eq` (`Core/Round.lean`) give `pack` of each kind of unpacked
  value. `unpack_pack_unpack` (`Core/Ops.lean`): packing loses only the NaN
  payload.
* **Rounding** (`Core/Round.lean`). Core's rounding of a quotient with its
  accuracy description is `Ref.round … .nearestEven` (`pack_roundWithAccuracy`),
  so it is round to nearest even of IEEE 754-2019 §4.3.1; `pack_round` and
  `pack_normalize` are the integer and signed cases.
* **Operations** (`Core/Ops.lean`, `Core/Sqrt.lean`). For every policy `P`
  that does not flush and whose NaN processing returns a NaN for a NaN
  operand (`Policy.CoreCompatible`):

  `canon (Spec.add P f .nearestEven a b).1 = pack (UnpackedFloat.add (unpack a) (unpack b))`

  and the same for `sub`, `mul`, `div`, `sqrt` and `fma`, on every encoding.
  `isNaN_of_canon_eq` and `eq_of_canon_eq` turn each into bit equality: the
  result is a NaN exactly when core's is, and otherwise has core's bits.
* **`Float` and `Float32`** (`Core/LeanFloat.lean`, and per architecture). At
  x86's default MXCSR and at A64's default FPCR:

  `(a + b).toBits.toBitVec = canon (X86Float.F64.add ⟨a.toBits⟩ ⟨b.toBits⟩).toBits`

  (`X86Float.F64.float_add`; `AArch64Float.F64.float_add` for A64), and the
  same for `-`, `*`, `/`, `Float.sqrt`, `Float.fma` (A64 `madd`) and the
  `Float32` (`F32`) operations. On raw encodings, `F64.isNaN_add` and
  `F64.add_eq_float` state: `F64.add a b` is a NaN exactly when
  `Float.ofBits a.bits + Float.ofBits b.bits` is, and otherwise has its bits. This is
  the form a `@[csimp]` lemma can use, with the NaN case left to integer code.

* **Comparisons, classification, bits, sign operations** (`Core/Compare.lean`,
  `Core/LeanFloatCompare.lean`). Core compares unpacked values by sign, then
  lexicographically by exponent and mantissa; on canonical significands this
  is the order of the rational values (`lex_eq`), so core's `compare` is
  `Spec.cmp` with `unordered` as `none` (`compare_eq`). Hence `Float.lt`,
  `Float.le` and `Float.beq` are IEEE `compareSignalingLess`,
  `compareSignalingLessEqual` and `compareQuietEqual` (`Spec.lt`, `Spec.le`,
  `Spec.eq`) under any policy without input flushing (`float64_lt`, …;
  `ofBits64_lt` on raw encodings), and the x86 and A64 `F64.lt`, `le`, `eq`
  (`X86Float.F64.float_lt`, `lt_eq_float`, …). `Float.isNaN`, `isInf` and
  `isFinite` are `Bits.isNaN`, … of the bits (`float64_isNaN`, …).
  `Float.ofBits` then `Float.toBits` is `canon` (`ofBits64_toBits`), and the
  bits of every `Float` are canonical (`float64_canon_toBits`), so never a
  signalling NaN (`float64_isSNaN`). `-a` and `Float.abs a` are `Spec.neg`
  and `Spec.abs` up to canonicalisation (`float64_neg`, with `isNaN64_neg`
  and `eq64_neg`).
* **minimum and maximum** (`Core/Compare.lean`, `Core/LeanFloatCompare.lean`).
  `Float.minimum`, `maximum`, `minimumNumber` and `maximumNumber` are IEEE
  `Spec.minimum`, … under any compatible policy, up to canonicalisation, on
  every encoding (`float64_minimum`, `isNaN64_minimum`, `eq64_minimum`). A64:
  `Float.minimum a b` is `fmin` and `Float.maximum` is `fmax` on every input
  (`AArch64Float.F64.float_minimum`, `min_eq_float`); `Float.minimumNumber`
  is `fminnm` and `maximumNumber` is `fmaxnm` on every `Float` and on raw
  encodings that are not signalling NaNs (`F64.float_minimumNumber`,
  `minnm_eq_float`). Under `fminnm` a signalling NaN gives a NaN, while core
  first canonicalises it to a quiet NaN and returns the other operand; this
  is `minNum` against `minimumNumber`, by design. x86: `minsd`/`maxsd` agree
  with `minimum`/`maximum` on numbers that are not both zeros
  (`X86Float.F64.float_minimum_of_num`, `min_eq_float_of_num`); on a NaN or
  two zeros they return the second operand, by design.
* **Integer conversions** (`Core/ToInt.lean`, `Core/LeanFloatInt.lean`). Core's
  `roundToInt` truncates (`roundToInt_eq`), so core's conversion of an
  encoding to an integer is `Spec.truncate` on a finite value, the given
  bounds on an infinity and `0` on a NaN (`toInt_unpack`). Core's
  `Float.toUInt8` … `toUInt64` and `Float.toInt8` … `toInt64` clamp it to the
  type; this is the generic `Spec.toInt P f .towardZero signed w` under any
  policy without input flushing whose out-of-range rule saturates
  (`Policy.SaturatingInt`: a NaN gives 0, any other out-of-range input the
  bound on its side) (`toInt_sat`, `float64_toUInt32`, …), and when the
  truncation is in range core's result is it whatever the policy
  (`float64_toUInt32_of_some`). The A64 policy saturates, so `Float.toInt32`,
  `toInt64`, `toUInt32` and `toUInt64` are `fcvtzs`/`fcvtzu` on every input
  (`AArch64Float.F64.float_toUInt32`, `cvtzu32_eq_float`,
  `F64.float_toInt32`). x86 returns the integer indefinite value out of
  range, by design, so there the theorems hold in range: `Float.toInt32 a` is
  `i` when `F64.toInt32? ⟨a.toBits⟩ = some i`, and then it is
  `cvtt32 ⟨a.toBits⟩` (`X86Float.F64.float_toInt32`, `float_toInt32_eq_cvtt32`,
  `float_toUInt32`). From integers, core's `UInt32.toFloat` … `Int64.toFloat`
  are `Spec.ofInt` in round to nearest even under any policy without output
  flushing (`ofInt_eq`, `uint32_toFloat`, …), never a NaN, so equal to
  `cvtsi2sd` and `scvtf`/`ucvtf` (`X86Float.F64.uint32_toFloat`,
  `int32_toFloat`, …), and the same for `Float32`. `USize` and `ISize`
  have the platform's width, `System.Platform.numBits`, and are stated at
  that width (`Core/LeanFloatSize.lean`): `Float.toUSize` is
  `Spec.toInt P binary64 .towardZero false System.Platform.numBits`
  (`float64_toUSize`), `Float.toISize` the signed form (`float64_toISize`),
  and `USize.toFloat`, `ISize.toFloat` are `Spec.ofInt` of `toNat` and
  `toInt` (`ofUSize_toFloat`, `ofISize_toFloat`).

  Core defines the signed conversions (`Float.toInt8` …, `Int8.toFloat` …)
  in `Init.Data.SInt.Float` and `Init.Data.SInt.Float32`. The bridge
  modules state them for the model (`model64_toInt32` on
  `a.toModel.toInt32`, `model64_ofInt32` on `Float.Model.ofInt32`), and
  `IEEEFloat/Core/LeanFloatSInt.lean`, `X86Float/LeanFloatSInt.lean` and
  `AArch64Float/LeanFloatSInt.lean`, which `import all` those two modules,
  restate them for `Float` and `Float32`.

* **Decimal literals, `ofNat` and `ofInt`** (`Core/OfScientific.lean`).
  `Float.ofScientific m s e` is `ofDecimal binary64 .nearestEven m (±e)`, the
  correctly rounded `m · 10^(±e)` (§5.12.2), and `Float32.ofScientific` the
  same at `binary32` (`float64_ofScientific`, `float32_ofScientific`). Core
  has two paths. When `m < 2^53` and `e ≤ 22` (`m < 2^23`, `e ≤ 10` for
  `Float32`) it converts `m` with `UInt64.toFloat` and multiplies or divides
  by `10^e` from a table of exact encodings (checked against core's own
  conversion of `10^e` by `decide +kernel`). Both operands are exactly
  representable, so the one rounding of the product or quotient rounds the
  exact decimal (`pack_fast`). Otherwise core runs its model
  `UnpackedFloat.ofScientific`, which is `ofDecimal` for every format with
  `p ≤ 2^e` (`pack_ofScientific`). Its short cuts (an exponent above `2^e`
  gives `+∞`, one below `-(2^e + log₂ m)` gives `+0`) are what correct
  rounding gives there. For a format whose significand is much wider than
  its exponent range the second short cut would fire too early, but
  binary64 and binary32 are far from that. `Float.ofNat n` is the rounding
  of `n` (`float64_ofNat`), and `Float.ofNat`, `Float.ofInt` are `Spec.ofInt`
  under any policy without output flushing (`float64_ofNat_spec`,
  `float64_ofInt`). None of these is ever a NaN.

Not covered: `Float.toFloat32`,
`Float32.toFloat`, `frExp`, `scaleB`, `floor`, `ceil`, `round` and the
elementary functions (opaque in core, with no model).

The encoding bridge is `Format.toCore` (`binary64.toCore` is core's
`Float.Model.Format.binary64` by `rfl`) together with `a.toBits.toBitVec` and
`Float.ofBits (.ofBitVec x)`: every statement on `Float` reads its bits, and
every raw-encoding statement goes through `Float.ofBits`, which is `canon`
on bits (`ofBits64_toBits`).

The audit (`lake -d tests exe audit`, run by `scripts/audit.sh`) keeps the bridge out
of the implementation. Only the bridge files and the native path's two
modules (§22) may mention `Float`, `Float32` and their models, except core's
pure model types: every declaration may use
`Float.Model.Format`, `UnpackedFloat` with its constructors and `Sign`, and
`pack`, `unpack` and their field parts (`isCoreModelType` in
`HardwareFloatTest/AuditCore.lean`). They are ordinary definitions over `Nat`,
`Int` and `BitVec` and run no host floating point; core's model operations
(`UnpackedFloat.add`, `round`, …) stay in the bridge. No
declaration outside them may reach a host float or a bridge definition,
except through a native entry point. The walk reads kernel terms, which do
not show compiler substitutions, so the audit also rejects any `@[csimp]`
lemma in a bridge file, and any `@[csimp]` replacement that is, or reaches,
a bridge definition or a host float, unless it is one of the approved
native substitutions (§22).

Core's NaN result is always the canonical NaN, where x86 and A64 propagate an
operand's payload or return their own default NaN; that is why the theorems
compare canonicalised results. The theorems are about core's model, not about
the host: compiled `Float` code runs on the host FPU, which matches the model
only in the default environment.

## 22. The native path — `X86Float/Native.lean`, `AArch64Float/Native.lean`

In the default environment, the binary32 and binary64 arithmetic and
integer conversions of both architectures compile to Lean core's `Float`
and `Float32` operations, which run on the host FPU. These functions are
replaced:

| Architecture | Functions | Core operation |
|---|---|---|
| x86 | `F64.add`, `sub`, `mul`, `div`, `sqrt` and the same in `F32` | `+`, `-`, `*`, `/`, `sqrt` |
| x86 | `F64.fma`, `fmadd132`, `fmadd213`, `fmadd231` and the same in `F32` | `fma`, with the operands in instruction order |
| x86 | `C.Double` and `C.Single`: `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `ofUInt32`, `ofUInt64`, `ofInt32`, `ofInt64` | as above and below |
| A64 | `F64.add`, `sub`, `mul`, `div`, `sqrt`, `madd` and the same in `F32` | `+`, `-`, `*`, `/`, `sqrt`, `fma` |
| A64 | `F64.cvtzs32`, `cvtzs64`, `cvtzu32`, `cvtzu64` and the same in `F32` | `Float.toInt32`, …, `Float32.toUInt64` |
| A64 | `C.Double` and `C.Single`: `add`, `sub`, `mul`, `div`, `sqrt`, `fma` and the conversions from integers | as above, through the API |
| both | `F64.ofUInt32`, `ofUInt64`, `ofInt32`, `ofInt64` and the same in `F32` | `UInt32.toFloat`, …, `Int64.toFloat32` |

Each function `F` has an entry point `Native.F` (for example
`X86Float.Native.F64.add`). An entry point with floating-point operands
first tests them in integer code (`IEEEFloat.Fast.nan64`, `nan32`). A NaN
operand goes to the integer implementation (`Fast.F64.add` on x86,
`Fast.F64.add` on A64), which applies the architecture's NaN rules, and
never reaches the host FPU. Otherwise the entry point casts the operands
with `Float.ofBits` and runs core's operation. If an arithmetic result is
not a NaN, its bits are the answer. If it is a NaN, which happens for an
invalid operation such as `∞ - ∞` or `sqrt(-1)`, the entry point discards it
and runs the integer implementation, which returns the architecture's
default NaN. Core's own NaN result is canonical, so it is never used. A
conversion from an integer never gives a NaN, so its entry point is core's
conversion alone. A64 `fcvtzs` and `fcvtzu` saturate as core's conversions
do, and give 0 for a NaN, so after the operand test their entry points have
no result test.

The `@[csimp]` lemma of each function, for example
`X86Float.F64.add_eq_native : @F64.add = @Native.F64.add`, states equality
on every input, NaN payloads included. Its proof splits on the two tests:
on the NaN branches the integer implementation is the function (the fast
implementation's `@[csimp]` theorem), and on the other branch
`F64.add_eq_float` (§21) gives the bits. The conversions use
`F64.uint32_toFloat`, `F64.model_ofInt32`, `F64.cvtzs32_eq_model` and
`F64.cvtzu32_eq_float`. Core exposes the bodies of its signed conversions
(`Int32.toFloat`, `Float.toInt32` and the like) to a module only through
`import all Init.Data.SInt.Float` and `Init.Data.SInt.Float32`, which the
two native modules use. The x86
C view's own hooks (`C.Double.add_eq_native`) point at the same entry
points. The A64 C view is compiled where the API hooks are visible, so it
calls them too.

The fast implementation's hooks stay in `X86Float/Fast/Csimp.lean`,
`X86Float/C/Fast.lean` and `AArch64Float/Fast/Csimp.lean`. A consumer that
imports only those modules compiles to the integer implementation. The native modules import them, so their own hooks for the same
functions come later in every import order and replace them in the active
`@[csimp]` map.

The binary16 and bfloat16 hooks are separate. `X86Float.APIHalf` supplies
them (`X86Float/Fast/CsimpHalf.lean`, §14). `X86Float.Native` does not
import that module and replaces none of them, so the binary16 and bfloat16
API always runs the integer implementation.

These stay on the integer path: the flag-returning `…With` and `…Env`
operations, every other rounding mode, binary16 and bfloat16, the A64 FZ,
FZ16, DN and AHP settings, and the remaining operations: comparisons,
classification, `min`/`max`, the sign operations, and the x86 conversions
to integers. Comparisons and classification are a few integer instructions
on the bits. On an AMD EPYC 9R14, x86 `F64.lt` runs at 5.9 million calls
per second and core's `Float.lt` with its two `Float.ofBits` at 4.9
million. `F64.isNaN` runs at 10.9 million and `Float.isNaN` at 9.1 million.
The Graviton4 shows the same order. Core's conversions to integers saturate
and give 0 for a NaN, where x86 returns the integer indefinite value.

**Operands.** The binary32 and binary64 entry points of both architectures
take the value types, whose field is a `UInt32` or `UInt64`, held unboxed in
compiled code. An entry point reads `a.bits`, casts it with `Float.ofBits`,
runs the host operation and returns `⟨r.toBits⟩`, so no `Nat` is built and
the sign of an operand or of a result costs nothing. A `BitVec 64` would be
a `Nat` at run time, and a pattern at or above `2 ^ 63`, which includes
every negative double, would be a big (GMP) `Nat` on the heap; no entry
point of the fixed-width API takes or returns one.

On x86, on the EPYC 9R14, `tests/.lake/build/bin/bench 400000 nativens`
pinned to one core (median of three runs) gives, in nanoseconds per call on positive
and on negative operands: `F64.add` 5.4 and 5.4, `F64.mul` 5.7 and 5.7,
`F64.fma` 9.8 and 9.5, `F64.ofInt64` 1.6 and 1.6, `F32.add` 5.4 and 5.4,
`F64.cvtt64` 49 and 49, against a loop floor of 1.2. The `…With` forms
return `F64 × Flags`, whose `F64` is boxed in the pair:
`F64.addWith .nearestEven` takes 88 and 83 ns.

On AArch64, the table gives nanoseconds per call on the Graviton4. Each figure is the
median of five runs of `tests/.lake/build/bin/bench 4096000 nativens` pinned to
one core. The first argument is the number of calls per line. The
`nativens` group times calls on operands built before timing:

| Call | positive operands | negative operands |
|---|---|---|
| A64 `F64.add` | 3.3 | 3.3 |
| A64 `F64.mul` | 3.3 | 3.3 |
| A64 `F64.madd` | 4.2 | 4.2 |
| A64 `F64.sqrt` | 2.9 | 24 |
| A64 `F64.cvtzu64` | 1.9 | 1.9 |
| A64 `F32.add` | 3.1 | 3.1 |

`sqrt` of a negative operand is invalid, and the host's NaN sends it to the
integer code.

**Host contract.** The native path assumes that the calling thread's FPU is
in its default state. On x86-64 that is MXCSR control bits as in `0x1F80`:
round to nearest even, FTZ and DAZ clear, all exceptions masked. Any sticky
status bits may be set. On AArch64 it is FPCR `0`, with any FPSR. Core's
`Float` model makes the same assumption, and the Lean runtime never changes
these registers. A program that changes them through FFI loses the
guarantee for core `Float` and for this path alike. Such a program can call
the `…With` or `…Env` operations instead: they never use the host FPU. The
native path may change the host's sticky flags (MXCSR bits 0 to 5, FPSR
cumulative bits), and this library never reads them.

The trust is that of every compiled Lean `Float` program: the C compiler,
the C library's `sqrt` and `fma`, and the host FPU. The tests compare the
entry points with the integer implementation (`lake -d tests test` block `native`)
and with the hardware (`hwdiff --model native`, `a64hwdiff --model native`,
and `seqdiff` for the x86 unsigned conversions on their whole domain).

**Audit.** `HardwareFloatTest/AuditCore.lean` lists the native entry points
(`nativeEntryPoints`) and the core operations they may run
(`nativePrimitives`: `ofBits`, `toBits`, `add`, `sub`, `mul`, `div`, `sqrt`
and `fma` of `Float` and `Float32`, and the conversions between them and
`UInt32`, `UInt64`, `Int32` and `Int64`). It also lists the approved native
`@[csimp]` substitutions, source and target (`nativeCsimpPairs`). Any other
`@[csimp]` is rejected if its replacement reaches a host float or a native
entry point, in its kernel term or in its compiled code, following the
replacement's own active `@[csimp]` chain. On kernel terms, an entry point reaches
host floating point only through these, and every other declaration reaches
it only through an entry point. On the compiled IR, which has every
`@[csimp]` substitution applied, the walk from every compiled declaration
of the three libraries, auxiliary ones included, reaches no host float
except through an entry point, and each entry point calls only the listed
operations, directly (`HardwareFloatTest/NativeCheck.lean`). Each function in the
table must be compiled as its entry point in the active `@[csimp]` map, and
a downstream `module` (`HardwareFloatTest/NativeUse.lean`) must call the entry
points. No excluded function may reach an entry point. The excluded
functions are those with a name component ending in `With` or `Env`, or
containing `F16`: the binary16 and bfloat16 namespaces and the conversions
to and from them, such as `F32.toBF16`. The check follows each one's
compiled code, its active `@[csimp]` chain, and, for a definition that
callers expand (`@[macro_inline]`, `@[inline]`, or with no compiled code of
its own), the constants of its body under their substitutions. The compiled
body of each entry point with a floating-point operand must branch on its
integer NaN test before its first host float value, so a NaN operand cannot
reach the host. A negative fixture (`HardwareFloatTest/NativeBoundaryFixture.lean`)
has a probe for each of these rules, and each must be caught. Calls in
a `module` that imports only `X86Float.C.Fast`, `AArch64Float.Fast.Csimp`, the
API façades `X86Float.API` with `X86Float.APIEnv`, `X86Float.APIHalf`, or
`AArch64Float.API` (`HardwareFloatTest/NativeNarrowX86.lean`,
`NativeNarrowA64.lean`, `NativeNarrowX86API.lean`, `NativeNarrowX86Half.lean`,
`NativeNarrowA64API.lean`) must call the fast implementation directly. A `scoped` or `local` `@[csimp]` stays
forbidden.

### Namespaces of the fast implementations

A fast implementation is in the namespace `P.Fast`, where `P` is the layer
it implements, read off the module path, subject first; a format or a C
type comes after `Fast`:

| Namespace | Modules |
|---|---|
| `IEEEFloat.Fast` (`N`, `U128`) | `IEEEFloat/Fast/` |
| `X86Float.Fast` (`F64`, `F32`, `F16`, `BF16`) | `X86Float/Fast/` |
| `X86Float.C.Fast` (`Double`, `Single`) | `X86Float/C/Fast.lean` |
| `X86Float.X87.Fast` (`Ext`) | `X86Float/X87/Fast/`, and the `…Env` hook targets in `X86Float/X87/APIEnv.lean` |
| `AArch64Float.Fast` (`F64`, `F32`, `F16`) | `AArch64Float/Fast/` |
| `AArch64Float.F128.Fast` | `AArch64Float/F128/Fast/` |
| `AArch64Float.C.LongDouble.Fast` | `AArch64Float/C/LongDouble/Fast.lean` |

The word-level functions defined beside a value type are in that type's
namespace instead: `IEEEFloat.F16.Fast` … `IEEEFloat.F128.Fast`
(`IEEEFloat/Types.lean`), and `IEEEFloat.C.Double.Fast` and
`IEEEFloat.C.Single.Fast` (`IEEEFloat/C/Types.lean`), the hook targets of
the target-independent C view.

## 23. x87 extended: encodings and conversions — `IEEEFloat/Explicit.lean`, `X86Float/X87/`

C's `long double` on x86-64 is the x87 80-bit double
extended-precision format. This section gives its encodings, its
classification and its conversions to and from binary32, binary64 and the
integers, with exceptions masked. The sources are the Intel SDM, Vol. 1
§4.2.2 and §8.2.2 (the data type and its unsupported encodings), §8.1 (the
control and status words), §4.8.3.5 (NaNs) and §4.9 (exceptions), and the
Vol. 2 pages of `FLD`, `FST`/`FSTP`, `FILD`, `FIST`/`FISTP`, `FISTTP`,
`FCHS`, `FABS` and `FXAM`. The APM agrees on each of these rules that it
states: Vol. 1 §6.3.3 and §6.3.4 (pp. 302–309: pseudo-denormals, NaNs,
Table 6-7, the unsupported encodings of Table 6-9, the indefinite values
of Table 6-10) and its Vol. 5 pages of the same instructions, with one
exception: the APM's `FST` page lists IE for a signalling NaN or
unsupported source without excepting `fstp m80fp`, which here copies
every encoding and raises nothing, as the SDM says (*Where the sources
disagree*). Every rule
was checked on an AMD EPYC 9R14 (Zen 4) with `tests/hw/x87`. Where the SDM is silent and the rule is observed,
the text says so, and *Sources* gives the machines and the evidence.

### The format and the encoding layer

| Lean | Rule |
|---|---|
| `Format.x87` | `⟨15, 64⟩`: the values of the format. Its canonical encodings are exactly those of this generic format with the integer bit made explicit: bias 16383, `emin = −16382`, `emax = 16383`, denormals at biased exponent 0 with value `±0.f · 2^−16382`, quiet bit 62. So the generic `round`, classification and theory apply unchanged. `Format.x87.width` is 79. |
| `XBits f` | An encoding with an explicit integer bit: `f.width + 1` bits, the sign on top, then `e` exponent bits, then the integer bit `J` (bit `p − 1`), then the `p − 1` fraction bits. `X86Float.X87.F80` is `XBits Format.x87`, which is `BitVec 80` by definition (`f80_eq`). The specification works on `F80`; the API works on the value type `X87.Ext` (below). |
| `XBits.jbit`, `dropJ`, `insertJ` | `J`; the encoding with `J` removed (a `Bits f`); `J` inserted. `insertJ x.jbit x.dropJ = x` and `(insertJ j b).dropJ = b`. |
| `XBits.impliedJ`, `ofCanon` | The integer bit a canonical encoding has: 1 unless the biased exponent is 0. `ofCanon b` inserts it. |
| `xdecode`, `xencode`, `XValue` | `xdecode x` is `canonical x.dropJ` when `J` is the implied bit and `noncanonical x.dropJ` otherwise. `xencode` inverts it. `xencode (xdecode x) = x` for all `2^(width+1)` patterns, and `xdecode (xencode v) = v` for every `v`, with no validity condition, since the tag fixes `J` (`xencode_xdecode`, `xdecode_xencode`). `xdecode x = canonical b` exactly when `x = ofCanon b` (`xdecode_canonical_iff`). |
| `XClass`, `XBits.cls` | A canonical encoding has the IEEE class of its `Bits f`. A non-canonical one is a *pseudo-denormal* (biased exponent 0, `J = 1`), a *pseudo-infinity* (all-ones exponent, `J = 0`, fraction 0), a *pseudo-NaN* (all-ones exponent, `J = 0`, fraction nonzero), or an *unnormal* (any other exponent, `J = 0`, including a zero fraction). The last three are *unsupported* (`XClass.isUnsupported`). |
| `XBits.operand` | What an arithmetic or conversion instruction reads. A canonical encoding is itself. A pseudo-denormal is the normal with biased exponent 1 and the same sign and fraction, which has its value `±1.f · 2^−16382` (SDM §8.2.2), flagged as a denormal operand. An unsupported encoding is `none`. |
| `XBits.toRat?` | The value of a canonical or pseudo-denormal encoding, `none` otherwise. A pseudo-denormal and its normal have the same value, so `toRat?` on raw encodings is injective (up to the sign of zero) only on canonical ones. |
| `XBits.neg`, `abs` | Change, or clear, the sign bit only. |

### The x87 policy — `X86Float/X87/Policy.lean`

`x87Policy` is the SSE policy `x86Policy` (§16) with x87 NaN selection
(`x87Policy_eqExceptNaN`). With more than one NaN operand, the result is
the winning NaN, quieted, and invalid is raised iff some operand is
signalling (`X87.propagate`, `X87.nanWins`):
- a quiet NaN beats a signalling one, wherever it is (SDM NaN table, x87
  column; APM Vol. 1 Table 6-7, p. 306);
- among NaNs of the same kind, the larger significand wins (the same
  tables);
- with equal significands and opposite signs, the positive NaN wins, in
  either operand order and for quiet and signalling pairs. The SDM does not
  say this, and the APM says the result is undefined (Table 6-7, note 4).
  It is observed on the AMD EPYC 9R14, and on the Intel Xeon 8488C for
  the cases *Sources*, row 1, lists.

The default NaN, the NaN rule of conversions, tininess after rounding, the
denormal-operand flag, no flushing, and the integer indefinite are those of
SSE. The arithmetic that uses the selection among several NaNs is in §25.
`x87StorePolicy` is `x87Policy` without the denormal-operand flag.
The narrowing stores use it, since the `FST`/`FSTP` page says a denormal
source raises no `#D` (the APM's Vol. 5 `FST` page lists no DE), and the
AMD EPYC 9R14 and the Intel Xeon 8488C agree (*Sources*).

### The operations — `X86Float/X87/Spec/Basic.lean`

Each operation returns its result with a `Status`: the six sticky flags and
`C1`. Exceptions are masked. Rounding modes come from the control word's
`RC` field (`rcMode`: `00` nearest, `01` down, `10` up, `11` toward zero).
`defaultCW` is `0x037F`, the `FNINIT` and Linux default.

| Lean | Instruction | Rule |
|---|---|---|
| (none) | `fld m80fp`, `fstp m80fp` | Copy the 80 bits unchanged, every encoding included, and raise nothing. |
| `fchs`, `fabs` | `fchs`, `fabs` | Change or clear the sign bit only, on every encoding. No flags, and `C1` is 0. A non-canonical operand gives a non-canonical result. |
| `fxam`, `fxamClass` | `fxam` | `C3 C2 C0`: `000` unsupported, `001` NaN, `010` normal, `011` infinity, `100` zero, `110` denormal or pseudo-denormal (`101`, empty, is outside the value-level API). `C1` is the sign. No flags. |
| `fld32`, `fld64` (`fldFrom`) | `fld m32fp`, `fld m64fp` | The exact widening, the generic conversion under `x87Policy`. A subnormal source raises the denormal-operand flag and becomes an x87 normal. A signalling NaN is quieted with invalid, its payload moved to the top of the 63-bit fraction. `C1` is 0. The result is canonical. |
| `fst32 rm`, `fst64 rm` (`fstTo`) | `fst`/`fstp m32fp`, `m64fp` | An unsupported operand gives the destination's default NaN (`0xFFC00000`, `0xFFF8000000000000`) with invalid. Otherwise the generic conversion under `x87StorePolicy` in mode `rm`, a pseudo-denormal by its value. No denormal-operand flag. Overflow, underflow (tininess after rounding) and precision as the rounding gives them. A NaN keeps its sign and the top bits of its payload, and a signalling NaN is quieted with invalid. |
| `ofInt rm`, `fild w` | `fild m16int`, `m32int`, `m64int` | The integer rounded to the x87 format, exact for every magnitude below `2^64`, so `fild` raises nothing and gives `C1 = 0`. |
| `fist rm w` | `fist`/`fistp m16int`, `m32int`, and `fistp m64int` | An unsupported operand, a NaN, an infinity, or a value whose rounded integer is out of range gives the integer indefinite `0x80…0` with invalid. Otherwise the integer rounded in `rm`, with precision if it differs from the value. No denormal-operand flag. |
| `fisttp w` | `fisttp m16int`, `m32int`, `m64int` | `fist .towardZero w`, with `C1` cleared. |
| `toInt?`, `toIntRound?`, `toInt16?` … `toUInt64?`, `toInt128?`, `toUInt128?` | (none) | The specification forms: truncate (or round in `rm`); `none` for an unsupported encoding, a NaN, an infinity or an out-of-range value. A pseudo-denormal is read by its value. |
| `ofInt64`, `ofUInt64`, `ofInt128 rm`, `ofUInt128 rm` | (none) | From 64-bit integers, exact. From 128-bit integers, rounded in `rm`. |
| `ofCLiteral?`, `toHexString`, `toShortestDecimal` | | `long double` literals and printing: §24. |
| `indefinite` | | The QNaN floating-point indefinite, `0xFFFF C000000000000000` (`indefinite_toNat`). |

**`C1`.** For the rounding instructions (`fst`, `fstp`, `fist`, `fistp`)
`C1` is 1 exactly when the result is inexact and larger in magnitude than
the exact value (`roundedUp`, `roundedUpInt`). An overflow to infinity
counts, and an overflow to the largest finite value does not. The SDM
and the APM say "rounded up". The AMD EPYC 9R14 and the Intel Xeon 8488C show that
this means up in magnitude (*Sources*, row 2),
in every rounding mode: under round-down, `−(1 + 2^−24)` stored to
`m32fp` gives `−(1 + 2^−23)` with `C1 = 1`. `fisttp`, `fld`, `fild`,
`fchs` and `fabs` clear `C1`. Any later `fstp m80fp` also clears it, so a harness must read
the status word straight after the instruction under test.

### Bit examples

Each is checked on hardware by `tests/hw/x87` (and in `lake -d tests test`).
Encodings are written sign-and-exponent, then the 64-bit significand.

| Operation | Operand | Result | Flags |
|---|---|---|---|
| `fst32 rn` | `0000 8000000000000001` (pseudo-denormal) | `0x00000000` | UE, PE (no DE) |
| `fst32 rn` | `3FFF 4000000000000000` (unnormal) | `0xFFC00000` | IE |
| `fst32 rn` | `7FFF 8000000000000005` (signalling NaN) | `0x7FC00000` | IE |
| `fld32` | `0x00000001` | `3F6A 8000000000000000` | DE |
| `fld32` | `0x7F800001` | `7FFF C000010000000000` | IE |
| `fld64` | `0x0000000000000001` | `3BCD 8000000000000000` | DE |
| `fld64` | `0xFFF0000000000001` | `FFFF C000000000000800` | IE |
| `fst64 rn` | `3C00 FFFFFFFFFFFFFFFF` (`2^−1022 (1 − 2^−64)`) | `0x0010000000000000` | PE, `C1` (no UE: tininess after rounding) |
| `fst32 down` | `BFFF 8000008000000000` (`−(1 + 2^−24)`) | `0xBF800001` | PE, `C1` |
| `fst32 up` | `3F37 8000000000000000` (`2^−200`) | `0x00000001` | UE, PE, `C1` |
| `fst32 tz` | `40C7 8000000000000000` (`2^200`) | `0x7F7FFFFF` | OE, PE (no `C1`) |
| `fst32 rn` | `40C7 8000000000000000` (`2^200`) | `0x7F800000` | OE, PE, `C1` |
| `fist rn 32` | `BFFF C000000000000000` (`−1.5`) | `−2` | PE, `C1` |
| `fist rn 16` | `400E 8000000000000000` (`32768`) | `0x8000` | IE |
| `fistp rn 16` | `7FFF C000000000000000` (quiet NaN) | `0x8000` | IE |
| `fisttp 16` | `7FFF C000000000000000` (quiet NaN) | `0x8000` | IE |
| `fisttp 16` | `C00E 8000100000000000` (just below `−32768`) | `0x8000` | PE |
| `fisttp 16` | `C00E 8000000000000000` (`−32768`) | `0x8000` | none: the same bits as the indefinite, without invalid |
| `fisttp 16` | `C00E 8001800000000000` (`−32769.5`, `−32769` after truncation) | `0x8000` | IE (no PE) |
| `fild 64` | `−2^63` | `C03E 8000000000000000` | none |
| `fchs` | `3FFF 4000000000000000` (unnormal) | `BFFF 4000000000000000` | none |
| `fxam` | `0000 8000000000000001` | `110` (denormal), `C1 = 0` | none |
| `fxam` | `3FFF 4000000000000000` | `000` (unsupported) | none |

### The value type and the API — `X86Float/X87/Ext.lean`, `API.lean`, `API/Basic.lean`, `APIEnv.lean`

`X86Float.X87.Ext` is a structure around the two machine words of an
80-bit value, as `fstp m80fp` stores them: `sig : UInt64`, the significand
with `J` in bit 63, and `se : UInt16`, the sign in bit 15 and the biased
exponent in bits 0–14. Every one of the `2^80` patterns is a value. The
boundary with the specification is `x.toBits : F80` (`x.se ++ x.sig`) and
`Ext.ofBits : F80 → Ext`, inverse to each other (`toBits_ofBits`,
`ofBits_toBits`); `@[ext]` goes through `toBits`.

| Lean | Rule |
|---|---|
| `DecidableEq`, `Hashable` | Equality and hash of the 80 bits, not IEEE 754 equality: `+0 ≠ −0`, and a NaN equals itself. |
| `Inhabited`, `Repr`, `ToString` | `+0`; `Repr` prints `X86Float.X87.Ext.ofBits 0x…#80`, which reads back; `ToString` is `toShortestDecimal` for a finite value and `toHexString` otherwise (§24). |

There are no arithmetic or order instances. The operations are in
`X86Float.X87.Ext`, so that they read as methods (`x.cls`, `x.neg`). Each
has up to three forms, named by suffix as in the binary64 API (§1):

| Form | Example | Meaning |
|---|---|---|
| `op` | `Ext.add x y : Ext` | Control word `0x037F` (round to nearest, extended precision, every exception masked), value only. |
| `opWith` | `Ext.addWith rm x y : Ext × Status` | Rounding control `rm`, extended precision, masked, with the flags and `C1` (`Status`). An operation that does not round takes no mode: `ofF32With`, `cvtt32With`. |
| `opEnv` | `Ext.addEnv env x y : Option (Step Ext)` | The control and status words `env`, every control word (§27): precision control and unmasked exceptions. `none` exactly when the instruction is not specified there: an exception is already pending (`ES` set, or a sticky flag set whose exception is unmasked), or the precision control is the reserved `PC = 01` (`Env.ready?`). |

`fma` is not an x87 instruction and has no `…Env` form.

Integers are core's `Int16`, `Int32`, `Int64` and `UInt64`; 128-bit integers
are `BitVec 128`. The binary32 and binary64 operands are `IEEEFloat.F32` and
`IEEEFloat.F64`. Every function is by definition the specification on
`toBits`, mapped back with `Ext.ofBits` (`Ext.lift (r, st) = (Ext.ofBits r, st)`),
so a proof unfolds it to the specification.

| Specification (`X87.…`, on `F80`) | API (`X87.Ext.…`) |
|---|---|
| `cls`, `fxamClass`, `fxam`, `XBits.isCanonical`, `XBits.sign`, `XBits.toRat?`, `indefinite` | `cls`, `fxamClass`, `fxam`, `isCanonical`, `isUnsupported`, `sign`, `toRat?`, `indefinite` |
| `fchs`, `fabs` | `neg`, `abs` (value only: they raise nothing and clear `C1`) |
| `fld32`, `fld64`; `fst32 rm`, `fst64 rm` | `ofF32With`, `ofF64With`; `toF32With rm`, `toF64With rm` |
| `ofInt rm`; `fild 16`, `fild 32`, `fild 64`; `ofUInt64`; `ofInt128With rm`, `ofUInt128With rm` | `ofIntWith rm`; `ofInt16`, `ofInt32`, `ofInt64` (exact); `ofUInt64`; `ofInt128With rm`, `ofUInt128With rm` |
| `fist rm w`, `fisttp w` (`w` = 16, 32, 64) | `cvt16With rm` … `cvt64With rm`, `cvtt16With` … `cvtt64With` |
| `toInt16?` … `toUInt64?`, `toInt128?`, `toUInt128?` | the same names |
| `arithReg op rm`, `arithM32`, `arithM64`, `arithInt 16`, `arithInt 32` | `arithWith op rm`, `arithF32With`, `arithF64With`, `arithInt16With`, `arithInt32With` |
| `add rm` … `div rm`, `fsqrt rm`, `fma rm` | `addWith rm` … `divWith rm`, `sqrtWith rm`, `fmaWith rm` |
| `fcom`, `fucom`, `fcomi`, `fucomi`, `ftst`, `fcomM32`, `fcomM64`, `cmpPredWith`, `cmpPred` | `fcom`, `fucom`, `fcomi`, `fucomi`, `ftst`, `fcomF32`, `fcomF64`, `cmpPredWith`, `cmpPred` |
| `execFld32`, `execFist`, `execFisttp`, `execArithReg`, `execArithM32`, `execFsqrt`, `execFst32`, `execFld80`/`execFstp80`, `execFchs`, … | `ofF32Env`, `cvt32Env`, `cvtt32Env`, `arithEnv`, `arithF32Env`, `sqrtEnv`, `toF32Env`, `moveEnv`, `negEnv`, … |
| `ofCLiteralWith?`, `ofCLiteral?`, `ofSignedLiteral?`, `toHexString`, `toShortestDecimal` | the same names (§24) |

### Reference, fast path and theory — `X86Float/X87/Ref/Basic.lean`, `Fast/`, `Theory/Basic.lean`, `IEEEFloat/Theory/Explicit.lean`

`X87.Ref.*` builds each operation on the generic reference implementation
(`IEEEFloat.Ref`), proved equal to the specification on every input. The
fast implementation (`X87.Fast.*`) reads an 80-bit pattern as a 16-bit
sign-and-exponent word and a 64-bit significand word. It covers `fld32`,
`fld64`, `fst32`, `fst64`, `ofInt` (below magnitude `2^128`, through the
rounding kernel `rndX` from `2^64`; `X86Float/X87/Fast/OfInt.lean`), `fild`, `ofInt64`,
`ofUInt64`, `fist`, `fisttp`, `toInt16?` … `toUInt64?`, `toInt128?`,
`toUInt128?`, `cls`, `fxamClass`, `fxam`, `fchs` and `fabs`. The 128-bit
forms truncate by one shift of a natural number of at most 192 bits and
build the 128-bit pattern from the magnitude (`Fast.toI128`; at an
exponent of `2^128` or more every nonzero value is out of range). The
infinite and NaN cases are integer code too: `fstMax` for the stores,
`fldMax` for the loads, the indefinite for `fist`. It takes the reference
only for `fist` and `fisttp` at a width outside `[1, 64]` and for `ofInt`
from magnitude `2^128`, and it is proved equal to the reference on every
input (`Fast.fst64_eq_ref` and the others, and `Ref.fst64_eq_spec`). The
`@[csimp]` lemmas in `X86Float/X87/Fast/Csimp.lean` (`toF64With_eq_fast` and
the others) make the `Ext` functions compile to it, on the two words
(the integer stores `cvt16` … `cvtt64` compute the result word directly,
`Fast.fistW` and `Fast.fisttpW`);
`Ext.ofInt128With` and `Ext.ofUInt128With` run the fast `ofInt` and never
the reference. The specification functions on `F80` have no hooks and run
their definitions. `X86Float/X87/API/Basic.lean` defines the API and
`Fast/Csimp.lean` adds the hooks of the value-level forms; `X86Float/X87/API.lean`
imports both, so code that imports only `X86Float.X87.API` compiles to the
fast path. `APIEnv.lean` defines the `…Env` forms with their hooks. The
`X86Float` umbrella imports all of them.

The theorems about these operations are in
`IEEEFloat/Theory/Explicit.lean` (generic in the format) and
`X86Float/X87/Theory/Basic.lean`:
- classification, complete and exclusive (`cls_canonical_iff`,
  `cls_pseudoDenormal_iff` and the others);
- the operand reading (`operand_eq_none_iff`, `operand_eq_some_true_iff`);
- the bijection between canonical encodings and `Bits f` (`canonEquiv`);
- values (`toRat?_pseudoDenormal`, `toRat?_canonical_eq_iff`,
  `toRat?_eq_iff`);
- canonical results (`fld32_isCanonical` and the others);
- the sign-bit operations (`fchs_fields`, `cls_fchs`);
- exact widening and the round trips, with signalling NaNs apart
  (`fld32_exact`, `fst32_fld32`, `fst32_fld32_snan`);
- exact 64-bit integers (`fild_exact`, `ofUInt64_exact`);
- double rounding through round-to-odd at the x87 format
  (`round_round_odd_binary64`), and the counterexample for rounding to
  nearest twice (`double_rounding_nearest_counterexample`). For
  `q = 2^80 + 2^27 + 1`, rounding to nearest at the x87 format and then to
  binary64 gives `2^80`, and rounding directly gives `2^80 + 2^28`;
- the integer stores against the specification forms
  (`fist_of_toIntRound?`, `fisttp_of_toInt?`, `fist_intMin_64`);
- `C1` (`fstTo_c1`, `fist_c1`, `fisttp_c1`, `fxam_c1`);
- the class tables (`fstTo_unsupported`, `fist_pseudoDenormal`,
  `cls_fld64_normal` and the others).

**Unfolding at the concrete format.** The kernel cannot check a
definitional unfolding of a `match` on `x.operand` at `Format.x87` for a
variable `x`. It starts to evaluate the field arithmetic and runs out of
time or recursion depth, and this affects even the generated `fstTo.eq_def`.
Proofs about `fstTo`, `fist`, `toInt?` and `toIntRound?` should therefore
rewrite with `fstTo_eq_fstOp`, `fist_eq_fistOp`, `toInt?_eq_toIntOp` or
`toIntRound?_eq_toIntRoundOp`. These state each operation over the operand
value, and each holds by `rfl`. Then generalise `x.operand`.

## 24. x87 extended: literals and printing — `X86Float/X87/Literal/API.lean`, `X86Float/X87/Literal/Print.lean`

### Literals

C's `long double` constants on x86-64 are the constants with an `l`/`L`
suffix, at the x87 format: `parseCFloat` and `parseSigned` return
`CType.longDouble` for them (§9). The `double` and `float` entry points
reject them with `ParseError.wrongType`, and `ofCLiteral` with
`ParseError.longDouble`.

| Lean | Rule |
|---|---|
| `X87.ofCLiteralWith? rm s` | `parseCFloat`, then, for an `l`/`L` constant, `CLiteral.toBits Format.x87 rm`: one correct rounding of the exact value to the x87 format, never through binary64, with the five IEEE flags of §2–3 (tininess after rounding). The result is the canonical 80-bit encoding (`ofCanon`), which sets `J` whenever the biased exponent is nonzero: for a normal result and also for infinity on overflow (`0x1p16384L` gives `7FFF 8000000000000000`). `J` is 0 for zeros and subnormals. A constant with another suffix gives `ParseError.wrongType .longDouble ty`. |
| `X87.Ext.ofCLiteral? s` | `X87.Ext.ofCLiteralWith? .nearestEven s`, on the value type `Ext`. |
| `X87.ofSignedLiteral? s` | `parseSigned`, then nearest-even rounding of the magnitude, then a leading `-` flips the sign bit (C's unary minus). |

This is `strtold`'s rounding of the constant without its suffix, in every
rounding mode.

At the x87 format the overflow threshold depends on the mode. In
nearest-even it is the midpoint `(2 − 2^−64)·2^16383 ≈
1.18973149535723176505e4932`, so `1.18973149535723176506e4932L` gives `+∞`
with OE and PE. Toward zero (and downward for positive values) the same
constant gives the largest finite value, `7FFE FFFFFFFFFFFFFFFF`, with PE
only: rounded with an unbounded exponent it is still the largest finite
value, so there is no overflow. Only values of at least `2^16384`
(`0x1p16384L`) overflow there, giving the largest finite value with OE
and PE. Tininess is detected after rounding: `0x1.fffffffffffffffep-16383L`
(`2^−16382 − 2^−16446`) rounds to `2^−16382` with UE and PE, and
`0x1.ffffffffffffffffp-16383L` rounds to `2^−16382` with PE only.

**Performance** (`lake -d tests exe litbench`, AMD EPYC 9R14, through
`X87.Ext.ofCLiteral?`): at most about 170 µs for a 1000-character decimal
constant (at and beside midpoints, the first 990 digits of the boundary
expansions, long significands near `1e4932` and `1e-4951`), about 60 µs for
1000-character hex, and up to about 70 µs for random constants, below the
1 ms bound. The worst cases are in `tests/lit-bench-baseline.txt`. The result type is `Ext × Flags`: `C1` has no meaning for a
translation-time constant.

**Implementation.** Compiled code runs `ofCLiteralWithImpl?` and
`ofSignedLiteralImpl?` (`ofCLiteralWith?_eq_impl`,
`ofSignedLiteral?_eq_impl`): the digit-list parsers `parseCFloatDs` and
`parseSignedDs` (`parseCFloat_eq_ds`, `parseSigned_eq_ds`) and the
bounded conversion `LitConv.DLit.toBits` of §9, at `Format.x87`. Only the
digits that can affect the rounding are read into an integer, and a
written exponent far outside the range gives the overflow or tiny result
without building `10^e`. There is no Clinger fast path at this format.

### Printing — `X86Float/X87/Literal/Print.lean`

`X87.toHexString x (suffix := false)` and `X87.toShortestDecimal x
(suffix := false)` are the generic printers of §10 at `Format.x87`,
applied to the value `x` reads as (its operand, `XBits.operand`):

| Encoding | Printed as |
|---|---|
| canonical | its `J`-dropped bits, by the generic printer: finite values, `inf`, `qnan:0xP`, `snan:0xP` |
| pseudo-denormal | its value, the value of the canonical normal with biased exponent 1 (`toHexString_pseudoDenormal`, `toShortestDecimal_pseudoDenormal`) |
| unnormal, pseudo-infinity, pseudo-NaN | `[-]x87:0xHHHHHHHHHHHHHHHHHHHH`: `-` iff the sign bit is set, then the 20 lower-case hex digits of all 80 bits (so the sign appears twice), by both printers (`toShortestDecimal_unsupported`) |

`suffix := true` appends `L` to a finite output, so that it is a
`long double` constant; infinities, NaNs and the raw form never get it.
`toShortestDecimal` is meant for finite values (use `toHexString` for
infinities and NaNs); it prints an unsupported encoding in the raw form, as
`toHexString` does, never as a number. `X87.parseHexOutput` reads the
generic hex forms as canonical encodings (`ofCanon`) and the raw form back
to its bits. It accepts a raw
form only with exactly 20 digits, a `-` that matches the sign bit, and an
unsupported encoding.

| Theorem | Statement |
|---|---|
| `parseHexOutput_toHexString_eq` | For every encoding, `parseHexOutput (toHexString x) = some x`, or `some x.pseudoNormal` for a pseudo-denormal; `parseHexOutput_toHexString` (canonical), `…_unsupported` and `…_pseudoDenormal` are the cases. |
| `parseHexOutput_toShortestDecimal_unsupported` | For an unsupported encoding, `parseHexOutput (toShortestDecimal x s) = some x`, for either `s`. |
| `ofSignedLiteral?_toShortestDecimal`, `ofSignedLiteral?_toHexString` | For canonical finite `x`, `∃ fl, X87.ofSignedLiteral? (toShortestDecimal x true) = .ok (x, fl)`, and the same for `toHexString x true`, both zeros included. |
| `…_pseudoDenormal` versions | The same strings read back as `x.pseudoNormal`, whose value equals `x`'s: numerical equality, not bit equality. |
| `sigDigits_toShortestDecimal_le[_canonical]`, `toShortestDecimal_closest[_canonical]` | Minimality and closeness as for `F64` (§10), with the same `sigDigits` and `decimalMagnitude`. |

The round trips are instances of the generic ones through `signedLiteral`
(`signedLiteral_ok_iff`).
Proofs avoid unfolding a `match` on `x.operand` at `Format.x87` (§23):
the character functions `toHexChars` and `toDecChars` are irreducible and
not exposed, and are stated through private functions of the operand.

**Implementation and performance.** Compiled code runs `toShortestDecimal`
as `toShortestDecimalImpl` (`toShortestDecimal_eq_impl`), whose search is
`shortestCoreFast` (`IEEEFloat/Literal/ShortestFast.lean`,
`shortestCoreFast_eq`: equal to `shortestCore`). It works on natural
numbers, estimates the digit count from `Nat.log2` instead of dividing by
10 once per digit, and uses one division and a few products per search
step. The generic search takes about 8 ms for a value near `2^±16445`.
With this one, the worst cases (`lake -d tests exe litbench`, AMD EPYC 9R14) are
about 185 µs for shortest printing and 9 µs for hex printing.

## 25. x87 extended: arithmetic and comparisons — `X86Float/X87/Spec/Arith.lean`, `Ref/Arith.lean`, `Theory/Arith.lean`

The x87 arithmetic instructions `fadd`, `fsub`, `fsubr`,
`fmul`, `fdiv`, `fdivr` and `fsqrt`, the library's correctly rounded `fma`,
and the comparisons `fcom`/`fcomp`/`fcompp`, `fucom`/`fucomp`/`fucompp`,
`fcomi`/`fcomip`, `fucomi`/`fucomip` and `ftst`. Precision control is
extended and every exception is masked. The sources are the Intel SDM,
Vol. 1 §4.8.3.5 and its NaN table (x87 column), §4.9.2 (exception
priority), §8.1 (the status word) and §8.2.2 (unsupported encodings), and
the Vol. 2 page of each instruction. The APM agrees on each rule below
that it states, except where this section says otherwise: Vol. 1 Table 6-7 (NaNs), §6.4.6 and Table 6-14 (the
comparisons, pp. 320–321), Table 6-18 (invalid, p. 330), Table 6-19 (the
priority, p. 332, with an unsupported operand above a signalling NaN) and
Table 6-21 (masked results), and the Vol. 5 pages of each instruction.
The popping forms differ from the
plain ones only in the register stack, so they share a specification.
Which register is written, and the pops, are the instruction semantics'
responsibility.

### Operands — `X87.Operand`

An instruction reads each operand as an `Operand`: `some (b, d)` with `b`
the encoding of `Format.x87` it computes with and `d` the *mark*, which
says that reading it raises the denormal-operand flag beyond what the
generic operation raises; or `none` for an unsupported register.

| Lean | Operand | Reading |
|---|---|---|
| `reg x` | a register | `x.operand` (§23): a canonical encoding is itself, unmarked; a pseudo-denormal is the normal of biased exponent 1 with the same sign and fraction, marked; an unnormal, pseudo-infinity or pseudo-NaN is `none`. |
| `mem32 m`, `mem64 m` (`widenMem`) | `m32fp`, `m64fp` | Widened exactly. A NaN keeps its sign and its fraction moves to the top of the 63-bit fraction, so a signalling NaN stays signalling and the operation's NaN rule sees it as signalling. This is not `fld` followed by the operation, which would quiet it first. A subnormal is widened to an x87 normal and marked. |
| `memInt w n` | `m16int`, `m32int` | Converted exactly, unmarked. |

### The operations

| Lean | Instruction | Rule |
|---|---|---|
| `add rm`, `sub rm`, `mul rm`, `div rm` | | The generic operation at `x87Policy` in mode `rm` on two operands, `sub rm x y` being `x − y`. The result is the canonical encoding. An unsupported operand gives the indefinite `FFFF C000000000000000` with invalid alone, whatever the other operand is. |
| `arith op rm dst src` | | `op` = `add sub subr mul div divr`. `sub` is `dst − src`, `subr` is `src − dst`, and the same for `div` and `divr`. |
| `arithReg op rm dst src` | `fop ST(0), ST(i)`, `fop ST(i), ST(0)`, `fopp ST(i), ST(0)` | `dst` is `ST(0)` in the first form and `ST(i)` in the other two. |
| `arithM32`, `arithM64`, `arithInt` | `fop m32fp`, `m64fp`, `fiop m16int`, `m32int` | `dst` is `ST(0)` and the memory operand is the source. |
| `fsqrt rm` (`sqrt`) | `fsqrt` | The generic square root at `x87Policy`. |
| `fma rm x y z` | (none) | `x · y + z` rounded once, at `x87Policy`. x87 has no fused multiply-add, so this is a library definition: NaN selection is the x87 rule over the three operands, and `0 · ∞ + qNaN` returns the quiet NaN and raises nothing. The C view's `fmal` is this `fma`. |
| `compare signaling x y` | | The generic comparison at `x87Policy`, which uses no NaN rule and so is the SSE comparison (`compare_x87_ucomi`, `compare_x87_comi`). An unsupported operand compares unordered with invalid. |
| `fcom`, `fcomM32`, `fcomM64` | `fcom`/`fcomp`/`fcompp`, memory forms | `C3 C2 C0`; invalid for any NaN. |
| `fucom` | `fucom`/`fucomp`/`fucompp` | `C3 C2 C0`; invalid only for a signalling NaN. |
| `ftst` | `ftst` | `ST(0)` against `+0`, invalid for any NaN. |
| `fcomi`, `fucomi` | `fcomi`/`fcomip`, `fucomi`/`fucomip` | `ZF PF CF` (`cmpCodes`), with the invalid rule of `fcom` and `fucom`. `C3 C2 C0` are unchanged. |
| `cmpPredWith`, `cmpPred` | (none) | The IEEE 754-2019 §5.11 predicates on two registers. |

**Condition codes.** `cmpCodes` gives `C3 C2 C0` = `000` for greater,
`001` for less, `100` for equal and `111` for unordered; `fcomi` and
`fucomi` set `ZF PF CF` to the same pattern, as `ucomis*` sets them. A comparison
returns its codes as an update (`CmpOutcome.codes = some …`). An invalid
comparison writes the unordered codes whether IE is masked or not; with IE
unmasked (§27) it also sets `ES` and `B` and the popping forms do not pop
(`Exec.resolveCmp`). The `fcom` family and `ftst` clear `C1`;
`fcomi`, `fcomip`, `fucomi` and `fucomip` leave it unchanged
(`CmpOutcome.writesC1 = false`, and `Env.recordCmp` then keeps the
status word's `C1`).

**`C1` after `fcomi`.** `C1` is left unchanged on all observed hardware
(AMD EPYC 9R14, Intel Xeon 8488C). The SDM Vol. 2 `FCOMI` page says it is
cleared, and so does the APM's `FUCOMI` page, while the APM's `FCOMI`
page gives a value only for a stack underflow; the specification follows
the hardware. A run that starts from
`fninit` cannot tell the two apart, since `C1` is then already 0, so the
hardware harness checks it separately with `C1` preset to 1
(`x87arithdiff --family vendor`, `scripts/x87-arith-tests.sh vendor`), and
that check fails if the processor clears it.

**The denormal-operand flag and the priority.** The generic operation
raises the denormal flag for a canonical subnormal operand unless the
result is a NaN, an invalid operation or a division by zero. A marked
operand raises it under the same condition (`markDE`): no operand is a
NaN, and the operation raised neither invalid nor divide-by-zero. This
gives the masked cases of the SDM's priority (Vol. 1 §4.9.2):
- an unsupported operand beats a signalling NaN: the indefinite with
  invalid alone;
- a NaN operand suppresses the denormal flag of the other operand;
- divide-by-zero suppresses the denormal flag of a denormal dividend;
- otherwise the denormal flag comes before overflow, underflow and
  precision, which are added to it as the rounding gives them.

**The denormal flag of `fcomi` and `fucomi`.** The SDM's two sources
disagree here. Vol. 1 Table C-2 lists the denormal-operand exception for
`FCOMI`, `FCOMIP`, `FUCOMI` and `FUCOMIP`, while their Vol. 2 instruction
page omits `#D` from the floating-point exceptions. The APM's Vol. 5
`FCOMI` and `FUCOMI` pages list DE, and its Vol. 1 §6.3.3.3 says a
pseudo-denormal source raises it. On the AMD EPYC 9R14
and the Intel Xeon 8488C they raise `DE` for a denormal or pseudo-denormal
operand compared with a number, as `fcom` does (*Sources*, after the
table of observed rules; for a pseudo-denormal, the AMD alone). The
specification follows Table C-2, the APM and the
hardware: `fcomi` and `fucomi` use `compare`, with the same denormal rule as
`fcom` and `fucom`.

**NaN results.** One NaN operand: that NaN, quieted. Two NaNs: a quiet NaN
beats a signalling one, then the larger fraction wins, then the positive
sign. The rule is symmetric, so the result does not depend on the operand
positions, `fsubr` and `fdivr` included (`nanResult_comm`). Invalid is
raised exactly when some operand is a signalling NaN.

**`C1`.** For the arithmetic and `fma`, `C1` is 1 exactly when the result
is inexact and larger in magnitude than the exact result. An overflow to
infinity counts, an overflow to the largest finite value does not. For
`fsqrt` it is 1 when the result is inexact and its square exceeds the
operand. A result that raises no precision has `C1 = 0`.

### Bit examples

Each is a `lake -d tests test` case (block `x87-arith-examples`,
`tests/HardwareFloatTest/X87ArithExamples.lean`). Encodings are written
sign-and-exponent, then the 64-bit significand; `rn` is round to nearest.

| Operation | Operands | Result | Flags |
|---|---|---|---|
| `fadd rn` | `3FFF 4000000000000000` (unnormal), `3FFF 8000000000000000` (1) | `FFFF C000000000000000` | IE |
| `fadd rn` | 1, unnormal | `FFFF C000000000000000` | IE |
| `fadd rn` | `7FFF 0000000000000000` (pseudo-infinity), 1 | `FFFF C000000000000000` | IE |
| `fadd rn` | `7FFF 4000000000000001` (pseudo-NaN), 1 | `FFFF C000000000000000` | IE |
| `fadd rn` | `0000 8000000000000001` (pseudo-denormal), 1 | `3FFF 8000000000000000` | DE, PE |
| `fadd rn` | pseudo-denormal, `0000 0000000000000000` | `0001 8000000000000001` (the canonical normal) | DE |
| `fadd rn` | unnormal, `7FFF 8000000000000005` (signalling NaN) | `FFFF C000000000000000` | IE |
| `fadd rn` | `7FFF C000000000000001` (quiet NaN), pseudo-denormal | `7FFF C000000000000001` | none (no DE) |
| `fdiv rn` | pseudo-denormal, +0 | `7FFF 8000000000000000` | ZE (no DE) |
| `fadd rn` | `7FFF C000000000000002`, `7FFF C000000000000001`, in both orders | `7FFF C000000000000002` | none |
| `fadd rn` | `FFFF C000000000000001`, `7FFF C000000000000001`, in both orders | `7FFF C000000000000001` | none |
| `fadd rn` | `7FFF C000000000000001`, `7FFF 8000000000000005`, in both orders | `7FFF C000000000000001` | IE |
| `fsubr rn` | `7FFF 8000000000000005`, `7FFF C000000000000001` | `7FFF C000000000000001` | IE |
| `fadd rn` | `7FFF 8000000000000005`, 1 | `7FFF C000000000000005` | IE |
| `fadd down` | `BFFF 8000000000000000` (−1), `BFBF 8000000000000000` (−2^−64) | `BFFF 8000000000000001` | PE, `C1` |
| `fadd up` | −1, −2^−64 | `BFFF 8000000000000000` | PE (no `C1`) |
| `fadd m32fp rn` | 1, `0x7F800001` (signalling NaN) | `7FFF C000010000000000` | IE |
| `fadd m32fp rn` | 1, `0x00000001` (subnormal) | `3FFF 8000000000000000` | DE, PE |
| `fiadd m16int rn` | 1, −32768 | `C00D FFFE000000000000` (−32767) | none |
| `fisub m32int rn` | pseudo-denormal, 1 | `BFFF 8000000000000000` | DE, PE, `C1` |
| `fisubr m32int rn` | pseudo-denormal, 1 | `3FFF 8000000000000000` | DE, PE, `C1` |
| `fidiv m32int rn` | 1, 0 | `7FFF 8000000000000000` | ZE |
| `fidiv m32int rn` | +0, 0 | `FFFF C000000000000000` | IE |
| `fimul m16int rn` | `7FFF 8000000000000005`, 3 | `7FFF C000000000000005` | IE |
| `fsqrt rn` | `4000 8000000000000000` (2) | `3FFF B504F333F9DE6484` | PE (no `C1`) |
| `fcom` | quiet NaN, 1 | `111` | IE |
| `fucom` | quiet NaN, 1 | `111` | none |
| `fucom` | signalling NaN, 1 | `111` | IE |
| `fcom`, `fucom` | unnormal, 1 | `111` | IE |
| `fcom` | 1, 2 | `001` | none |
| `fcom` | −0, +0 | `100` | none |
| `fcom` | pseudo-denormal, +0 | `000` | DE |
| `ftst` | pseudo-denormal | `000` | DE |
| `fcomi` | quiet NaN, 1 | `ZF PF CF = 111` | IE |
| `fucomi` | quiet NaN, 1 | `ZF PF CF = 111` | none |

### Reference and theory — `X86Float/X87/Ref/Arith.lean`, `X86Float/X87/Theory/Arith.lean`

`X87.Ref` defines each operation for the explicit integer-bit encoding of
every format (`addX`, `arithRegX`, `fsqrtX`, `fmaX`, `arithMemX`, `fcomX`
and the rest), with the rounding done by the generic reference
implementation (`IEEEFloat.Ref.add` and the others) in integer arithmetic.
The comparisons use `Spec.compare`, which computes on the classification
only. The instances at `Format.x87` are proved equal to the specification
on every input (`add_eq_spec`, `arithReg_eq_spec`, `arithM32_eq_spec`,
`fsqrt_eq_spec`, `fma_eq_spec`, `fcom_eq_spec`, `fucomi_eq_spec`,
`cmpPred_eq_spec` and the others). The
generic forms are what block `x87-tiny-arith` of `lake -d tests test` runs on tiny
formats (below).

The theorems about these operations are in
`X86Float/X87/Theory/Arith.lean`:

| Theorem | Statement |
|---|---|
| `arith_some`, `arithReg_of_operand` | On two operands with values, every two-operand form is `arithOut` of the generic operation (`ArithOp.spec`): the canonical encoding, the flags with `markDE` of the marks, and `C1` for the exact result `ArithOp.exact`. |
| `arith_isCanonical`, `arithReg_isCanonical`, `arithM32_isCanonical`, `arithM64_isCanonical`, `arithInt_isCanonical`, `fsqrt_isCanonical`, `fma_isCanonical` | Every computing operation returns a canonical encoding. |
| `arith_c1`, `arithReg_c1`, `fma_c1` | `C1 = 1` iff precision is raised and the result is an infinity or larger in magnitude than the exact result. |
| `fsqrt_c1` | `C1 = 1` iff precision is raised and the square of the result exceeds the operand. |
| `arithReg_unsupported_left`, `…_right`, `arithM32_unsupported`, `fsqrt_unsupported`, `fma_unsupported` | An unsupported operand gives `unsupportedResult`, the indefinite with invalid alone. |
| `arithReg_unsupported_snan` | The same with a signalling NaN as the other operand. |
| `arithReg_pseudoDenormal_left`, `…_right`, `fsqrt_pseudoDenormal` | A pseudo-denormal operand gives the result and `C1` of its normal (`pseudoNormal`), with `markDE true` applied to the flags. |
| `arithReg_ofCanon` | On canonical operands, the generic operation with its own flags. |
| `arith_nan`, `nanResult_comm` | With a NaN operand the result is `nanResult` (the same in either position), the flags are invalid iff some operand is signalling, and nothing else, so no denormal flag from the other operand. |
| `arith_qnan_snan`, `arith_nan_larger`, `arith_nan_positive` | Quiet beats signalling, the larger fraction wins, and on equal fractions the positive NaN wins, each in both positions. |
| `div_by_zero`, `arith_div_by_zero` | A finite nonzero dividend, marked or not, over a zero gives the infinity of the xor sign with divide-by-zero alone. |
| `x87Policy_nan_lawful`, `add_x87_x86` … `fma_x87_x86`, `add_x87_default` | `x87Policy` is lawful and differs from `x86Policy` only in its NaN rules (`x86Policy_eqExceptNaN_x87`). By `IEEEFloat.Spec.add_indep` and the others, on non-NaN operands with a non-NaN SSE result the x87 operation is the SSE one, bits and flags, so the x86 class tables (`X86Float/Theory/ClassTables.lean`) apply. An invalid operation without NaN operands gives the default NaN. |
| `compare_some`, `fcom_of_operand`, `fucom_of_operand`, `fcomi_of_operand`, `fucomi_of_operand`, `ftst_of_operand` | The codes are `cmpCodes (Spec.cmp a b)`; invalid is `a.isNaN ∨ b.isNaN` for `fcom`, `fcomi` and `ftst` and `a.isSNaN ∨ b.isSNaN` for `fucom` and `fucomi`; the denormal flag is raised when no operand is a NaN and one is subnormal or marked. |
| `cmpCodes_eq`, `cmpCodes_injective` | `C3` is equal-or-unordered, `C2` unordered, `C0` less-or-unordered. |
| `fcomi_ofCanon`, `fucomi_ofCanon` | On canonical operands `fcomi` and `fucomi` are SSE's `comis*` and `ucomis*`. |
| `fcom_unsupported_left` … `ftst_unsupported` | An unsupported operand compares unordered (`111`) with invalid alone. |
| `fcom_c1` … `fcomM64_c1`, `fcom_codes_isSome` … | The comparisons clear `C1` and, masked, always write their codes. |
| `cmpPredWith_of_operand`, `cmpPred_of_operand` | A predicate holds of the comparison classification. |
| `widenMem_isSNaN`, `mem32_isSNaN`, `arithM32_snan`, `arithM64_snan` | A signalling NaN memory operand stays signalling, so with a non-NaN register the result is the widened NaN quieted, with invalid. |
| `widenMem_subnormal`, `arith_denormal_of_marked`, `fcomM32_subnormal` | A subnormal memory operand becomes a canonical normal of the same value and is marked; a marked operand raises the denormal flag when no operand is a NaN and the operation raises neither invalid nor divide-by-zero. |
| `arithM32_add_subnormal` | `fadd m32fp` with a subnormal memory operand and a finite register (a pseudo-denormal included) raises the denormal flag. The step is `add_finite_invalid_divByZero`: adding two finite values raises neither invalid nor divide-by-zero. |
| `memInt_exact`, `arithInt_eq_arith` | For `w ≤ 64` an integer operand is `intBits n.toInt`, unmarked, finite and of value `n.toInt`, so `fiop` is the register operation on that encoding. |
| `fma_zero_inf_qnan` | `0 · ∞ + qNaN` gives the quiet NaN with no flags. |

**Unfolding at the concrete format.** As in §23, a proof must not ask the
kernel to unfold the match of `X87.fma` on `reg x` for a variable `x`.
`Ref.fmaOp` states `fma` over its operands with the same matcher, and
`Ref.fma_eq_fmaOp` holds by `rfl`; the other operations match on
`Operand` values or on the `ArithOp`, so they reduce once the operands are
rewritten (`arithReg_eq_arith`, `fsqrt_eq_sqrt`, `fcom_eq_compare`).

**Tiny exhaustive tests** (block `x87-tiny-arith`,
`tests/HardwareFloatTest/X87TinyArith.lean`). The generic reference forms
on the explicit-bit forms of `⟨3, 3⟩`, `⟨3, 4⟩`, `⟨4, 3⟩` and `⟨2, 3⟩`
are compared, result bits, all six flags and `C1`, with a model written in
the test from the rules above. The model reads each pattern by its fields,
rounds exact results with the rational oracle of block `x87-tiny`, and
finds square roots by searching the grid by squares. Every operand pair
runs through the six two-operand forms and every operand through `fsqrt`
in the four rounding modes, and every pair through `fcom`, `fucom`,
`fcomi`, `fucomi`, `ftst` and the quiet `lt` predicate. `fma` is sampled:
every triple of `⟨3, 3⟩` with an addend from a fixed set of 24 patterns
covering each class and both signs, and 20000 random triples per mode of
each other format. The memory forms run every IEEE `⟨2, 3⟩` pattern widened
into `⟨3, 3⟩` against every register. About 6.3 million cases in all,
in about 40 seconds. `--fault ulp|nan|flag|zerosign` must produce failures.

**Implementation and performance.** Compiled code runs fast kernels
(`X86Float/X87/Fast/Round.lean`, `Fast/Add.lean`, `Fast/Mul.lean`,
`Fast/Div.lean`, `Fast/Sqrt.lean`, `Fast/Fma.lean`, `Fast/Cmp.lean`, at the
operation level `Fast/Arith.lean`), each proved equal to its specification
on every input (`Fast.arithReg_eq_spec`, `Fast.sqrtOp_eq_spec`,
`Fast.fma_eq_spec`, `Fast.compare_eq_spec` and the form and comparison
instances); the `Ext` operations are routed to them with `@[csimp]`
(`Fast/Csimp.lean`, §23). The 80-bit value is read as its 16-bit and 64-bit
words and a result is built with one big-number allocation. Addition
aligns the significands in 128 bits with a sticky bit; multiplication
takes the full 128-bit product; division forms a 66-bit quotient whose
sticky bit is a nonzero remainder; the square root is the integer square
root of the scaled radicand, with the remainder deciding the sticky bit
and the nearest-even tie; `fma` adds the exact 128-bit product to the
shifted addend and compresses the sum to round to odd. Denormal and
pseudo-denormal operands are normalised into the kernels; unsupported
operands give the indefinite at once; the remaining special cases (NaN
operands, denormal square roots, carries out of an all-ones significand)
take the integer reference. `C1` is computed from integers, not from the
exact rational. `ftst` of a register that is not normal compares it with
zero by the integer `IEEEFloat.Ref.cmp` (`Fast.ftstOp`).

The audit's routing check (`tests/HardwareFloatTest/X87ArithCsimpCheck.lean`)
compiles a caller of every x87 entry point (the `Ext` operations of §23,
this section, §26 and §27, the C view and the consumer sequences, 223 in
all) under each public module, in the probe modules
`tests/HardwareFloatTest/X87Probe*.lean`, and walks the compiled call graph
of each: it must reach the operation's kernel, and it may reach rational
code (`Rat`, the specification, the references) only through the fallbacks
listed for that operation. It also checks the first `@[csimp]` target of
each hooked operation and that every library module importing an
operation imports its hook. Which inputs reach each fallback is stated by
path classifiers pinned to the compiled dispatch by theorems
(`tests/HardwareFloatTest/X87Paths.lean`): the dispatch is written with its
fallbacks as parameters, shown equal to the code by `rfl`, and a false
classifier makes the result independent of the fallback. The `lake -d tests test`
block `x87-paths` evaluates the classifiers over the x87 corpus and the
random hardware operands and fails if a fallback runs outside its
documented input classes, if normal operands reach one outside the classes
they can have (a result at the bottom of the normal range or a rounding
carry, an exact zero, the `fma` cancellation, the all-ones square root),
or if a class is never exercised. The classes and pin theorems are listed
in the check's doc comment. On the AMD EPYC 9R14 (`lake -d tests exe bench 200000 x87`, one
core, under load) add, sub, mul, div, sqrt and `fma` run at about 1.3 to
1.7·10^6 operations per second, and the mix of the hardware diff's random
operands (every class) at about 1.3 to 1.8 µs per operation. CI runs
`bench --floor 1000000 1000000 x87`, which fails below 10^6 operations
per second.

## 26. x87 extended: environment, consumer sequences and the `long double` C view — `X86Float/X87/Env.lean`, `X86Float/Consumer/X87.lean`, `X86Float/C/LongDouble*.lean`

This section threads the x87 operations of §23 and of
`X86Float/X87/Spec/Arith.lean` through the control and status words, gives the
instruction sequences compilers emit where x86-64 has no instruction, and
builds C's `long double` on x86-64 from them. The sources are the Intel
SDM, Vol. 1 §8.1.3 (status word), §8.1.5 (control word), §4.9 and §8.4–8.5
(exceptions), and C11 §5.2.4.2.2, §6.3.1.4, §6.3.1.5, §7.12 and Annex F.

### The environment — `X86Float/X87/Env.lean`

`X87.Env` is the 16-bit control word `cw` and a status word `sw`.

| Lean | Rule |
|---|---|
| `Env.cw`, `fldcw`, `fnstcw` | The control word is kept as its 16 bits, so `fnstcw` then `fldcw` restores it exactly. Under a word with every exception masked `fldcw` changes nothing else (`Env.fldcw_of_allMasked`); a word that unmasks a set sticky flag also sets `ES` and `B` (§27). |
| `rcMode`, `pcOf`, `masksOf` | The fields read off it: `RC` (bits 10–11), `PC` (bits 8–9 as an `Option Precision`: single, reserved (`none`), double, extended), and the masks `IM DM ZM OM UM PM` (bits 0–5, set = masked). |
| `SW` | The six sticky flags, `C0 C1 C2 C3`, and `ES` and `B` (§27; they stay 0 while every exception is masked). `TOP` and `SF` are not modelled, and `SW.toBits` writes them as 0. |
| `Env.inScope` | `PC` is extended and every exception is masked. `0x037F` (`defaultCW`) is in scope. |
| `Masked.run` | Internal. Runs a masked operation in the control word's rounding mode, ORs its flags into the sticky flags and writes its `C1`; `none` outside `inScope`. |
| `Masked.fld32Env` … `Masked.fsqrtEnv`, `Masked.fistEnv`, `Masked.fisttpEnv`, `Masked.arithRegEnv`, `Masked.fcomEnv`, … | Internal. The operations of §23 and of `Spec/Arith.lean` threaded through an in-scope environment. `fcom`, `fucom` and `ftst` write `C3 C2 C0` and clear `C1`; `fcomi` and `fucomi` return the `ZF PF CF` update and leave `C3 C2 C0` and `C1` alone; `fchs`, `fabs` and `fxam` are defined under every control word. |

The public environment forms are the `Ext.…Env` operations of §23, which
take every control word (§27). The masked layer (`X87.Masked`) states the
in-scope case, where the full forms are the masked specification
(`arithRegEnv_iff` and the others, §27), and implements the consumer
sequences below.

| Theorem | Statement |
|---|---|
| `Masked.run_of_default`, `Masked.…Env_default` | Under `cw = 0x037F` each operation returns its masked specification in round to nearest, and the environment with its flags accumulated. |
| `Masked.run_of_inScope` | In scope, each operation is its masked specification in `rcMode cw`. |
| `Masked.runSeq_flags_le`, `Masked.…Env_sticky` | Along any sequence of operations the sticky flags never go from set to clear. |

### The consumer sequences — `X86Float/Consumer/X87.lean`

Each sequence is written instruction by instruction over §23 and
`Spec/Arith.lean`, on `F80`, and again on `Ext` over the API (`u64ToExtWith`,
`extToU64With`, `fistTrunc16Env` … `fistTrunc64Env`), proved equal to the
`F80` form (`u64ToExtWith_eq`, `extToU64With_eq`, `fistTrunc32Env_eq`, …).
The `Ext` forms are the functions the hardware diff compares.

| Lean | Sequence | Theorem |
|---|---|---|
| `u64ToF80With rm n` | `uint64 → long double`: `fild m64int` of the bits (read as signed), then `fadd m32fp` of `2^64` (`0x5F800000`) when the top bit is set. | `u64ToF80With_eq`: it equals `ofInt .nearestEven n`, in every rounding control. Both steps are exact, so `rm` has no effect and no flag is raised. |
| `f80ToU64With rm x` | `long double → uint64`: `fld m32fp` of `2^63`, `fcomi`; below `2^63` (or unordered) `fisttp m64int`; otherwise `fsub` of `2^63` (exact), `fisttp m64int` and `btc rax, 63`. | `f80ToU64With_of_toUInt64?`: whenever `toUInt64? x = some u`, the result is `u` and invalid is not raised, in every rounding control. Outside that range the result is what the instructions give; for example `-1.0` gives `0xFFFFFFFFFFFFFFFF` with no flag, so this sequence is not an Annex F conversion. |
| `fistTruncEnv w env x` | Truncation without SSE3: `fnstcw`, set `RC` to toward zero, `fldcw`, `fistp`, `fldcw` of the saved word. | `fistTruncEnv_eq`: it equals `Masked.fisttpEnv env w x` in every environment, `none` outside the scope included. The sequences run on the masked layer: they are specified in scope only. |

### `long double` — `X86Float/C/LongDouble.lean`

`C.LongDouble.T` is `X87.Ext`. The operations are those of `C.Double`, in
the default environment.

- An operation is the x87 instruction where one exists: `+ - * /` are
  `fadd`, `fsub`, `fmul`, `fdiv`, `sqrtl` is `fsqrt`, `-x` is `fchs`,
  `fabsl` is `fabs`, the comparisons are those of `cmpPred`, `(float)` and
  `(double)` are `fstp m32fp`/`m64fp` and back `fld`, `(long double)` of
  `int32_t` and `int64_t` is `fild`, and the Annex F conversions to
  `int32_t` and `int64_t` are `fisttp`. The functions that read operand
  values are written on `XBits.operand` and proved equal to the
  instruction (`add_eq_fadd`, `sqrt_eq_fsqrt`, `toFloat_eq_fst32`,
  `toInt32AnnexF_eq_fisttp` and the others), since proofs cannot evaluate
  an instruction on a variable operand.
- Where compilers use a sequence, it is the proved one: `uint32_t` is
  zero-extended and loaded with `fild m64int`, and `uint64_t` is
  `u64ToExtWith`.
- Otherwise it is the specification: `fmal` is `X87.fma`, `fminl` and
  `fmaxl` are `C.fmin` and `C.fmax` on the operand values, the ordinary C
  conversions to integers are `X87.toInt32?` and the others, the Annex F
  unsigned conversions are `C.toUIntAnnexF` on the operand value, and the
  128-bit conversions are `X87.ofInt128With`, `ofUInt128With`, `toInt128?` and
  `toUInt128?`. `copysignl` is `C.copysign` on the `J`-dropped encodings,
  keeping the first operand's `J`.

A pseudo-denormal is a finite value: every operation reads it as its
value, so `fpclassify` of one is `normal`. `-x`, `fabsl` and `copysignl`
change only the sign bit and keep it a pseudo-denormal.

Unsupported encodings are outside the C contract, and no operation on
other encodings produces one. On them the C view returns the hardware
result where there is an instruction: the indefinite with invalid for the
arithmetic, the default NaN for `(float)` and `(double)`, the integer
indefinite for `fisttp`, unordered for the comparisons. Where there is no
instruction it reads them the same way: `fminl`, `fmaxl` and `fmal` give
the indefinite, the classification macros call them NaNs (they compare
unordered with themselves), and the Annex F unsigned conversions give all
ones with invalid. This is the instruction rule; glibc's `fmal`, which reads non-canonical encodings as
ordinary values, differs from it there. Whether a C implementation treats
them as trap representations is not decided here.

### The contract — `X86Float/C/LongDouble/Permitted.lean`

The predicates carry §17's contract over to 80-bit encodings.

| Lean | Permitted results |
|---|---|
| `BinPermitted op x y r`, `FmaPermitted`, `UnPermitted .sqrt` | For operands that are not unsupported: the value of `r`, read as an operand is (a pseudo-denormal as its value), is permitted for the operand values (`BinOp.Permitted`, …). So any encoding of a permitted value is accepted. An unsupported `r` has no value and is accepted only when an operand is a signalling NaN, the one case where every result is (`ValueWith`). Nothing is asked when an operand is unsupported. |
| `UnPermitted .neg`, `.fabs`, `CopysignPermitted` | On every encoding: `r` keeps the operand's `J` and `r.dropJ` is the exact result on the `J`-dropped operands. |
| `ToFloatPermitted`, `ToDoublePermitted` | `ConvertPermitted` on the operand value. |
| `OfFloatPermitted`, `OfDoublePermitted` | The value of `r` is `ConvertPermitted` from the source; an unsupported `r` only for a signalling-NaN source. |
| `ToIntAnnexFPermitted signed w` | `ToIntPermitted` on the operand value. |
| `NaNRel x y` | Equal, or both canonical NaNs, or both unsupported. It is an equivalence; on canonical encodings it is `NaNRel` of the `J`-dropped encodings (`nanRel_ofCanon`); an unsupported encoding is related to the unsupported encodings and to nothing else (`nanRel_unsupported`). |

The predicates do not require a canonical encoding. That the C view returns one is a theorem about the implementation: `computing_isCanonical` (every computing operation, on every operand encoding).

All are decidable. `x87_permitted` and `annexF_permitted` say that every
`C.LongDouble` operation gives a permitted result. The proofs are those of
§17: `x87Policy` differs from `x86Policy` only in which NaN it returns, so
it rounds as the reference does and its NaN rules are lawful, a NaN
operand gives a NaN, and no result is a signalling NaN
(`X86Float/C/LongDouble/Policy.lean`).

## 27. x87 extended: the full control word — `X86Float/X87/Exec/PC.lean`, `Exec/Basic.lean`, `Theory/Exec.lean`

§26 specifies the operations only for precision control
extended with every exception masked. This section covers every control
word: precision control single and double, and each exception unmasked.
The sources are the Intel SDM, Vol. 1 §8.1.3, §8.1.5.2 and §8.4–8.5, and
Vol. 3A §4.9 (exception priority), and the APM, Vol. 1 §6.2.3.2, §6.3.5
(precision control) and §6.8.4 to §6.8.6 (Tables 6-19, 6-21 and 6-22,
pp. 332–338: the priority and the masked and unmasked responses, the
rebias by 2^24576 included), which agree with the SDM. Where the SDM leaves a case open, or
reads otherwise, the rule is what both test machines do. The
observations are `tests/hw/x87/observations/note-3a-pc.txt` (precision
control), `note-3b-unmasked.txt` (unmasked exceptions) and
`note-3c-c1.txt` (`C1`), with the raw reports (`pc.txt`, `unmasked.txt`, …)
in one directory per machine. On both machines (AMD EPYC 9R14 and Intel
Xeon Platinum 8488C) the reports are identical line for line.

### Precision control — `X86Float/X87/Exec/PC.lean`

`X87.Precision` is `single`, `double` or `extended`, with 24, 53 and 64
bits. The reserved setting has no constructor. `pcOf cw : Option Precision` reads
bits 8–9 and gives `none` for the reserved value.

Precision control changes seven operations: `fadd`, `fsub`, `fsubr`,
`fmul`, `fdiv`, `fdivr` (every form) and `fsqrt`. The loads, stores,
conversions, comparisons, `fchs`, `fabs` and `fxam` do not depend on it
(`note-3a-pc.txt`, item 5).

The exact result is rounded by the generic `round` at
`Precision.fmt pc = ⟨15, p⟩`: precision `p`, and the extended exponent
range with emin = −16382. The rounded value is then widened into the
80-bit encoding (`widenValue`: the significand is shifted left by
`64 − p`). A tiny result is therefore rounded at the fixed quantum
2^(−16382−p+1), not on the extended subnormal grid. 5828 of 5828 tiny
cases agree with this rule at each of single and double (`note-3a-pc.txt`,
item 1). The masked overflow result is the largest `p`-bit
value at the extended exponent, or infinity, as the rounding mode decides
(`note-3a-pc.txt`, item 3). Tininess is after rounding at `p` bits. `C1` is 1
exactly when the result is inexact and larger in magnitude than the
exact value, which is the §25 rule at `p` bits (`note-3c-c1.txt`, item 1).

| Lean | Rule |
|---|---|
| `pcRoundBits pc rm q` | `round pc.fmt rm q`, then widened and encoded; it returns the flags of `round`. |
| `addPC` … `divPC`, `sqrtPC`, `arithPC`, `arithRegPC`, `arithM32PC`, `arithM64PC`, `arithIntPC`, `fsqrtPC` | The §25 operations with this rounding. At `extended` each one is defined as its §25 operation. |

| Theorem | Statement |
|---|---|
| `pcFinite_extended`, `pcRoundBits_extended` | At `extended` the rounding is §25's `x87Policy` rounding. |
| `arithPC_extended`, `arithRegPC_extended`, `arithM32PC_extended`, `arithM64PC_extended`, `arithIntPC_extended`, `fsqrtPC_extended`, `addPC_extended` … `sqrtPC_extended` | At `extended` each operation is the §25 one. |
| `pcRoundBits_decode`, `widenValue_valid`, `widenValue_toRat?` | The encoding is exact: it decodes to the widened result of `round`, which is valid and has the same value. |
| `pcRoundBits_toRat?`, `pcRoundBits_flags` | The value and the flags are those of `round` at `⟨15, p⟩`. |
| `pcRoundBits_mono` | The rounding is monotone. |

### Outcomes — `X86Float/X87/Exec/Basic.lean`

An instruction under an arbitrary control word may write its
destination, may not write it, or may leave a fault pending. The outcome
is a `Step α`, which has three fields:

- `dest : Option α`, the value written, or `none` when the destination
  is not written;
- `sw`, the new status word;
- `pops`, whether a popping form pops.

`SW` carries `ES` (bit 7) and `B` (bit 15). An instruction sets them
exactly when it raises a flag whose mask is clear (`note-3b-unmasked.txt`: 24380 of 24380
lines), and `Env.fldcw` sets them exactly when the new word unmasks a
sticky flag that is already set (below). The fault itself arrives at the
next waiting instruction. It is not modelled, and the model only records
that it is pending.

The `exec…` operations, and the public `Ext.…Env` forms of §23 written
on them, return `Option (Step α)`. They return `none` in two cases:

- **Reserved precision control** (`pcOf cw = none`). The SDM
  calls the setting reserved and the observations did not run it.
- **A pending fault** (`Env.pending`): `ES` is set, or a sticky flag is
  set whose mask is clear. On hardware the next waiting instruction
  delivers the exception before it runs, so the instruction does not run
  in this environment. After `Env.fldcw` the two conditions coincide
  (`Env.fldcw_es_eq_pending`); the second also covers an environment
  built directly with a set flag unmasked.

Both cases are `Env.ready?`. `execFchs`, `execFabs` and `execFxam` also
return `none` in them, so every `exec…` has the same domain.

The resolution (`resolve`) follows the SDM priority, IE > ZE > DE >
OE/UE > PE (Vol. 1 §4.9.2, §8.5). The highest condition whose exception
is unmasked selects the response, and the response decides which flags
are recorded; these are two different things (`note-3b-unmasked.txt`, "Priority"):

- IE, ZE or DE unmasked: that flag alone is recorded. Lower conditions
  are not recorded, masked or not (a masked DE, UE or PE of the same
  operation is dropped).
- OE or UE unmasked, register destination: OE or UE, PE when the
  rebiased rounding is inexact (whether PM is set or clear), and DE when
  an operand was denormal with DM set (§8.5.6). PE and DE are recorded
  with the response, they do not select it.
- OE or UE unmasked, memory destination: OE or UE alone; PE is not
  recorded (`note-3c-c1.txt`, item 4).
- Otherwise (nothing unmasked raised, or only PE unmasked): every flag of
  the masked operation is recorded, and the result is the masked one.

| Highest condition, unmasked (selects the response) | Outcome (flags recorded) |
|---|---|
| IE | Not written, no pop, IE alone, `C1 = 0`. This holds for arithmetic, stores and `fld` of a signalling NaN alike (1570/1570). |
| ZE | Not written, no pop, ZE alone, `C1 = 0` (70/70). |
| DE | `fld m32fp`/`m64fp` writes the widened value with DE and `C1 = 0`, as the note on the SDM's Vol. 2 `FLD` page says (the SDM's Vol. 1 §8.5.2 and the APM's Table 6-22 say otherwise; *Sources*). Arithmetic and `fsqrt` do not write, and set DE alone. |
| OE or UE, register destination | The exact result times 2^−24576 (overflow) or 2^+24576 (underflow), rounded at the precision control (`rebiasResult`). OE or UE, plus PE when this rounding is inexact. `C1` is the rounded-up rule applied to the value written. |
| OE or UE, memory destination (`fst`/`fstp m32fp`/`m64fp`) | Not written, no pop, OE or UE alone, `C1 = 0` (360/360; `note-3c-c1.txt`, item 4). |
| PE alone | As masked, with `ES` and `B` set (1819/1819). |

An unmasked UE is raised for a tiny result even when it is exact. The
masked operation raises nothing in that case (`note-3b-unmasked.txt`). For arithmetic,
tininess is judged on the exact result at `p` bits (`pcTiny`). For the
stores, it is judged at the destination format (`storeTiny`). The rebias
constant is `rebiasExp = 24576` (SDM Vol. 1 §8.4.1). `fist`, `fistp` and
`fisttp` raise no OE or UE: an out-of-range value raises IE.

**Comparisons.** An invalid comparison writes unordered, whether IE is
masked or not. For `fcom`, `fucom` and `ftst` that is `C3 C2 C0 = 1 1 1`, and for `fcomi` and
`fucomi` it is `ZF PF CF = 1 1 1`. With IE unmasked it also sets `ES` and
`B`, leaves the fault pending, and the pop is suppressed: `fcomp`,
`fcompp` and `fcomip` stay at the same `TOP` (`note-3b-unmasked.txt`, "IE unmasked",
196 + 126 lines). This contradicts the SDM's text for `FCOM*` and
`FCOMI*`, which says the codes are not set when IE is unmasked. A
comparison with a denormal operand and DE unmasked likewise writes its
result and does not pop. `fcom` and `fucom` write `C1 = 0`. `fcomi`,
`fcomip`, `fucomi` and `fucomip` leave `C1` unchanged, masked and
unmasked, on both vendors (`note-3c-c1.txt`, item 5).

**The environment instructions.** `Env.fnstsw` is `sw.toBits`, with
`ES` and `B` included. `Env.fnstcw` is the control word. `Env.fldcw`
loads the word and sets `ES` and `B` when it unmasks a sticky flag that
is set: after a masked divide-by-zero, `fldcw 0x037B` then `fnstsw`
reads `0xB884` on the AMD EPYC 9R14 and the Intel Xeon 8488C (`0x8084`
without `TOP`). An `fldcw` that unmasks only clear flags changes nothing
else. Re-masking never
clears `ES`: with a fault pending the next `fldcw` is a waiting
instruction and delivers the fault without loading its word, so the
model keeps `ES` and `B` (`Env.fldcw_grows`). Evidence: `cwseq.txt`
(147 lines per machine, every flag, AMD and Intel identical;
`tests/hw/x87/observations/note-3d-fldcw.txt`), checked by `x87obs`. `Env.fnclex`
clears the six sticky flags, `ES` and `B`. The SDM and the APM (Vol. 5
`FCLEX` page, p. 230) leave `C0`–`C3` undefined after `fnclex`, and the
model keeps them.

**`fld m80fp` and `fstp m80fp`** (`execFld80`, `execFstp80`) copy the 80
bits unchanged, raise nothing and clear `C1`; `fstp` pops. They raise no
exception, so every mask gives the masked outcome. On both machines all
700 lines of `unmasked.txt` for these two instructions are copies with
nothing raised, `C1 = 0` and no fault, under every control word, for
signalling NaNs, denormals and pseudo-denormals alike (`note-3b-unmasked.txt`: "fld m80
… raise no DE").

Not covered: `fma`, which has no x87 instruction; `frndint`, which is
out of scope; and `fldcw`, which is `Env.fldcw` of §26.

### Theory — `X86Float/X87/Theory/Exec.lean`

| Theorem | Statement |
|---|---|
| `execArith_masked`, `execArithReg_masked`, `execArithM32_masked`, `execArithM64_masked`, `execArithInt_masked`, `execFsqrt_masked`, `execFld32_masked`, `execFld64_masked`, `execFild_masked`, `execFst32_masked`, `execFst64_masked`, `execFist_masked`, `execFisttp_masked`, `execCmp_masked_cc` | In scope (§26), each `exec…` writes its masked specification at extended in `rcMode cw`, and the status word that `Masked.run` gives. |
| `arithRegEnv_iff`, `arithM32Env_iff`, `arithM64Env_iff`, `arithIntEnv_iff`, `fsqrtEnv_iff`, `fld32Env_iff`, `fld64Env_iff`, `fildEnv_iff`, `fst32Env_iff`, `fst64Env_iff`, `fistEnv_iff`, `fisttpEnv_iff`, `fcomEnv_iff`, `fucomEnv_iff`, `ftstEnv_iff`, `fcomM32Env_iff`, `fcomM64Env_iff` | On the masked domain (in scope, `ES` clear) the §26 `Masked.…Env` operation returns `(r, env')` exactly when `exec…` writes `r`, and `env'` is the environment after the step. |
| `execCmp_masked_zpc` | The same for `fcomi` and `fucomi` (`writesC1 = false`), whose `C1` both leave unchanged. |
| `execSimple_grows`, `execArith_grows`, `execFsqrt_grows`, `execFst32_grows`, `execFst64_grows`, `execFist_grows`, `execFisttp_grows`, `execCmp_grows`, `execFxam_grows`, `runSeq_grows`, `resolve_grows`, `resolveCmp_grows` | The sticky flags, `ES` and `B` never go from set to clear, in one step or along a sequence. |
| `resolve_mem_noWrite`, `execFst32_noWrite`, `execFst64_noWrite`, `execFist_noWrite`, `execFisttp_noWrite`, `execArith_noWrite` | An unmasked IE, ZE, DE, OE or UE never writes a memory destination, and an unmasked IE, ZE or DE never writes an arithmetic result. |
| `resolve_invalid`, `resolve_divByZero`, `resolve_denormal`, `resolve_overflow`, `resolve_underflow`, `resolve_noUnmasked`, `resolve_masked` | The priority: the highest unmasked condition decides the outcome, and the conditions below it are not raised. |
| `resolve_pops`, `resolveCmp_pops`, `resolveCmp_dest`, `resolveCmp_es` | A popping form pops exactly when it writes. A comparison writes its codes always and pops exactly when nothing unmasked is raised. |
| `resolve_c1_of_none`, `resolveCmp_c1_fcomi`, `execFisttp_c1` | `C1 = 0` when nothing is written, `fcomi` and `fucomi` keep `C1`, and `fisttp` writes `C1 = 0`. |
| `round_noOverflow`, `round_noUnderflow`, `isTiny_false_of_ge`, `rebias_flags` | If the rebiased value lies in `[2^−16382, 2^16383)` in magnitude, its rounding at any precision control raises neither overflow nor underflow. The value written is then normal, with an exponent in the extended range. |
| `le_abs_of_overflow`, `abs_lt_of_tiny` | An overflow at precision control means `|q| ≥ 2^16383`, and a tiny result means `|q| < 2^−16382`. |
| `arithExact_range` | A nonzero exact result of the six operations on finite x87 operands has magnitude in `[2^−32890, 2^32829)`. Every finite operand is an integer multiple of `2^−16445` below `2^16384` (`decode_int`). |
| `arithExact_rebias_overflow`, `arithExact_rebias_underflow`, `arithPC_overflow`, `arithExact_of_overflow`, `execArith_rebias_overflow` | **The rebias constant is enough.** For every exact result that overflows at the precision control, the value times 2^−24576 rounds with neither overflow nor underflow. The same holds for every tiny exact result (`pcTiny`, the test `execArith` uses) times 2^24576. |
| `execFld80_eq`, `execFstp80_eq` | In the domain, the 80-bit load and store write their operand, raise nothing, clear `C1` and pop as the form says. |
| `Env.ready?_of_inScope`, `Env.ready?_of_pending`, `Env.ready?_of_reserved`, `Env.fnclex_not_pending`, `Env.fnstsw_eq` | The domain, and `fnclex` clearing a pending fault. |
| `Env.fldcw_es`, `Env.fldcw_es_of_not_pending`, `Env.fldcw_es_eq_pending`, `Env.fldcw_grows`, `Env.fldcw_of_allMasked`, `Env.fldcw_of_inScope` | `fldcw` sets `ES` and `B` exactly when it unmasks a set flag; afterwards `ES` is the pending fault; it never clears `ES`, `B` or a flag; under an all-masked word it only loads the word. |

`arithPC_overflow` says that on the finite branch the overflow flag
`execArith` tests is the overflow of `round` at `⟨15, p⟩`, at every
precision control. `arithExact_of_overflow` says the flag is set only on
that branch. Together they give `execArith_rebias_overflow`: whenever
`execArith` takes the rebias path for an overflow, the exact result
exists and the rebiased rounding raises neither overflow nor underflow.
The observations check the rebiased results: 160 + 168 per precision
control in `c1.txt`, and 29/29/70 and 51/51/93 in `unmasked.txt`.

### Tests

- The block `x87-pc-unmasked` of `lake -d tests test` holds 136 cases taken from
  the AMD reports, labelled `file:line`: 30 from `pc.txt`, 30 from
  `pcb.txt`, 40 from `unmasked.txt`, 30 from `c1.txt` and 6 from
  `cwseq.txt`, and the `fldcw 0x037B` case (`0x8084` without `TOP`).
- The exe `x87obs` (`tests/HardwareFloatTest/X87ObsMain.lean`, run by
  `scripts/audit.sh`) reads every line of `pc.txt`, `pcb.txt`,
  `other.txt`, `unmasked.txt`, `c1.txt` and `cwseq.txt` for both
  machines: 187,966 cases, each checked against `Ext.…Env` and `Env.fldcw`. It checks the destination
  register or memory with its sentinel, the status word apart from
  `TOP`, the fault against `ES` (for `cwseq`, also where the fault
  arrives), the pop, and `RFLAGS` for `fcomi`. Only `frndint`, out of
  scope, is skipped (1,584 lines). A report fails on a mismatch, an
  unparsed data row, any other skip, an unspecified (`none`) outcome, or
  when it checks no case.
- The exe `x87execdiff` (`X87ExecHw.lean`, `X87ExecDiff.lean`,
  `X87ExecDiffMain.lean`, with the stubs of `tests/hw/x87/exec.S`) runs
  every instruction form under 156 control words: precision control
  single, double and extended, the four rounding controls, and 13 mask
  settings (all masked, each exception unmasked alone, all unmasked, and
  five pairs). Each stub fills the registers with a sentinel, loads the
  case's control word and a preset status word, and sets `ZF PF CF` to
  `110` before the instruction, so an unwritten destination or `RFLAGS`
  is seen. A `SIGFPE` handler checks that the fault is at the stub's
  `fwait` and reads the x87 state from the signal context. Each case
  compares the destination, the other register, the status word with
  `ES`, `B` and `TOP`, the tag word, `RFLAGS` for `fcomi`, and whether a
  fault was delivered, against `Ext.…Env` from `{ cw, sw := preset }`. The
  inputs are the x87 arithmetic corpus, random operands, tiny and near-overflow
  operands at precision single and double, denormal and pseudo-denormal
  operands, and stores that overflow or underflow at binary32 and
  binary64. `scripts/x87-arith-tests.sh ci` runs it (on the AMD EPYC
  9R14, 10,669,077 checks, 2,997,502 of them faulting, none
  disagreeing).
- TestFloat `extF80` vectors at rounding precision 32 and 64
  (`testfloat_gen -precision32`, `-precision64`) for add, sub, mul, div
  and sqrt in the four x87 modes, against `arithRegPC` and `fsqrtPC` at
  precision single and double: 1,494,144 checks, none disagreeing.
- The fault-injection lines `x87exec`, `x87exec-corpus`, `x87exec-store`
  and `testfloat-x87-pc` plant wrong models (precision control ignored,
  no rebias, a memory store written on an unmasked overflow, `DE` ranked
  above `ZE`, an invalid comparison that does not write its codes, `ES`
  never set) and each must be detected.

### Implementation and performance — `X86Float/X87/Fast/PC*.lean`, `Fast/Exec.lean`, `APIEnv.lean`

The `Ext.…Env` operations are compiled to the fast code by the
`@[csimp]` hooks of `APIEnv.lean` (`arithEnv_eq_fast` and the others).
Rounding at precision single and double uses an integer kernel
that rounds the exact significand to `p` bits on the extended exponent
range; at extended it is the kernel of §25. The `…Env` operations decide
the status word in Boolean code and compute tininess and the rebiased
result only when the masks need them. No compiled path reaches rational
code except through the named slow paths of the x87 routing check
(`tests/HardwareFloatTest/X87ArithCsimpCheck.lean`), each with the
inputs that reach it, and the block `x87-pc-paths` of `lake -d tests test`
counts which inputs reach each one, from classifiers proved equal to the
dispatch. On the AMD EPYC 9R14, `bench --floor` runs `fadd` at precision
double at about 1.9·10^6 operations per second, `fmul` at single and
`fsqrt` at single at about 1.7 to 1.8·10^6, `fdiv` at double at about
1.6·10^6, and `Ext.arithEnv` of `fadd` at about 1.6·10^6, with every
exception masked or with only precision unmasked.

## 28. binary128: `long double` on AArch64 — `AArch64Float/F128/`, `AArch64Float/C/LongDouble.lean`, `AArch64Float/C/LongDouble/`

C's `long double` on AArch64 Linux is IEEE 754-2019
binary128, `Format.binary128 = ⟨15, 113⟩`: bias 16383, `emin = −16382`,
quiet bit 111. No A64 instruction operates on it. Compiled code calls the
runtime's soft-float routines (`__addtf3`, `__subtf3`, `__multf3`,
`__divtf3`, the comparisons, `__extenddftf2`, `__trunctfdf2`, `__fixtfdi`,
`__floatditf` and the like) and libm's `sqrtl` and `fmal`. The Arm ARM
fixes none of their rules, so the policy below is written from observation,
together with IEEE 754-2019 for everything IEEE
fixes. The routines were run only as black boxes, through
`tests/f128/f128_oracle.c`, never read.

### Observations

The calibration runs (`tests/f128/obs/`, generated by
`gen-calibration.py` and `gen-tininess.py`) ran 1598 vectors through each
routine on a Graviton4 (Neoverse V2, Amazon Linux 2023, glibc 2.34), with
the soft-float routines of GCC 11.5 and again of GCC 14.2 (identical
outputs), clearing FPSR before every call and reading it after. The vectors cover: every pair of NaN operands with
distinct payloads and signs in each position for `+ - * /` and `fmal`, the invalid operations, halfway cases
and their neighbours in each operation, overflow, exact and inexact tiny
results, results just below `2^emin` that round to it, the integer
conversions at and beyond their bounds and on NaNs, NaN conversions to and
from binary16/32/64, every comparison on NaNs and zeros, and 237 of the
vectors again with `FPCR.FZ` and `FPCR.DN` set. The specification
reproduces every recorded result and flag (`lake -d tests test` block `f128-obs`).

### The policy — `AArch64Float/F128/Policy.lean`

| Lean | Rule (observed unless IEEE fixes it) |
|---|---|
| `nanRules.nan1`, `nan2` | A64 selection: the first signalling NaN in operand order, else the first quiet NaN, quieted with sign and payload kept; invalid iff some operand is signalling. |
| `selectNaN3` (`fmal(x, y, z)`) | The first signalling NaN of `z, x, y` (A64's order), but the first *quiet* NaN of `x, y, z`: `fmal(qNaN₁, qNaN₂, qNaN₃)` is `qNaN₁`, where `fmadd` gives `qNaN₃`. |
| `softDefaultNaN` | The default NaN of `+ - * /` and `fmal`: sign 0, every fraction bit set, `0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF`. |
| `f128SqrtPolicy` | `sqrtl`'s default NaN is A64's, `0x7FFF_8000_0000_0000_0000_0000_0000_0000`; otherwise `f128Policy`. |
| `fmaZeroInfQNaN = true` | `fmal(0, ∞, qNaN)` is the default NaN with invalid, as on A64. |
| `tininess = .beforeRounding` | `(1 + 2^-112)·2^-8000 × (2 − 2^-111)·2^-8383 = 2^-16382 (1 − 2^-224)` rounds to `2^-16382` and raises underflow; so does `(double)` of `2^-1022 (1 − 2^-113)`. |
| `exactTinyUnderflow = false`, `denormalOperand = false` | An exact tiny result raises nothing; `FPSR.IDC` is never raised. |
| `flushInput`, `flushOutput` = `none`, no `DN` | With `FPCR.FZ` and `FPCR.DN` set, every result and flag is unchanged. |
| `nanRules.convert = convertNaN false` | Conversions of NaNs: sign kept, fraction shifted (widening appends zeros, narrowing drops low bits), quiet bit set, invalid iff signalling. |
| `saturateSign` | Float to integer outside the range, and NaNs: the bound on the operand's sign side (a NaN with sign 0 gives the maximum, with sign 1 the minimum), invalid only, no inexact. A64 `FPToFixed` gives 0 for a NaN. |

`F128.f128Policy_eq` (`AArch64Float/F128/Theory.lean`) states the relation
to A64: `f128Policy = { aarch64Policy Env.default with nan := nanRules,
intInvalid := saturateSign }`. So `sqrt`, the format conversions, the
comparisons and the conversions from 128-bit integers are the A64
specification at binary128 in every rounding mode (`sqrtWith_eq_fsqrt`,
`toF64With_eq_fcvt`, `ltWith_eq`, `ofInt128With_eq_scvtf`, …), and the
exact ones from 32- and 64-bit integers at FPCR = 0 (`ofInt64With_eq_scvtf`, …); `+ - * /` and `fma` equal `fadd` …
`fmadd` whenever the result is not a NaN (`addWith_eq_fadd`, …); the
truncating conversions equal `fcvtzs`/`fcvtzu` on non-NaN operands
(`truncInt32With_eq_fcvtzs`, …). The differences are kernel-checked examples:
`div_zero_zero`, `sqrt_neg_one`, `fma_qnan_order`, `truncInt32_nan`.

The x86-64 `__float128` routines behave differently (the recording
`tests/f128/obs/calibration.x86-64`): a NaN is chosen by significand, the
default NaN is `0xFFFF_8000_…_0000`, and tininess is detected after
rounding. They are an oracle for non-NaN results only.

### The operations — `AArch64Float/F128/Basic.lean`

On the value type `IEEEFloat.F128` (§1). Each `…With rm` form is the
generic specification at `Format.binary128` and `f128Policy` on `toBits` in
rounding mode `rm`, and returns the result and the flags
(`F128.addWith rm a b = IEEEFloat.F128.lift (Spec.add f128Policy binary128
rm a.toBits b.toBits)`). The plain form is round to nearest even with the
flags dropped. There is no `…Env` form: the routines read only the
rounding mode of the FPCR and ignore `FZ`, `DN`, `AHP` and the trap
enables, so a caller with an FPCR `env` writes `F128.addWith env.mode`
(`Theory.lean` states the A64 relations for every `env`).

- `add sub mul div fma` (`fma x y z = x * y + z`, `fmal`'s order), `sqrt`
  (at `f128SqrtPolicy`);
- `compareWith signaling`, `cmp`, and `eq` (quiet, `==`), `lt` and `le`
  (signalling, `<` and `<=`), `unordered` (quiet), with their `…With`
  flag forms (no rounding mode);
- `toF16 toF32 toF64` (rounded, to `IEEEFloat.F16`/`F32`/`F64`) and
  `ofF16 ofF32 ofF64` (from them, exact, so `ofF64With a` takes no rounding
  mode; a signalling NaN is quieted with invalid);
- `ofInt32 ofInt64 ofUInt32 ofUInt64` on core's `Int32`, `Int64`, `UInt32`,
  `UInt64` (exact, so `ofInt64With x` takes no rounding mode), and
  `ofInt128 ofUInt128` on `BitVec 128` (rounded once; exact below `2^113`);
- `truncInt32With … truncUInt128With`: C's casts as the runtime performs
  them, toward zero whatever the mode, inexact when the value changes,
  `saturateSign` otherwise, returning `Int32 × Flags` … `BitVec 128 ×
  Flags`, and `truncInt32 … truncUInt128` the value alone; and the
  specification forms `toInt32? … toUInt128?` (`Option Int32` …), `none`
  where C11 6.3.1.4 leaves the conversion undefined.

Classification, `sign`, `toRat?`, `neg` and `abs` are the value type's own
(`x.isNaN` is `IEEEFloat.F128.isNaN x`, §1).

### Fast implementation — `IEEEFloat/Fast/Nat*.lean`, `AArch64Float/F128/Fast/Basic.lean`, `Fast/API.lean`, `Fast/Csimp.lean`

There is no native path (Lean core has no binary128). Every function of
`Basic.lean` has an integer implementation, installed by a `@[csimp]`
lemma `F128.<name>_eq_fast : @F128.<name> = @F128.Fast.<name>`; the
implementation reads the two words and builds its result with `F128.ofBits`:

- the sign and biased exponent come from `hi` and the fraction, a `Nat`, from
  both words (`fieldsOf`). The arithmetic kernels have field forms (`addF`,
  `mulF`, `divF`, `sqrtF`, `fmaF`) that take the bit pattern as a thunk and
  build it only for a NaN result (`addW_addG`, …);
- `eq`/`eqWith` compare the words (equal words or two zeros, neither a NaN;
  invalid for a signalling NaN: `eqWith_eqG`), and `lt`, `le`, `cmp`,
  `compareWith` order them by sign and magnitude (`keyLt`, `key_lt_words`,
  `ltWith_ltG`, …);
- `toF16`/`toF32`/`toF64` round a normal operand from its significand
  compressed to round-to-odd at 63 bits, computed from the words without a
  128-bit `Nat` (`sigOdd`, `sigOdd_eq`, `roundB_rto`, `narrow_convG`);
- `truncInt*`/`truncUInt*` and `toInt*?` read a magnitude below `2^48` from
  `hi` and the zero test of `lo` (`truncW`, `truncW_eq`).

Underneath:

- the kernels (`addG`, `mulG`, `divG`, `sqrtG`, `fmaG`, the conversions and
  comparisons, `AArch64Float/F128/Fast/Basic.lean`) work on the fields of the
  encodings in `Nat` arithmetic, for every well-formed format, so the same
  code is tested exhaustively on tiny formats. NaN selection, infinities,
  zeros and invalid operations are decided on the fields;
- a finite result is the `Nat` rounding core `Fast.N.round`
  (`IEEEFloat/Fast/NatRound.lean`) of an exact product, of a sum compressed
  to round-to-odd (`Fast.N.sum2`, `NatSum.lean`, which never forms
  `2^(exponent difference)`), or of a quotient compressed with a sticky bit
  from the remainder (`Fast.N.divCompress`, `NatDiv.lean`); the square root
  is `Fast.N.sqrtPosCoreN` (`NatSqrt.lean`), an integer square root with a
  remainder test, which needs no tininess or overflow case at binary128
  (`binary128_sqrtOk`);
- each kernel is proved equal to the reference implementation `Ref.*
  f128Policy` (`addG_eq`, …), and so to the specification. Every kernel
  needs only `f.WF`, except `sqrtG`: `sqrtG_eq` also needs `fracBits ≤
  -emin`, so that the square root of every finite operand is normal and
  needs no tininess or overflow case (`sqrtOk_of`). Binary128 satisfies it
  (`112 ≤ 16382`). On a well-formed format that fails it, such as `⟨2, 5⟩`,
  `sqrtG` is wrong: the smallest subnormal `0x01` gives `0x10`, where the
  specification gives `0x04`. Reuse the kernel only on formats with that
  condition.

No compiled path reaches `Rat`, the specification, the reference
implementation or the decoded-value layer: `F128CsimpCheck` (run by the
audit) walks the compiled call graph of probe callers of every `F128` and
`C.LongDouble` entry point under each public import, with no fallback
allowlist.  A probe covers an entry only if its compiled code reaches the
entry or its fast implementation (a call the compiler erases does not
count; a probe of a C view entry hooked to an `@[inline]` word function
of `IEEEFloat.F128.Fast` must compile to that function's code).  Its bite tests show that it fails on a
missing hook, a specification call behind a fast helper, a wrong hook
target, an incomplete probe set and an erased probe call, an inlined one
included.

Throughput on this project's x86-64 host (`bench 200000 f128`, one core,
`tests/bench-f128-baseline.txt`, 2026-12-18), in operations per second:
add 0.71M, sub 0.82M, mul 0.89M, div 0.64M, sqrt 0.66M, fma 0.72M, `toF64`
1.8M, `truncInt64` 1.9M, `lt` 3.8M, `eq` 3.8M. The target for binary128
is 10^5.

### Literals and printing — `AArch64Float/F128/Literal/API.lean`, `Literal/Print.lean`

`F128.ofCLiteral? s` reads a C11 floating constant with an `l` or `L`
suffix (C11 6.4.4.2), rounded once from its exact value to binary128 in
round to nearest even; `ofCLiteralWith? rm` takes the rounding mode, and
`ofSignedLiteral?` also accepts a leading sign. A constant with another
suffix gives `ParseError.wrongType .longDouble`. The rounding is
`roundBitsWith f128Policy.tininess Format.binary128 rm` of the exact value:
underflow is raised for a tiny inexact result, tininess detected before
rounding, as for the arithmetic. Compiled code runs
`IEEEFloat.LitConv.DLit.toBitsBefore` (`IEEEFloat/Literal/Tiny.lean`), the
bounded integer conversion with the before-rounding underflow test, which
never builds a `Rat` (`DLit.toBitsBefore_eq`). The test runs only for an
inexact result that is not tiny after rounding and has biased exponent 0
or 1 (`bexp_roundBits_le_one`), and then compares the literal's leading
digits with `2^-16382 = 5^16382 / 10^16382`, so the integers it builds stay
below `2 · 5^16382` whatever the length of the literal.
Its core conversions
`LitConv.ofDecimalImpl` and `ofHexImpl` branch on `wfB f`: a well-formed
format runs the workers `ofDecimalWF` / `ofHexWF`, which have no rational
arithmetic, and only a degenerate format (not `Format.WF`) rounds the exact
rational, in `ofDecimalDegen` / `ofHexDegen`.  The routing checks leave a
degenerate worker unexplored only where the compiled code calls it in the
`wfB f = false` branch (`tests/HardwareFloatTest/DegenGuard.lean`), not by
name; a rational call in the well-formed branch, or the branches swapped,
is reported (`DegenGuardFixture.lean`).

`F128.toHexString x sfx` prints `%La`'s form (`0x1.…p±e`, a subnormal as
`0x0.…p-16382`), and `F128.toShortestDecimal x sfx` the shortest decimal
that reads back to `x`, closest to `x` among those; `sfx` appends `L`. A
NaN prints as `qnan:0x…` or `snan:0x…` with its payload, which
`F128.parseHexOutput` reads back. Compiled code runs `toShortestDecimal`
with the search on natural numbers (`toShortestDecimal_eq_impl`); the
parsers' and printers' helpers on the bit pattern are private, so the text
API is on `IEEEFloat.F128` alone; the decimal exponent
of that search is computed on natural numbers too (`decExpN`,
`IEEEFloat/Literal/ShortestFast.lean`). Theorems: the round trips
`ofSignedLiteral?_toShortestDecimal`, `ofSignedLiteral?_toHexString` and
`parseHexOutput_toHexString` (every encoding), minimality
`sigDigits_toShortestDecimal_le` and closeness `toShortestDecimal_closest`.
The format-generic bridge they rest on, shared with the x87 printers, is
`IEEEFloat/Literal/Bridge.lean` (namespace `IEEEFloat.Literal.Bridge`), so
`AArch64Float` imports nothing from `X86Float`.

Oracles: glibc's `strtold`, `printf("%La")` and `printf("%.*Le")` where
`long double` is binary128 (AArch64), and `strtof128` and `strfromf128` on
x86-64. On x86-64 `strtof128` detects tininess after rounding, so the
underflow flag of an inexact result that rounds to exactly `±2^-16382`
from an exact value below `2^-16382` in magnitude (checked from the
literal's rational value) is allowed to differ there, and only there
(`tests/ORACLES.md`). Worst cases
(`litbench`, AMD EPYC 9R14): about 230 µs for a 1000-digit literal, 260 µs
for shortest printing and 13 µs for hex printing.

## 29. Rounding to an integral value — `IEEEFloat/Spec/RoundIntegral.lean`, `X86Float/RoundInt.lean`, `X86Float/X87/RoundInt.lean`, `AArch64Float/RoundInt.lean`, `AArch64Float/F128/RoundInt.lean`, `IEEEFloat/C/Round.lean`

### The operation

`Spec.roundIntegral P f rm exact a` is IEEE 754-2019 §5.9: the five
`roundToIntegral…` operations (`exact = false`, direction `rm`) and
`roundToIntegralExact` (`exact = true`, the current direction passed as
`rm`). The operand is unpacked by the policy, so input flushing raises its
flags. A NaN gives the policy's one-operand NaN result (a signalling NaN
is quieted with invalid). An infinity is returned unchanged. A finite
operand rounds to the integer `Spec.roundInt f rm`, encoded exactly, and a
zero result has the operand's sign. Only `roundToIntegralExact` raises
inexact, and only when the value changed. No denormal flag is raised: an
architecture adds it where its instruction does.

Theorems (`IEEEFloat/Theory/RoundIntegral.lean`): `roundIntegral_finite`
(a finite operand gives `roundInt` exactly, with inexact iff `exact` and
the value changed, for every format with `fracBits ≤ bias`),
`roundIntegral_of_isInf`, `roundIntegral_of_integral` (an integral operand
is returned with no flags), `roundIntegral_sign`, and
`roundIntegral_toIntRound?` (the result agrees with the integer the
float-to-integer conversions compute).

The integer kernel `Fast.roundIntegralN` (`IEEEFloat/Fast/RoundIntegral.lean`)
works on the encoding: it shifts the significand right by the number of
fraction bits below the units place, rounds by the remainder, and shifts
back. `roundIntegralN_eq` proves it equal to `Spec.roundIntegral` for every
policy; every rounding entry point below runs it through `@[csimp]`.

### x86 `roundss`, `roundsd`, `cvtss2si`, `cvtsd2si` — `X86Float/RoundInt.lean`

`F64.roundsdWith rm imm a` and `F32.roundssWith rm imm a` (SSE4.1; Intel
SDM Vol. 2B, ROUNDSD/ROUNDSS and their rounding-control table):
`imm[1:0]` selects nearest even, down, up or toward zero; `imm[2] = 1`
takes `MXCSR.RC` (here `rm`) instead; `imm[3] = 1` suppresses the
precision exception (`roundToIntegral`), `imm[3] = 0` raises it
(`roundToIntegralExact`). The `…Env env` forms take the whole MXCSR.

Hardware observations (AMD EPYC 9R14, every `imm[3:0]` in every MXCSR
setting of the harness, and `imm[7:4]` nonzero), which the specification
follows:

- `imm[7:4]` is ignored;
- a denormal operand raises no `DE` (the SDM lists only invalid and
  precision for these instructions);
- under `DAZ` a denormal operand is a zero of its sign and raises nothing;
  `FTZ` has no effect, since no result is tiny;
- a zero result keeps the operand's sign (`roundsd` up of −0.5 is −0);
- a signalling NaN is quieted with invalid, as by the other SSE
  operations.

`F64.cvt32With rm a`, `F64.cvt64With rm a` and the `F32` forms are
`cvtsd2si`/`cvtss2si` (Vol. 2A, CVTSD2SI) rounding by `MXCSR.RC`:
`Spec.toInt x86Policy f rm true w`, with the integer indefinite value and
invalid for a NaN, an infinity or an out-of-range result, and precision
when inexact.

### x87 `frndint` — `X86Float/X87/RoundInt.lean`

`X87.Ext.frndintWith rc x` (Intel SDM Vol. 2A, FRNDINT), with every
exception masked: `Spec.roundIntegral x87Policy` in the rounding control's
mode with precision raised when the value changed. A signalling NaN is
quieted with invalid; an unsupported encoding gives the indefinite with
invalid; a denormal or pseudo-denormal operand raises the denormal flag;
`C1` is 1 when the result was rounded up in magnitude. Precision control
does not apply: Vol. 1 §8.1.5.2 lists the instructions it affects, and
`frndint` is not among them. `X87.Ext.frndintEnv env x` runs it under a
whole control word (`X87.execFrndint`), unmasked exceptions included.

On the AMD host, `x87arithdiff --family round` and `x87execdiff` confirm
all of this in every precision-control setting (single, double,
extended), under the four rounding controls and every mask combination
of the harness: `PC` changes nothing, `DE` is raised for a denormal
operand, `C1` is as stated.

### A64 `FRINT*` — `AArch64Float/RoundInt.lean`

Arm ARM `FPRoundInt` and `FPRoundIntN`, at `F16` (needs `FEAT_FP16`),
`F32` and `F64`:

- `frintn`, `frinta`, `frintp`, `frintm`, `frintz` round in a fixed
  direction, `frinti` in `FPCR.RMode`; none raises IXC. `frintx` rounds in
  `FPCR.RMode` and raises IXC when inexact;
- NaNs follow `FPProcessNaN`: a signalling NaN is quieted with IOC, and
  `FPCR.DN` gives the default NaN. `FZ` (`FZ16` at half) flushes a
  subnormal operand to a zero of its sign with IDC;
- `frint32z`, `frint32x`, `frint64z`, `frint64x` (`FEAT_FRINTTS`, `F32` and
  `F64`) round toward zero or in `FPCR.RMode`. A NaN, an infinity, or a
  rounded value outside the signed 32- or 64-bit range gives `−2^31` or
  `−2^63` as a floating-point value with IOC and no IXC; otherwise the
  result is that of `frintz`/`frintx`, with IXC when inexact for all four:
  `FPRoundIntN` has no exact switch, and the `X` in the names means the
  current rounding mode. So `frint32z(1.5)` is `1.0` with IXC, and
  `frint32z(2^31)` is `−2^31` with IOC alone.

Each has the default form (`F64.frintn a`), the `…With` form (with `rm` for
`frinti`, `frintx`, `frint32x`, `frint64x`) and the `…Env env` form, with
traps through `Outcome.Permitted` and `TrapImpl`. The hardware harness has
the 29 encodings (`tests/hw/a64`); they have not been run on AArch64
hardware yet.

`F128.roundIntegralWith rm exact a` is the generic operation at binary128
under `f128Policy`.

### The C functions — `IEEEFloat/C/Round.lean`, `X86Float/C/Round.lean`, `X86Float/C/LongDouble/Round.lean`, `AArch64Float/C/Round.lean`

`rint`, `nearbyint`, `trunc`, `floor`, `ceil`, `round`, `roundeven`,
`lrint`, `llrint` (C11 7.12.9, F.10.6; `roundeven` is IEEE 754-2019
`roundToIntegralTiesToEven`, which C11 does not name), at `float`,
`double` and `long double`, each as `fWith rm a` (result and flags under
the rounding direction `rm`) and `f a` (round to nearest).

The contract, `C.RoundPermitted fn rm a r fl` and
`C.LrintPermitted rm w a r fl`: anything for a signalling NaN; otherwise
the value of `Spec.roundIntegral` in the function's direction (a quiet NaN
for a quiet NaN), no flag but invalid and inexact, and inexact as C fixes
it: `rint` raises it exactly when the value changed (F.10.6.4),
`nearbyint` never (F.10.6.3), and `ceil`, `floor`, `round`, `trunc` may
but need not for a non-integral operand (F.10.6.1, F.10.6.2, F.10.6.6,
F.10.6.8), never for an integral one; `roundeven` never raises it
(IEEE 754-2019 §5.9: `roundToIntegralTiesToEven` does not signal inexact).
`lrint`/`llrint` (7.12.9.5, F.10.6.5): the integer rounded in `rm`, inexact
exactly when that changed the value; out of range, a NaN or an infinity
raises invalid without inexact and the value is unspecified. The
conversion is one operation in `rm`: `2^63 - 0.5` rounds to `2^63` to
nearest, which is out of range, so `lrint` raises invalid alone, where
`rint` followed by a conversion would also raise inexact. The views of
this library raise no inexact where C leaves it open.

| function | x86 `double`/`float` | x86 `long double` (x87) | A64 `double`/`float` | A64 `long double` (binary128) |
|---|---|---|---|---|
| `rint` | `roundsd`/`roundss` imm 4 | `frndint` | `frintx` | `roundIntegralWith rm true` |
| `nearbyint` | imm 12 | `frndint`, precision discarded | `frinti` | `roundIntegralWith rm false` |
| `floor` | imm 9 | `frndint` down, precision discarded | `frintm` | down |
| `ceil` | imm 10 | `frndint` up, precision discarded | `frintp` | up |
| `trunc` | imm 11 | `frndint` toward zero, precision discarded | `frintz` | toward zero |
| `roundeven` | imm 8 | `frndint` nearest, precision discarded | `frintn` | nearest even |
| `round` | generic, ties away, no inexact | generic, ties away, no inexact | `frinta` | ties away |
| `lrint`, `llrint` | `cvtsd2si`/`cvtss2si` to 64 bits | `fistp m64int` | `frintx` then `fcvtzs` | `Spec.toInt` in `rm` |

Out of range, `lrint` on x86 gives the integer indefinite
`0x8000000000000000`; on A64 `fcvtzs` saturates. At A64 `double` and
`float` every operand that `frintx` changes is below `2^52` in magnitude,
so its integer is in range and `frintx` then `fcvtzs` never raises
inexact with invalid. At binary128 that is not so, and `lrintl` is
`Spec.toInt` at the binary128 policy in `rm` (compiled as rounding to an
integral value and truncation, keeping inexact only in range,
`lrintWith_eq_fast`). The theorems
`…round_permitted`, `…lrint_permitted`, `…llrint_permitted` (and for x87
`long double`, `RoundPermittedL`/`LrintPermittedL`, read on the operand's
value as the other x87 `long double` results are) say every view's result
is permitted.

The C library is checked as a black box (`tests/libm/round_oracle.c`,
`lake -d tests exe libmround`, `scripts/libm-tests.sh`): its answers must
be permitted, and must equal the view of the host bit for bit except for
NaNs and the open choices, which are reported. glibc 2.34 on x86-64 raises
no inexact from `floor`, `ceil`, `trunc`, `round` and `roundeven`, and its
out-of-range `lrint` is `0x8000000000000000`.

## 30. The exact library functions — `IEEEFloat/C/LibmSpec.lean`, `LibmTheory.lean`, `LibmExact.lean`, `LibmPermitted.lean`, `IEEEFloat/Fast/Libm.lean`, `X86Float/C/Libm.lean`, `AArch64Float/C/Libm.lean`

C11 Annex F specifies a group of `<math.h>` functions exactly: `fmod`,
`remainder`, `remquo` (7.12.10, F.10.7), `frexp`, `ldexp`, `scalbn`,
`scalbln`, `ilogb`, `logb` (7.12.6, F.10.3), `nextafter`, `nexttoward`
(7.12.11.3–4, F.10.8.3–4) and `fdim` (7.12.12.1, F.10.9.1). On both
targets they are library functions, not instructions. Each is specified
once in `IEEEFloat.C`, over `Rat` and `Int`, for every format and every
policy `P`:

* `remGen near a b` is `x − n·y`, with `n = remQuot near (x / y)` the
  quotient truncated (`fmod`) or rounded to nearest even (`remainder`). An
  infinite `x` or a zero `y` is invalid; a finite `x` with an infinite `y`
  gives `x`; a zero result has the sign of `x` (IEEE 754-2019 §5.3.1).
* `remquo k` is `remainder` with `remquoQuot k`: the low `k` bits of `n`,
  with the sign of `x / y`.
* `frexp` gives `x / 2^e` with `e = ⌊log₂ |x|⌋ + 1`; `±0` gives `±0` and
  `e = 0`.
* `scalbn rm a n` is `x · 2^n` rounded in `rm`. `ldexp`, `scalbn` and
  `scalbln` differ only in the width of `n` (`int`, `int`, `long`).
* `logb` is `⌊log₂ |x|⌋` as a value; `logb(±0) = −∞` with divide-by-zero,
  and `logb(±∞) = +∞`.
* `ilogb K` is the same exponent as an integer. A zero, an infinity and a
  NaN give `K.ilogb0`, `INT_MAX` and `K.ilogbNaN`, each with invalid
  (F.10.3.5).
* `nextafter` gives `y` if `x = y`; otherwise it gives `Bits.next`, the
  adjacent encoding toward `y`, with `Bits.stepFlags`: overflow and
  inexact when a finite `x` steps to an infinity, and underflow and
  inexact when the result is subnormal or zero (F.10.8.3).
* `nexttoward conv` takes `y` in another format `g`, the target's
  `long double`, and compares it with `x` by value (`cmpAcross`).
* `fdim sub` gives `sub a b` when `x > y`, and `+0` otherwise.

Exact results are written as `P.finite` of the exact rational value.
Rounded results are rounded in the mode the caller passes, which is the
current rounding direction.

### Choices C leaves open

| Point | C11 | This library |
|---|---|---|
| NaN result payload | F.10 ¶11 returns "a NaN"; no payload rule | The target's arithmetic NaN rule for the same number of operands (`P.nan.nan1`, `nan2`). On x86 the first NaN operand, quieted. On AArch64 the first signalling NaN, else the first quiet NaN, quieted. An invalid operation gives the default NaN. |
| Signalling NaN operands | F.2.1 leaves them to the implementation | Quieted, with invalid, as the arithmetic does |
| `remquo` quotient bits | 7.12.10.3 ¶2: at least 3 bits, sign of `x / y` | 3 bits (`k = 3`). The quotient is `0` when the result is a NaN or `y` is infinite. `RemquoPermitted` asks, for finite `x` and infinite `y` (integral quotient `0`), a multiple of 8 with the sign of the zero `x / y`. |
| `frexp` exponent for `±∞`, NaN | 7.12.6.4 ¶3: unspecified | `0` |
| `FP_ILOGB0`, `FP_ILOGBNAN` | 7.12 ¶8: `INT_MIN` or `-INT_MAX`; `INT_MAX` or `INT_MIN` | Parameters (`ILogbConsts`). x86-64: both `INT_MIN`, as observed from the host C library. AArch64: `-INT_MAX` and `INT_MAX`, as observed from glibc 2.34 on the Graviton4 (`tests/libm/observations/ARM-0x41-0xd4f/exact-oracle-info.txt`). |
| `nexttoward` when `x = y` | 7.12.11.4: `y` converted to the type of `x` | `x`, except that a zero takes the sign of `y` |
| `nexttoward` with a NaN `y` | F.10 ¶11 | `y` is converted to the format of `x` by the target's NaN conversion, and the NaN rule of two operands is applied to `x` and the result |
| `fdim` rounding and flags | 7.12.12.1: `x − y` | The target's subtraction: `subsd`/`subss`, x87 `fsub`, A64 `fsub`, binary128 soft-float |
| `nexttowardl` | 7.12.11.4 | `nextafterl`: each `C.LongDouble.nexttowardWith` is `nextafterWith`, so NaN selection is that of `nextafterl` too |
| x87 unsupported encodings (unnormals, pseudo-infinities, pseudo-NaNs) | none (C sees no such values) | The QNaN floating-point indefinite with invalid, as the x87 arithmetic gives; `ilogbl` gives `FP_ILOGBNAN` with invalid. Used as `nexttoward`'s `y`, such an encoding is read as a signalling NaN. A pseudo-denormal is read as its value (Intel SDM Vol. 1 §8.2.2). |

The underflow flag of `nextafter` follows F.10.8.3: a subnormal or zero
result raises underflow and inexact even though the result is exact.

### Theorems

* `Libm.fmod_exact`, `Libm.remainder_exact`: for finite `x` and nonzero
  `y`, no flag is raised and the result is exactly `x − n·y`. They also
  give the ranges `|fmod(x, y)| < |y|` and `2 |remainder(x, y)| ≤ |y|`.
* `Libm.frexp_exact`: for a finite nonzero `x` and a format with at least
  three exponent bits (so that `1/2` is normal), no flag is raised and
  the fraction is exactly `x / 2^e`, with `1/2 ≤ |x / 2^e| < 1`.
* `Libm.scalbn_clamp`: `scalbn` at `n` equals `scalbn` at `n` clamped to
  `±(emax − emin + p + 1)`. Beyond that bound the result always overflows,
  or is always below half the smallest subnormal.
* `Libm.next_adjacent`: `Bits.next` steps to a neighbour. The result
  compares above (or below) `x`, and no non-NaN encoding lies strictly
  between them.
* The permitted predicates of `IEEEFloat/C/LibmPermitted.lean` give each
  function's result under the reference policy (`refPolicy`), up to
  `QuietRel` for NaNs; any result is permitted when an operand is a
  signalling NaN.
  - `RemquoPermitted` adds a quotient congruent to `n` modulo 8, with the
    sign of `x / y`.
  - `FrexpPermitted` adds the exponent of finite operands.
  - `IlogbPermitted` admits both of C's choices for each constant.

  `fmod_permitted` and the others prove the specification satisfies them
  at every policy with quiet NaN rules. Each C view restates them on its
  types: `X86Float.C.Double.fmod_permitted` and so on, the x87 forms with
  the hypothesis that the operands are supported encodings.

### Implementations

`IEEEFloat.Fast.Libm` computes each function on `Nat` and `Int`, with the
NaN processing passed in as arguments, and `Libm.fmod_eq_spec` and the
others prove each equal to the specification.

* Remainders work on the integer significands at the common exponent.
* Scaling clamps `n` first, then rounds with `Fast.N.round`.
* `nextafter` adds or subtracts one on the encoding.

Each C view's `…With` form has a `@[csimp]` hook to its integer
implementation. The audit route checks (`CViewCsimpCheck`,
`A64CsimpCheck`, `X87ArithCsimpCheck`, `F128CsimpCheck`) walk probes of
every entry point and find no rational code below them.

### The C views

Each view has an `fWith rm` form, which returns the flags (and the
integer result for `remquo`, `frexp` and `ilogb`), and a plain form in
round to nearest.

* x86-64: `X86Float.C.Double`, `C.Single` (at `x86Policy`) and the x87
  `C.LongDouble` (at `x87Policy`, its `fdim` through `fsub` with the
  64-bit significand).
* AArch64: `AArch64Float.C.Double`, `C.Single` (at
  `aarch64Policy Env.default`) and the binary128 `C.LongDouble` (at
  `f128Policy`).

`nexttoward` takes the target's `long double`.

### Tests

* `lake -d tests test` block `libm-tiny` runs every operand pair of three
  tiny formats, with a wider format for `nexttoward`'s `y`, and every
  `scalbn` scale within two of the clamp bound, plus `±2^40`. It compares
  with a rational model written separately from C11.
* Block `libm-kat` checks hand-derived known answers on both targets'
  views, among them the `int` and `long` extremes of the scale.
* `scripts/libm-exact-tests.sh quick x86` compares every C view function with
  the host C library through `tests/libm/exact_oracle.c` (black box), and
  checks each of the view's answers against the permitted predicates. On
  AArch64 Linux, `scripts/libm-exact-tests.sh quick a64` does the same.

The contracts are in `tests/ORACLES.md`.

## 31. x87 extended: `fscale`, `fxtract`, `fprem` and `fprem1` — `X86Float/X87/Spec/Scale.lean`, `Ref/Scale.lean`, `Fast/Scale.lean`, `X86Float/X87/Scale.lean`

The scaling and remainder instructions with every exception masked, at
precision control extended, in the four rounding controls. The sources
are the Intel SDM (325383-093US, September 2026) Vol. 2A pages `FPREM`
(pp. 3-366–3-367), `FPREM1` (pp. 3-368–3-369), `FSCALE` (pp. 3-378–3-379)
and `FXTRACT` (pp. 3-420–3-421) (their Operation sections, the flags they
list, and Tables 3-33 `FPREM`,
3-34 `FPREM1` and 3-36 `FSCALE`, whose rows are `ST(0)` and whose columns
are `ST(1)`), and Vol. 1 §4.8.3.5, §4.9 and chapter 8 for the operands,
NaNs and the status word, read beside the APM's Vol. 5 pages `FPREM`
(pp. 282–283), `FPREM1` (pp. 284–285), `FSCALE` (pp. 294–295) and
`FXTRACT` (pp. 325–326) and its Vol. 1 §6.4.4, §6.4.5 and Table 6-21
(pp. 318–319, 335). Where the SDM leaves a rule open and the APM states
it, the rule is the APM's; where neither does, the rule is the one the AMD
EPYC 9R14 shows, and is an observed rule, rows 17 to 25 of *Observed
rules* (evidence: `tests/hw/x87/observations/AuthenticAMD-0x19-0x11/scale.txt`).
The Intel Xeon 8488C (EC2 m7i) shows the same
(`tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt`: every
line after the header is the AMD report's), so these are claimed for both
machines.

### The API

| Lean (on `X87.Ext`) | Instruction | Result |
|---|---|---|
| `Ext.fscaleWith rm x y` | `fscale` | `ST(0)`: `x · 2^trunc(y)` rounded in `rm`; `ST(1)` is unchanged. Flags and `C1`. |
| `Ext.fxtractWith x` | `fxtract` | `((s, e), status)`: `s` is the new `ST(0)` (the significand), `e` the new `ST(1)` (the exponent). |
| `Ext.fpremWith x y`, `Ext.fprem1With x y` | `fprem`, `fprem1` | `ST(0)`: the partial remainder of `x` by `y`; `ST(1)` unchanged. `RemCodes`: the flags, `C1`, `C2`, and `C3`, `C0` (`none` when left unchanged). |
| `Ext.fpremNWith n`, `Ext.fprem1NWith n` | the same | With the partial-reduction choice `n : PartialN` (below) as a parameter; `fpremWith` is `fpremNWith amdPartialN`. |

Each is defined as the specification on `toBits` (`X87.fscale`,
`X87.fxtract`, `X87.fpremN`, `X87.fprem1N`) with a `@[csimp]` hook to the
fast form. Operands are read as in §25 (`reg`): an unsupported register
gives the QNaN floating-point indefinite with invalid, a pseudo-denormal is
the normal of biased exponent 1 and raises the denormal-operand flag. NaN
operands follow the x87 NaN rule of §25 (`propagate`). A canonical
subnormal or a pseudo-denormal operand raises the denormal-operand flag
unless the result is a NaN or the operation is invalid or divides by zero
(`markDE`).

The exponent of a finite nonzero value `v` is `⌊log₂ |v|⌋` (`expOf`), for
a denormal too: `fxtract` returns it, and the exponent difference `D` of
`fprem` and `fprem1` is the difference of these.

### `fscale`

The result is `ST(0) · 2^trunc(ST(1))` rounded once in the rounding
control, where `trunc` rounds toward zero (the SDM: "truncates the value
in the source operand (toward 0) to an integral value"; the APM's Vol. 1
§6.4.5, p. 319: "truncated to an integer", though its Vol. 5 page's
summary line says `rndint`, *Where the sources disagree*). Table 3-36 gives
the special operands: `±∞ · 2^(−∞)` and `±0 · 2^(+∞)` are invalid, and give
the indefinite; `±∞` with any other finite or infinite scale stays `±∞`;
a finite `ST(0)` scaled by `+∞` is `±∞`, by `−∞` is `±0`, with the sign of
`ST(0)`. Overflow, underflow and precision come from the rounding (§25:
tininess after rounding, underflow only when inexact); `C1` is set when the
result was rounded up in magnitude, an infinity included (row 25). The
invalid cases of Table 3-36 are row 23.

**Huge scales.** A finite nonzero `ST(0)` scaled by `2^n` with `|n| ≥ 2^16`
overflows or rounds as a value below half the smallest denormal, so the
fast form clamps `trunc(ST(1))` to `±2^16` (`clampScale`) and never expands
a huge `ST(1)` to an integer. `Fast.fscaleFin_clamp` proves the clamp does
not change any result (`rndX_far`: far outside the normal range the
rounding kernel does not depend on the exponent).

Checked on the AMD EPYC 9R14 and the Intel Xeon 8488C (`x87scalediff`, whose corpus holds scales
at `0`, `±1`, `±63`, `±64`, `±16383`, `±16384`, `±16445`, `±16446`,
`±16447`, `±32767`, `±32768`, `±65535`, `±65536`, `±65537`, `±100000`,
non-integral scales, scales of biased exponent 16400, 17000 and 32766, and
denormal and pseudo-denormal scales): a non-integral scale is truncated
toward zero (`2.5` scales by 4, `−2.5` by 1/4, `0.75` by 1); a denormal
scale truncates to 0 and raises `DE`; a huge positive scale (up to the
largest finite value) gives `±∞`, with the sign of `ST(0)`, with `OE PE`
and `C1` under nearest, and the largest finite value with `OE PE` toward
zero; a huge negative scale gives `±0` with `UE PE`, or the smallest
denormal with `UE PE` and `C1` when the rounding direction is away from
zero.
`fscale` of a pseudo-denormal by 0 gives the canonical normal
`0001:8000000000000001` with `DE`. The instruction pages of the SDM and
the APM call `C0`, `C2` and `C3` undefined; the machine leaves them
unchanged (row 24), and the specification does not return them.

### `fxtract`

A finite nonzero `ST(0)` of exponent `e` (`⌊log₂ |v|⌋`) gives the
significand `v / 2^e` (exponent field `3FFF`, the sign of `v`) in `ST(0)`
and `e`, as an exact x87 integer, in `ST(1)`. Both are exact, also for a
denormal and a pseudo-denormal: the denormal `0000:0000000000000005` gives
`3FFF:A000000000000000` and `−16443`; the pseudo-denormal
`0000:8000000000000001` gives `3FFF:8000000000000001` and `−16382`; both
raise `DE`. A zero gives itself and `−∞` with divide-by-zero (the SDM,
Vol. 2A p. 3-420: "If the floating-point zero-divide exception (#Z) is
masked and the source operand is zero, an exponent value of –∞ is stored
in register ST(1) and 0 with the sign of the source operand is stored in
register ST(0)"; the APM, Vol. 5 p. 325 and Vol. 1 Table 6-21, p. 335,
says the same, and the machine does it); `±∞` gives itself
and `+∞`; a NaN gives the quieted NaN in both registers, with invalid for a
signalling NaN; an unsupported register gives the indefinite twice with
invalid (row 22). `C1` is cleared; `C0`, `C2` and `C3` are left unchanged
(row 24; the SDM and the APM call them undefined).

### `fprem` and `fprem1`

Let `A = |ST(0)|`, `B = |ST(1)|` and `D = expOf ST(0) − expOf ST(1)`
(the SDM's "EXPONENT(ST(0)) – EXPONENT(ST(1))").

- **Complete reduction, `D < 64`** (`D < 0` included). `Q` is `A / B`
  truncated (`fprem`) or rounded to the nearest integer, ties to even (`fprem1`; the APM, Vol. 5
  p. 284), the result is `sign(ST(0)) · (A − Q · B)`, exact, `C2 = 0`, and
  `C0`, `C3`, `C1` are bits 2, 1 and 0 of `Q`, a magnitude (row 19). A zero
  remainder has the sign of `ST(0)`.
- **Partial reduction, `D ≥ 64`.** The SDM's pseudocode: with `N` "an
  implementation-dependent number between 32 and 63", `Q` is
  `A / B / 2^(D − N)` truncated, for both instructions, and the result is
  `sign(ST(0)) · (A − Q · B · 2^(D − N))`, exact, with `C2 = 1`. `C0`, `C3`
  and `C1` are cleared (row 20).
- **Special operands** (Tables 3-33 and 3-34). An infinite `ST(0)` or a
  zero `ST(1)` is invalid and gives the indefinite; a finite `ST(0)` with an
  infinite `ST(1)`, and a zero `ST(0)` with a nonzero `ST(1)`, give
  `ST(0)` unchanged with `C0 = C1 = C2 = C3 = 0`. A NaN result (a NaN
  operand, an invalid operation, an unsupported register) clears `C1` and
  `C2` and leaves `C0` and `C3` unchanged (`RemCodes.c3c0 = none`; row 21).

`N` is a parameter (`PartialN`, `Int → Nat`, with `PartialN.Valid`
for the SDM's range); `amdPartialN D = 32 + D mod 32` is the APM's choice
(Vol. 5 pp. 282, 284) and the test machine's (`amdPartialN_valid`; row 17).
`D` is taken between normalized exponents (row 18).

**Observation of `N`, AMD EPYC 9R14.** `scripts/x87-arith-tests.sh
observe-scale` writes the committed report
`tests/hw/x87/observations/AuthenticAMD-0x19-0x11/scale.txt` (2026-12-22,
`x87scalediff --report --n 50000 --seed 7`, nearest). Its part 2 lists the
partial cases (`C2 = 1`) of the corpus and random pairs by the residue of
`D mod 32`: 33,600 for `fprem` and 33,691 for `fprem1`, the model with
`amdPartialN` agreeing on every one, and `N` determined uniquely by the
result in 9,188 and 9,197 of them, with an example for each residue (in
the others several `N` give the same remainder, for example a zero one).
The 6,899 and 6,847 partial cases with a denormal operand agree when `D`
is taken between normalized exponents; taken between the biased exponent
fields throughout (the cutoff `D < 64`, `N` and the shift `D − N`), the
model fails 920 and 915 of them. The ordinary runs check
every residue of `D mod 32` too, and the `partialn` fault (`N = 63`) is
detected. An earlier probe (a C program with inline `fprem`/`fprem1`)
agreed, but its report is not kept and is not evidence.

**Observation of `N`, Intel Xeon 8488C.** The same command on an EC2
m7i.large, run as `OUT=tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i
scripts/x87-arith-tests.sh observe-scale` (without `OUT` it writes to
`GenuineIntel-0x6-0x8f/`, a different report set), wrote
`tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt`
(2026-12-22, the same seed and counts). Apart from its header (CPU,
microcode `0x2b000670`, kernel, glibc, compiler and the commit built) and
the CPU line of the differential part, every line is the AMD report's: the same replies to the 88 cases, the same 33,600 and
33,691 partial reductions agreeing with `amdPartialN`, the same 920 and
915 failures of the field-based `D`, and 9,681,056 differential cases with
0 failures. `amdPartialN` is named for the APM, which states the rule; the
Intel part follows it too.

**What the SDM leaves open, and the rule taken.**

| Question | SDM | APM | Rule (AMD EPYC 9R14, Intel Xeon 8488C) |
|---|---|---|---|
| `N` of the partial reduction | "implementation-dependent", 32 to 63 | `32 + (ExpDiff mod 32)` (Vol. 5 pp. 282, 284) | a parameter; `32 + D mod 32` by default (row 17) |
| `EXPONENT(·)` of a denormal in `D` | not said | not said | the normalized exponent (`expOf`), not the biased field (row 18) |
| `C0 C3 C1` of a negative quotient | "the least significant bits" of `Q` | `Quotient mod 8` | the bits of `\|Q\|` (row 19) |
| `C0 C3 C1` in the partial case | the pseudocode does not set them; the flags list says they are the quotient bits | the *Action* clears them; the code tables give the quotient bits | cleared (row 20) |
| `C0`, `C3` after a NaN result | not said | `C2` cleared for an infinite dividend or zero divisor (Vol. 1 Table 6-21) | unchanged; `C1`, `C2` cleared (row 21) |
| `fprem1`'s rounding of a tie | "the nearest integer value" | "the nearest even integer" (Vol. 5 p. 284) | ties to even (`2.5 rem 1 = 0.5`, `3.5 rem 1 = −0.5`, `5.5 rem 1 = −0.5`): specified by the APM |
| `fprem1`'s partial step | the pseudocode truncates | truncates | truncates |
| `fscale` `±∞ · 2^(−∞)`, `±0 · 2^(+∞)` | Table 3-36 marks them invalid; the `#IA` list omits them | IE for a signalling NaN or unsupported operand only | the indefinite with invalid (row 23) |
| `C0 C2 C3` after `fscale`, `fxtract` | undefined | undefined | unchanged, not returned (row 24) |
| `fxtract` of a NaN or unsupported encoding, `ST(1)` | not said | not said | the quieted NaN, or the indefinite, in both registers (row 22) |
| `fprem1` with `D < 0` | covered by `D < 64` | the *Action* skips the reduction; the description rounds to nearest even | the reduction (`0.75 rem 1 = −0.25`), as the SDM (*Where the sources disagree*) |
| a non-integral or denormal scale | truncated toward zero | truncated (Vol. 1 p. 319); `rndint` in the Vol. 5 summary line | truncated; a denormal scale is 0, with `DE` |

### Implementation and tests

The reference (`Ref/Scale.lean`) and the fast form (`Fast/Scale.lean`)
keep the specification's case splits (`fscaleCase`, `fxtractCase`,
`premCase`, which read only the integer fields) and compute the finite
branches in integers: `fscale` rounds the significand of `ST(0)` at the
exponent `qexp + trunc(ST(1))`; `fxtract` rounds the significand at
`−log₂ sig` and converts the exponent; `fprem` brings both operands to the
smaller quantum (the modulus first multiplied by `2^(D − N)` in the partial
case), divides once, rounds the quotient to nearest even for `fprem1`, and
rounds the remainder, which is below `2^65` (`remCore_lt`). The reference
rounds with `roundBitsP` at `x87Policy`, the fast form with the x87
rounding kernel `rndX`. `Ref.fscale_eq_spec`, `Ref.fxtract_eq_spec`,
`Ref.fpremN_eq_spec` and `Ref.fprem1N_eq_spec`, and `Fast.fscaleF_eq_ref`
and the rest, prove them equal for every `N`. Compiled code reaches no
rational code except the kernel's `rndSlow` (the x87 routing check).

Tests: the hardware harness `x87scalediff` (`tests/hw/x87/arith.S`,
`scripts/x87-arith-tests.sh`, part `scale`) runs each instruction with the
condition codes preset to 1 and to 0 and compares both registers left, the
six flags, the four codes and `TOP`; the known answers of block
`x87-scale-examples` of `lake -d tests test`
(`HardwareFloatTest.X87ScaleExamples`) are worked out from the rules
above. `x87scalediff --report` (`scripts/x87-arith-tests.sh observe-scale`)
writes the observation report named above. The comparison is exact only on
a CPU with a committed report (`characterized` in
`tests/HardwareFloatTest/X87ScaleDiff.lean`, matched on the vendor,
family, model and stepping of the driver's `header`): the AMD EPYC 9R14
and the Intel Xeon 8488C. On any other CPU,
such as a GitHub-hosted runner, `x87scalediff` prints a notice and leaves
out what rows 17 to 25 decide: the partial reductions and the operands
with a denormal (skipped), the codes of a NaN result and of a negative
quotient, `fxtract` of a NaN or an unsupported encoding (skipped), the
invalid `fscale` specials (skipped), `C0 C2 C3` of `fscale` and `fxtract`,
and `C1` of an inexact `fscale`. The fault-injection lines then skip
(`--require-characterized`).

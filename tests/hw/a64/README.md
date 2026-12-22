# The AArch64 hardware driver

`a64float-hw` runs single A64 floating-point instructions on supplied bit
patterns, under an explicitly loaded FPCR and FPSR, and reports the
destination and FPSR. It is the AArch64 counterpart of `tests/hw/driver.c`
and speaks the same line protocol, extended for FPCR/FPSR, so a Lean
harness can drive it the way `HardwareFloatTest/Hw.lean` drives the x86 driver.

Files: `driver.c` (protocol, feature gating, trap detection, the SIGFPE
path, the self-check), `ops.S` (one hand-written stub per instruction),
`check-encodings.sh` (disassembles the build and checks that each stub holds
the instruction its name says), and `Makefile` (builds
`tests/.lake/hw/a64float-hw`). `scripts/a64-hw-tests.sh` builds the driver, prints
the CPU and runs the self-check (and, with `ci` or `nightly`, the Lean
harness below). It needs AArch64 Linux, and any ARMv8.0
assembler: the `FEAT_FP16` and `FEAT_BF16` encodings are `.inst` words.

## Commands

One command per line on stdin, one reply line per command on stdout. Each
reply is flushed as soon as it is written, so a client can keep the driver
on a pipe and wait for each reply. Blank lines and lines starting with `#`
are ignored. Notices (CPU, missing features, trap support) go to stderr.

Every number is a complete hexadecimal token of 1 to 16 digits, without
`0x`. A command with a malformed token, too few or too many fields, or a
line over 511 characters gets `E bad-args`, and nothing runs.

```
<op> <fpcr> <a> <b> <c> [<fpsr_in> [<pre>]]
```

This runs `<op>` with FPCR := `fpcr`, FPSR := `fpsr_in` (default 0) and the
destination preloaded with `pre` (default `A5A5A5A5A5A5A5A5`). The first
five fields are the x86 driver's command, with FPCR in place of MXCSR.

- `fpcr` may set only `IOE DZE OFE UFE IXE IDE` (bits 8–12, 15), `FZ16`
  (19), `RMode` (23:22), `FZ` (24), `DN` (25) and `AHP` (26). Anything else,
  including `FIZ`, `AH` and `NEP` (bits 0–2, which the model fixes at 0), is
  rejected with `E bad-fpcr`. After the write, the driver reads FPCR back.
  `AH`, `FIZ` and `NEP` must read 0, and the control bits must read as
  written. Otherwise the reply is `E fpcr-readback <op> <fpcr_read>`.
- `fpsr_in` may set only the cumulative flags `IOC DZC OFC UFC IXC IDC`
  (`9F`) and `QC`. Anything else gives `E bad-fpsr`. A nonzero value tests
  that the instruction accumulates flags rather than replacing them.
- Operands:

  | kind | instruction as executed | result |
  |---|---|---|
  | binary | `op d0, d1, d2`: Vn = `a`, Vm = `b` | `d0` |
  | unary (`fsqrt fneg fabs`) | `op d0, d1`: Vn = `a` | `d0` |
  | fused | `op d0, d1, d2, d3`: Vn = `a`, Vm = `b`, Va = `c` (`fmadd` = c + a·b) | `d0` |
  | compare | `op d1, d2`: Vn = `a`, Vm = `b` | `NZCV` |
  | `fcvt`, `bfcvt` | `fcvt d0, s1`, `bfcvt h0, s1`: source = `a` | `d0` |
  | `scvtf`/`ucvtf` | `scvtf d0, x1`: `x1` = `a` (a `W` form reads bits 31:0) | `d0` |
  | float to integer | `fcvtzs x0, d1`: source = `a` | `x0` |

  The forms are shown with `d`, `s` and `x`. The H, S, D, W and X variants
  are analogous. Each source register is loaded with the whole 64-bit
  operand (`fmov dN, xM`), and the instruction reads its own width.
- The result is the whole 64-bit destination. For a floating-point result
  this is `d0`, so a correct H or S write shows zeros above the result.
  For an integer result it is `x0`, so a `W` write shows its
  zero-extension. For a compare it is `NZCV` as a 4-bit value (N = 8,
  Z = 4, C = 2, V = 1), preloaded from `pre & F`.

Replies:

| reply | meaning |
|---|---|
| `R <result> <fpsr>` | completed; `fpsr` is the whole FPSR read right after the instruction |
| `F <reg> <dest> <fpsr> <cause>` | a trapped exception: a SIGFPE whose `si_code` is a floating-point code and whose saved PC is the stub's instruction under test. `reg` is `v0`, `x0` or `nzcv`, and `dest` is its contents in the signal frame (the low 64 bits for `v0`). `fpsr` is from the signal frame. `cause` is the `si_code`: `inv div ovf und res unk other` |
| `U <reason> <op>` | not run, because this machine can't run it: `no-fp16`, `no-bf16`, `no-frintts`, or `traps` (a requested trap enable does not stick). A harness must count this as *not covered*, never as a pass or a mismatch |
| `E <reason> <op> ...` | rejected, or an infrastructure failure: `unknown-op`, `bad-args`, `bad-fpcr`, `bad-fpsr`, `fpcr-readback`, `fpcr-restore` (the stub did not restore the caller's FPCR/FPSR) |

The `F` reply has a fifth field, `<cause>`, which the x86 driver's reply
lacks.

Other commands:

- `cpu` gives `C cpu=<n> midr=<MIDR_EL1> implementer=.. part=... variant=.
  revision=. hwcap=.. hwcap2=.. fp=. fphp=. asimdhp=. bf16=. afp=.
  frintts=. traps=<mask>(<names>)`. `MIDR_EL1` comes from
  `/sys/devices/system/cpu/cpu<n>/regs/identification/midr_el1`, or failing
  that from the `processor : <n>` block of `/proc/cpuinfo` (where
  `CPU revision` is decimal). At startup the driver pins itself with
  `sched_setaffinity` to the CPU it is running on, `<n>`, so the MIDR
  and trap mask describe the CPU that runs every test. On a heterogeneous
  machine, choose the core type with `taskset`. If pinning fails, `cpu=-1`
  is shown with a notice, and the MIDR is cpu0's. The features come from
  `getauxval(AT_HWCAP/AT_HWCAP2)`.
- `ops` gives `O <op> ...`, every op this CPU can run.
- `traps` gives `T <mask>`, the FPCR trap enable bits that stick.
- `sweep <op> <fpcr> <start> <count> <pre> [<fpsr_in>]` runs `op` with
  `a` = `start` … `start+count-1` and `b` = `c` = 0. If the request can
  run, the driver writes the text line `S <count>` and then exactly
  `count` 16-byte little-endian records, each holding:
  - the result (or the destination at a trap), as `uint64`;
  - the FPSR, as `uint32`;
  - a status, as `uint32` (0 = ok, 1 = trap).

  The record format is the same as the x86 `sweep`, which has no `S`
  line. A request that can't run gets a single `U` or `E` line instead.
  If an FPCR readback or restore check fails part-way, the driver reports
  it on stderr and exits with status 3, so the client sees EOF before
  `count` records.
- `sweep2 <op> <fpcr> <start> <count> <pre> [<fpsr_in>]` is the same
  over operand pairs: index `i` = `start` … `start+count-1` runs `op` with
  `a` = `i & FFFF`, `b` = `(i >> 16) & FFFF` and `c` = 0, so indices
  `0` … `FFFFFFFF` are every pair of half-precision operands (the
  exhaustive binary16 pair sweeps, `scripts/a64-sweep-tests.sh`).
- `selfcheck`, or `a64float-hw --selfcheck` (which exits 1 on any
  failure), runs the known-answer cases below.

## Op names

- `<mn>_<p>`, with `p` ∈ `h s d`, for `fadd fsub fmul fdiv fnmul fsqrt
  fmadd fmsub fnmadd fnmsub fneg fabs fmin fmax fminnm fmaxnm fcmp fcmpe`.
- `fcvt_<src>2<dst>` for the six pairs of `h s d`.
- `scvtf_<w|x>2<h|s|d>` and `ucvtf_<w|x>2<h|s|d>`.
- `<mn>_<h|s|d>2<w|x>` for `fcvtzs fcvtzu fcvtns fcvtnu fcvtas fcvtau
  fcvtms fcvtmu fcvtps fcvtpu`.
- `bfcvt` (single to bfloat16).
- `<mn>_<p>`, with `p` ∈ `h s d`, for `frintn frinta frintp frintm frintz
  frinti frintx` (round to an integral value).
- `<mn>_<p>`, with `p` ∈ `s d`, for `frint32z frint32x frint64z frint64x`
  (round to an integral value in the signed 32- or 64-bit range).

That's 162 ops. The `_h` arithmetic, compares and `frint*`, the `h2w`/`h2x`
conversions and `scvtf`/`ucvtf` to `h` need `FEAT_FP16` (`HWCAP_FPHP`).
`bfcvt` needs `FEAT_BF16` (`HWCAP2_BF16`), and `frint32*`/`frint64*` need
`FEAT_FRINTTS` (`HWCAP2_FRINT`). Everything else, including every `fcvt`,
needs only `FEAT_FP`. A missing `FEAT_FP16`, `FEAT_BF16` or `FEAT_FRINTTS`
skips only its own encodings, with a notice at startup, and they are
omitted from `ops`.

`FEAT_FP` itself is a prerequisite. The first thing the driver does is
check `HWCAP_FP`. If it is absent, the driver prints a message with
`write(2)` and exits with status 2, before touching FPCR. The C library
already assumes FP/SIMD on AArch64 Linux, so the driver does not promise
to run without it. Only little-endian AArch64 is supported, and a
big-endian build fails at compile time.

## FPCR and FPSR handling

Each stub does the following, in order:
1. Saves the caller's FPCR and FPSR, and loads the operands and the
   preload.
2. Writes FPCR and issues an `ISB`, then reads FPCR back.
3. Writes FPSR.
4. Executes the instruction.
5. Reads FPSR (and `NZCV`).
6. Restores the caller's FPCR and FPSR.

Nothing runs between the FPSR write and read except the instruction under
test. The driver then checks that FPCR and FPSR are back to the caller's
values.

## Trapped exceptions

Trapping is optional in the architecture. At startup the driver installs
its SIGFPE handler and unblocks SIGFPE (a launcher may pass it blocked);
it exits if either call fails. It then writes each trap enable on its own
and keeps the ones that read back set. A command that requests a trap
enable outside that set is answered `U traps` without being run.

Where traps are supported, the handler accepts a SIGFPE as the test's
outcome only if all of these hold:
- a stub is running;
- `si_code` is one of the floating-point codes (`FPE_FLTDIV`, `OVF`,
  `UND`, `RES`, `INV`, `UNK`);
- the saved PC is that stub's `a64_<op>_insn`.

It then reads the destination and FPSR from the signal frame (the
`fpsimd_context` record and the general registers) and long-jumps back,
after which the driver restores FPCR and FPSR. Any other SIGFPE, for
example one sent with `kill` or one arriving between commands, is fatal:
a message on stderr and exit status 4, never a reply.

On Graviton4 (Neoverse V2, `MIDR_EL1` `0x410fd4f1`) no trap enable sticks,
so trapping is unsupported there, and the SIGFPE path has not yet run on
hardware. The harness checks a trap reply against the specification's
permitted trap states (`TrapPermit.allows`: destination unwritten, FPSR
gains only raised flags, and a `cause` that Linux could report for a
permitted syndrome, `unk` only when the syndrome can be IDF alone; an
OS-interface assumption, tests/ORACLES.md); `lake -d tests test` block `a64-ref` checks that rule on replies
generated from the specification under every `TrapImpl`, and the
stand-in driver's `traps-ok`/`traps-trap` modes check that trap settings
are run and checked on a machine whose enables stick, and `traps-cmp`/
`traps-cmp-bad` that a real trap reply (`fcmpe_s` under IOE or IDE) is
accepted, or rejected when its FPSR gains an unraised flag.

## Self-check

The driver has 89 known-answer cases. Each expected result and FPSR value
was worked out by hand from the Arm ARM pseudocode (DDI 0487:
`FPUnpackBase`, `FPProcessNaNs`/`FPProcessNaNs3`, `FPRoundBase`,
`FPMulAdd`, `FPMin`/`FPMinNum`, `FPCompare`, `FPToFixed`, `FPConvert`,
`FPConvertBF`) and IEEE 754-2019. A few of the derivations:

- `fadd_s 7fc00002 7f800001` gives `7fc00001`, `IOC`. The signalling NaN
  wins over a quiet NaN in the first operand, and is quieted.
- `fmadd_s` with Vn = `7f800001`, Vm = 1.0 and Va = `7fc00003` gives
  `7fc00001`, `IOC`. `FPProcessNaNs3` looks for signalling NaNs in the
  order Va, Vn, Vm before it looks for quiet ones.
- `fmadd_s 0 7f800000 7fc00003` (0 × ∞ + qNaN) gives the default NaN
  `7fc00000` and `IOC`. `FPMulAdd` replaces the quiet addend after NaN
  processing. A signalling addend, `7f800003`, gives `7fc00003`.
- `fminnm_s 7fc00002 3f800000` gives `3f800000`, with no flags.
- `fcvtzs_s2w 7fc00000` gives 0, `IOC`. `fcvtzs_d2w` of 2^40
  (`4270000000000000`) gives `7fffffff`, `IOC`.
- `fcvtzu_s2w bf000000` (−0.5) gives 0, `IXC` only. The rounded integer is
  0, which is in range, but the conversion was inexact.
- `fcvtnu_d2w 41effffffff00000` (2^32 − 0.5) gives `ffffffff`, `IOC`
  only. The value rounds to 2^32, which is out of range. `FPToFixed`
  raises inexact only when the result does not saturate.
- `fmul_s 0d800001 30800000` (2^-130 · (1 + 2^-23)) with `FZ` = 1 gives
  +0, `UFC` without `IXC`. With `FZ` = 0 it gives `00080000`, `UFC|IXC`.
- `fmadd_s` with Vn = 2^-126, Vm = −2^-26 and Va = 2^-126 gives
  `00800000`, `UFC|IXC`. The exact value 2^-126 · (1 − 2^-26) is tiny
  before rounding and rounds up to the minimum normal. With tininess
  detected after rounding (as on x86) it would give only `IXC`.
- `fadd_s 7f800001 3f800000` under `DN` = 1 gives `7fc00000`, `IOC`.
  `fnmul_s 7fc00002 3f800000` under `DN` = 1 gives `ffc00000`, because the
  negation happens after NaN processing.
- `fneg_s 7f800001` gives `ff800001`, with no flags. Only the sign
  changes, under `DN` too.
- `fcvt_s2h 7fc00000` under `AHP` = 1 gives `0000`, `IOC`. `ffc00001`
  gives `8000`, `IOC`, with `DN` set or not.

The rest cover:
- the two-operand NaN order at H, S and D;
- the fused sign changes (`fmsub` negates Vn, `fnmadd` negates Va);
- the rounding conversions (`fcvtns`/`fcvtas` of 2.5, `fcvtms`/`fcvtps` of
  −2.5) and both signed bounds;
- `FZ16` (input flush without `IDC`), `FZ` not flushing half, and `fcvt`
  ignoring `FZ16`;
- `fcmp` under `FZ`;
- `AHP` infinity and the finite exponent 31;
- NaN widening and narrowing in `fcvt`;
- the `NZCV` encodings, and `fcmp` against `fcmpe` on a quiet NaN;
- `scvtf`/`ucvtf` rounding and overflow to half;
- `bfcvt` ties and NaN;
- `fsqrt(−0)`;
- overflow in RN and RZ;
- `x − x` in RM;
- `fnmul` in RP (rounded, then negated);
- FPSR accumulation;
- four trap cases;
- the restoration of a nonzero caller state (case 89).

A trap case expects a trap that leaves the preloaded destination and
reports the expected `si_code`: `FPE_FLTDIV` for the divide-by-zero case
and `FPE_FLTINV` for the two invalid cases. It is reported `UNSUPPORTED`,
not `PASS`, where its trap enables don't stick.

Case 89 checks that the caller's state survives. It sets the caller's
FPCR to RZ, `FZ`, `DN`, `AHP` and (with `FEAT_FP16`) `FZ16`, and the
caller's FPSR to all six flags and `QC`. It then runs `fadd_s 3f800001
33800000` with FPCR = 0 and FPSR = 0. This sum is a tie: it gives
`3f800002` with `IXC` in RN, but `3f800001` under the caller's RZ. The
case checks that result, and that the caller's FPCR and FPSR are unchanged
afterwards.

Output: one line per case, `K PASS|FAIL|SKIP|UNSUPPORTED <n> <what>: <op>
fpcr=.. a=.. b=.. c=.. fpsr_in=.. -> <reply>[, expected <reply>]`, then
`K summary pass=.. fail=.. skip=.. unsupported=.. total=..`. `SKIP` means
a required feature is missing.

## The Lean harness

`lake -d tests exe a64hwdiff` (`tests/HardwareFloatTest/A64HwDiff.lean`) drives the
driver in batches and compares every reply with a Lean model: `ref` (the
reference implementation, the default), `spec`, `api` (the compiled public
API), `host` (Lean `Float`/`Float32` on the machine) or `kat` (the
self-check's known answers, the docs/SPEC.md §18 bit examples and
operand-swapped twins). Options: `--model`, `--n` (random inputs per op and
setting), `--seed`, `--ops a,b,…`, `--envs default,rp,…|all|traps` (named FPCR
settings; `all` is the 64 settings that need no trap support, each `RMode`
with each combination of `FZ`, `FZ16`, `DN`, `AHP`, named like
`rz-fz-dn-ahp`; `traps` is the trap grid built from the enables that stick: every
combination of them with `FZ`, `FZ16`, `DN`, `AHP` and RN/RZ; exit 77 with
`SKIP` where none sticks), `--no-corpus`,
`--no-fpsr-in`, `--batch`, `--jobs` (cells run at once; default the CPU
count), `--driver`, `--fault`, `--quiet`.
`scripts/a64-hw-tests.sh ci|nightly` runs it after the checks above; the
oracle contract is in `tests/ORACLES.md` (*AArch64 hardware*).

`tests/hw/a64/fixture-driver.py` is a stand-in driver for any machine (two
sign-bit ops, with selectable defects), used by
`scripts/a64hwdiff-fixture-test.sh` to check the harness's coverage rules.

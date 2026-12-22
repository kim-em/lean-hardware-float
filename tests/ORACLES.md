# Oracle contracts

Each oracle used by the test suite checks only the parts of an outcome
listed here.  A blank cell means *not checked by that oracle*; a harness
must never report agreement on something it did not compare.

Behaviour specific to the x86 profile — NaN payloads, the integer
indefinite value, SSE `min`/`max` operand forwarding and the
`comis*`/`ucomis*` flag triple — is checked **only against hardware**.
binary16 and bfloat16 have no SSE arithmetic; there the NaN rules are
checked against the `tests/half` oracle, whose hardware part runs them
through the binary32 SSE instructions and F16C.

The AArch64 column says how each oracle applies to the A64 profile.  Its
architecture-specific behaviour (NaN selection and payloads, the default
NaN, saturated integers, `fmin`/`fminnm`, `NZCV`, `AHP`, flushing and
tininess) is checked only against AArch64 hardware: the row *Hardware,
AArch64* below, whose cells read as for the x86 row with A64 registers.

| Oracle | Result bits (non-NaN) | NaN payloads | Zero signs | Sticky flags | Integer indefinite | `comis*`/`ucomis*` ZF/PF/CF | Fault outcome | Environments | AArch64 | x87 status word (`C0 C1 C2 C3`) |
|---|---|---|---|---|---|---|---|---|---|---|
| Hardware (`tests/hw`, real instructions) | yes | yes | yes | all six | yes | yes (and OF/SF/AF = 0) | yes: trap taken, destination unwritten, MXCSR at fault | every MXCSR setting | n/a (x86 instructions); see *Hardware, AArch64* | n/a |
| Hardware, consumer sequences (`tests/hw/seq.S`, `seqdiff`) | yes, against the Lean sequence (`X86Float/Consumer`) | yes | yes | all six, against the Lean sequence | yes | n/a | | the four rounding-control settings, masked, no FTZ/DAZ | n/a: these are x86 sequences; on A64 most C operations are one instruction (row *Core C contract on the AArch64 C view*) | n/a |
| Known answers (`katModel`, hand-derived from the SDM) | yes | yes | yes | all six | yes | yes | yes: trap taken, destination (including RFLAGS) unwritten, flags at fault | default, unmask-ie, ftz, ftz-unmask-ue (only the listed cases) | n/a (SDM cases); the A64 known answers are the driver self-check, `a64float-hw --selfcheck`, hand-derived from the Arm ARM (see *AArch64 hardware* below) | n/a |
| Hardware, AArch64 (`tests/hw/a64`, real A64 instructions) | yes | yes | yes | all six cumulative flags (`IOC DZC OFC UFC IXC IDC`), as accumulated onto a supplied starting FPSR | yes: the saturated integer, and the zero-extension of a `W` write | `NZCV` of `fcmp`/`fcmpe` (in place of the x86 triple) | yes, where the FPCR trap enables stick: trap taken, destination (`v0`, `x0` or `NZCV`) unwritten, FPSR at the trap; otherwise reported as unsupported, never as a pass | every FPCR setting of `RMode FZ FZ16 DN AHP` and the trap enables, with `AH FIZ NEP` = 0 | yes: the hardware oracle for AArch64 (Integer column: saturated values; flags column: FPSR; comparison column: `NZCV`) | n/a |
| Host model (`hostModel`, Lean `Float`/`Float32`) | yes | | yes | | | | | default MXCSR only | yes, on AArch64 hardware (`a64hwdiff --model host`): `fadd fsub fmul fdiv fsqrt` at S and D, `fcvt` S↔D, `scvtf`/`ucvtf` to S and D; FPCR = 0, non-NaN result bits only | n/a |
| Native path against hardware (`nativeModel`, `hwdiff --model native`, and `seqdiff` for the unsigned conversions: the default-rounding API compiled to core `Float`/`Float32`, with the integer fallback) | yes | yes | yes | | | | | MXCSR control bits `0x1F80`, any sticky bits | yes, on AArch64 hardware (`a64hwdiff --model native`): `fadd fsub fmul fdiv fsqrt fmadd ucvtf scvtf fcvtzs fcvtzu` at S and D; FPCR = 0, any FPSR, the whole result | n/a |
| Native path against the integer implementation (`lake -d tests test` block `native`) | yes | yes | yes | | n/a | n/a | | default only (round to nearest even) | yes: the A64 `F32`/`F64` arithmetic, integer conversions and C view, against the `…With .nearestEven` forms, on whichever host runs `lake -d tests test` | n/a |
| Core `Float` statements (`lake -d tests test` block `core-float`: the bridge theorems run on compiled `Float`/`Float32`) | yes, after mapping every NaN to the canonical one | no (core has one NaN) | yes | core has none; on the library side, the denormal and invalid flags of the neutral `minimum`, `maximum` and `…Number` operations at both widths | the saturated or in-range value each statement fixes | n/a | | default only | yes: the A64 statements (arithmetic, `madd`, comparisons, sign operations, the `fmin` family and the integer conversions), on whichever host runs `lake -d tests test` | n/a |
| Field reading (`CoreTypes.fieldRead`; `lake -d tests test` block `core-types`) | yes: compiled `decode` against it; `encode` only as the round trip `encode (decode b) = b`; core's `unpack`/`pack` on non-NaN encodings | yes | yes | n/a (no flags) | n/a | n/a | | n/a (no environment) | n/a: the encoding layer is architecture-neutral | n/a |
| Specification, tiny formats (exhaustive; rounding to an integral value: `Spec.roundIntegral` and the kernel `Fast.roundIntegralN` against `TinyOracle.roundIntegral`, blocks `roundInt`, `roundIntN`, every tiny format with an integral binade and binary16) | yes | yes | yes | all six | n/a | n/a | | all rounding modes | yes: `lake -d tests test` block `a64-tiny`, under the AArch64 policy (tininess before rounding, flushing, `DN`) | n/a |
| Explicit-integer-bit encodings, tiny formats (exhaustive; `lake -d tests test` block `x87-tiny`: a field reading and a rational rounding oracle) | yes: `xdecode`/`xencode`, the class, the fields, `operand` and `toRat?` of every pattern, and x87-style loads and stores between tiny explicit and tiny IEEE formats | yes (SDM quieting and truncation; the default NaN) | yes | all six | n/a | n/a | | the four x87 rounding modes | n/a: x87 only | n/a |
| A64 `bfcvt` oracle (`A64BFOracle.lean`, the Arm ARM `FPConvertBF` on natural numbers; `lake -d tests test` block `a64-bfcvt`, `a64bfcvt spec`, `a64bfcvt hw`) | yes | yes (`FPConvertNaN`, default NaN) | yes | all six cumulative flags in the A64 FPSR layout (`IOC OFC UFC IXC IDC`; `DZC` never raised) | n/a | n/a | yes (spec mode): the trap reported (first enabled exception in pseudocode order) and the FPSR written, for the default `TrapImpl` | every FPCR value of `RMode FZ FZ16 DN AHP` and the trap enables | yes: the A64-only bfloat16 operation | n/a |
| Core C contract on the AArch64 C view (`lake -d tests test` block `a64-c`, decidable `IEEEFloat.C.*Permitted`) | yes, against the target-independent reference (round to nearest) | no: any quiet NaN where the reference is a NaN | yes (either zero for an `fmin`/`fmax` zero tie) | `fmin`/`fmax`: only invalid, and only for a signalling NaN (`MinMaxFlagsOK`); Annex F conversions to integers: invalid exactly when out of range, no inexact for an integral operand, no divide-by-zero, overflow, underflow; integer to floating: every flag equal to the reference `Spec.ofInt refPolicy` (API forms) | the value only where the conversion is defined (any value with invalid otherwise) | n/a | | FPCR = 0; integer to floating through the API also with `RMode` RP, RM, RZ and `FZ`, `FZ16`, `UFE`, `DN` set | yes: the C view on A64 (`AArch64Float.C`), compiled | n/a |
| Berkeley TestFloat (`testfloat_gen`) | yes; also the x87 `extF80` conversions (`X86Float.X87.Ext` `ofF32With ofF64With toF32With toF64With ofIntWith ofInt32 ofInt64 ofUInt64 cvt32With cvt64With cvtt32With cvtt64With` and the specification forms), and the `extF80` arithmetic and comparisons (`add sub mul div sqrt` against `X87.Ext.arithWith`/`X87.Ext.sqrtWith`, `eq le lt eq_signaling le_quiet lt_quiet` against `X87.Ext.cmpPredWith`, each also against the reversed form or the instruction's condition codes), canonical operands only: non-canonical `extF80` operands are excluded and counted (`excluded=`), and checked against hardware | excluded (a NaN must be a NaN) | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag, no x87 `C1`; invalid of fma `±0 × ±∞ + qNaN` excluded) | excluded (invalid must give `toInt? = none`, or invalid from `fist`/`fisttp`) | | | all rounding modes and round-to-odd; tininess after rounding; `extF80` at rounding precision 80 in the four x87 modes (`near_even min max minMag`), conversions to integer in each; `extF80_add sub mul div sqrt` also at rounding precision 32 and 64 (`-precision32`, `-precision64`) against `X87.Ext.arithEnv`/`X87.Ext.sqrtEnv` under a control word of precision control single or double with every exception masked | yes: `testfloat --arch a64 [--model ref]` (`--model ref` is rejected without `--arch a64`, as for `refcheck`), `-tininessbefore`; the four `RMode` settings (no round-to-odd), float-to-integer in each conversion's own rounding; invalid of `0 × ∞ + qNaN` compared (A64 raises it); IDC and `NZCV` not compared | n/a |
| Reference libraries (softfloat-lean-code, FloatLib; one oracle) | yes (a NaN must be matched by a NaN) | | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag; FloatLib: invalid of fma `±0 × ±∞ + qNaN` excluded) | excluded | | | the four rounding-control settings, masked, no FTZ/DAZ | yes: `refcheck --arch a64 [--model ref]`, the four `RMode` settings with `FZ DN AHP` clear; softfloat-lean-code with an AArch64 specialization (tininess before rounding, invalid for `0 × ∞ + qNaN`); FloatLib with UFC not compared (it detects tininess after rounding) | n/a |
| `strtod`/`strtof` (literal parsing, `tests/literals`) | yes | n/a | yes | overflow, underflow, inexact | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | not run on AArch64 yet | n/a |
| glibc `printf("%.*e")` + `strtod`/`strtof` (printing, `tests/literals/shortest_oracle.c`) | digit count of the shortest decimal; the decimal's value when glibc's nearest `k`-digit decimal reads back; read-back bits of our decimal and hex strings | n/a (NaN form checked by our own parser only) | yes | n/a | n/a | n/a | | nearest (printf also in up/down to get the grid neighbours) | not run on AArch64 yet | n/a |
| glibc `strtold` (x87 `long double` literal parsing, `tests/literals/strtold_oracle.c`, `littest x87`) | yes: the 80-bit pattern | n/a | yes | invalid, div-by-zero, overflow, underflow, inexact | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | n/a: `long double` is binary128 there; the oracle exits 5 and `littest x87` skips | n/a |
| glibc `printf("%La")`, `printf("%.*Le")` + `strtold` (x87 printing, `shortest_oracle.c` type `l`, `printtest --x87`) | digit count of the shortest decimal; the decimal's value when glibc's nearest `k`-digit decimal reads back; the exact value of `%La` against our hex string; `strtold` read-back of our decimal and hex strings | n/a (NaN and raw forms checked by our own parser only) | yes | n/a | n/a | n/a | | `%La` in all four modes; `%.*Le` neighbours in down, toward zero, up; `strtold` nearest | n/a: x87 only | n/a |
| glibc binary128 parsing: `strtold` where `long double` is binary128 (AArch64), `strtof128` elsewhere (x86-64) (`tests/literals/strtof128_oracle.c`, `littest f128`) | yes: the 128-bit pattern | n/a | yes | invalid, div-by-zero, overflow, underflow, inexact; with `strtof128`, UE may be clear where ours is set for an inexact result of magnitude exactly 2^-16382 whose exact input (its rational value) is below 2^-16382 (glibc on x86-64 detects tininess after rounding, binary128 on AArch64 before; known answers `exemptionCases`): counted and reported, no other flag difference allowed; with `strtold` everything enforced | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | yes: `strtold` (run on a Graviton4, glibc 2.34); on x86-64 `strtof128` | n/a |
| glibc binary128 printing: `printf("%La")`, `printf("%.*Le")` + `strtold` (AArch64), `strfromf128` (`%a`, `%.Ne`) + `strtof128` elsewhere (`shortest_oracle.c` type `q`, `printtest --f128`) | digit count of the shortest decimal; the decimal's value when glibc's nearest `k`-digit decimal reads back; `%La` string equal to our hex string and of the same exact value; glibc read-back of our decimal and hex strings | n/a (NaN forms checked by our own parser only) | yes | n/a | n/a | n/a | | `%La` in all four modes; `%.Ne` neighbours in down, toward zero, up; parse nearest | yes: `long double` there; on this host `_Float128` | n/a |
| glibc `strtod`, `strtof`, `strtold` as C library functions (`littest strtod`: the whole C11 7.22.1.3 grammar through `X86Float.C.strtod…`/`AArch64Float.C.strtod…`; the oracles of `tests/literals`) | yes: the result pattern (x87 80 bits, binary128 128 bits) | yes: `NAN(n-char-sequence)` payloads | yes | invalid, div-by-zero, overflow, underflow, inexact, and `errno == ERANGE`; also the end pointer | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | yes: on AArch64 the A64 entry points against `strtod`, `strtof` and binary128 `strtold`; on either host the A64 entry points against the x86 ones in process | n/a |
| glibc `snprintf` (`printf` conversions `%a %A %e %E %f %F %g %G` with flags, width and precision; `tests/literals/printf_oracle.c`, `printtest printf`) | yes: the whole output string, against `X86Float.C.format…` and `AArch64Float.C.formatLongDouble…` | no payload is printed; the sign bit is compared | yes | n/a (printing raises no flags) | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | yes: on AArch64, `d` and `f` through `AArch64Float.C.format…` and binary128 `long double` with every flag, against `snprintf("%L…")`; on x86-64 binary128 only through `strfromf128` (`%[.precision]conv`) | n/a |
| binary16/bfloat16 oracle (`tests/half`): A, integer arithmetic, compared with `Ref`/`Spec` and the compiled API | yes | yes (SSE rules at the format) | yes | all six | n/a | n/a | | all six modes | not run on AArch64 yet | n/a |
| … B, host instructions (F16C, SSE, AVX512-BF16), compared with A | yes | yes | yes | binary16: all six (DE by rule); bfloat16: invalid, denormal, div-by-zero | n/a | n/a | | the four SSE modes | not run on AArch64 yet | n/a |
| C compiler's `__int128` conversions (`tests/int128`, `lake -d tests exe int128oracle`): `(float)`/`(double)` of `__int128` and `unsigned __int128`, against `F32`/`F64` `ofInt128With`/`ofUInt128With` | yes | n/a | yes | invalid, div-by-zero, overflow, underflow, inexact | n/a | n/a | | nearest, up, down, toward zero (`fesetround`) | not run on AArch64 yet; the A64 128-bit conversions are checked against `Ref` in `lake -d tests test` block `int128` | n/a |
| Hardware, x87 (`tests/hw/x87`, real x87 instructions, `x87hwdiff`) | yes: the whole result at its memory width (80 bits for register results, raw: non-canonical encodings are compared as stored) | yes | yes | all six (`IE DE ZE OE UE PE`, status-word bits 0–5), and `SF` = `ES` = 0 | yes: `fist`, `fistp`, `fisttp` at 16, 32 and 64 bits; `toInt128?`/`toUInt128?` against the C compiler's conversions where C defines them | n/a (no `fcomi`/`fucomi` in this harness) | | the four rounding controls with every exception masked and precision control extended (`0x037F 0x077F 0x0B7F 0x0F7F`) | n/a (x86 instructions) | `C1` (bit 9) for every op; `C3 C2 C0` (bits 14, 10, 8) for `fxam`, not compared for the other ops (undefined there); `TOP` (bits 11–13) not compared |
| … exhaustive sweeps (`x87hwdiff sweep`: `fld m32fp`, `fild m32int`) | yes, all 2^32 operands | yes | yes | all six, and `SF` = `ES` = 0 | n/a | n/a | | `0x037F` | n/a | `C1` (bit 9) |
| Hardware, x87 arithmetic and comparisons (`tests/hw/x87/arith.S`, `x87arithdiff`) | yes: every register left on the stack, raw 80 bits (the result and the untouched operand register), for every encoded form of `fadd fsub fsubr fmul fdiv fdivr` (`ST(0),ST(i)`, `ST(i),ST(0)`, popping, `m32fp`, `m64fp`, `m16int`, `m32int`), `fsqrt` and `frndint`; the operands left by every comparison | yes | yes | all six, and `SF` = `ES` = 0 | n/a | yes: `ZF PF CF` of `fcomi`/`fcomip`/`fucomi`/`fucomip`, and `OF SF AF` = 0 | | the four rounding controls, masked, precision control extended (`frndint` also single and double, `--family round`) | n/a (x86 instructions) | `C1` for every op, with `C1` preset to 1 before the instruction (except the `fcomi` family, preset 0, which leaves it unchanged; see the notes); `C3 C2 C0` for the comparisons (`fcomi` family: left as preset, `1 0 1`); not compared after arithmetic; `TOP` (bits 11–13) after the instruction, against the registers the form leaves (one fewer per pop), and after the stub's stores the tag word `0xFFFF` and `TOP` = 0 |
| … `C1` check (`x87arithdiff --family vendor`: `fcomi_c1`, `fcomip_c1`, `fucomi_c1`, `fucomip_c1`) | yes, as above | yes | yes | all six | n/a | yes, as above | | as above | n/a | `C1` preset to 1 must stay 1, on every vendor (the vendor `cpuid` gives is printed); `C3 C2 C0` left as preset; `TOP` as above |
| … consumer sequences (`x87arithdiff --family seq`: `uint64 → long double`, GCC's and Clang's `long double → uint64`, truncation by the rounding control and `fistp` at 16, 32, 64 bits) | yes: against the composed instruction models, which must equal `X87.Ext.ofUInt64`, `X87.Ext.toUInt64?` (where `some`) and `X87.Ext.cvtt16With`/`cvtt32With`/`cvtt64With` | yes | yes | all six, against the composed models (`fisttp`'s for the truncation) | yes (`fist`/`fisttp` indefinite inside the sequences) | n/a | | the four rounding controls, masked | n/a | `C1` (preset to 1) |
| glibc `fmal`, `sqrtl` (x87 `long double`, `x87arithdiff --family lib`; black box) | yes, canonical operands only; against `X87.Ext.fmaWith` and `X87.Ext.sqrtWith` | excluded (a NaN must be a NaN) | yes | invalid, div-by-zero, overflow, underflow, inexact (no denormal-operand flag; `fmal`: invalid of `±0 × ±∞ + qNaN` not compared) | n/a | n/a | | nearest, down, up, toward zero (x87 control word and `fesetround`) | not run on AArch64 (there `long double` is binary128) | not compared |
| C library rounding functions (`tests/libm/round_oracle.c`, `libmround`; black box, under `fesetround`) | yes: `rint nearbyint trunc floor ceil round roundeven` and `lrint llrint` at `float`, `double` and `long double` (x87 on x86-64, binary128 on AArch64), against the C views `X86Float.C`/`AArch64Float.C` `…With rm`; the library's answer and the view's answer are each checked against the contract `RoundPermitted`/`LrintPermitted` and must agree | excluded (a NaN must be a NaN, for both) | yes | invalid, div-by-zero, overflow, underflow, inexact (`fetestexcept`), for both answers against the contract; where C leaves inexact open (`trunc floor ceil round` on a non-integral operand) a difference is reported as an open choice, not a failure; `roundeven` must not raise inexact | `lrint`/`llrint` out of range: the value is unspecified in C, reported as an open choice; both answers must raise invalid exactly there | yes: `--fault` on the library's answers, `--fault-view` on the view's (lines `libm-round`, `libm-round-view`) | | nearest, down, up, toward zero | yes: the same oracle on an AArch64 host (`scripts/libm-tests.sh`, also in the `hardware-a64` CI job), with the A64 C view and the binary128 `long double` | not compared |
| Hardware, x87 `fscale`, `fxtract`, `fprem`, `fprem1` (`tests/hw/x87/arith.S`, `x87scalediff`) | yes: both registers left on the stack, raw 80 bits (`fscale`, `fprem`, `fprem1`: the result and the untouched `ST(1)`; `fxtract`: the significand and the exponent) | yes | yes | all six, and `SF` = `ES` = 0 | n/a | n/a | | the four rounding controls, masked, precision control extended | n/a (x86 instructions) | all four, each op run with `C3 C2 C1 C0` preset to 1 and to 0: `C1` everywhere; `C2` and the quotient bits `C0 C3 C1` of `fprem`/`fprem1`, and `C0`, `C3` left unchanged after a NaN result; `C0 C2 C3` left unchanged by `fscale` and `fxtract`; `TOP` after the instruction (two registers) and the empty stack after the stores; `--observe-n` lists the values of `N` each partial reduction allows |
| Hardware, x87 under the full control word (`tests/hw/x87/exec.S`, `x87execdiff`) | yes: against the `X87.Ext.…Env` functions of `X86Float/X87/APIEnv.lean` in the environment `{ cw, sw := preset }`: the destination written or not (registers preloaded with a signalling-NaN sentinel, memory with a sentinel of its width) and its raw bits, and the other register, for every encoded form of `fadd fsub fsubr fmul fdiv fdivr`, `fsqrt`, `frndint`, `fchs fabs`, `fld m32fp/m64fp/m80fp`, `fild`, `fst`/`fstp m32fp/m64fp`, `fstp m80fp`, `fist`/`fistp`/`fisttp`; the operands left by every comparison | yes | yes | all six, accumulated onto a preset of masked flags | yes (the stores at 16, 32, 64 bits) | yes: `ZF PF CF` of the `fcomi` family, preset `1 1 0` so an unwritten update is seen, and `OF SF AF` = 0 when written | yes: `SIGFPE` at the stub's `fwait` exactly when the model sets `ES`, the signal context's x87 state equal to the stub's `fxsave` image; destination unwritten and no pop on unmasked `IE`, `ZE`, `DE` (except `fld`), memory `OE`/`UE`; the rebiased register result on unmasked `OE`/`UE` | precision control single, double, extended × the four rounding controls × all masked, each of the six unmasked, all unmasked, `DE+ZE`, `OE+UE`, `OE+PE`, `UE+PE`, `IE+DE` (156 control words); a random preset status word per case (`C0`–`C3`, masked flags); a preset with a pending fault (or a reserved `PC = 01`, `--pcs reserved`) is not specified: decided from the control word and preset alone, counted as a skip and not run, and the model must give `none` there; `none` for any other case is a failure | n/a (x86 instructions) | every bit, `ES` and `B` included: `C1`, `C3 C2 C0` (written by the comparisons and `fxam`, otherwise left as preset); `TOP` against the registers the form leaves (pops when the model pops, the loads push when they write), and the abridged tag word |
| binary128 runtime, AArch64 (`tests/f128`, `long double`: libgcc's soft-float routines, glibc's `sqrtl`/`fmal`; `f128diff --target a64`) | yes | yes | yes | invalid, div-by-zero, overflow, underflow, inexact, and `IDC`, which must stay clear | yes: the saturated integer of C's truncating casts (`saturateSign`, NaNs by their sign) at 32, 64 and 128 bits | n/a (comparisons are C's `== != < <= > >=`, the C99 quiet macros and `isunordered`, as 0 or 1) | n/a (no traps) | the four FPCR rounding modes; each case also with `FPCR.FZ` and `FPCR.DN` set (`--fpcr`, default `0,3000000`), which must change nothing | yes: the oracle for the whole binary128 outcome (`AArch64Float.F128`) | n/a |
| binary128 `__float128`, x86-64 (`tests/f128`, libgcc and glibc's `sqrtf128`/`fmaf128`; `f128diff --target x86`) | yes | no: a NaN must be a NaN (`__float128` chooses a NaN by significand; its default NaN is `0xFFFF_8000_…`) | yes | invalid, div-by-zero, overflow, inexact; not underflow (tininess after rounding) | yes: the saturated integer (agrees with the AArch64 runtime on every calibration vector) | n/a (as above) | n/a | the four rounding modes (`fesetround`); no FPCR; `tof16`/`fromf16` unavailable (`U no-f16`: no `_Float16`), counted as `unavailable=` and not covered | yes: an extra check of `AArch64Float.F128` | n/a |
| Calibration recordings (`tests/f128/obs`, lake -d tests test block `f128-obs`) | yes: the specification reproduces the Graviton4 recording | yes | yes | all six as recorded (`IDC` clear) | yes | n/a | n/a | the four rounding modes; the `FZ`/`DN` vectors | yes: the observation runs from which the binary128 policy was written; the x86-64 recording may differ only in NaN results, underflow, `no-f16` and `bad-fpcr`, and each of these differences must occur | n/a |
| binary128 known answers (lake -d tests test block `f128-kat`, hand-derived from IEEE 754-2019 and the stated policy) | yes | yes: NaN selection of 1, 2 and 3 operands, both default NaNs, NaN conversions | yes | all six | yes: `saturateSign` on NaNs, infinities and out-of-range values | n/a | n/a | the four rounding modes | yes: `AArch64Float.F128` (API and specification) | n/a |
| Berkeley TestFloat `f128` (`testfloat --arch f128 [--model api\|spec]`) | yes | excluded (a NaN must be a NaN) | yes | invalid, div-by-zero, overflow, underflow, inexact; invalid of `0 × ∞ + qNaN` compared (the policy raises it, as SoftFloat does) | excluded (invalid must give invalid; the saturated integer is not compared) | n/a | n/a | `-tininessbefore`; the four FPCR rounding modes; `f128_to_i32 i64 ui32 ui64` in `minMag` only (C's casts) | yes: `AArch64Float.F128` | n/a |
| binary128 fast path against `Ref` (lake -d tests test blocks `f128-fast`, `f128-divsqrt`: the `Nat` kernels and the compiled `AArch64Float.F128` API) | yes | yes | yes | all six | yes: the saturated integer | n/a | n/a | the four FPCR rounding modes on edge, structured and random operands; the kernels exhaustively on tiny formats, and the division and square-root kernels in all six rounding modes, round to odd included | yes: `AArch64Float.F128`, compiled | n/a |
| Core C contract on the `long double` C view (lake -d tests test block `f128-c`, decidable `IEEEFloat.C.*Permitted` at binary128) | yes, against the target-independent reference | no: any quiet NaN where the reference is a NaN | yes (either zero for an `fmin`/`fmax` zero tie) | as for *Core C contract on the AArch64 C view* | the value only where the conversion is defined | n/a | n/a | the four rounding modes | yes: `AArch64Float.C.LongDouble`, compiled | n/a |
| Exact library functions, tiny formats (exhaustive; `lake -d tests test` block `libm-tiny`: a rational model written from C11 7.12 and F.10, independent of `IEEEFloat/C/LibmSpec.lean`) | yes: `fmod`, `remainder`, `remquo` (and its quotient), `frexp` (and its exponent), `scalbn` (every `n` within two of the clamp bound `emax − emin + p + 1`, and `±2^40`), `ilogb`, `logb`, `nextafter`, `nexttoward` (a wider `y` format), `fdim`, on `IEEEFloat.Fast.Libm` | yes, at the x86 NaN rules | yes | invalid, div-by-zero, overflow, underflow, inexact | n/a | n/a | | all rounding modes (`scalbn`, `fdim`) | the implementations are format- and policy-generic; the A64 view is checked by `libm-kat` and the C library run | n/a |
| Exact library functions, known answers (`lake -d tests test` block `libm-kat`, hand-derived from C11 7.12, F.10 and IEEE 754-2019) | yes, including `ldexp` and `scalbn` at `INT_MIN` and `INT_MAX` and `scalbln` at `INT64_MIN` and `INT64_MAX` for each type | yes: the default NaN, quieting, x86 first-operand selection | yes | invalid, div-by-zero, overflow, underflow, inexact | `ilogb`: `INT_MAX`, `FP_ILOGB0`, `FP_ILOGBNAN` | n/a | | the four rounding modes where the function rounds | yes: `AArch64Float.C.Double` and `C.LongDouble` (binary128) | x87 `long double`: values and unsupported encodings |
| C library, exact functions (`tests/libm/exact_oracle.c`, `libmoracle`, `scripts/libm-exact-tests.sh`; black box) | yes, against each C view's `…With` form; and each of the view's answers against the Annex F contract (`IEEEFloat.C.*Permitted`; Notes) | compared and counted, not failed (C leaves the payload open; Notes) | yes, except `remainder` zeros in directed modes (Notes) | invalid, div-by-zero, overflow, underflow, inexact, as `fetestexcept` reports them | `ilogb` results and `FP_ILOGB0`/`FP_ILOGBNAN`; `remquo`: the low three quotient bits; `frexp`: the exponent of finite values | n/a | | the four rounding modes (`fesetround`) | yes: `scripts/libm-exact-tests.sh quick a64` and fault line `libm-a64` on AArch64 Linux, binary128 `long double` (run on AWS Graviton4; STATUS.md) | canonical operands compared; non-canonical encodings counted (Notes) |

Notes:

* **C library, exact functions.** The driver (`tests/libm/exact_oracle.c`,
  built with `-frounding-math -fno-builtin`) calls one function per line in
  the requested rounding mode, after `feclearexcept(FE_ALL_EXCEPT)`, and
  prints the result's bits, `fetestexcept` and any integer result. It
  first reports `LDBL_MANT_DIG`, `FP_ILOGB0` and `FP_ILOGBNAN`; the harness
  stops unless `long double` is the target's, and compares `ilogb` of
  zeros and NaNs with the view's `ilogbConsts`. Where C leaves the
  result open, the harness counts agreement and disagreement and does not
  fail: the payload of a NaN result (glibc's `nextafter` returns `y`'s NaN
  where the library returns `x`'s, quieted), the flags of a signalling NaN
  operand, `remquo`'s quotient beyond its low three bits (C11 7.12.10.3
  ¶2 fixes only those, and their sign: a nonzero host quotient without
  the sign of `x / y` fails, whatever its low three bits), and `frexp`'s exponent for an
  infinity or a NaN (7.12.6.4 ¶3 leaves it unspecified). Two deviations are
  reported rather than failed: glibc's `remainderf` returns `-0` for some
  exact zero results of a positive `x` in round toward negative (IEEE
  754-2019 §5.3.1 gives a zero remainder the sign of `x`); and glibc reads
  x87 pseudo-denormals and unnormals as numbers, where the x87 arithmetic
  and this library give the indefinite with invalid for an unnormal.
  Separately from the C library, every answer of the view is checked
  against the contract the views are proved to meet
  (`IEEEFloat.C.FmodPermitted` and the others): the result bits, `remquo`'s
  low three quotient bits with their sign when they are nonzero (for a
  finite `x` and an infinite `y`, a multiple of 8 with the sign of the zero
  `x / y`), the
  `frexp` exponent of finite values, and `ilogb`. That contract states no
  exceptions, and states `ldexp`, `scalbn`, `scalbln` and `fdim` in round to
  nearest only, so those are not checked in the other modes; nor are x87
  operands that are not supported encodings. A violation is a failure.
  `libmoracle --contract-only` runs this check alone, without the C
  library, for either target on any host (fault lines `libm-contract` and
  `libm-contract-a64`). Under a fault, `libmoracle` lists every function,
  type and rounding mode the fault applies to that showed no failure as
  `UNDETECTED` and counts them in the `undetected` field of its `TOTAL`
  line, which `scripts/fault-injection.sh` requires to be 0; the oracle
  lines count detections of the comparison with the C library, the
  contract lines those of the contract. `intout` adds one to the integer
  output of `ilogb`, `frexp` and `remquo`. `libm-tiny` likewise requires a
  failure per function, format and mode.
* **Hardware.** The driver (`tests/hw/driver.c`, `tests/hw/ops.S`) executes
  exactly one instruction per command, with MXCSR loaded explicitly and the
  sticky flags cleared beforehand; the caller's MXCSR is restored
  afterwards.  A result is compared at the width of the result kind (32 or
  64 bits; RFLAGS masked to `0x8D5`).  A fault is compared on the
  destination register's contents at the fault (the stub preloads it with a
  known value) and on the MXCSR flags at the fault.  The driver names the
  destination register in its fault reply (`F <reg> <dest> <mxcsr>`, with
  `<reg>` one of `xmm0`, `rax`, `rflags`); for `comis*`/`ucomis*` the
  destination is RFLAGS, read from the signal context and masked to
  `0x8D5`, which the stub preloads with all six flags set.  MXCSR values
  with bits the CPU does not accept (outside the `fxsave` MXCSR_MASK) are
  rejected with an error reply instead of being loaded.  FMA3 forms are skipped
  with a logged notice on CPUs without FMA3, and `roundss`/`roundsd` on CPUs
  without SSE4.1 (the driver leaves them out of `ops` and answers a command
  or sweep naming them with `E no-fma`/`E no-sse41`).  Inputs: a fixed corpus (edge
  values, for FMA3 forms quiet and signalling NaNs with a distinct payload
  in each source position, and the constructed rounding-boundary cases of
  `tests/HardwareFloatTest/Boundary.lean`), then seeded random operands.
  The FMA3 forms are modelled through the instruction-form wrappers
  (`Spec.fmadd132`…, `Ref.fmadd132`…, `F32/F64.fmadd*With` and `fmadd*`
  in model `api-fma`, `F32/F64.fmadd*Env` in model `env`), and once more
  through the generic `Spec.fma` (model `generic-fma`).  `roundss`/`roundsd`
  and `cvtss2si`/`cvtsd2si` are also run through the public wrappers
  (model `api-round`: `F32.roundssWith`, `F64.roundsdWith`, `cvt32With`,
  `cvt64With`, checked against the value-only forms in round to nearest
  and the `…Env` forms, so a disagreement between them fails).
* **Exhaustive sweeps.** `sweep` (`tests/HardwareFloatTest/Sweep.lean`,
  run by `scripts/sweep-tests.sh`) runs a unary instruction on every
  operand of a range through the driver's binary `sweep` command and
  compares result bits and all six flags.  Models: `api` (the default and
  the model of the recorded runs: the compiled public API, `F32.sqrtWith` and
  `F32.sqrt`, ..., through the `@[csimp]` hooks), `fast` (the low-level
  `X86Float.Fast` functions), `ref` and `spec`; an unknown model is a usage
  error.  The range must be nonempty and lie inside the operation's source
  width (else exit 2), so a misconfigured shard cannot count towards
  exhaustive coverage.  The sweeps are not run in CI: they are run by
  hand, locally, at low priority, and the recorded runs and their commits
  are in `STATUS.md`.
* **Compiled API against Ref.** `lake -d tests test` (block `api`,
  `tests/HardwareFloatTest/ApiCheck.lean`) compares every hooked `F32` /
  `F64` function (the `*With` forms, the default-rounding projections,
  comparisons, conversions, classification, float to integer) with
  the reference `IEEEFloat.Ref.* x86Policy`, result bits and flags, in all six rounding modes,
  including `.nearestAway` and `.odd`, which MXCSR cannot select: on the
  edge-case corpus, the constructed boundary cases and seeded random
  operands.
* **Consumer sequences.** `lake -d tests exe seqdiff` (§13 of docs/SPEC.md) runs
  each multi-instruction sequence of `X86Float/Consumer` as real
  instructions (`tests/hw/seq.S`, linked into the same driver). It compares
  the result bits and flags with the Lean composition of the specification's
  instructions. It also checks that composition against the operation it is
  proved equal to (`ofUInt64With`, `toUInt64?`, `C.fmin`, ...): result bits
  always, and flags where that operation fixes them. For `fmin`/`fmax` the
  hardware flags are also checked against the C exception contract
  `C.MinMaxFlagsOK` (invalid only for a signalling NaN). No unmasked
  environments are run: a fault would interrupt the sequence part-way.
* **Host model.** Lean's `Float` operations run on the host FPU in the
  default environment.  The host may canonicalise NaNs, so NaN results are
  not checked; it gives no flags.  Outside the native path (below), host
  floating point is used only in tests, and `scripts/audit.sh` enforces
  this.  For the
  operations core defines through its model (`+ - * /`, `sqrt`, `fma`,
  the comparisons, classification, `neg`, `abs`, `minimum`/`maximum` and
  the `…Number` forms, and the integer conversions, in both widths), the
  oracle is no longer independent evidence about the specification: the
  bridge theorems (docs/SPEC.md §21) prove that core's
  model computes the x86 and A64 results up to NaN canonicalisation, on
  every input where the architecture's operation is the IEEE one (x86
  `minsd` and `cvttsd2si` differ by design outside numbers and outside
  the range), so a host-model mismatch on these operations means the
  host FPU disagrees with core's model (for example in a non-default
  environment). Block `core-float` of `lake -d tests test` runs the theorem
  statements on compiled `Float`, decimal literals (`Float.ofScientific`
  against `ofDecimal`), `ofNat`/`ofInt` and the `USize`/`ISize`
  conversions included. Under `--fault` the block faults the model
  results (`ulp`, `zerosign`) or swaps the operands of the binary
  arithmetic (`swap`), and the fault matrix (`tests/fault-matrix.txt`,
  line `core-float`) requires each variant to be detected. `nan` and `flag`
  do not apply: core canonicalises NaNs and has no flags.
* **Native path** (docs/SPEC.md §22). The default-environment
  binary32 and binary64 arithmetic and integer conversions of both
  architectures compile to core's `Float`/`Float32` operations, which run on
  the host FPU. A NaN operand, and a NaN result of the arithmetic, take the
  integer implementation instead. Correctness on every input is proved,
  given the host contract (§22); the tests check the host and the compiled
  code. `lake -d tests test` block `native` calls the rewritten public functions
  (`F64.add`, …, the C view's `C.Double.add`, …, and the entry points
  `Native.F64.add` themselves) on edge tuples, constructed cancellations and
  random encodings, and compares the exact bits, NaN sign and payload
  included, with the integer `…With` forms in round to nearest even. It
  fails if, for some arithmetic operation or A64 conversion to an integer,
  the native branch or the integer path was never taken. The conversions
  from integers get integer edges at the precision boundaries and random
  integers of every length; the A64 conversions to integers get every power
  of two from below one to past `2^64`, its neighbours and random values of
  each magnitude. The hardware models (`native` in `hwdiff` and
  `a64hwdiff`) compare the same functions with the instructions, whole
  result bits, no flags: the default-environment functions return none. x86
  has no single unsigned conversion before AVX-512, so `seqdiff` compares
  `F64.ofUInt64` and the other unsigned conversions, in the default
  environment, with the compiler's sequences (`seq_u64tosd`, …) on their
  whole domain, the half with the top bit set included. The extra fault
  variant `native` flips the lowest bit of every result of the native
  branch: a floating-point result that is not a NaN, and the integer result
  of A64 `fcvtzs`/`fcvtzu` for an operand that is not a NaN (block `native`
  checks this on `A64.applyFault`); matrix lines `native`, `hw-native`,
  `a64hw-native` and `seqdiff`.
* **Core types** (docs/SPEC.md §1). `decode` reads every
  non-NaN encoding of a well-formed format through core's
  `UnpackedFloat.unpack`, and `encode` writes every valid non-NaN value
  through core's `pack`. The oracle is a field reading by `Nat` arithmetic
  on the encoding (`fieldRead` in tests/HardwareFloatTest/CoreTypes.lean),
  which shares no function with the library. `lake -d tests test` block `core-types` runs
  the compiled `decode` on every encoding of every format with `e ≤ 4` and
  `p ≤ 6`, well-formed or not, on every binary16 and bfloat16 encoding, and
  on binary32 and binary64 edges and random encodings. It checks that the
  result is that field reading (compiled `decode` and `encode` run the
  field reading and assembly `decodeFields` and `encodeFields`, through
  proved `@[csimp]` lemmas), that `decode`'s
  definition, core's `unpack` read as fields, is the same on every non-NaN
  encoding of a well-formed format, that `encode` maps it back to the bits,
  and, for a well-formed format, that `Core.ofValue` of it is core's
  `unpack` and that core's `pack` of it is the bits when they are not a NaN.
  The comparison is exact, NaN sign and payload included; core's model has
  no flags. The kernel checks the definitions themselves (through `unpack`
  and `pack`, which compiled code does not run) on every encoding of `⟨3, 3⟩` by `decide +kernel`:
  `encode (decode b) = b`, and core's `pack` of `ofValue (decode b)` is `b`
  for every non-NaN `b`.
  Under `--fault`, `nan` flips a NaN payload bit, `ulp` changes a
  nonzero trailing field and `zerosign` flips the sign of a zero, and the
  fault matrix (line `core-types`) requires each to be detected.
* **Explicit-integer-bit encodings** (`IEEEFloat.Explicit`).
  `lake -d tests test` block `x87-tiny` (`tests/HardwareFloatTest/X87Tiny.lean`)
  takes every pattern of the explicit-bit forms of `⟨3, 3⟩` (128),
  `⟨3, 4⟩` and `⟨4, 3⟩` (256 each), reads its sign, biased exponent,
  integer bit and fraction by division, and checks against that reading
  `xencode (xdecode x) = x`, the canonical tag, `XBits.cls` (pseudo-denormal,
  unnormal, pseudo-infinity, pseudo-NaN or the IEEE class), the field
  accessors, `ofCanon`, `neg`, `abs`, `XBits.operand` (a pseudo-denormal is
  the normal of biased exponent 1, flagged, of equal value by `toRat?`) and
  `XBits.toRat?`.  It then runs stores (`XBits.operand`, then `Spec.convert
  x87StorePolicy rm`, the default NaN with invalid for an unsupported
  operand) and loads (`Spec.convert x87Policy rm`, then `ofCanon`) between
  each of these and the tiny IEEE formats `⟨3, 3⟩ ⟨2, 3⟩ ⟨3, 4⟩ ⟨4, 3⟩
  ⟨2, 4⟩`, in the four x87 rounding modes, against an oracle that rounds
  the exact value of the source fields directly (binade, quantum clamped
  at the subnormal quantum, overflow and tininess after rounding judged
  with an unbounded exponent range) and writes the result's fields, `J`
  included.  Result bits and all six flags are compared, NaN payloads
  included.  The fault matrix (line `x87-tiny`) requires `ulp`, `nan`,
  `flag` and `zerosign` to be detected.
* **Tiny formats.** `lake -d tests test` compares the specification with an
  independent brute-force oracle (`tests/HardwareFloatTest/TinyOracle.lean`)
  that rounds by searching the enumerated finite values of the format, and
  decides overflow and tininess in an enumerated unbounded-exponent set.
  Formats `(3,3) (2,3) (3,4) (4,3) (2,4)`, all six rounding modes; fma
  triples on `(3,3) (2,3) (2,4)`; `unordered` (true iff either operand is
  a NaN, invalid iff either is signalling).  Conversions in the MXCSR
  environment (`EnvOps.convert`, `EnvOps.ofInt`; UE, OE, PE, DE, IE
  unmasked, FTZ, FTZ with UE unmasked, DAZ) from every tiny format, from
  binary64 values at and beside the destination's values and midpoints,
  and from integers up to `±2^70`, with the unbounded-exponent rounding
  computed by locating the binade (so sources outside the enumerated set's
  range are covered).  The same run checks the worked bit examples of
  docs/SPEC.md §6 against the specification (block `examples`).
* **TestFloat.** `lake -d tests exe testfloat` (`tests/HardwareFloatTest/TestFloat.lean`,
  run by `scripts/testfloat-tests.sh ci|nightly`) reads `testfloat_gen`
  output (`-tininessafter`, the x86 rule) and checks
  `IEEEFloat.Spec.* x86Policy` against it for binary16/32/64: `add sub mul div sqrt mulAdd` (our
  `Spec.fma`), conversions between the three formats, `i32 i64 ui32 ui64`
  to float (`Spec.ofInt`), in all six rounding modes including `-rodd`;
  float to `i32 i64 ui32 ui64` in `-rminMag -exact` (truncation, compared
  with `Spec.toInt?`, inexact iff the truncated value differs from the
  operand); and `eq le lt eq_signaling le_quiet lt_quiet` (`Spec.eq`,
  `Spec.le`, `Spec.lt`; the other three are test-model predicates built
  from `Spec.cmp` with quiet or signalling invalid behaviour).
  - x87 (`TestFloatX87.lean`): `testfloat_gen` `extF80`
    at rounding precision 80 (its default, `-precision80`) in
    `near_even min max minMag`, against the API on `X87.Ext`.
    `f32_to_extF80` and `f64_to_extF80` against `Ext.ofF32With`/`ofF64With`;
    `extF80_to_f32` and `extF80_to_f64` against `Ext.toF32With rm`/`toF64With rm`;
    `i32 i64 ui32 ui64` to `extF80` against `Ext.ofIntWith rm`, required to
    agree, value and flags, with the specification's `X87.fild` and with
    `Ext.ofInt32Env`/`ofInt64Env`, and in value with `Ext.ofInt32`/`ofInt64`
    and `Ext.ofUInt64`; `extF80_to_i32`
    and `extF80_to_i64` (`-exact`) against `Ext.cvt32With rm`/`cvt64With rm`,
    required to agree with `X87.toIntRound? rm`, and in `minMag` with
    `Ext.cvtt32With`/`cvtt64With` and `X87.toInt?`; `extF80_to_ui32` and
    `extF80_to_ui64` (`-exact`) against `X87.toIntRound? rm` on
    `[0, 2^w - 1]` (inexact iff the integer differs from the operand), and
    in `minMag` `X87.toInt?` and `Ext.toUInt32?`/`toUInt64?`.  The extF80 hex is the 80-bit encoding
    (sign and exponent, then the significand with its integer bit).  `C1`
    and the denormal-operand flag are not compared.  An `extF80` operand
    that is not canonical (pseudo-denormal, unnormal, pseudo-infinity,
    pseudo-NaN) is excluded and counted (`excluded=` per job and in the
    total); the pinned generator produced none at level 1 or level 2, and
    these encodings are checked against hardware.  Each function has a
    complete sweep at both levels (level 1: 372 to 912 cases per function
    and mode, 36384 in all; level 2: 8800 to 63756, 1678400 in all).  The
    fault matrix line `testfloat-x87` requires `ulp`, `flag` and
    `zerosign` to be detected.
  - Results: bits compared exactly, zero signs included.  When TestFloat's
    result is a NaN we require only a NaN of the same format (SoftFloat's
    NaN payload conventions are its own).  For float→integer, when
    TestFloat signals invalid we require `toInt? = none` and do not compare
    its integer (SoftFloat's overflow value is its own convention);
    otherwise `toInt?` must be `some` of TestFloat's integer.
  - Flags: SoftFloat's invalid, infinite (divide-by-zero), overflow,
    underflow and inexact are compared exactly with IE, ZE, OE, UE, PE;
    our DE is dropped, since SoftFloat has no denormal-operand flag.
  - One exemption: the invalid flag of mulAdd `±0 × ±∞ + qNaN` (either
    order).  SoftFloat 3 raises it (`s_mulAddF16/32/64.c`, label
    `infProdArg`, in every specialization, including 8086-SSE), whereas
    the SDM (Vol. 1 §14.5.2, Table 14-17), `Spec.fma` and AMD Zen 4
    hardware do not.  For exactly these cases IE is not compared on
    either side; the result and the other flags are compared as usual,
    and the case is checked against hardware instead (the hardware
    harness, including a known-answer case).  They are counted, not
    skipped: each job and the total print `ie-exempt=`.
  - AArch64 (`--arch a64`, `TestFloatA64.lean`): `testfloat_gen
    -tininessbefore`, checked against `AArch64Float.EnvOps` (`--model
    spec`) or `AArch64Float.Ref.EnvOps` (`--model ref`) with the default
    `TrapImpl`: `add sub mul div sqrt` (`fadd` …), mulAdd (`fmadd`),
    conversions between the three formats (`fcvt`), `i32 i64 ui32 ui64` to
    float (`scvtf` from `W`, `scvtf` from `X`, `ucvtf` from `W`, `ucvtf`
    from `X`, on the generator's source bits), in `near_even minMag min max` (FPCR `RMode`;
    A64 has no round-to-odd, and `near_maxMag` only in `fcvtas`/`fcvtau`);
    float to `i32 i64 ui32 ui64` with `-exact` in each conversion's own
    rounding (`fcvtzs/zu` minMag, `fcvtns/nu` near_even, `fcvtas/au`
    near_maxMag, `fcvtms/mu` min, `fcvtps/pu` max); and `eq le lt
    eq_signaling le_quiet lt_quiet` as predicates of `fcmp`/`fcmpe`'s
    `NZCV` (with `fcmpe` for the signalling forms).  Flags are FPSR
    IOC, DZC, OFC, UFC, IXC mapped to SoftFloat's five; IDC is never raised
    with `FZ` clear.  Nothing is exempt: A64 raises invalid for
    `0 × ∞ + qNaN`, as SoftFloat does.  For float→integer, when TestFloat
    signals invalid we require IOC and do not compare the saturated
    integer (checked against hardware).
  - Coverage: CI runs one complete level-1 sweep per function and mode,
    except the 3-operand mulAdd sweeps (6133248 cases each), of which a
    seeded uniform sample of about 500000 is checked.  The nightly run
    uses level 2 (sampled) plus complete level-1 mulAdd sweeps; level 2
    of mulAdd (over 10^10 cases) is out of reach.  `--seed` changes the
    generator's random operands and the sample; failures print the
    function, rounding mode, seed and operands in hex.
* **Reference libraries.** `kaznak/softfloat-lean-code` (core operators,
  Apache-2.0) and `lean-dojo/FloatLib` (MIT), pinned in
  `scripts/fetch-reflibs.sh`, are never dependencies of this library.  Each
  is wrapped by a test-only Lake project with the library's own toolchain,
  `tests/reflibs/softfloat-oracle` (compiled) and
  `tests/reflibs/floatlib-oracle` (`run.sh`, run with `lake env lean --run`,
  since linking would need native code for ~1800 Mathlib modules).  The
  harness `lake -d tests exe refcheck --oracle <driver>` (`scripts/reflib-tests.sh`)
  talks to a driver through a line protocol:

  ```
  <op> <rm> <a> [<b> [<c>]]   ->   <result-hex> <flags-hex>   |   unsupported
  ```

  Operands and results are hex bit patterns; `rm` is `rne`, `rdn`, `rup` or
  `rtz`; flags use the MXCSR layout (IE 01, ZE 04, OE 08, UE 10, PE 20; DE
  is never reported).  Ops: `f32.`/`f64.` `add sub mul div sqrt fma`
  (`fma a b c` = a·b+c; the three FMA3 forms are mapped onto it),
  `cvt.f32.f64`, `cvt.f64.f32`, `cvt.i32.f32`, `cvt.i64.f32`,
  `cvt.i32.f64`, `cvt.i64.f64` (signed integer to float), and
  `cvtt.f32.i32`, `cvtt.f32.i64`, `cvtt.f64.i32`, `cvtt.f64.i64`
  (truncating, `rm` ignored).

  | Driver | Library entry points | Ops | Flags |
  |---|---|---|---|
  | softfloat-oracle | `SoftFloat.softfloat sp` (`Ops`: `addition` … `fusedMultiplyAdd`, `convertFormat`, `convertFromInt`, `convertToInteger` with `exact := true`) with a specialization of our own: tininess after rounding, no invalid for `0 × ∞ + qNaN` (SDM Table 14-17) | all of the above | from the library |
  | floatlib-oracle | `FloatLib.Floats.Formats.BinaryInterchange.Model.{add,sub,mul,div,sqrt,fma}` with `(mode := …) (status := true)`, on `Model.ofNatBits`/`toNatBits` of `FloatFormat.ieee 8 23` and `ieee 11 52` | arithmetic only (conversions answer `unsupported` and are counted as skipped) | from the library |

  Each driver's support set is declared in `RefCheck.driverSupport` (the
  driver is inferred from the oracle path, or given with `--driver`): an
  `unsupported` answer for a declared op is an infrastructure error (exit
  3), and so is a selected supported op that gets no checks in some
  rounding mode (exit 4), so a driver that silently drops an operation
  fails the job.  Only FloatLib's conversions may be skipped.

  Compared, per command, against the specification (`specModel`): the
  result bits whenever either side's result is not a NaN (both NaN counts as
  agreement; payloads are not compared), hence zero signs; and the five
  IEEE flags (the spec's DE bit is masked off).  For truncating conversions
  the result bits are not compared when the oracle reports invalid (the
  integer indefinite value is hardware-only), but the flags are.  FMA
  `0 × ∞ + qNaN` is compared like every other case, flags included: the
  SDM (Vol. 1 §14.5.2, Table 14-17) raises no invalid there, and the
  softfloat driver's specialization is set to match.  FloatLib signals
  invalid there (its `Status.fma` documents this as its choice under
  IEEE 754-2019 §7.2, which leaves it to the implementation); for the
  FloatLib driver, in exactly that case, the invalid flag is not compared
  (as for TestFloat; the hardware harness checks it), and such items are
  counted (`ie-exempt=`), not skipped.
  `min`/`max` and the comparisons are not cross-checked (x86-specific).
  - AArch64 (`refcheck --arch a64 [--model spec|ref]`,
    `A64RefLib.lean`): ops prefixed `a64.` select the softfloat driver's
    second specialization, `a64ish` (tininess before rounding, invalid for
    `0 × ∞ + qNaN`, as Arm ARM `FPMulAdd`); the FloatLib driver accepts
    and ignores the prefix (its single behaviour detects tininess after
    rounding, so UFC is not compared, counted `uf-exempt=`).  Extra ops:
    `f16.` arithmetic (both drivers), `cvt` from and to `f16`,
    `cvt.u32.*`/`cvt.u64.*` (unsigned to float), and
    `cvti.<f16|f32|f64>.<i32|i64|u32|u64>` (to integer in `rm`, with
    `rna` for ties away; inexact reported).  Mapping: `fadd fsub fmul
    fdiv fsqrt` directly; `fnmul` as `mul` with the oracle's result
    negated; `fmadd n m a` as `fma n m a`, and `fmsub`, `fnmadd`,
    `fnmsub` as `fma` with `n` and/or `a` negated on the operand bits;
    `fcvt`, `scvtf`, `ucvtf` as `cvt`; the ten float-to-integer forms as
    `cvti` in their own rounding, under FPCR = 0 only; the others under
    the four `RMode` settings.  Compared as above, with the FPSR flags
    mapped to the MXCSR layout (IOC, DZC, OFC, UFC, IXC; IDC dropped).
    Not cross-checked: `fneg fabs`, `fmin fmax fminnm fmaxnm`,
    `fcmp fcmpe`, `bfcvt` (no oracle operation; `bfcvt` has its own
    oracle, *A64 `bfcvt`* below).
  Both libraries are run in CI (`reference-libraries` job), but since one is
  validated against the other they count as a single oracle.
* **Shortest printing.** `tests/literals/shortest_oracle.c` (built by
  `make -C tests/literals` to `tests/.lake/literals/shortest-oracle`) answers
  `K T HEX` with the shortest digit count `k` of the finite value: the
  first `k` for which one of the three `k`-digit decimals printed by glibc
  `printf("%.*e", k-1, |x|)` in FE_DOWNWARD, FE_TONEAREST and FE_UPWARD
  (the grid neighbours of `|x|` and the nearest one) reads back through
  `strtod`/`strtof` as `|x|`; it also returns the FE_TONEAREST string and
  whether it reads back.  `C T STR` returns the bits `strtod`/`strtof`
  read from `STR` (a trailing `f` is allowed for `strtof`).
  `lake -d tests exe printtest` checks, on the binary64 and binary32 corpora, every
  power of two, every binary32 boundary class, random bit patterns and
  structured subnormal/binade-edge values: equal digit counts; equal
  values when glibc's nearest `k`-digit decimal reads back (both are then
  the closest `k`-digit decimal); that the decimal string reads back to
  the same bits through `F64`/`F32.ofSignedLiteral?` and through
  `strtod`/`strtof`; that every bit pattern's hex string reads back through
  `parseHexOutput`, and finite and infinite ones through `strtod`/`strtof`.
  The digit count and the decimal value compared are read from the emitted
  string itself, by the harness's own reader (`PrintTest.parseOutput`:
  significand digits without leading and trailing zeros, and the
  exponent), so a rendering with extra digits fails even when it reads
  back.  An oracle answer that cannot be read is an infrastructure error
  (exit 3), not a mismatch.
* **`strtod`/`strtof`.** `tests/literals/strtod_oracle.c` (built by
  `make -C tests/literals` to `tests/.lake/literals/strtod-oracle`) reads lines
  `T M S` (`T` = `d` for `strtod`, `f` for `strtof`; `M` = `n`/`u`/`d`/`z`,
  set with `fesetround` around the call; `S` the rest of the line) and
  prints the result bits, how many characters `strtod` consumed, the
  string length, the exceptions raised (cleared before the call; OE = 8,
  UE = 0x10, PE = 0x20) and whether `errno` was `ERANGE`, in the "C" locale.
  `lake -d tests exe littest` compares values only on strings our parser accepts:
  unsuffixed constants against `strtod`, `f`/`F`-suffixed ones against
  `strtof` on the string with the suffix removed (so a binary32 constant
  is checked as a single rounding, never via binary64), and requires
  `strtod` to consume the whole string.  `strtod` accepts a superset
  (whitespace, sign, `inf`/`nan`, hex without `p`, no suffixes), so it is
  never used to decide acceptance: every input's accept/reject decision
  and error class (`syntax`/`longDouble`) is checked against an
  independent recogniser in the test code, plus a hand-written list of
  rejected inputs and the known class of every generated grammar-valid
  string.  Signed constants (`ofSignedLiteral?`) are compared against
  `strtod`/`strtof` on the signed string.  The AArch64 parsers
  (`AArch64Float.F64/F32.ofCLiteralWith?`, `ofSignedLiteral?`) are checked
  against ours on every accepted string and mode (`a64Expected`): the same
  bits and flags, except that underflow is also raised for an inexact
  result of magnitude `2^emin` whose exact value is below it (tininess
  before rounding).  A missing or failing oracle is an infrastructure
  error (exit 3).
  *Flags:* glibc (2.34 and later, checked on 2.34) computes the correctly
  rounded result in the current rounding mode and raises overflow,
  underflow and inexact as IEEE 754 specifies for x86, with tininess
  detected *after* rounding (e.g. `0x1.fffffffffffff8p-1023` and
  `2.2250738585072013e-308`, which round to `2^-1022` with an unbounded
  exponent, raise inexact only; `0x1.ffffffffffffffp-1023` toward zero
  raises underflow).  No disagreement on these three flags was found in
  over a million comparisons in all four modes, so all three are enforced.
  Invalid and divide-by-zero cannot occur and are not compared;
  `errno`/`ERANGE` is recorded but not compared.  Round to nearest away
  and round to odd have no C equivalent; they, and all six modes, are
  covered by the in-process cross-check of the specification
  (`roundBits` on the exact rational) against `LitConv.ofDecimalImpl` /
  `ofHexImpl`, the Clinger fast path `LitConv.ofDecimalFast` (inputs in
  and around its range), and the bounded digit converters
  `LitConv.decDigits` / `hexDigits` (significands padded with up to 1200
  zero or random digits).
* **128-bit integer conversions.** No x86-64 or A64 instruction converts a
  128-bit integer, so there is no hardware oracle. `tests/int128/int128_oracle.c`
  (built by `make -C tests/int128` to `tests/.lake/int128/int128-oracle`) runs the
  C compiler's own conversions (with GCC and Clang on x86-64 Linux, the
  runtime's `__floattisf`, `__floatuntisf`, `__floattidf`,
  `__floatuntidf`) in the mode set with `fesetround`, and reads the flags
  back with `fetestexcept`. The runtime must honour the rounding mode and
  raise the flags: libgcc's helpers do, compiler-rt's
  (`clang --rtlib=compiler-rt`) do not, so the oracle first checks five
  conversions whose answers follow from IEEE 754-2019 alone (for example
  `u2s rdn` of `2^128 - 1` is `FLT_MAX` with inexact) and exits with status
  4 if any is wrong, which `int128oracle` reports as an oracle error.
  `lake -d tests exe int128oracle` compares it, bits and
  flags, with the library on the boundary corpus of `lake -d tests test` block
  `int128` (powers of two and neighbours, the ties at 24 and 53 bits,
  `FLT_MAX`, `2^128 - 2^103` and neighbours, the signed extremes) and on
  random operands. Block `int128` itself checks the compiled API and C
  views of both architectures against `Ref` (all six modes on x86, the four
  `RMode` settings on A64), against `Spec` (round to nearest), and at the
  binary32 overflow boundary.
* **binary16 and bfloat16**.  `tests/half/half_oracle.c`
  (built by `make -C tests/half` to `tests/.lake/half/half-oracle`) contains two
  oracles written independently of the Lean library and of each other:
  - **A**, integer arithmetic: the exact sum, product, quotient or square
    root as `m · 2^e` (a 128-bit `m`) plus a sticky bit, rounded by its own
    `round_to` (from IEEE 754-2019 §4.3, §7.4–7.6, tininess after rounding)
    with the SDM NaN and exception-priority rules.  Every op, both
    formats, all six modes.  `min max ucomi comi eq lt le unordered`
    compare by integer keys (the encodings read as sign-magnitude
    integers, both zeros 0); `cls neg abs` work on the fields.
  - **B**, the host's instructions.  binary16: the binary32 SSE
    instruction on operands widened by `vcvtph2ps`, rounded toward zero
    with the low bit set when inexact (round to odd at 24 ≥ p + 2 bits),
    then narrowed by `vcvtps2ph` with the rounding immediate; invalid and
    divide-by-zero from the SSE instruction, overflow, underflow and
    precision from `vcvtps2ph`, DE added by the priority rule (binary16
    subnormals are binary32 normals).  `vcvtps2ph` directly for
    binary32 → binary16 (all six flags from hardware), `vcvtph2ps` (and
    `cvtss2sd`) for widening, and binary64 → binary16 through `cvtsd2ss`
    rounded to odd (sources outside binary32's normal range are clamped to
    a value that rounds identically).  bfloat16: the binary32 SSE
    instruction on `a <<< 16` (which raises IE, DE and ZE itself), then for
    nearest-even the round-to-odd value narrowed by `vcvtneps2bf16` when
    the CPU has AVX512-BF16 (it treats binary32 subnormals as zero, so
    those intermediates, and CPUs without it, use a bit-level nearest-even
    narrowing; where both apply they are compared too), and for directed
    modes the binary32 result in the same mode truncated to the nested
    bfloat16 grid.  B checks no flags for binary32 → bfloat16, and no
    overflow, underflow or precision for bfloat16; it cannot do
    `nearestAway` or `odd`.  `min max ucomi comi eq lt le unordered`:
    `minss maxss ucomiss comiss cmpss` on the operands widened exactly
    (`vcvtph2ps` for binary16 numbers, the bits for a binary16 NaN so that
    it stays signalling, the shift for bfloat16), all flags (binary16 DE by
    rule); `cls` from binary32 compares (signalling from the widening's
    IE); `neg abs` by `xorps`/`andps` on the widened value (binary16
    signalling NaNs skipped).  Without F16C there is no B for binary16:
    `selfcheck` then prints `SKIP` and exits 77, `half-tests.sh` skips
    those runs, still comparing `Ref` with A, and fault injection reports
    those lines as skipped (CI leaves them out).  Checked hardware facts are
    listed in `docs/SPEC.md` §14 (e.g. `vcvtph2ps` raises no DE).
  - `half-oracle selfcheck` compares A with B; `lake -d tests exe halftest`
    compares `Ref`, the compiled public API `X86Float.F16`/`BF16` (the fast
    implementation) and, on samples, `Spec` with A through binary record
    streams.  Compared: result bits exactly (NaN payloads and zero signs
    included) and all six flags.  Failures print a replayable
    `half-oracle eval <fmt> <op> <rm> <a> [<b>]` command and the seed.
  - **Coverage.** CI (`scripts/half-tests.sh ci`, job `half`): every
    input of `sqrt` and of the widenings to binary32 and binary64 (2^16 per
    format) in all six modes; for `add sub mul div`, every pair of 64
    special values (zeros, subnormal and normal boundaries, one and its
    neighbours, the largest finite values, infinities, quiet and
    signalling NaNs with several payloads) plus 2^16 seeded random pairs,
    in all six modes; the same for `min max ucomi comi eq lt le
    unordered` (which ignore the mode); every input of `cls neg abs`;
    2^18 random binary32 and binary64 sources for the
    narrowings (biased towards the format's range and rounding
    boundaries); the compiled API against A on every unary input, every
    special pair and 2^16 random cases per op and mode (2^16 random
    sources for the narrowings); the compiled API's `fma` against `Ref`
    (every triple of 28 edge values including NaNs of both kinds and
    payloads, 2^14 random and 2^14 near-cancelling triples per mode, with
    the count of triples where the single rounding differs from
    multiply-then-add) and its integer conversions against `Ref` (401
    boundary and 2^16 random integers per mode for the four conversions
    to float, every encoding for the four to integer), which the oracle
    does not have; `Spec` against A on 2000 random cases per
    op and mode,
    and `Spec = Ref` on another 2000; and the A-against-B self-check on
    every unary input and 2^22 random cases per op and SSE mode.
    `half-tests.sh nightly` (24 shards, run by hand, locally; the
    recorded runs are in `STATUS.md`): every one of the 2^32 operand
    pairs of `add sub mul div`, and every binary32 source of the narrowing
    to the format, for both formats in all six modes (60 sweeps of 2^32),
    and every operand pair of `min max ucomi comi eq lt le unordered` (16
    sweeps): Ref against A, and A against B in the SSE modes; plus the CI
    suite with 2^20 pairs and a shard-dependent seed.  `<slice> 8` splits
    the 76 sweeps into 8 slices of 9 or 10.
  - **Cost** (AMD EPYC 9R14, one core): `Ref` takes about 3.3–4.3 µs
    per binary operation and 1.4–2.3 µs per unary operation or
    conversion; `Spec` about twice that; A and B together about 47 ns per
    case.  One 2^32 sweep is therefore about 4 core-hours for `Ref`
    (about one hour on a 4-core runner) and 3.5 core-minutes for the
    self-check.  The comparisons and min/max cost about as much as the
    arithmetic (a 2^32 sweep of binary16 `min`, Ref against A, measured
    5.7 core-hours with the oracle stream on the same host), so the 76
    sweeps are about 300–430 core-hours, and one slice of 8 about
    2.2 core-hours per shard of 24.
* **AArch64 hardware.** The driver (`tests/hw/a64/driver.c`,
  `tests/hw/a64/ops.S`, built to `tests/.lake/hw/a64float-hw` by
  `scripts/a64-hw-tests.sh`; protocol in `tests/hw/a64/README.md`)
  executes exactly one A64 instruction per command: the arithmetic,
  `fsqrt`, `fnmul`, the four fused forms, `fneg`/`fabs`,
  `fmin`/`fmax`/`fminnm`/`fmaxnm` and `fcmp`/`fcmpe` at H, S and D;
  `fcvt` between H, S and D; `scvtf`/`ucvtf` from W and X to H, S, D; the
  ten float-to-integer conversions from H, S, D to W and X; `bfcvt`.
  - FPCR is written explicitly before each instruction (with `AH`, `FIZ`
    and `NEP` clear; a request that sets them is rejected) and read back:
    `AH`/`FIZ`/`NEP` must read 0 and `RMode FZ FZ16 DN AHP` must read as
    written, else the reply is an error, never a result.  FPSR is loaded
    from the command (default 0) and read immediately after the
    instruction; the caller's FPCR and FPSR are restored and checked.
  - Compared: the whole 64-bit destination (`d0` for floating-point
    results, so the zeroing above an H or S write is seen; `x0` for
    integer results, so the zero-extension of a `W` write is seen; for
    `fcmp`/`fcmpe` the 4-bit `NZCV`), and the whole FPSR.
  - Feature gating per encoding, from `AT_HWCAP`/`AT_HWCAP2`: half
    arithmetic, half compares, half-source integer conversions and
    `scvtf`/`ucvtf` to half and `frint*` at half need `FEAT_FP16`
    (`fphp`); `bfcvt` needs `FEAT_BF16`; `frint32*`/`frint64*` need
    `FEAT_FRINTTS` (`HWCAP2_FRINT`); `fcvt` between H, S and D needs only
    `FEAT_FP`, so it and `AHP` run everywhere.  A missing feature skips
    only its encodings, with a notice on stderr and the reply
    `U no-fp16`/`U no-bf16`/`U no-frintts`, which a harness must count as
    not covered.  The encodings needing `FEAT_FP16`/`FEAT_BF16`/
    `FEAT_FRINTTS` are `.inst` words, and every build disassembles the
    stubs (`tests/hw/a64/check-encodings.sh`) to check that the stubs are
    exactly the 162 ops and that each holds the
    instruction its name says.  `FEAT_FP` is a prerequisite (checked first;
    exit 2 without it); only little-endian builds are accepted.
  - Protocol robustness: every reply is flushed; tokens must be complete
    hex numbers and the field count exact, else `E bad-args` and nothing
    runs; a sweep is framed by an `S <count>` line before its records.
  - Trapped exceptions: at startup the driver writes each trap enable
    (`IOE DZE OFE UFE IXE IDE`) and keeps those that read back set.  A
    request for a trap enable that does not stick is answered `U traps`
    (unsupported), not run, and never counted as a pass.  Where traps
    stick, a trap is reported as `F <reg> <dest> <fpsr> <cause>` with the
    destination read from the signal frame (it is preloaded, so a write
    is visible).  A SIGFPE counts only if a stub is active, `si_code` is
    a floating-point code and the saved PC is the stub's instruction;
    any other SIGFPE is fatal (exit 4).  SIGFPE is explicitly unblocked.  Graviton4 (Neoverse V2, `MIDR_EL1` `0x410fd4f1`):
    no trap enable sticks, so trapping is untested there.
  - The driver pins itself (`sched_setaffinity`) to the CPU it starts on,
    and every run records that CPU's `MIDR_EL1` (implementer, part, variant, revision),
    `AT_HWCAP`/`AT_HWCAP2` and the decoded `fp fphp asimdhp bf16 afp`
    bits, and the trap-enable mask (`cpu`, and on stderr at startup).
  - The known-answer self-check (`--selfcheck`, 89 cases: NaN selection
    and the fused order, `0 × ∞ + qNaN`, `fmin`/`fminnm`, saturating and
    rounding conversions, `FZ`/`FZ16` flushing, tininess before rounding,
    `DN`, `fneg`/`fabs` of signalling NaNs, `AHP`, `fcvt` NaN widening and
    narrowing, `NZCV`, `bfcvt`, overflow, accumulation onto a nonzero
    FPSR, four trap cases, and the restoration of a nonzero caller
    FPCR/FPSR) has its expected values worked out by hand
    from the Arm ARM pseudocode; it compares result and FPSR exactly (for
    trap cases, the unwritten destination and the `si_code`).  On
    Graviton4 all 85 non-trap cases pass and the 4 trap cases are
    unsupported.
  - The Lean harness, `lake -d tests exe a64hwdiff`
    (`tests/HardwareFloatTest/A64HwDiff.lean`, run by
    `scripts/a64-hw-tests.sh ci|nightly` after the driver checks), sends
    commands to the driver in batches (one driver process per batch;
    a fixed pool of `--jobs` workers, default the CPU count, takes the
    op-and-setting cells in turn, so memory stays bounded) and compares every reply with a model: the
    whole 64-bit destination and the whole FPSR.  A trap reply must name
    the right register and leave its preload, and its state must be one
    the specification permits (`Outcome.Permitted`, `TrapPermit.allows`):
    the reported `si_code` names an enabled trappable exception the
    operation raises (`unk` for an input-denormal trap), and the saved
    FPSR keeps its other bits and the starting flags and gains only flags
    the operation raises; a known answer also fixes the `si_code`.  The
    permitted states come from the specification run with the
    `TrapImpl` that reports and writes everything.  No available machine
    takes these traps, so `a64-ref` checks this comparator on synthetic
    trap replies.  Models
    (`A64HwModels.lean`): `spec` (`AArch64Float.EnvOps`), `ref`
    (`AArch64Float.Ref.EnvOps`, the default), `api` (the public
    `F16`/`F32`/`F64` functions, `…Env`, `…With` (in the FPCR rounding
    mode, when no other FPCR bit is set) and the default projections, compiled through the `@[csimp]` hooks of
    `AArch64Float/Fast/Csimp.lean`; the three forms must also agree with each
    other), `host` (Lean `Float`/`Float32` and the integer-to-float
    conversions, on the machine's own FPU: FPCR = 0, non-NaN result bits,
    no flags) and `kat` (the driver self-check's known answers, the
    AArch64 bit examples of docs/SPEC.md §18 and operand-swapped twins of
    asymmetric cases, all hand-derived from the Arm ARM, each with its own
    FPCR and starting FPSR).
  - Inputs (`A64Gen.lean`): the corpus (every pair of the edge values of
    each format, signalling and quiet NaNs with distinct payloads in every
    operand position of the fused forms, `0 × ∞ + qNaN`, the constructed
    rounding-boundary cases of `Boundary.lean` re-targeted to each A64
    form, the conversion and float-to-integer range boundaries, and
    `bfcvt` boundaries), then seeded random operands (random bit patterns
    biased towards the edge exponents; `W` sources with random upper
    halves, which must be ignored).  A quarter of the commands start
    from a random nonzero FPSR, so accumulation onto the starting flags
    is checked.
  - Settings (`--envs`): the grid of the 64 settings that need no trap
    support, each `RMode` with each combination of `FZ`, `FZ16`, `DN`
    and `AHP`, named by the `RMode` (none for `RN`) and the set controls
    in the order `fz fz16 dn ahp` (`default`, `rp`, `fz-dn`,
    `rz-fz-fz16-dn-ahp`, …; `--envs all` or `grid` selects them), the
    aliases `fz-rm` and `fz-fz16-dn-ahp-rz`, 16 named trap settings (each
    of `ioe dze ofe ufe ixe ide`, all six `all-traps`, and combinations
    with the other controls such as `fz-ufe`, `fz-ide-ioe`,
    `rz-fz-dn-all-traps`, `ahp-ioe-ufe`), and the trap grid
    (`--envs traps`, below); trap-enable commands are answered `U traps` on hardware where they do not stick
    and counted as `uncovered`. The corpus adds, for conversions to half,
    the AHP boundaries (`ahpBoundaryArgs`: the IEEE half overflow
    threshold, `2^16`, the AHP largest magnitude and overflow threshold,
    `2^17`, and neighbours).
  - Trap replies, on hardware that takes traps: the destination must keep
    its preload, FPSR must keep the starting flags and gain only flags the
    operation raises (as `Outcome.Permitted`), and the signal's cause must
    be one a permitted syndrome can lead the kernel to report
    (`TrapPermit.causeOk`). A permitted syndrome holds the first enabled
    exception in the pseudocode's order and only enabled ones; a scalar
    instruction's syndrome is valid (`AArch64.FPTrappedException`:
    `TFV = 1` unless `is_ase`, and `ISS<7,4:0>` are the accumulated
    exceptions). So a named exception `b` is accepted iff it is enabled and
    raised and is the first, or the first is IDF, or `b` ranks above the
    first in IOF, DZF, OFF, UFF, IXF; `unk` (and `other`) iff the first is
    IDF, so that the syndrome can be IDF alone.
  - **OS-interface assumption.** The cause is not architectural: the
    harness reads the Linux SIGFPE `si_code`, and when the syndrome holds
    several exceptions Linux chooses which one to report (the first of
    IOF, DZF, OFF, UFF, IXF; `FPE_FLTUNK` when none of them is set). The
    comparator therefore accepts any cause that some permitted syndrome
    could lead Linux to name. This is test-harness behaviour only: the
    specification (`AArch64Float.EnvOps`) relies only on the Arm ARM.
  - Trap settings: `--envs traps` is the machine's trap grid, built from
    the enables that stick (`trapGridEnvs`): every nonempty combination of
    them with `FZ`, `FZ16`, `DN`, `AHP` and `RMode` RN or RZ (2016
    settings where all six stick), on random inputs. Where no enable
    sticks, as on Graviton4, `a64hwdiff --envs traps` exits 77 with a
    `SKIP` line and `scripts/a64-hw-tests.sh` skips it with a `SKIP` line;
    the named trap settings (`ioe`, `fz-ufe`, `all-traps`, …) can still
    be selected by name.
  - No available machine takes floating-point traps (Graviton4: no enable
    sticks), so the trap path is checked without hardware. `lake -d tests test`
    block `a64-ref` checks the comparator on fixed synthetic replies and
    on replies generated from the specification: 3000 random commands
    under random settings with trap enables, every trapping one under all
    eight `TrapImpl`s, as the driver would reply (accepted), and with the
    destination written, an unraised flag added, a cause not enabled, or
    `unk` when the first exception is not IDF (rejected). The stand-in
    driver checks it end to end through the driver protocol: in mode
    `traps-cmp` it answers `fcmpe_s` commands that trap (IOE with a NaN,
    IDE with an operand flushed under FZ) with a valid `F nzcv 5 <fpsr>
    <cause>` reply, which must be accepted, and in `traps-cmp-bad` with a
    trap FPSR that gains DZC, which must be rejected; without
    `trapPermit` the accepting run fails (5031 of 27312 replies).
  - Coverage (`budgetMet`): every op the driver advertises must meet its
    random-input budget in every selected setting: each random command is
    compared, or not run because a requested trap enable does not stick
    (`U traps`) or because it sets `FZ16` on a CPU without `FEAT_FP16`
    (`U no-fp16` with `fphp=0`), or, for `host` only, outside the model's
    contract.  Any
    other `U` reply for an advertised op, or a skip by a model that
    predicts every command (`spec`, `ref`, `api`), fails the run with exit
    4.  Only ops the CPU does not advertise (no `FEAT_FP16`/`FEAT_BF16`)
    are left out, with a notice.  `scripts/a64hwdiff-fixture-test.sh`
    (CI `build` job, any machine) checks these rules against a stand-in
    driver (`tests/hw/a64/fixture-driver.py`): an advertised op answering
    `U` (any reason, including `traps` with no trap enable requested) must
    fail with exit 4, a wrong answer with exit 1, and `U traps` for a trap
    enable that does not stick must pass; with `fphp=0` and `--envs
    default,fz16`, `U no-fp16` under `FZ16` must pass and `U no-fp16`
    without it must fail, and with `fphp=1` any `U no-fp16` must fail.
  - Exit status as `hwdiff` (0 pass, 1 mismatches, 2 usage,
    3 infrastructure, 4 coverage: a budget missed, or nothing checked for
    a requested op or setting).
    A failure prints the driver command, replayable with
    `echo '<cmd>' | tests/.lake/hw/a64float-hw`, and the seed.
  - Runs: on Graviton4 (AWS c8g, `MIDR_EL1` `0x410fd4f1`, `fp16 bf16`,
    no `afp`, no trap enable sticks) through SSM, with the Lean toolchain
    and the sources copied in; in CI on the hosted arm64 runner
    (`hardware-a64` job; `ci`: `ref` 10^7 random inputs per op in
    FPCR = 0 and 2·10^5 in each directed `RMode`, `api` 5·10^4 and
    `spec` 2·10^4 in the four `RMode` settings, `host` 2·10^5, `kat`, and
    `ref` 2000 per op in each of the 64 non-trap settings with `api` and
    `spec` 500 there (random inputs only), and, where an enable sticks,
    `ref` 20 in each trap-grid setting; `nightly`, in six shards with distinct seeds, `ref` 6·10^7
    per op in FPCR = 0 and 6·10^6 in each directed `RMode`, `api` 6·10^5
    and `spec` 1.2·10^6 in the four `RMode` settings, `host` 6·10^6,
    `ref` 2·10^5 in each of the 64 non-trap settings, `api` and `spec`
    3·10^4 there, and, where an enable sticks, `ref` 3000 in each
    trap-grid setting).
  - Sizing, measured on Graviton4 (133 ops, random inputs only, FPCR = 0,
    `--jobs` workers): `ref` 93 000 commands per second on 1 core,
    370 000 on 4, 705 000 on 8 (linear); on 4 cores `spec` 290 000, `api`
    229 000, `host` 637 000 driver commands (of which 14% are in its
    contract), `ref` over 13 FPCR settings 358 000; `ref`
    over the 64-setting grid 690 000 on 8 cores (874 431 616 commands,
    corpus included, in 21 minutes).  So on a 4-vCPU arm64 runner `ci`
    takes about 72 minutes (60 of them `ref` in FPCR = 0, the grid 2), and
    a nightly shard about 115 minutes (`ref` FPCR = 0: 60, directed: 18,
    `spec` 6, `api` 4, `host` 3.5, the grid: `ref` 15, `api` 3, `spec`
    2.5; the trap grid is skipped there), under the 300-minute job timeout and
    GitHub's 6-hour limit even at half the measured speed.
* **A64 exhaustive sweeps.** `a64sweep`
  (`tests/HardwareFloatTest/A64Sweep.lean`, run by
  `scripts/a64-sweep-tests.sh`) runs one A64 instruction on every input of
  a range with the driver's binary `sweep` command (unary: the operand is
  the index) or `sweep2` (half operand pairs: `a` = bits 0–15 of the
  index, `b` = bits 16–31), one driver process per shard, and compares the
  whole destination and the FPSR cumulative flags of every record (16
  bytes: result, FPSR, status; FPSR starts at 0, no trap enabled).
  Models: `api` (the default and the model of the recorded runs: the compiled public
  API `F16`/`F32`/`F64`, through the `@[csimp]` hooks into
  `AArch64Float.Fast`: `…With` in the FPCR rounding mode when no other
  FPCR bit is set, and under FPCR = 0 also the default projection, for the
  integer conversions too; `…Env` otherwise),
  `ref` (`AArch64Float.Ref.EnvOps`) and `spec`.  Exit status: 0 pass,
  1 mismatches, 2 usage (a range outside the source width or empty),
  3 infrastructure (driver missing, short output, any byte after the
  advertised records, a `U`/`E` reply to an op the driver advertises), so
  a misconfigured shard cannot count as coverage; 77 skipped (a `SKIP`
  line, nothing checked) when the driver's `cpu`/`ops` replies say the CPU
  lacks the op (`bfcvt` without FEAT_BF16, the half ops or `FZ16` without
  FEAT_FP16).  The driver's `cpu` line (MIDR, HWCAPs) is printed with
  every run and kept in the script's logs; `a64-sweep-tests.sh` reports
  skipped sweeps separately from passes, validates the `nightly` shard
  and slice bounds and rejects a selection that schedules no sweep.  The
  rules are checked on any machine against a stand-in driver
  (`scripts/a64sweep-fixture-test.sh`, CI job `build`).  `--fault` applies the
  A64 fault variants of `a64hwdiff` (`applyFault`: no `swap` on unary
  ops, `ulp` only on finite and integer results, `nan` only on NaN
  results).
  - The sweeps (`a64-sweep-tests.sh list`): the binary32 unary
    instructions `fsqrt`, `fcvt` to double and to half, `fcvtzs`/`fcvtzu`
    to `W` and `X`, `scvtf`/`ucvtf` from `W`, and `bfcvt`, on all 2^32
    inputs in FPCR = 0 (10 sweeps); every operand pair of the native half
    instructions `fadd fsub fmul fdiv fnmul fmin fmax fminnm fmaxnm fcmp
    fcmpe` in each of the four `RMode` settings (44 sweeps of 2^32); and
    every input of the half unary instructions (`fsqrt fneg fabs`, `fcvt`
    to single and double, the 20 float-to-integer forms) in the four
    `RMode` settings and with `FZ16`, `FZ`, `DN` and `FZ` with `FZ16`.
  - binary16 and bfloat16 against the specification: the x86 half sweeps
    (`halftest`, above) already check the format-generic arithmetic
    (`Ref` and `Spec` at binary16 and bfloat16 against an independent
    integer oracle in every mode); the A64-specific behaviour (tininess
    before rounding, `FZ16`, the A64 NaN rules, `bfcvt`) is covered by the
    hardware sweeps above through the API, which is proved equal to the
    specification.
  - Runs: not in CI.  The set is run by hand, locally, at low priority, as
    `scripts/a64-sweep-tests.sh nightly <shard> 16 <slice> 4 api` for
    every shard and slice (16 shards of each sweep's range, a quarter of
    the sweeps per slice), with the recorded runs in `STATUS.md`.
    One-off evidence (Graviton4, 8 vCPUs, `--shards 8`,
    model `api`): 21 of the 54 sweeps in full (the ten binary32 unary
    sweeps and the eleven binary16 pair sweeps in round to nearest), 2^32
    cases each, 0 mismatches.
  - Sizing, measured on Graviton4 with 8 driver processes: a 2^32 sweep
    takes 742–1000 s for most ops, about 2000 s for `fminnm`/`fmaxnm`
    (more operands take the reference path) and `fcvtzs`/`fcvtzu` (out of
    range inputs saturate through the reference path); the 21 sweeps
    took 6.8 h, the whole set projects to 16.4 h, i.e. 131 vCPU-hours.
    One shard of one slice (1/16 of the range of 13 or 14 sweeps) is
    about 2 vCPU-hours.
* **A64 `bfcvt`**.  `bfcvt` is the only A64
  bfloat16 instruction in scope: its operand is binary32, so its whole
  input space is the 2^32 binary32 patterns, and there are no bfloat16
  operand pairs on A64 (the format-generic bfloat16 arithmetic, unary
  inputs and operand pairs are swept against the `tests/half` oracle by
  the half sweeps above).  The oracle `HardwareFloatTest.A64.BFOracle`
  (`tests/HardwareFloatTest/A64BFOracle.lean`) transcribes `FPConvertBF`,
  `FPUnpack`, `FPConvertNaN` and `FPRoundBase` with `isbfloat16` step by
  step on natural numbers (it imports nothing from the library), with the
  exceptions in pseudocode order and the trap taken at the first enabled
  one (the library's default `TrapImpl`: report that one, write the
  untrapped flags raised); its own known answers (the three hardware
  self-check cases and the bit examples of docs/SPEC.md §20) are checked
  first.  Models (`A64BFCvt.lean`): `api` (`F32.toBF16With env.mode` when
  FPCR sets only a rounding mode, otherwise `F32.toBF16Env env`, and under
  FPCR = 0 also `F32.toBF16`), `api-env` (`F32.toBF16Env` always), `ref`, `spec`.
  Compared: the bfloat16 result and the six flags exactly, or the trap
  cause and the FPSR written.  Input sets: `all` (2^32) and `edge` (the
  2^25 operands with exponent field 0 or 255; `FZ` and `DN` act on no
  other operand, `Spec.bfcvt_fz_of_not_subnormal`,
  `Spec.bfcvt_dn_of_not_isNaN`).
  - `lake -d tests test` block `a64-bfcvt` (about 2.7·10^6 comparisons, 3.5 s on
    4 cores): every bfloat16 value as `hi <<< 16` with eight low halves
    (`api`, RN) and four (`api` RP RM RZ, `ref` RN); a stride through the
    edge set plus the subnormal and NaN extremes and 4000 random operands
    biased to the edge exponents in 32 control settings (the four `RMode`
    settings with nothing, `FZ`, `DN`, both, `FZ16`, `AHP`, `AHP` and
    `FZ16`, all of them; `api` and `ref`) and 13 trap settings (`api`,
    `api-env`, `ref`); `spec` on a sample in 7 settings.  A fault variant
    is applied to the library models and must be detected by each.
  - `a64bfcvt spec` (`scripts/a64-bfcvt-tests.sh nightly`, 8 shards, run
    by hand, locally): all 2^32 operands in FPCR 0, RP, RM, RZ
    and with all five trap enables (`9F00`), and the edge set in 24
    settings (`FZ`, `DN`, `FZ`+`DN` in each `RMode`; `FZ16`, `AHP`, all
    controls; `IOE`, `UFE`, `OFE`, `IXE`, `IDE`, `FZ`+`UFE`, `FZ`+`IDE`,
    all traps with `FZ`+`DN`, all traps in RZ).  Cost: about 3.3 µs per
    operand on one core, the oracle included, with `Ref` behind the API
    (measured on an x86 build host: `api` and `ref` 3.3 µs, `spec` 4.9 µs,
    `api` under FPCR = 0 8.7 µs since it also checks the default
    projection), so
    one 2^32 sweep is about 4 core-hours (10.4 under FPCR = 0) and the
    whole set about 27 core-hours, 8 shards of about 3.4 core-hours.  Too
    slow for every push, so it is run locally; with the fast `bfcvt` behind
    the API the `api` sweeps are much cheaper than these figures.
  - `a64bfcvt hw` (the driver's binary `sweep bfcvt`, one driver process
    per shard): the hardware against the oracle on every record (whole
    64-bit destination, FPSR flags, trap status), and against the library
    on every `--lib-stride`-th operand; exactly the declared number of
    records must arrive (fewer, or any byte after them, is an
    infrastructure error, exit 3), and a CPU without `FEAT_BF16` gives
    `SKIP`, exit 77.  `--fault` mutates only the library predictions (the
    oracle's stay clean), so the hardware fault lines detect faults through
    the library comparison alone.  `scripts/a64-bfcvt-hw.sh` runs it
    on an AArch64 host with `FEAT_BF16`: `a64hwdiff --ops bfcvt` in every
    non-trap setting (`ref`), the four `RMode` settings (`spec`, `api`), the
    known answers and the trap settings whose enables stick (the driver's
    `traps` mask; none on Graviton4, so that run is logged as skipped);
    the edge set in 15 settings; all
    2^32 operands in RP, RM, RZ and RN (RN is also
    `a64sweep --op bfcvt`, against the API).  `tests/hw/a64/bfcvt-fixture.py`
    is a stand-in for the driver's `sweep bfcvt` (not an oracle), for
    testing the harness on any machine (defects `wrong short extra trap
    nobf16`).  On a Graviton4 (8 cores) `a64-bfcvt-hw.sh all` takes about
    18 minutes: steps 1 to 3 about 30 s, each 2^32 sweep about 4 to 5
    minutes.  Its run found no mismatches in 4 · 2^32 + 15 · 2^25
    operands (1.77 · 10^10 records) and 2.9 · 10^6 `a64hwdiff` commands.
  - Fault lines: `a64-bfcvt` (`ulp nan flag zerosign`), `a64bfcvt-hi`
    (`ulp nan flag`: the largest finites in RZ, infinity, the first NaNs),
    `a64bfcvt-edge` (`nan flag zerosign`: flushed subnormals and default
    NaNs under `FZ`+`DN`), and the same two slices on hardware
    (`a64bfcvt-hw-hi`, `a64bfcvt-hw-edge`, the arm64 job, the fault on
    the library predictions on every 16th operand; skipped without
    `FEAT_BF16`).  No `swap`
    (one operand).
* **A64 reference implementation against the specification.** `lake
  test` block `a64-ref` (`A64RefCheck.lean`) runs every op of the driver
  protocol through `spec`, `ref` and `api` without hardware, on the corpus
  in FPCR = 0 (and the three directed `RMode` settings for one- and
  two-operand ops) and on 1500 random commands per op with a random
  FPCR setting of `envTable` (trap enables included) and starting FPSR.
  All three must agree on the whole destination and FPSR, and on a trap
  on the exceptions reported and the FPSR written (default `TrapImpl`).
  It also checks the operand-swapped known answers against `spec`, and
  the hardware trap comparator on synthetic trap replies.  Under a fault
  variant only the `ref` and `api` sides are faulted, and a variant counts
  as detected only if both comparisons detect it.
* **The AArch64 C view against the C contract.** `lake -d tests test` block `a64-c`
  (`A64CView.lean`) evaluates the compiled C view (`AArch64Float.C.Double`,
  `Single`) on special values and random operands (all pairs for the binary
  operations, triples of the first twelve for `fma`) and decides the core
  contract of each result: `BinOp.Permitted`, `UnOp.Permitted`,
  `FmaPermitted`, `ConvertPermitted`, `ToIntPermitted` (value and flags)
  and `MinMaxFlagsOK` for the flags of `fminnm`/`fmaxnm`.  It is a
  conformance check, not a bit-exact oracle: NaN payloads and the flags of
  the arithmetic operations are not constrained by the contract.  Fault
  variants `swap ulp nan flag zerosign` (`flag` flips invalid of
  `fmin`/`fmax` and inexact of the integer conversions; `nan` changes the
  payload of a NaN result of `-x` and `fabs`, the only operations whose NaN
  payload the contract fixes).  The integer to floating conversions are
  compared bit-exactly with `IEEEFloat.Spec.ofInt refPolicy`, flags
  included for the API forms.  64-bit random operands use all 64 bits.
* **Fixed-width integer conversions and C-view classification.**
  `lake -d tests test` block `toint` (`ToIntEdge.lean`) compares the compiled
  `toInt32?`, `toInt64?`, `toUInt32?` and `toUInt64?` of the x86 API
  (`F64`, `F32`) and of both C views (`C.Double`, `C.Single` on x86 and on
  A64) with `IEEEFloat.Spec.toInt?` on the operands next to every integer
  boundary, special values and random operands, plus hand-worked known
  answers.  Fault variant `ulp` adds one to every defined result of the
  compiled side.  Block `a64-classify` (`A64CClassify.lean`) compares the
  compiled `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal` and
  `fpclassify` of `C.Double` and `Single` on A64 (`IEEEFloat.C.Double`/`Single`,
  which run the `@[csimp]` hooks of `IEEEFloat/C/Types.lean`) with the generic
  `IEEEFloat.C` definitions at the format, which have no hook, on the
  special-value corpus and random operands.
* **`strtold`**.  `tests/literals/strtold_oracle.c`
  (built by `make -C tests/literals` to `tests/.lake/literals/strtold-oracle`)
  checks at startup that `long double` is the x87 format
  (`LDBL_MANT_DIG == 64`, `LDBL_MAX_EXP == 16384`); otherwise it prints
  `SKIP …` and exits 5, and `littest x87` exits 77.  It reads lines `M S`
  and prints the 80-bit result (sign and exponent, then the 64-bit
  significand), the characters consumed, the length, the exceptions raised
  (cleared before the call; `fetestexcept` covers the x87 status word and
  MXCSR) and `ERANGE`, in the "C" locale.  `lake -d tests exe littest x87` gives it
  each `l`/`L` constant our parser accepts, with the suffix removed, and
  requires it to consume the whole string.  The inputs: long decimals near
  the halfway points of the 64-bit significand in the normal and subnormal
  ranges and at the overflow threshold, extreme and enormous written
  exponents, subnormals and hex constants, every suffix and rejected
  inputs, then random strings, in the four modes.  Acceptance and the
  `wrongType`/`syntax` class come from the independent recogniser, as for
  `strtod`; on every `l`/`L` constant the `double`/`float` entry points must
  give `ParseError.wrongType` (`ofCLiteral`: `ParseError.longDouble`).  Signed constants
  (`X87.Ext.ofSignedLiteral?`) are compared on the signed text in nearest-even.
  Flags: glibc 2.34 `strtold` raises overflow, underflow (tininess after
  rounding) and inexact as IEEE 754 specifies; no disagreement on any of
  IE, ZE, OE, UE or PE turned up in about 2.5 million comparisons, so all
  five are compared.  DE is not reported by the oracle, and ours must be
  clear.  `errno` is recorded but not compared.  Round to nearest away and
  round to odd are covered by an in-process check of `roundBits Format.x87`
  against `X87.Ext.ofCLiteralWith?` in all six modes.  Quick mode (CI): 118940
  checks, about 11 s; `full` (nightly): about 2.5 million checks, 13
  minutes.  Fault line `littest-x87` (`ulp flag zerosign`).
* **x87 printing**.  `printtest --x87` runs the x87 printers
  on random and boundary encodings (every class, both signs, the binade and
  subnormal edges, pseudo-denormals, unsupported encodings) against
  `tests/literals/shortest_oracle.c` queries of type `l`: `%.*Le` digit
  counts (with the grid neighbours in down, toward zero and up), `%La` in
  all four modes compared by exact value (glibc prints x87 values as
  `0x8.…p`, not `0x1.…p`) and read back with `strtold`, and `strtold` of
  our decimal and hex strings.  glibc 2.34's `%Le` reads a pseudo-denormal
  as a denormal (it ignores `J`), so the digit-count query is given the
  equal canonical normal; `%La` prints its value correctly.  Unsupported
  encodings are checked against the raw form, from both printers, and
  `X87.Ext.parseHexOutput`.  The oracle answers the `l` queries only where
  `long double` is the x87 format (`LDBL_MANT_DIG` 64, `LDBL_MAX_EXP`
  16384, at least 10 bytes); elsewhere it answers them with a `SKIP` line,
  still answers the binary64 and binary32 queries, and `printtest --x87`
  exits 77.  The `digits` fault appends digits only to a nonzero value and
  only when the longer string reads back to the same bits.
  Quick mode (CI): 70800 checks, 6 s; `full` (nightly): about 3.1 million,
  4 minutes.  Fault line `printtest-x87` (`ulp nan zerosign digits jbit`;
  `jbit` prints the pattern with `J` as the exponent implies).
* **binary128 parsing**.  `tests/literals/strtof128_oracle.c`
  (built by `make -C tests/literals` to `tests/.lake/literals/strtof128-oracle`)
  calls `strtold` where `long double` is binary128 (`LDBL_MANT_DIG == 113`,
  `LDBL_MAX_EXP == 16384`, AArch64) and glibc's `strtof128` on `_Float128`
  elsewhere; it never uses the x87 format, and where neither exists it
  prints `SKIP …` and exits 5 (`littest f128` exits 77).  Its first line
  names the entry point (`I strtold`, `I strtof128`); then the protocol of
  `strtold_oracle.c` with 32 hex digits.  `lake -d tests exe littest f128` runs the
  inputs of `littest x87` moved to binary128 (halfway points of the 113-bit
  significand, the overflow threshold `(2 − 2^−113)·2^16383`, the subnormal
  range down to `2^−16494`, the values just below `2^−16382`, enormous
  exponents, every suffix, rejects, random strings) in the four modes, and
  `roundBitsWith .beforeRounding Format.binary128` against
  `F128.ofCLiteralWith?` in all six modes.  Flags: all five compared.  The
  only allowed difference, and only with `strtof128`, is UE for an inexact
  result of magnitude exactly `2^−16382` whose input is below `2^−16382` in
  magnitude, judged from the input's exact rational value: glibc 2.34 on
  x86-64 detects tininess after rounding, our binary128 entry points before
  (`f128Policy`).  An exact `2^−16382`, or a value above it rounded down to
  it, is never exempt; ten known answers (`exemptionCases`, tag
  `l-exemption`) check the rule on every run.  The allowed cases are
  counted (`allowed: UE, …`; 174 of 121834 checks in quick mode).  With
  `strtold` on AArch64 nothing is allowed.  Quick mode: 121834 checks,
  about 40 s on this host under `nice -n 19` with 4 cores.  Fault line
  `littest-f128` (`ulp flag zerosign`).
* **C library `strtod`, `strtof`, `strtold`**.  `lake -d tests exe littest strtod`
  (`HardwareFloatTest.StrtodTest`) sends whole C strings, with leading
  white space, a sign, a body and trailing characters, to the oracles above
  (`strtod_oracle.c` types `d` and `f`, `strtold_oracle.c`,
  `strtof128_oracle.c`) in the four modes, and compares the result
  pattern, the number of characters consumed, the five flags and `ERANGE`.
  Bodies: grammar-valid constants with their suffixes, values near binary64
  and binary32 rounding boundaries, partial and complete `INF`, `INFINITY`,
  `NAN` and `NAN(…)` in mixed case with random n-char-sequences, and
  garbage over the grammar's alphabet; tails: empty, a partial exponent
  (`e`, `e+`, `p-`), `x`, `.`, a suffix or more garbage.  On x86-64 the
  x86 entry points (`long double` = x87) are checked, and binary128
  through `Strtod.toBits .afterRounding Format.binary128` against
  `strtof128`; on AArch64 the A64 entry points (`long double` = binary128).
  On either host the A64 entry points are also compared with the x86 ones
  at binary64, binary32 and binary128: they differ only by underflow (and
  with it `ERANGE`) on an inexact result of the smallest normal magnitude
  whose exact value is below it.  One libc behaviour is accepted: glibc
  2.39 (Ubuntu 24.04; not 2.34) stores `ERANGE` for `NAN(n-char-sequence)`
  when the sequence is a `strtoull` subject whose value exceeds `2^64 − 1`,
  although the result is a quiet NaN and no exception is raised; C11
  7.22.1.3p10 calls for `ERANGE` only when the result overflows or
  underflows, and ours does not store it.  Each oracle is first sent the
  probe `nan(0x10000000000000000)`; only if it reports `ERANGE` there is
  that difference accepted, on exactly those inputs (`payloadOutOfRange`,
  which reads the payload independently of `Strtod.payloadOf`), with the
  bits, flags and end pointer still compared; the cases are counted under
  `…/nan-payload-erange`.  Nothing else is allowed.  A new-line
  cannot be sent through the line protocol; the unit block `strtod`
  (`HardwareFloatTest.StrtodUnit`) covers it, and checks the scanner
  against an independent recogniser of the grammar, which also requires a
  numeric subject's text to be a number.  Quick mode (CI):
  1,115,013 checks, 19 s on this host; `full` (nightly) 20,994,621,
  6 minutes.  Fault line `littest-strtod` (`ulp flag zerosign nan end erange`;
  `end` moves the end pointer one character on, `erange` flips `ERANGE`,
  `nan` flips the lowest payload bit of a NaN result).
* **`printf` conversions**.  `lake -d tests exe printtest printf`
  (`HardwareFloatTest.PrintfTest`) sends lines `T M HEX SPEC` to
  `tests/literals/printf_oracle.c` (built by `make -C tests/literals` to
  `tests/.lake/literals/printf-oracle`), which sets the rounding mode with
  `fesetround` and answers with the text `snprintf` writes (`R …`, trailing
  spaces kept).  `T` is `d` (`double`), `f` (`float`, passed as the
  `double` it promotes to), `l` (x87 `long double`, `%L…`; skipped where
  `long double` is not the x87 format) or `q` (binary128: `%L…` where
  `long double` is binary128, `strfromf128` elsewhere, which takes only
  `%[.precision]conv`, so only such specifications are sent there).  The
  whole output must be equal.  Specifications: each flag with probability
  1/4, no width or one up to 40, no precision or one up to 30 (45 for `l`
  and `q`), any of the eight conversions.  Values: random encodings of
  every class (for `l`, unnormals, pseudo-denormals, pseudo-infinities and
  pseudo-NaNs too), small dyadic rationals `m · 2^-k` (so that rounding
  positions fall on ties), and boundary encodings under 56 fixed
  specifications in all four modes.  One exclusion: glibc 2.34's `%Le`,
  `%Lf` and `%Lg` of an x87 pseudo-denormal with a nonzero fraction drop
  the integer bit (they print the denormal with the same fraction), while
  its `%La` keeps it; our conversions print the value, and for those three
  conversions glibc is sent the equal canonical normal (biased exponent 1)
  instead.  One glibc deviation is accepted: under `%#g`/`%#G`, when the
  rounding to `P` significant digits carries the exponent from `P − 1` to
  `P` so that the exponential style is chosen, C11 7.21.6.1p8 keeps `P − 1`
  fraction digits (`%#.3g` of `999.5` is `1.00e+03`) and glibc 2.34 prints
  none (`1.e+03`, the text of `%#.0e`).  Those cases, and only those,
  accept that text, computed by our side; they are counted and reported,
  and 216 fixed `%#g` queries at the carry (`d-hand`) run in every mode.
  The probes must answer with one exact line and exit status 0, and the
  host's native `long double` is required: on x86-64 the x87 type and
  `strfromf128`, on AArch64 binary128 `strtold`/`snprintf`.  A `U` reply
  to a query counts as a malformed answer, since only specifications the
  oracle supports are sent.  Quick mode (CI): 321,976 checks (24 of them
  `%#g` carries accepted), 8 s on this host; `full` (nightly): 6,021,976,
  2.8 minutes.  Fault line `printtest-printf` (`ulp mode width case
  zeronan`: the encoding one higher, the directed modes swapped, one more
  column of width, the conversion's case flipped, an infinity or a NaN
  under the `0` flag padded with zeros after the sign).
* **binary128 printing**.  `printtest --f128` runs the
  binary128 printers on random and boundary encodings (every class, both
  signs, binade and subnormal edges, powers of two, NaN payloads) against
  `shortest_oracle.c` queries of type `q`: `printf("%.*Le")`/`printf("%La")`
  and `strtold` where `long double` is binary128, `strfromf128` with
  `"%.Ne"` and `"%a"` and `strtof128` elsewhere.  The digit count of our
  shortest decimal must equal glibc's, our nearest decimal its nearest when
  that reads back, glibc's `%La` string must equal our hex string without
  the suffix (glibc prints binary128 as `0x1.…p`) in all four modes, and
  glibc must read our decimal and hex strings back to the pattern.
  Infinities and NaNs print in the hex form from both printers and are
  checked by our parser.  The oracle answers the probe `P q 0` with the
  entry points it uses.  Quick mode: 55910 checks, about 25 s on this host.
  Fault line `printtest-f128` (`ulp nan zerosign digits`).
* **x87 hardware**.  The driver
  (`tests/hw/x87/driver.c`, `tests/hw/x87/ops.S`, built to
  `tests/.lake/hw/x87-hw`) executes one x87 instruction per command,
  `<op> <cw> <a>` with the operand in its memory format, and replies
  `R <result> <sw>`.  Each stub saves the caller's control word and MXCSR,
  runs `fninit`, loads the control word with `fldcw`, loads the operand
  (`fld m80fp`, or the memory operand of the load under test), executes the
  instruction, and at once stores the status word with `fnstsw`, before
  `fstp m80fp` (which clears `C1`) stores a register result or `fstp st(0)`
  pops the operand of a non-popping store; the stack is empty on return and
  the caller's state restored.  After the `fstp m80fp` of a register result
  the stub reads the status word again and ORs its exception, `SF` and `ES`
  bits into the reported word, so a flag raised by the store itself is
  checked too (the flags are sticky; `C1` stays as the instruction left
  it).  The destination memory is prefilled with
  `0x5a` bytes.  Ops: `fld` at `m32fp`, `m64fp`, `m80fp` (the last with
  `fstp m80fp`: the round trip, run on the whole 80-bit corpus, so the
  harness cannot canonicalise an operand unnoticed), `fild` at 16, 32 and
  64 bits, `fst`/`fstp` at `m32fp` and `m64fp`, `fist` at 16 and 32 bits,
  `fistp` and `fisttp` at 16, 32 and 64 bits, `fchs`, `fabs`, `fxam`.
  The model is the `X87.Ext` API (`ofF32With`, `ofF64With`, `ofInt16`/
  `ofInt32`/`ofInt64`, `toF32With`/`toF64With` and `cvt16With` …
  `cvt64With` in the control word's rounding mode, `cvtt16With` …
  `cvtt64With`, `neg`, `abs`, `fxam`), whose `Status` gives `C1` for every
  op (`fild`, `fchs` and `fabs` raise nothing and clear it, as their SDM
  pages state).  Two more ops, `cvts128` and
  `cvtu128`, are not instructions: they are the C compiler's conversions
  of a `long double` to `__int128` and `unsigned __int128` (GCC on x86-64
  calls libgcc's `__fixxfti` and `__fixunsxfti`), with the C exception
  flags.  C11 6.3.1.4p1 leaves an out-of-range conversion undefined, and
  libgcc does not raise invalid for every one, so they check `toInt128?`
  and `toUInt128?` one way only: where the specification gives a value,
  the C result must be that value without invalid.
  `cpu` reports the vendor, the model name and `LDBL_MANT_DIG`/`sizeof(long
  double)`, which must be `64/16`.  Inputs: for 80-bit operands, every
  canonical class and every non-canonical class (pseudo-denormals with
  zero and nonzero fractions, unnormals at exponents 1, 2, 63, 64, 16383,
  16446, 32765 and 32766 including pseudo-zeros, pseudo-infinities, and
  pseudo-NaNs with and without the quiet bit), quiet and signalling NaNs
  with distinct payloads, both signs; significands halfway (and one below
  and above) at every bit position, at every x87 exponent from above the
  binary32 and binary64 overflow thresholds down through their subnormal
  ranges to below half the smallest subnormal; the integer boundaries at
  16, 32, 64 and 128 bits (the limits, the minimum integer, just inside and just
  outside, halves, quarters and small offsets, with their bit-pattern
  neighbours): 71768 operands.  For the loads, the binary32 and binary64
  edge encodings (all classes, subnormal boundaries, NaN payloads) and the
  integer boundaries.  Then seeded random operands (`--n` per op and
  control word, `--seed`): uniform bit patterns, special exponents with
  random `J`, and values in the exponent windows around each op's rounding
  boundaries with structured significand tails.  The public x87 functions run the
  proved fast implementation (`X86Float/X87/Fast/Csimp.lean`). On an AMD EPYC
  9R14, 10^7 random inputs per op (23 ops, 235169468 checks with the
  corpus) take about 1400 to 1800 core-seconds (21 to 32 s on 192 shared
  cores), so about 6 to 8 minutes on a 4-core runner, so CI runs 10^7 per op
  (`scripts/x87-hw-tests.sh ci`) and the nightly `x87-long` job 3·10^7.
  Before the fast paths, with exact rational arithmetic, a check cost
  11–30 µs on one core.
* **x87 exhaustive sweeps.** `x87hwdiff sweep --op fld32|fild32` uses the
  driver's binary `sweep <op> <cw> <start> <count>` command (16-byte
  records: the 10 result bytes, the status word, 4 zero bytes) and compares
  each record as above.  Each shard reads its stream to the end, which must
  be exactly 16 bytes per operand: a short stream, a partial record or
  bytes after the last record are an infrastructure error (status 3).
  `scripts/x87-hw-tests.sh` checks this with stand-in drivers that append a
  stray byte or drop the last one.  About 10.7 µs per input on one core of the AMD
  EPYC 9R14 (shard 0 of 16, both sweeps: 5764 core-seconds, 69 s on 192
  cores, no mismatch), so both sweeps together are about 26 core-hours;
  `scripts/x87-sweep-tests.sh <shard> 16` splits them into 16 shards,
  each about 1.6 core-hours, run by hand, locally (recorded runs in
  `STATUS.md`).
* **x87 arithmetic and comparisons**.
  `tests/hw/x87/arith.S` adds one stub per encoded form; the driver's
  `<op2> <cw> <a> [<b> [<c>]]` command loads `ST(1) = b` and `ST(0) = a`
  (or `ST(0) = a` and the memory operand `b`) and replies
  `R <r0> <r1> <sw> <rflags>`: the registers left on the stack after the
  instruction, stored with `fstp m80fp` in stack order (`-` where none),
  the status word read with `fnstsw` at once after the instruction, and
  for the `fcomi` family RFLAGS read with `pushfq` at once after it.  Every
  instruction under test is written as its SDM opcode bytes (`ST(i)` is
  `ST(1)`), not as an AT&T mnemonic, since GNU `as` swaps
  `fsub`/`fsubr` and `fdiv`/`fdivr` in the `ST(i), ST(0)` forms; the
  object decodes (`objdump -M intel`) to the SDM form of each.  Before the
  instruction each stub sets `C3`, `C1` and `C0` to 1 (`fnstenv`, OR
  `0x4300` into the saved status word, `fldenv`), so the harness sees that
  the instruction writes `C1` and the comparison codes; under that preset
  the conversion ops that clear `C1` (`fld`, `fild`, `fldz`, `fchs`, `fabs`,
  `fisttp`, `fistp`, `fstp`) were also seen to clear it.
  The model is the `X87.Ext` API (`X86Float/X87/API.lean`):
  `Ext.arithWith op rm dst src` with `dst = ST(0)` for `op ST(0), ST(1)`
  and `dst = ST(1)` for `op ST(1), ST(0)` and its popping form,
  `arithF32With`, `arithF64With`, `arithInt16With`, `arithInt32With`,
  `sqrtWith`, `fcom`, `fcomF32`, `fcomF64`, `fucom`, `ftst`, `fcomi`,
  `fucomi`.  Inputs: all pairs of 228 80-bit values (each
  canonical and non-canonical class with distinct payloads at both signs,
  so NaN pairs with equal significands and opposite signs occur in both
  orders, and the mixed precedence cases: a quiet NaN with a denormal, a
  denormal dividend over zero, an unsupported operand with a signalling
  NaN; and significands with structured tails at the exponents around the
  denormal threshold, 1, the cancellation distance and the overflow
  threshold), those values against the conversion harness's binary32,
  binary64 and integer memory corpora, and for the one-operand ops its
  80-bit corpus; then
  `--n` seeded random tuples per op and control word (independent
  encodings, close exponents, exponent sums and differences at the ends of
  the range, a class value against a random one; exact squares for
  `fsqrt`).  On the AMD EPYC 9R14 every form agrees with the
  specification (corpus: 8.9·10^6 checks; `x87-arith-tests.sh ci` with
  `N=250000`, 10^6 random per op: 7.2·10^7 checks, 4347 core-seconds, 73 s
  on 192 cores), including `DE` from a pseudo-denormal, an unsupported
  operand against a NaN, a signalling NaN memory operand, the comparison
  codes and flags, and `C1`, except as below.  `TOP` in the status word
  read after the instruction must show the registers the form leaves
  (`fninit` leaves `TOP` = 0, the stub's loads decrement it, each pop
  increments it: 6 after the forms that keep both registers, 7 after the
  popping forms, `fcomp`, `fucomp` and the memory forms, 0 after `fcompp`,
  `fucompp` and `fcomp m32fp/m64fp`), and each stub ends with `fnstenv`,
  whose tag word must be `0xFFFF` and `TOP` 0: the stores emptied the
  stack.  The register fields alone cannot show a missing pop: a stub with
  `fadd ST(0), ST(1)` for `faddp` or `fcomp` for `fcompp` stores the same
  values (the `pop` fault variant).
  The harness sends the operands through the driver's binary `bin2`
  command (48-byte records each way, the same stubs; a mismatch is
  reported as the text command, which replays it), and `--profile` prints
  the time per check of generation, driver and model for each op.  Cost
  with the fast kernels, on one core of the (shared, loaded) AMD EPYC
  9R14: about 25 µs per check for the arithmetic and 9 to 12 for `fsqrt`,
  the comparisons and the sequences, of which generation is about 3 µs and
  the driver about 2; the rest is the model.  For the arithmetic the
  model's time is the specification's slow path: on the random pairs about
  55% take the fast kernels (about 1 µs), while a denormal or
  pseudo-denormal operand (about 10% of pairs) or an addition whose
  exponents are too far apart for the kernel (about 9%) costs 115 to 130
  µs.  `x87-arith-tests.sh ci` with `N=250000` (10^6 per op): 7.2·10^7
  checks in 1565 user-seconds.  At 10^7 per op (66 ops) that is about 3.6
  core-hours, about 55 minutes on a 4-core runner (no `timeout-minutes`
  on the hardware job: GitHub's 360-minute default).
  `scripts/x87-arith-tests.sh` keeps the `x87-hw-tests.sh` budget (CI
  `N=2500000` per control word, nightly `7500000`), overridable with `N=`.
* **x87 under the full control word**.  `tests/hw/x87/exec.S` has one stub per op, in the method of the
  observation harness `obs.S`: `fninit`, all eight registers filled with
  the sentinel `7FFF:A5A5A5A5A5A5A5A5` and freed, `fldcw` of the case's
  control word, the operands loaded, the preset status word written
  (`fnstenv`, every bit but `TOP` replaced, `fldenv`), `xor %eax, %eax`
  (`ZF PF CF` = 1 1 0, which no comparison writes), the instruction, then
  `fnstsw`, `pushfq` and `fxsave` (none of them waits), and `fwait`.  An
  unmasked exception is delivered there as `SIGFPE`; the driver's handler
  checks that it is at the stub's `fwait`, copies the x87 state of the
  signal context and resumes after the `fwait`, at the stub's non-waiting
  `fninit`.  So a case with no fault costs no signal and no `sigsetjmp`.
  The driver's `bin3 <op> <count>` takes 48-byte records (operands, preset,
  control word) and returns 64-byte ones (`R6`, `R7`, the memory
  destination, the status word at once and in the saved state, the
  abridged tag word, the `SIGFPE` bit, RFLAGS); a mismatch is printed as
  the text `exec` command, which replays it.  Inputs per op and control
  word: the arithmetic corpus (the conversion corpus for the loads and stores; `--corpus share`,
  CI: each tuple once, spread over the 156 control words; `all`, nightly:
  every tuple under every one), and `--n` cases of each family `random`
  (the arithmetic and conversion generators), `pcb` (results near overflow, tiny at every
  exponent down to −16448, just below 2^−16382, far beyond either end for
  the rebias, significands structured at the 24- and 53-bit rounding
  positions, squares of 25-bit odd numbers for `fsqrt`), `den` (denormal
  and pseudo-denormal operands against zeros, NaNs, infinities and normals)
  and `store` (`fst` around and beyond the m32/m64 overflow and underflow
  thresholds, `fist` around the integer limits).  On the AMD EPYC 9R14,
  `--corpus share --n 250` (the CI size): 1.07·10^7 checks, 0 mismatches,
  about 450 core-seconds; the arithmetic costs about 60 µs per check
  (the model at precision control single and double, and the exact
  rational result `exec…` computes for the tininess and rebias rules),
  the other ops 3 to 10.  `x87execdiff --fault` takes `pcignored`,
  `norebias`, `memstore`, `priority`, `cmpcodes`, `noes` and `noneum` (see
  `tests/fault-matrix.txt`).
* **`C1` after `fcomi`**.  The SDM Vol. 2 `FCOMI` page
  says `fcomi`, `fcomip`, `fucomi` and `fucomip` set `C1` to 0; the AMD
  EPYC 9R14 and the Intel Xeon 8488C both leave it unchanged (with `C1` = 1
  before the instruction it is still 1; flags, `ZF PF CF`, `C3 C2 C0` and
  the registers are as specified).  The specification follows the
  hardware.  The regular stubs of these four preset only `C3` and `C0`
  (`C1` = 0, as `fninit` leaves it), where the two rules agree; the `_c1`
  stubs (family `vendor`) preset `C1` = 1 and require it to stay 1, on
  every vendor.  The vendor `cpuid` leaf 0 gives is printed with the
  result.  The fault line `x87arith-vendor` plants the SDM's rule (`C1`
  cleared) with the `c1` fault and must see it fail.  CI's hardware job
  writes the vendor and the outcome to its step summary; each nightly
  `hardware-long` copy runs the check and uploads its outcome with its
  vendor ID, and the CPU vendor coverage job reports the outcomes by
  vendor.
* **x87 consumer sequences**.  The stubs `seq_*` run the
  sequences GCC 11 and Clang 15 emit at `-O2`: `fild m64int` and, with the
  top bit set, `fadd m32fp` of 2^64; GCC's `long double → uint64` (`fld
  m32fp` 2^63, `fcomi`, then `fsubrp ST(1), ST(0)` (DE E1, which GNU `as`
  prints `fsubp`), `fisttp`, `btc` of the top bit, or `fstp ST(1)` and
  `fisttp`); Clang's (`fucomi` of 2^63 with `x`, `setbe`, `fldz`,
  `fcmovbe`, `fsubp ST(1), ST(0)` (DE E9), truncation by `fnstcw`, RC = 11,
  `fldcw`, `fistp`, `fldcw`, and the top bit xored); and that truncation
  alone at 16, 32 and 64 bits.  The status word is read after the last x87
  instruction.  The model composes the instructions of the `X87.Ext` API
  (`seqU64ToF80`, `seqF80ToU64Gcc`, `seqF80ToU64Clang`, `seqTrunc` in
  `X87ArithHw.lean`), and each composition must equal the library's
  sequence (`Consumer.u64ToExtWith`, `Consumer.extToU64With`,
  `Consumer.fistTrunc16Env` … `fistTrunc64Env`) and the API function
  (`Ext.ofUInt64` with no flags, `Ext.toUInt64?` where it is `some`,
  `Ext.cvtt16Env` … `cvtt64Env` with the flags and `C1`) or the case fails.
* **glibc `fmal` and `sqrtl`** (black box).  The driver's
  `lib_fmal` and `lib_sqrtl` call them through volatile pointers with the
  x87 control word set to `cw` and MXCSR's rounding to the same direction
  (`fesetround`), every flag cleared (`feclearexcept`, `fnclex`), and report
  the OR of the x87 and MXCSR flags.  Compared against `X87.Ext.fmaWith` and
  `X87.Ext.sqrtWith` on canonical operands only (random operands are made
  canonical; the corpus is the 46 canonical class values, all triples, for
  `fmal`, and the canonical values of the one-operand 80-bit corpus for
  `sqrtl`, 71607 of its 71854 values; the 247 non-canonical ones go only
  to `fsqrt`): the result bits where the specification's result is not a NaN
  (a NaN must be a NaN), invalid, divide-by-zero, overflow, underflow and
  inexact.  Not compared, from observation: the denormal-operand flag
  (`fmal` raises `DE` where the SDM's priority suppresses it, for example
  `0 × ∞ +` a denormal; `sqrtl` raises `DE` with invalid for a negative
  denormal, which the `fsqrt` instruction does not); invalid for
  `±0 × ±∞ + qNaN`, which `fmal` raises (C11 F.10.10.1 allows it) and the
  library's `fma` does not; non-canonical operands, which glibc reads as
  values rather than as unsupported (they are checked against the
  instructions).  `C1` is not compared.  With these exclusions both agree:
  8.7·10^6 checks with 10^6 random per function and control word.  Budget
  (`LIB_N` per control word): 25000 in CI, 250000 nightly; about 116 µs
  per `fmal` check on one core.
* **TestFloat `extF80` arithmetic**.  `extF80_add sub mul
  div sqrt` (rounding precision 80, tininess after rounding, the four x87
  modes) against `X87.Ext.arithWith` (with `fsub`/`fdiv` also against
  `fsubr`/`fdivr` on the exchanged operands) and `X87.Ext.sqrtWith`, and
  `extF80_eq le lt eq_signaling le_quiet lt_quiet` against
  `X87.Ext.cmpPredWith`, also against the condition codes and flags of
  `fcom`/`fucom` (eq) and `fcomi`/`fucomi` (lt, le).  testfloat_gen has no
  `extF80_mulAdd`.  Vectors with a non-canonical operand are excluded and
  counted (none occur at level 1); `C1` and the denormal-operand flag are
  not compared.  Level 1: 1025856 checks, no mismatch.
* **Known answers.** A few dozen hardware cases, each worked out by hand
  from the Intel SDM, with full outcomes.  They exercise the comparator on
  NaN payloads, flags and trap outcomes independently of the library's
  models; asymmetric cases appear in both operand orders.
* **Failures** print the exact driver command (operands in hex, replayable
  with `echo '<cmd>' | tests/.lake/hw/x86float-hw`, or for the reference
  libraries `echo '<line>' | <driver>`) and the run's seed; every
  random run is replayable with `--seed`.

* **Literal and printing time.** `lake -d tests exe litbench` times the public
  `F64.ofCLiteral?`, `F32.ofCLiteral?`, `Literal.toShortestDecimal` and
  `Literal.toHexString`, one call at a time (the best of `--reps` calls
  per input, the worst input per category), against the target of 1 ms
  per call.  Categories, per format: about-1000-character decimals at and
  beside midpoints; the exact decimal expansions of the smallest
  subnormal, the largest subnormal (767 significant digits in binary64),
  the smallest normal, the largest finite value and the midpoints at those
  boundaries, and their neighbours padded to about 1000 characters; huge
  and tiny written exponents with short and about-1000-digit mantissas;
  about-1000-character hex constants; random grammar-valid constants;
  and for printing, every power of two, the fraction extremes of every
  binade, the specials, structured edge values, and random bit patterns.
  `--check tests/lit-bench-baseline.txt` reads lines
  `<category>|<limit ns>|<recorded worst ns>` (the convention of
  `tests/bench-baseline.txt`, with times): a worst case above the limit
  times `--slack` fails, one above twice the recorded worst warns, and a
  listed category that is not measured fails.  CI (hardware job) runs it
  with `--slack 2` for runner noise; the nightly benchmark job with no
  margin on ten times the random inputs.  After changing the converter or
  the printers, re-record with
  `lake -d tests exe litbench --record tests/lit-bench-baseline.txt`.

## Fault injection

`scripts/fault-injection.sh` runs each harness against deliberately broken
variants of the model under test (`tests/HardwareFloatTest/Fault.lean`) and
requires each run to report failures.  Each harness command is first run
unmodified on the same inputs (same seed and sample count) and must pass;
a variant counts as detected only if the run completes and reports model
mismatches (`hwdiff` exit status 1).  Usage errors (2), infrastructure
errors such as a missing driver or malformed replies (3), and explicitly
requested ops or environments that the model cannot check (4) are never
counted as detections.  The variants are: swapped operands,
a one-ulp error, the wrong NaN payload choice, a flipped flag, a
misclassified zero sign, and, for the native path's harnesses only, a
flipped lowest bit on the results of the native branch (`native`).  `tests/fault-matrix.txt` lists which variants
apply to which harness (`tests/fault-matrix-reflibs.txt` for the
reference-library cross-check, which needs `scripts/fetch-reflibs.sh` and
runs in the `reference-libraries` job); a variant is omitted only when the harness's
contract above does not check the affected bits.

`x87arithdiff` takes `--fault` with `ulp`, `nan`, `flag`, `zerosign`,
`jbit`, `c1` and `late` as for `x87hwdiff` (`c1` flips `C1` where the
instruction writes it, and clears it where the `fcomi` family leaves it
unchanged), and `firstnan` (when both
operands are NaNs of the same kind, the first, quieted, in place of the one
with the larger significand) and `swap` (the operands exchanged: `fsub` as
`fsubr`, `fdiv` as `fdivr`, a comparison's operands swapped), and `pop`
(not a model change: the driver's `_pop` stubs, in which each popping form
pops once fewer, with the same value in `ST(0)` and the same stores, so
only the `TOP` and empty-stack checks see it).  Each matrix line lists the
variants its contract checks (see `tests/fault-matrix.txt`).

`x87scalediff` takes `--fault` with `ulp` (a finite nonzero `ST(0)` result
off by one), `xexp` (the exponent `fxtract` leaves in `ST(1)` off by one),
`flag`, `c1`, `qbit` (the quotient bit in `C0` of a complete `fprem` or
`fprem1` flipped), `c2` (`C2` flipped), `partialn` (`N = 63` in every
partial reduction), `unchanged` (the codes the instruction leaves unchanged
written as 0, which only the runs with the codes preset to 1 see) and
`late` (the `_late` stubs, which read the status word after an
`fld st(0); fstp m80fp` pair: it clears `C1` and keeps `TOP`, so only the
`C1` check sees it). Each fault must be detected in every stub it applies
to (`undetected=0`; `late` does not apply to `fxtract`, which always
clears `C1`, nor `unchanged` to the `_p0` stubs). The stubs clear all four
codes before setting either preset.
`x87scalediff --report` (`scripts/x87-arith-tests.sh observe-scale`)
writes the observation report
`tests/hw/x87/observations/AuthenticAMD-0x19-0x11/scale.txt` (AMD EPYC
9R14) and `tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt`
(Intel Xeon 8488C, EC2 m7i, written with
`OUT=tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i`; without `OUT` the
script writes to the directory named by the CPU alone), the evidence
for rows 17 to 25 of `docs/SPEC.md`, *Observed rules*: the raw replies to
the cases those rules rest on, the partial reductions by the residue of
`D mod 32`, and a differential run, each against the model.
The exact comparison runs only on a CPU with a committed report, matched on
the vendor, family, model and stepping of the driver's `header`
(`characterized`: those two CPUs). Elsewhere `x87scalediff` prints a `NOTICE`, skips the
cases an observed rule decides and leaves out the codes those rules give
(docs/SPEC.md §31, *Implementation and tests*); the fault lines skip
(`--require-characterized`, status 77).

`x87hwdiff` (and `x87hwdiff sweep`) take `--fault` with the variants
`ulp`, `nan`, `flag`, `zerosign` as above, and the x87 variants `jbit`
(the model reads the operand with the integer bit the exponent implies, so
a pseudo-denormal is a denormal and an unnormal a normal), `c1` (`C1`
flipped), `indefw` (the integer indefinite of the wrong width) and `late`
(not a model change: the driver's `_late` stubs read the status word after
the result store, so `C1` from `fst`, `fist` and `fxam` is lost, which the
`C1` checks must catch).

`littest`, `printtest` and `seqdiff` take `--fault` too and follow the same
protocol (a `TOTAL checked=… failures=… errors=…` line; exit status 0 pass,
1 mismatches, 2 usage, 3 infrastructure, 4 nothing checked).  In `littest`
the variant alters every result of the library's conversion (bits and
flags; `ulp`, `flag`, `zerosign`: a constant has no operands to swap and is
never a NaN).  In `printtest` it alters the bit pattern given to both
printers (`ulp`, `nan`: another NaN payload in the hex form, `zerosign`;
printing raises no flags), and the extra variant `digits` appends digits
to the shortest decimal that still read back to the same bits, which only
the digit-count check detects.  In `seqdiff` it alters the prediction of
the Lean sequence model, generically over the sequences (`swap` exchanges
the operands of the two-operand sequences).

## binary128

The contracts of the binary128 oracles (rows *binary128 …* above).

`f128diff` runs every op of the oracle (`add sub mul div sqrt fma`, the 12
comparisons, `tof16/32/64`, `fromf16/32/64`, `toi32/64/128`, `tou32/64/128`,
`fromi32/64/128`, `fromu32/64/128`) on the edge corpus, structured hard
cases and seeded random operands; an op whose result cannot depend on the
rounding mode runs in nearest only.  It reads the oracle's type from its
`info` reply and refuses (`SKIP`, exit 77) a `--target` that does not
match.  The model under test is the public `AArch64Float.F128` API
(`--model api`) or the generic specification (`--model spec`).

The oracle's conversions to integers (`toi32 … tou128`) call the runtime's
routines `__fixtfsi __fixtfdi __fixtfti __fixunstfsi __fixunstfdi
__fixunstfti` by name rather than through C casts, since a cast of a NaN,
an infinity or an out-of-range value is undefined in C and need not reach
the routine.  A reply `U …` is accepted only as `U no-f16 <op>` for
`tof16`/`fromf16` from an oracle whose `info` says `f16=0`; any other is an
error (lake -d tests test block `f128diff-unavailable`).

On an AArch64 machine without Lean, `tests/f128/replay.py` stands in for
the oracle in three steps: `f128diff --oracle tests/f128/replay.py
--target a64 …` with `F128_REPLAY_MODE=record` logs the questions of a
run (seeded, so the same arguments ask the same questions); the AArch64
machine runs `f128-oracle` on `info` and the questions and interleaves
questions and replies; then the same `f128diff` run with
`F128_REPLAY_MODE=replay` and `F128_REPLAY_DB` set to that file compares
against the recorded AArch64 replies, and fails on any question that was
not recorded.

Excluded fields: on x86-64, NaN payloads and the underflow flag; binary16
conversions where the compiler lacks `_Float16`.  In TestFloat, NaN payloads
and the integer of an invalid conversion; TestFloat has no conversions
to or from 128-bit integers, which `f128diff` and `f128-kat` cover.

Fault injection (`tests/fault-matrix.txt`): `swap ulp flag zerosign
dropflag` on `f128diff --target x86` (both models); all six, `nan`
included, on `f128-kat`, `f128-obs` and `f128diff --target a64` (the a64
section, run on the AArch64 machine); `swap ulp flag zerosign` on TestFloat
`f128`.  `dropflag` drops the lowest raised flag of a result.

# Status of lean-hardware-float

## Toolchain

`leanprover/lean4:v4.38.0-rc2` (v4.38.0-rc1 plus three core backports; the bump changed only the toolchain pins).

Proofs use `lia`, not `omega` (PR #34).

- Checked on v4.38.0-rc2 at the bump: fresh `.lake` build of the three libraries (497 jobs) and all 21 `lean_exe` targets (`lake -d tests build`, 1170 jobs); `lake -d tests test` (51,723,703 checks, 0 failures); `scripts/audit.sh` (20,702 theorems, 0 problems); `scripts/hw-tests.sh ci` on AMD EPYC 9R14 (413,847,802 checks, 0 failures); `litbench --check tests/lit-bench-baseline.txt --slack 2` (37 rows, 0 failures; the binary64 and binary32 rows pass without a warning, shortest printing worst 32 µs for binary64 and 14 µs for binary32 on the loaded host). `scripts/a64-hw-tests.sh ci` was not rerun on rc2; its last run, on rc1 on Graviton4, gave 1,532,015,136 checks, 0 failures (traps grid skipped: no FPCR trap enable sticks).
- On the latest stable, v4.37.1: `lake build` (497 jobs, 0 warnings) passes, checked locally on the rc2 sources (84c3afe). Earlier, at the v4.38.0-rc1 bump, v4.37.0 passed `lake build` (489 jobs) and `scripts/audit.sh` (19,413 theorems, 0 problems).
- The consumer check (`scripts/consumer-tests.sh`, CI job `consumers`) is pinned at lean-verified-asm 39ae2b66 (its `main` on v4.38.0-rc2, kim-em/lean-verified-asm#165) and Kraken 385120a3 (`prep/v4.38.0-rc2`). Both pin rc2, so it builds this checkout on rc2. It passed locally on rc2 against `main` 0a72ab0, with lean-verified-asm at its PR head 554bec53 and Kraken 385120a3. The nine checked theorems use only the three standard axioms. That result carries over to the pin 39ae2b66: its Lean sources, Lake files and toolchain are byte-identical to 554bec53. Its other changes are CI workflows, C tests, a shell script and docs. The library gate on rc2 is the one recorded above (84c3afe) together with #99's checks on rc2 at d2779f6, whose tree is `main` 0a72ab0. The `v4.38.0-rc1-patch1` tag (cc7213a) went out before this job was re-enabled, against PLAN *Testing* 8; the job's first green run is after the tag, on the same library sources.
- `scripts/consumer-tests.sh` also builds lean-verified-asm's `X86Asm.Builtin.Convert` and `X86Asm.Builtin.MinMax` and checks the axioms of `u32ToFloat_spec`, `u64ToFloat_spec`, `floatToU32_spec`, `floatToU64_spec` and `minmax_spec` (`tests/consumers/LvaFloat.lean`).
- Since v4.38.0-rc1, big-number arithmetic is written in Lean instead of GMP, and its `Nat.gcd` is Euclid's algorithm (about 250 times slower on 1000-bit operands), so the rational shortest search made binary64 printing 10 times slower; `Literal.toShortestDecimal` is now compiled as `toShortestDecimalImpl` on the natural-number search (`toShortestDecimal_eq_impl`, in `IEEEFloat.Literal.ShortestFast`, which `import IEEEFloat` loads; importing only `IEEEFloat.Literal.Shortest` keeps the rational printer). `litbench` worst on rc1: binary64 24 µs on the boundary inputs and 32 µs on the random ones, binary32 10 µs. The audit's routing check covers it.
- On rc1 the x87 and binary128 shortest printers were 2.5 to 4 times slower and the `long double` parsers up to 2 times slower than on v4.37.0. The time went to powers of ten of about 16 000 bits (rc1's `Nat.pow` and multiplication), built once per grid in the natural-number search and in the parsers' range checks, to `5^16382` in binary128's before-rounding tininess test, and to reading the digits. Compiled code now runs the shortest search without a power of ten per grid, with two for the decimal exponent of which one is at most the significand (`shortestCoreInc`, `@[csimp] shortestCoreFast_eq_inc`, `IEEEFloat.Literal.ShortestInc`; the value types' `ToString` and the generic `Literal.toShortestDecimal` too, `toShortestDecimal_eq_inc`), decides `2^S ≤ 10^d` and `⌊log₂ 10^k⌋` from convergents of `log₂ 10` (`twoPowLeTenPow_eq_fast`, `log2TenPow_eq_fast`, `IEEEFloat.Literal.PowTen`), cancels `5^(e - emin)` in the tininess test (`DLit.tinyBefore_eq_fast`), and reads 18 decimal digits per machine word (`Parse.numeralWords`). `litbench` worst on one core: print x87 shortest 128 µs (v4.37.0: 200), print f128 shortest 202 µs (600), parse x87 116 µs (169), parse f128 154 µs (289), under the binary128 parser target of 1 ms. Those rows are re-recorded in `tests/lit-bench-baseline.txt`, and the audit's routing check expects the new hooks. These hooks, and #98's `toShortestDecimalImpl`, carry an `rc1 workaround` comment saying what to delete once core big-number arithmetic is fast again; the digit reader replaces the old one outright.
- `site/` is on v4.38.0-rc2 with Verso `v4.38.0-rc2`; CI, Pages and the README build it with `lake -d site exe demo-site --output _out`.

## Milestones merged

The implementation of all twenty-one milestones of PLAN.md is merged into
`main`. The exhaustive sweeps of milestones 13 and 20 are not required for
done (PLAN.md, *Testing* item 4); their recorded runs are in *Sweep
evidence* below.

| Milestones | PR | Commit |
|---|---|---|
| 1 | #2 | 6d66c99 |
| 2, 3, 8 | #5 | a26537c |
| 4, 5 | #8 | ff1d9ed |
| 6, 7, 9 | #9 | cb5698c |
| 10 | #17 | 2036dcf |
| 11 | #18 | adf8972 |
| 12 | #19 | b9b5c2a |
| 13 | #23 | 5324057 |
| 14 | #29 | 901780b |
| 15 | #20 | e9f7138 |
| 16 | #28 | aca7043 |
| 17 | #43 | 80aa1db |
| 18 | #48 | bf425c9 |
| 19 | #49 | 5369407 |
| 20a, x87 encoding and conversions | #63 | ccc6b7d |
| 20b, x87 literals and printing | #64 | b48f1f2 |
| 20c, x87 arithmetic, comparisons, environment, C view | #65 | 150d178 |
| 20d, x87 precision control and unmasked exceptions | #70 | c36a848 |
| 21, binary128 `long double` on AArch64 | #69 | 5fb2b78 |

CI on 5369407 is green: every job of `ci.yml`, run 49294740385.

## Release cleanup

- `SSE.add_eq_cases`, …, `SSE.convert_eq_cases`, `SSE.toInt_eq_toInt?` state the x86 case split by `rfl`; `X86Float.Legacy` is removed. The hardware and oracle tests pin the results; `lake -d tests test` block `core-types` checks `decode` against `fieldRead` and `encode` against known answers on values it assembles from their fields.
- The migration table (`docs/migration/`), `scripts/check-migration-table.sh`, `MigrationCheck.lean`, `tests/migration-bad.tsv` and the two equation-name proofs are removed.
- `X86Float/Spec/Value.lean` and `X86Float/Spec/Round.lean` are removed: the x86 default NaN is `NaN.default` (lemmas `NaN.decode_default`, `NaN.default_spec`, `NaN.default_isNaN`, `NaN.isSNaN_default`, `NaN.default_binary64/32/16`), and `Flags.toNat`/`ofNat` are `IEEEFloat.Flags.toNat`/`ofNat`.
- `round`/`roundBits` are `roundWith`/`roundBitsWith .afterRounding` (`roundBits_def`, `isTinyWith_afterRounding`).
- The x86 reference is `IEEEFloat.Ref.*` at `x86Policy`, proved by the generic `Ref.*_eq_spec`; `SSE.ref_add_eq_cases`, … state the x86 case split.
- `Rat'.log2` is `floorLog2` (`floorLog2_spec`, `floorLog2_eq_iff`, `floorLog2_eq_of_bounds`); the `Grid` bounds are `floorLog2_mono`, `floorLog2_pow`, `floorLog2_le_of_lt_pow`, `le_floorLog2_of_pow_le`, `lt_pow_of_floorLog2_lt`, `pow_le_of_le_floorLog2`.
- Duplicates removed: the `RoundInterval` copies of `RatPow`, `Rat'.log2_spec` and `Grid.p_eq` (`RoundInterval.Fmt.*`), `Core.numBits_toCore`/`toCore_fracBits`/`toCore_e`, `Fast.sign_decode` and the F128 `sign_dec` (use `Ref.decode_sign`), `Fast.flags_or_empty` and the `BFCvt` copy (use `Flags.or_empty`).
- The flag order `Flags.le` (`le_refl`, `le_trans`, `le_or_left`, `le_or_right`) and `Bits.isQNaN_eq`, `isQNaN_of_isSNaN`, `isSNaN_of_isQNaN`, `isSNaN_encode`, `eq_of_isZero`, `eq_zero_of_isZero`, `toRat?_of_isFinite` are in `IEEEFloat.Flags`/`IEEEFloat.Bits`, and `Grid.or_shift_div`, `decide_mul_pow_neg`, `abs_mul_pow`, `floorLog2_mul_pow` (was `log2_mul_pow`), `cellQ_mul_pow` in `IEEEFloat.Grid`; `Grid.pow_pos`, `pow_nonneg`, `pow_le_pow_iff`, `pow_lt_pow_iff` are `RatPow.two_zpow_pos`, `two_zpow_nonneg`, `two_zpow_le_iff`, `two_zpow_lt_iff`.
- Also removed: `X86Float.Flags.or_none`, `X86Float.Flags.empty_or`, `AArch64Float.FlagSet.or_empty`, Clinger's `or_empty'` (use `Flags.or_empty`, `Flags.empty_or`), `Literal.Bridge.sign_decode` (use `Ref.decode_sign`), `Core.log2_of_bounds` (use `floorLog2_eq_of_bounds`).
- Dead code removed: `X87.arithIntX`, `RMode.ofBits_toNat`, `X87.cmpZPC` (use `cmpCodes`), `LitConv.ratOf`.
- **C literal parser:** `parseCFloat` and `parseSigned` accept every C11 suffix (`l`/`L` gives `CType.longDouble`); the typed entry points report another type with `ParseError.wrongType`.
- **`IEEEFloat.CLiteral`** is the parsed-constant structure (the namespace `IEEEFloat.Literal` holds the printers).
- **AArch64 literals:** `AArch64Float.F64/F32.ofCLiteral?`, `…With?` and `ofSignedLiteral?`, with tininess before rounding, one shared parser for both widths compiled through the Clinger fast path (`DLit.toBitsBeforeFast`), and the printer round-trip, minimality and closeness theorems through them (`AArch64Float/Literal/API.lean`); `littest` checks them against the x86 parsers.
- **Literal bridge:** the format-generic lemmas are used as `IEEEFloat.Literal.Bridge.*`; `X86Float/Literal/Bridge.lean` keeps only the `F64`/`F32` theorems.
- **`LitConv.roundQ`** runs `Ref.log2`, `Ref.scale` and `Ref.roundDiv`.
- **Signed `Float` conversions:** `IEEEFloat.Core.LeanFloatSInt`, `X86Float.LeanFloatSInt` and `AArch64Float.LeanFloatSInt` are modules, imported by their library roots.
- **Imports:** `import X86Float.C` includes `CmpPred` and `C.LongDouble`, as `import AArch64Float.C` does; `IEEEFloat` imports `Fast.NatRound`, `Fast.NatSum` and `Fast.NatBits`.
- **Clinger fast path:** `IEEEFloat/Literal/Clinger.lean`, in `IEEEFloat.LitConv` (was `X86Float.LitConv`), on the `Fast.mulUP`/`divUP`/`ofIntUP` kernels at `C.refPolicy` (private adapters; the `10^k` tables built in integer arithmetic), with the bounded-scan copies `DLit.toBitsFast`, `parseToBitsFast` and `DLit.toBitsBeforeFast`; the audit's routing check covers the A64 parsers, with a bite fixture (`LiteralRouteFixture.lean`).
- Literal names removed or renamed: `parseCFloatL`, `parseSignedL`, `parseCFloatDsL`, `parseSignedDsL`, `scanSuffixL`, `charsL` (use the unsuffixed names); `Literal` → `CLiteral`, `DLit.toLiteral` → `DLit.toCLiteral`; the `X87`/`F128` printer theorems `parseSignedL_render`, `parseSignedL_toShortestDecimal`, `parseSignedL_toHexString`, `signedLiteralL_of_ofSignedLiteral?`, `decimalLiteralL?_render`, `sigDigitsL_render`, `decimalMagnitudeL_render`, `decimalLiteralL?_toShortestDecimal`, `sigDigitsL_toShortestDecimal`, `decimalMagnitudeL_toShortestDecimal` lose the `L`; `LitConv.divRound`, `scale`, `log2Q` are `Ref.roundDiv`, `Ref.scale`, `Ref.log2`; the modules `IEEEFloat.Literal.LongDouble`, `X86Float.Literal.LongDouble`, `X86Float.Literal.Clinger` and `X86Float.Literal.Bounded` are removed (import `IEEEFloat.Literal.Bridge`, `IEEEFloat.Literal.Clinger`).
- **`X86Float.Spec` removed:** x86 operations are stated as `IEEEFloat.Spec.* x86Policy` (`ucomi`/`comi` are `Spec.compare x86Policy f false/true`, `cvtt` is `Spec.toInt x86Policy f .towardZero true`, `convert src dst rm a` is `Spec.convert x86Policy rm src dst a`); the x86-only definitions (`min`, `max`, `fmadd132/213/231`, `cmpDenormal`, `cvttLo`/`cvttHi`, `scaleB`, `rflags`) and the theorems about the x86 instance are in `X86Float.SSE`; `intIndefinite` is `X86Float.intIndefinite`.
- **`X86Float.Ref` removed:** the x86 reference is `IEEEFloat.Ref.* x86Policy`; `Ref.*_eq_cases` are `SSE.ref_*_eq_cases`, `Ref.propagate_none` is `NaN.propagate_none`, the float-to-integer reference is `Fast.cvttRef`; `SSE.ref_div_eq_spec`, `SSE.ref_sqrt_eq_spec` discharge the NaN side conditions at `x86Policy`.
- **Theorem names:** the suffix names the layer equated to: `_eq_spec`, `_eq_ref`, `_eq_fast`; `IEEEFloat.Ref.add_eq` … `cmp_eq` are `…_eq_spec`; the `_fn` lemmas are `_eq_spec` (A64 `Fast`, `Fast.EnvOps`, `ahpHookInt`) or removed where a value-level `_eq_spec` exists (A64 `Ref`); x86 `Fast.F64.ucomi_eq_ref` … are `…_eq_spec`; A64 `Ref.EnvOps.scvtf_eq`/`ucvtf_eq` are `…_eq_spec`; `Fast.daz_fn`, `widenR_fn`, `roundedF_fn` are `daz_eq`, `widenR_eq`, `roundedF_eq`.
- **Fast namespaces:** `AArch64Float.FastAPI.F16/F32/F64` are `AArch64Float.Fast.F16/F32/F64`; `Fast.CView.Double/Single` are `IEEEFloat.C.Double.Fast`/`Single.Fast` (the target-independent hooks) and `X86Float.C.Fast.Double`/`Single` (the x86 ones); A64 `Fast.LongDouble` is `AArch64Float.C.LongDouble.Fast`; binary128 is `AArch64Float.F128.Fast`; `scripts/gen-a64-ref-api.py` is `scripts/gen-a64-fast-api.py`.
- **Duplicates removed:** `AArch64Float.FlagSet.or_comm`, `or_assoc`, `or_self`, `empty_or` and `X87.Fast.empty_or` (use `IEEEFloat.Flags.*`); `Flags.empty_or'` is `Flags.empty_or`; `X86Float.Format.convWide_*`/`intWide_*` are `IEEEFloat.Format.convWide_*`/`intWide_*`.
- **Neutral core:** the `Flags` and `RoundingMode` docstrings no longer quote MXCSR bit order or SSE `RC` codes (now on `X86Float.Env` and `RoundingControl`); `C.permitted_iff (x r)`; `Fast.roundCoreWith_x86` is `roundCoreWith_afterRounding`.
- **x87:** `PrecisionControl` is merged into `Precision`: `pcOf : Option Precision` (`none` for the reserved `PC = 01`), and `precisionOf` is removed; `X87.ofInt128`/`ofUInt128` (and their `Fast`/`Ref` forms) are `ofInt128With`/`ofUInt128With`, with the lemmas `ofInt128With_eq`, `ofInt128With_eq_fast` and the unsigned forms.
- **Core `Float` theorem names** (both architectures): named by the left-hand side: `float_<op>` for core's operation, `uint32_toFloat` (was `ofUInt32_toFloat`) and the like for core's integer conversions, `model_<op>` for core's model, `<op>_eq_float` for the library's operation (`lt_eq_float_lt` is `lt_eq_float`, `eq_eq_float_beq` is `eq_eq_float`, `min_eq_float_minimum` is `min_eq_float_of_num`); x86 `model_toInt32_cvtt` is `model_toInt32`, `float_toInt32_cvtt` is `float_toInt32_eq_cvtt32`.
- **Value types:** `IEEEFloat.F16`, `BF16`, `F32`, `F64` (`IEEEFloat/Types.lean`, imported by the `IEEEFloat` umbrella) wrap `UInt16`/`UInt16`/`UInt32`/`UInt64`, with `toBits`/`ofBits`, `@[ext]`, bitwise `DecidableEq`, `Hashable`, `Inhabited` (+0), a `Repr` that reads back with no namespace open (`IEEEFloat.F64.ofBits 0x…#64`), a shortest-decimal `ToString`, and the architecture-neutral classification, `sign`, `toRat?`, `neg`, `abs`, compiled through word-level `@[csimp]` hooks; `HardwareFloatTest.ValueTypes`/`ValueTypesRepr` check them, `ValueTypesCsimpCheck` (audit) their compiled routes, and `lake -d tests exe bench 4000000 valuens` times them.
- **x86 binary32/64 API on the value types:** every `X86Float.F32`/`F64` operation (`API.lean`, `APIEnv.lean`, `CmpPred.lean`, the literal entry points, the C view and `C.Permitted`, `LeanFloat*`, `Consumer/`, `Theory/`) takes and returns `IEEEFloat.F32`/`F64` (`op`, `opWith rm : F64 × Flags`, `opEnv env : Outcome F64`), with integers as `Int32`/`Int64`/`UInt32`/`UInt64` (`cvtt32 : F64 → Int32`, `cmpRflags : … → UInt64`) and 128-bit integers as `BitVec 128`; the `BitVec` API is removed, as are `X86Float.F64.cls`/`isNaN`/`isSNaN`/`isInf`/`isZero`/`isFinite`/`isSubnormal`/`toRat?`/`neg`/`abs` (the value types' own functions replace them); `Fast.cvttU` is `Fast.cvttW` on `UInt64`; the consumer register operations (`andpd`, `cmpunordsd`, …) and sequences (`fminF64`, `fabsF64`, the `uint64` halving test) and the fast `fmin`/`fmax` NaN quieting and DAZ work on the `UInt64`/`UInt32` field; `F64.lift`, `Outcome.map`; `X86Float.F16`/`BF16` stay on `BitVec` and are written qualified under `open IEEEFloat X86Float`.
- **x86 binary16/bfloat16 API on the value types:** every `X86Float.F16`/`BF16` operation (`APIHalf.lean`) takes and returns `IEEEFloat.F16`/`BF16` (`addWith rm : F16 × Flags`, `add`), with `toF32`/`toF64`/`ofF32`/`ofF64` on `IEEEFloat.F32`/`F64`, integers as `Int32`/`Int64`/`UInt32`/`UInt64` and `cmpRflags : … → UInt64`; the `BitVec` API is removed, as are `X86Float.F16`/`BF16` `cls`/`isNaN`/`isSNaN`/`isQNaN`/`isInf`/`isZero`/`isFinite`/`isSubnormal`/`toRat?`/`neg`/`abs`; the bit examples are `HardwareFloatTest.HalfExamples`, and `lake -d tests exe bench 200000 half` times the API.
- **AArch64 F16/F32/F64 API on the value types:** every `AArch64Float.F16`/`F32`/`F64` operation (`API.lean`, `APIEnv.lean`, `CmpPred.lean`, `Literal.lean`, the C view, `C.Permitted`, `C.Int128`, `LeanFloat*`, `Native.lean`, `Consumer.lean`, `Theory/`) takes and returns `IEEEFloat.F16`/`BF16`/`F32`/`F64`, with integers as `Int32`/`Int64`/`UInt32`/`UInt64` and 128-bit integers as `BitVec 128`; `op` is FPCR = 0, `opWith rm : F64 × Flags` is FPCR = 0 in mode `rm` (no `rm` for an operation that does not round: `min…`, `cmp…`, `eq…`, `cvt<k>…`, the exact widenings), `opEnv env : Outcome F64` takes the whole FPCR; the `BitVec` API and its `opWith env` forms are removed, as are the A64 `neg`/`abs` (the value types' own replace them); `cmp`/`cmpe` still return `BitVec 4`.
- **New A64 forms:** `eqEnv`/`ltEnv`/`leEnv`/`unorderedEnv`, `F32`/`F64` `ofInt128Env`/`ofUInt128Env`, `cmpPredEnv`; `Theory/Untrapped.lean` proves `opEnv env` is the `AArch64Float.Spec` instruction in `env` when no trap is enabled (`F64.addEnv_noTraps`, …).
- **A64 renames:** `Spec.compare` is `Spec.fpCompare` (`compare_eq`, `compare_flush`, `compare_flush_operands` are `fpCompare_eq`, `fpCompare_flush`, `fpCompare_flush_operands`); the A64 `Spec.eq`/`lt`/`le`/`unordered` are removed (`IEEEFloat.Spec.eq (aarch64Policy env)`, …); `F64.cvtzu32With_neg_half` … are `Spec.fcvtzu_neg_half_f64_w32`, `_f64_w64`, `_f32_w32`, `_f16_w32`; `F32.cvtpu32With_subnormal_fz` … are `F32.cvtpu32Env_subnormal_fz`, `F64.cvtpu64Env_subnormal_fz`, `F16.cvtpu32Env_subnormal_fz16`/`_fz`; `F32.cmpWith_subnormal_zero_fz` … are `F32.cmpEnv_subnormal_zero_fz`, `F64.cmpEnv_subnormal_zero_fz`, `F16.cmpEnv_subnormal_zero_fz16`/`_fz`; `cmpPredWith env s` is `cmpPredWith s` (FPCR = 0) or `cmpPredEnv env s`.
- **A64 fast implementation on words:** `AArch64Float.Fast.faddU` … `toFixedU` (`Fast/Basic.lean`) run the core kernels on `UInt64` words and are proved equal to the specification (`faddU_spec`, …); the `Bits`-level `Fast.fadd` …, `Fast.EnvOps`, `scvtfGood`/`ucvtfGood` and the `C.Fast` classifiers are removed; `Fast/API.lean` reads and builds the value types' fields (`Fast/Values.lean`); `scripts/gen-a64-fast-api.py` regenerates `Fast/API.lean` and `Fast/Csimp.lean` (430 hooks, each proof listing only the lemmas it uses).
- `IEEEFloat.Fast.toU64` and `toU64_eq` are removed (no `BitVec 64` operand reaches the native path).
- `IEEEFloat.F16`/`BF16`/`F32`/`F64` `lift` (`lift_fst`, `lift_snd`) are in `IEEEFloat/Types.lean`, shared by the x86 and AArch64 APIs.
- **x87 API on the value type:** every x87 operation (`X87/API.lean`, `APIEnv.lean`, `Literal/`, `Consumer/X87.lean`, `C.LongDouble`) takes and returns `X86Float.X87.Ext` (`sig : UInt64`, `se : UInt16`); `F80` (`BitVec 80`) is the specification layer, public because the API definitions and the theorems are stated on it.
- **x87 environment forms:** one public `Ext.opEnv env : Option (Step _)` per instruction, under every control word, `none` for a pending exception or the reserved `PC = 01`; the masked layer (`Env.run`, the old in-scope `…Env` forms) is the internal `X87.Masked`; no `fmaEnv`.
- **API façades:** `X86Float.API`, `X86Float.APIEnv`, `AArch64Float.API` and `X86Float.X87.API` import their `@[csimp]` hooks (the definitions are in `…/API/Basic.lean`, `X86Float/APIEnv/Basic.lean`); `AArch64Float.Theory.APIEnv` and `X86Float.Theory.APIEnv` import the façades; the audit probes `X86Float.X87.API`, `X86Float.API`/`APIEnv` and `AArch64Float.API` alone.
- **x86 binary16/bfloat16 fast path:** `X86Float.APIHalf` is a façade over `APIHalf/Basic.lean` and the 88 `@[csimp]` hooks of `X86Float/Fast/CsimpHalf.lean`, which run `X86Float.Fast.F16`/`BF16` (`Fast/Half.lean`: `addS`, `sqrtSN`, `fmaU`, `convertU`, `ofIntU`, `cmpU`, `toInt32OptU`, … at binary16/bfloat16, no reference fallback); `HalfCsimpCheck.lean` and `NativeCheck.lean` check the hooks under `import X86Float.APIHalf` (probe `NativeNarrowX86Half`), `halftest ci` checks the compiled API against the oracle and its `fma` and integer conversions against `Ref`, and CI holds every row of `bench 1000000 half` above 10^6 ops/s (`tests/bench-half-baseline.txt`; EPYC 9R14: `F16.addWith` 9.3 M, `BF16.fmaWith` 7.0 M).
- **x87 integer stores:** `Ext.cvt16` … `cvtt64` (and `…With`) compute the result word (`Fast.fistW`, `Fast.fisttpW`), with no `BitVec` or `Nat`.
- **x87 hex read-back:** `Ext.parseHexOutput` (`parseHexOutput_toHexString`, `parseHexOutput_toHexString_unsupported`).
- **x87 harness threads:** `x87hwdiff`, `x87arithdiff` and `x87execdiff` run at most `--jobs` tasks at once (default 16; `JOBS` in `scripts/x87-hw-tests.sh` and `scripts/x87-arith-tests.sh`).
- The `long double` casts of both C views take and return the value types at the `float`/`double` end: `C.LongDouble.toFloat : T → F32`, `toDouble : T → F64`, `ofFloat : F32 → T`, `ofDouble : F64 → T` (AArch64 binary128 and x87); the permitted-result theorems state them on `toBits`.
- A64 `Fast.minMaxU` keeps finite operands with a zero on the word path (a selected zero gets the sign rule of `Ref.minMaxCore`); only infinities, NaNs and operands that input flushing changes go to the reference.
- A64 `Fast.faddU` … `toFixedU` take the kernel's word path first, then the NaN path, then the reference at `Fast.a64PN env` (`a64P env`, not inlined), so an `…Env` form builds no policy record on the word path; `…Env` forms finish through `Fast.finishU` (`ok` with no trap enabled) with `env.fz`/`env.fz16` as the flushing bit (`Fast.flushes64`, …). The word paths test the FPCR bits directly (`Fast.flushBit`, `keepU`, `flushOutU`, `guard1/2/3`, `ahpOff`), `fcvtU` builds its `FZ16`-cleared policy only for the reference (`Fast.fcvtPN`), and `toFixedU` rounds once. Graviton4 (median of 5): `F64.addEnv` with `FZ` 2.60 M ops/s, `F32.mulEnv` 4.22 M, `F16.maddEnv` with `FZ16` 1.48 M, `F64.toF16Env` with `AHP` 0.53 M (0.28 before). Graviton4 `bench 1000000 a64` (median of 5): `F64.addEnv default` 8.6 M ops/s (3.0 before), the `op`/`opWith` rows are unchanged.
- `AArch64Float.Env.default` is `@[inline]`, so the default-FPCR policy of the `op`/`opWith` forms is a closed term. Graviton4 `bench 4096000 nativens` on negative operands: A64 `F64.add` 3.3 ns, `F64.madd` 4.2 ns, `F64.cvtzu64` 1.9 ns, `F64.sqrt` (invalid) 24 ns, the same as on positive operands except `sqrt`.
- `isFiniteU`, `clsU`, `toIntU`, `toRatU` are `IEEEFloat.Fast` (`IEEEFloat/Fast/Bits.lean`; `X86Float/Fast/Bits.lean` is removed); the AArch64 C view's copies of `isFiniteU`/`clsU` are removed.
- **binary128 value type:** `IEEEFloat.F128` (`IEEEFloat/Types.lean`) is `{lo hi : UInt64}`, with `toBits : BitVec 128` (`hi ++ lo`), `ofBits`, `toBits_ofBits`/`ofBits_toBits`, `toNat_toBits`, `@[ext]`, bitwise `DecidableEq`, `Hashable`, `Inhabited` (+0), a `Repr` that reads back (`IEEEFloat.F128.ofBits 0x…#128`), a shortest-decimal `ToString`, `lift`, and `cls`/`isNaN`/`isSNaN`/`isQNaN`/`isInf`/`isZero`/`isFinite`/`isSubnormal`/`isNormal`/`sign`/`toRat?`/`neg`/`abs` compiled through word-level `@[csimp]` hooks (`IEEEFloat.F128.Fast`, checked by `ValueTypesCsimpCheck`); compiled `ofBits` reads the two words off the natural number (`Fast.ofBits`, `ofBits_eq_fast`).
- **binary128 API on `IEEEFloat.F128`:** every `AArch64Float.F128` operation (`Basic.lean`, `Fast/`, `Theory.lean`, `Literal/`) and the C view `C.LongDouble` (`T := IEEEFloat.F128`, its `@[csimp]` hooks and `C/LongDouble/Permitted.lean`, stated on `toBits`) take and return `IEEEFloat.F128`, with `toF16/32/64` and `ofF16/32/64` on `IEEEFloat.F16`/`F32`/`F64`, integers as `Int32`/`Int64`/`UInt32`/`UInt64` and 128-bit integers as `BitVec 128`; `opWith env` is `opWith rm` (the routines read only the rounding mode: `F128.addWith env.mode`), `ofF16With`/`ofF32With`/`ofF64With` and the comparisons take no `rm`, `truncInt32 … truncUInt128` are `truncInt32With … truncUInt128With` (value and flags) with `truncInt32 …` the value alone; `F128.T`, `F128.neg`/`abs`/`isNaN`/`isSNaN`/`isInf`/`isFinite`/`isZero`/`isSubnormal`/`signbit` (use the value type's, `signbit` is `sign`) and `C.LongDouble.Fast.clsG` are removed; `C.LongDouble.copysign` compiles to a mask of the two `hi` fields; `C.LongDouble.binEval`/`unEval` are on `T`, with `binBits`/`unBits` on the bit pattern (`toBits_binEval`).
- binary128 `eq`/`eqWith` compile to a comparison of the two words (the same words or two zeros, neither a NaN; invalid for a signalling NaN: `F128.Fast.eqWith_eqG`), and `lt`/`le`/`cmp`/`compareWith`/`unordered` to a sign-and-magnitude order on them (`F128.Fast.keyLt`, `key_lt_words`, `ltWith_ltG`, …).
- binary128 arithmetic reads the sign and exponent from `hi` and the fraction from both words: the kernels' field forms `F128.Fast.addF`/`mulF`/`divF`/`sqrtF`/`fmaF` take the bit pattern as a thunk, built only for a NaN result (`addW_addG`, …).
- binary128 `toF16`/`toF32`/`toF64` round a normal operand from a 63-bit round-to-odd significand read from the words (`F128.Fast.sigOdd`, `sigOdd_eq`, `F128.Fast.roundB_rto`), any other from the fields (`narrow_convG`; the kernel `convG` is `convFields` of the three fields).
- binary128 `truncInt*`/`truncUInt*`/`toInt*?` read a magnitude below `2^48` from `hi` and the zero test of `lo` (`F128.Fast.truncW`, `truncW_eq`); the kernel's `truncCore` is `truncFields` of the three fields.
- The exact integer conversions take no rounding mode: `F128.ofInt32With`/`ofInt64With`/`ofUInt32With`/`ofUInt64With`, and `F64.ofInt32With`/`ofUInt32With` on x86 and AArch64 (`F128.ofInt64With_eq_scvtf` … at FPCR = 0, `F128.ofInt64With_exact` … without `rm`; `Consumer.u32ToF64With_eq` by `Consumer.finite_mode`).
- The binary128 text API is on `IEEEFloat.F128` alone: the parsers and printers on the bit pattern (`litBits`, `signedBits`, `hexString`, `decString`, `toDecChars`, the `OnBits` theorems) are private, `toDecChars_eq_fast` is removed, and `F128.ofSignedLiteral?_ok_iff` is in `F128/Literal/API.lean`.
- `F128CsimpCheck` counts a probe of an inlined C view entry only if it compiles to its word function's code (`sameCode`), with the erased-call fixture `erasedInlined`.
- `tests/bench-f128-baseline.txt` is a 2026-12-18 run of the API on `IEEEFloat.F128`; every row is faster than the `BitVec 128` API in the same run (`div` 0.61M → 0.64M operations per second, `toF64` 1.35M → 1.8M, `eq` 1.48M → 3.8M).
- **C view, one target-independent part:** `IEEEFloat.C.FpCategory` (with `toInt`, `ofClass`), the format-generic `fpclassify`, `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal` and `MinMaxFlagsOK` are in `IEEEFloat/C/Basic.lean`; `IEEEFloat.C.Double`/`Single` (`IEEEFloat/C/Types.lean`) hold `neg`, `fabs`, `copysign`, `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal`, `fpclassify`, `toInt32?` … `toUInt64?` and `ofUInt128InRange`/`ofUInt128RoundsFinite` with their `@[csimp]` hooks (`Double.Fast`, `Single.Fast`); `X86Float.C` and `AArch64Float.C` keep only the target-dependent operations. Removed: `X86Float.C.FpCategory`, `AArch64Float.C.FpCategory` and their generic classifiers, `X86Float.C.fabs`/`neg` on bits, the x86 fast `fpclassify`/`copysign` of `Double`/`Single`, and `AArch64Float/C/Fast.lean`. `X86Float.C.Double`/`Single` and `AArch64Float.C.Double`/`Single` `export` the shared operations, so after `open X86Float.C` (or `AArch64Float.C`) `Double.isnan` and `Double.add` both resolve (tested in `HardwareFloatTest.ModuleUse` and `A64CModuleUse`).
- **Module layout:** the x87 modules are grouped as `X87/Spec/`, `X87/Ref/`, `X87/Exec/`, `X87/Fast/`, `X87/Literal/`, `X87/Theory/`; the A64 fast implementation is `AArch64Float/Fast/` (`Fast/API.lean`, `Fast/Csimp.lean`; the `AArch64Float.Fast` umbrella is removed), the reference `AArch64Float/Ref/`, the instructions `AArch64Float/Spec/Ops.lean`, binary128 `F128/Fast/` and `F128/Literal/`, `C.LongDouble` `C/LongDouble/`; `X86Float/Fast/C.lean` is `X86Float/C/Fast.lean`, `X86Float/Theory/NaNRel.lean` `X86Float/C/NaNRel.lean`, `AArch64Float/C/Quiet.lean` `Theory/QuietNaN.lean`, `AArch64Float/Theory.lean` `Theory/Policy.lean`, `AArch64Float/APIEnv.lean` `Theory/APIEnv.lean`, `Theory/EnvAPI.lean` `Theory/Untrapped.lean`, `AArch64Float/Literal.lean` `Literal/API.lean`. The roots `IEEEFloat`, `X86Float` and `AArch64Float` import every module of their library. Fast namespaces follow the module path, subject first (docs/SPEC.md §22): `X86Float.Fast.C` is `X86Float.C.Fast`, `AArch64Float.Fast.F128` is `AArch64Float.F128.Fast`, `AArch64Float.Fast.C.LongDouble` is `AArch64Float.C.LongDouble.Fast`.
- Unused private theorems removed: `F128.parseHexOutput_decString_of_not_finite`, `XBits.sign_getLsbD`.
- **Test package:** the tests are the Lake package `tests/` (`hardwarefloat-tests`, requiring the root by path): the library `HardwareFloatTest` (`tests/HardwareFloatTest/`), every test, check, oracle, bench and diff executable, and `testDriver`. The root package has only `IEEEFloat`, `X86Float` and `AArch64Float`. Commands run from the repository root: `lake -d tests test`, `lake -d tests build <exe>`, `tests/.lake/build/bin/<exe>`; the C harnesses build into `tests/.lake/{hw,half,f128,int128,literals}`, TestFloat, the reference libraries and the consumer clones into `tests/.lake`.
- **No build warnings:** a fresh build of both packages shows none; every pinned-toolchain `lake build` in CI and nightly passes `--wfail`. Hypotheses no proof needed are removed: `Fast.rto_le`, `rto_eq_zero`, `rto_le'`, `rto_zero_iff`, `pick_spec` (`0 < D`), `rtoAt_pos` (`0 < d`), `order_facts` (`m1 < 2 ^ f.fracBits`), `infBits_lt` (`Good f`), and `f.WF` from `hexNumToBits_toHexNum`, `parseHexChars_render`, `core_facts`, `out_facts`, `toShortestDec_m`, `Literal.Bridge.sigDigits_toShortestDecimal`.
- **Visibility:** 152 proof internals are `private`: theorems used only by other proofs in their own module whose name marks them as a proof step (`aux`, `step`, `core`, `lemma`, a numbered or primed variant) or whose statement mentions a private or `Fast`/`LitConv` definition, and which have no attribute, are not `_eq_spec`/`_eq_ref`/`_eq_fast`/`_permitted`, and belong to no family (the same stem across operations, arities, sides, fields, formats or architectures) that is cited in a docstring, SPEC, STATUS, the README or the site or has a public member. Helpers whose privatisation would change the generated C stay public, so every module's C is byte-identical.
- **Public API test coverage:** every public library definition outside `Fast/`, `Theory/` and `Consumer/` is run by compiled code of a test executable, except `X87.Ref.fmaOp` (the kernel needs it to case on the operands of `X87.fma`) and the `Prop` instance `Flags.instLE`; the new checks are in the unittests blocks `x87-fast` (`X87ExecCheck`), `x87-cview`, `x87-print`, `x87-literals`, `api`, `toint`, `cmppred`, `a64-ref` (`A64EnvCheck`), `a64-c`, `f128-c`, `a64-examples`, `core-types`, `a64-classify`, `x87-tiny`, `native` (the integer conversions of `F32`/`F64` called from `HardwareFloatTest.IntConvNarrowX86` and `IntConvNarrowA64`, modules importing only `X86Float.API` or `AArch64Float.API`, against `Spec.ofInt`) and the new `literals` (`ParseUnit`).
- Removed: `Flags.none`, `Parse.step`, `Literal.decExpFast` (`decExpFast_eq`), the encoding-level `X87.ofCLiteral?` (on `F80`: `X87.ofCLiteralWith? .nearestEven`; on `Ext`: `X87.Ext.ofCLiteral?`), and `AArch64Float.IOC`/`DZC`/`OFC`/`UFC`/`IDC` (use `fpsrOfFlags`); `Core.mkU`, `Core.sqrtDelta`, `LitConv.exactBits`, `Literal.candAtG` and the lemmas stated with them are private.
- Under `import IEEEFloat.Literal.Bounded` alone `Literal.parseToBits` compiles to the bounded `parseToBitsImpl` (`parseToBits_eq_impl`), with the Clinger hooks to `LitConv.parseToBitsFast`; block `runtime` times a 300000-digit significand through `HardwareFloatTest.ModuleRuntimeBounded` (a module importing only `IEEEFloat.Literal.Bounded`), and the audit's literal routing check reads its compiled call target.
- **PLAN.md** states the released library: the value types, the fast and native operation lists, every C11 suffix accepted with `ParseError.wrongType` at the typed entry points, the toolchain in `lean-toolchain` and Kraken at `tests/consumers/pins.txt`, the `-patchN` tag rule, the binary128 CI budget of `f128-tests.sh quick`, the consumer job as a requirement for the next tag, which imports select the native path, and no milestone or decision history.
- **Docs for users:** `README.md` covers depending on the library (`rev = "v4.38.0-rc2-patch1"`, the latest release, with `v4.38.0-rc1-patch1` named for rc1), the value types, the `op`/`opWith rm`/`opEnv env` scheme, where each format lives, the host FPU contract and the tests; `HardwareFloatTest.ReadmeExamples` (in `lake -d tests test`) checks its examples. The tour adds C's `long double` (x87 double rounding and precision control, unsupported encodings, binary128 NaN rules), the AArch64 fast path in its diagram, the host FPU contract and the `ci` budgets of each harness. SPEC, ORACLES, the bench baselines, ci.yml, nightly.yml and the x87 harness sources cite no milestones, decisions, issues or PLAN.md.
- **Release:** `v4.38.0-rc2-patch1` is tagged at c992de6, after the consumer check passed locally on rc2 (against `main` 0a72ab0 with lean-verified-asm at 554bec53, #101); the `consumers` CI job on the tagged commit passed after the tag was pushed. `v4.38.0-rc1-patch1`, the first release on the value-type API, is tagged at cc7213a, with the old-to-new name table as its release notes. Kraken (`prep/hwfloat-value-types`, ced3a53d) and lean-verified-asm (#150, 4bd7a3c3) build against it. The tag went out before the `consumers` CI job was re-enabled (#97), against PLAN *Testing* 8; that job passes locally on the same library sources.

## Text conversion

- **Shortest printing of infinities and NaNs:** `Literal.toShortestDecimal f b` prints an infinity or a NaN as `toHexString f b` does (`inf`, `-inf`, `qnan:0x…`, `snan:0x…`, never suffixed; `toShortestDecimal_of_not_finite`, `parseHexOutput_toShortestDecimal_of_not_finite`), as the value types' `ToString` and the x87 and binary128 printers already did; before, binary32 `0x7f800000` printed `3.4028237e38`. The compiled forms (`toShortestDecimalImpl`, `toShortestDecimalInc`) agree. The theorems about the decimal output (`parseDecimalOutput_toShortestDecimal`, `readDecimalString_toShortestDecimal`, `Bridge.parseSigned_toShortestDecimal`, `decimalLiteral?_toShortestDecimal`, `sigDigits_toShortestDecimal`, `decimalMagnitude_toShortestDecimal`) take `b.bexp ≠ f.maxBExp`. Known answers in `ParseUnit` (`0x7f800000` gives `inf`, with or without the suffix); the `literals` block checks every non-finite pattern it prints against the hex printer and `parseHexOutput`. Checked: `lake build` (501 jobs), `lake -d tests build` (1176 jobs), `lake -d tests test` (51,723,703 checks, 0 failures), `scripts/audit.sh` (20,782 theorems, 0 problems).
- **`strtod`, `strtof`, `strtold` (C11 7.22.1.3):** `Strtod.toBits t f rm s` (`IEEEFloat/Literal/Strtod.lean`) returns the value, the flags, the characters consumed (`endptr - nptr`) and whether the call stores `ERANGE` in `errno` (when it does not, `errno` keeps its value), over the whole grammar: leading white space, a sign, decimal and hexadecimal significands (a hexadecimal one without a binary exponent too), `INF`/`INFINITY`/`NAN`/`NAN(n-char-sequence)` in any case, and the longest prefix of the expected form (`SignedExpected`, scanned by `Scan.scan`).  A number is rounded once from its exact value, a minus sign negating before rounding; compiled code converts the magnitude through the Clinger fast path at the swapped direction, for either tininess rule (`DLit.toBits`, `DLit.toBitsBeforeFast`; `convert_eq_impl` from `roundBitsWith_neg`, `@[csimp] toBits_eq_impl`), reads the exponent with `Parse.numeralFast` (`expOpt_eq_fast`) and saturates a NaN payload as it reads it (`payloadOf_eq_impl`), so no part costs quadratic work in the number of digits.  Implementation-defined choices, glibc 2.34's on x86-64 observed as a black box: the payload of `NAN(n-char-sequence)` is the sequence's `strtoull` base-0 value (saturated at `2^64 − 1`) modulo `2^(p−1)` with the quiet bit set, other sequences give the default quiet payload; `ERANGE` exactly on overflow or underflow.  C views: `X86Float.C.strtod`, `strtof`, `strtold` (x87 `X87.Ext`, tininess after rounding) and `AArch64Float.C.strtod`, `strtof`, `strtold` (binary128 `F128`, tininess before rounding), each with a `…With rm` form; the C literal parser `parseCFloat` is unchanged.  Tests: `lake -d tests test` block `strtod` (`StrtodUnit`: known answers, `Scan.scan` against an independent recogniser on 20,000 random and the hand-written strings, `convert` against `convertImpl` in 5 formats, 6 modes, both tininess rules); `littest strtod` against glibc's `strtod`, `strtof`, `strtold` and `strtof128` on whole C strings in the four modes, comparing bits, consumed characters, flags and `ERANGE` (1,115,013 checks in quick mode and 20,994,621 in full mode, 0 failures; fault line `littest-strtod`, all six variants detected).  One libc behaviour is accepted, only where the oracle shows it on a probe: glibc 2.39 (Ubuntu 24.04) stores `ERANGE` for `NAN(n)` when `n` is a `strtoull` subject above `2^64 − 1`, which C11 7.22.1.3p10 does not call for; under that glibc in the `ubuntu:24.04` container the quick run accepts 77 such cases per format.  The same container's `strtof` and `strtold` round a few hexadecimal subnormals as if their low bits were zero (`strtof("0x1.000001p-150")` gives `+0`; the IEEE 754 result is `2^-149`), and fail 3 checks here and 3 of `littest` and 5 of `littest x87` on `main`; those are not accepted.  GitHub's `ubuntu-latest` passed `littest` on `main`, so this may not reach CI.  The scanner's agreement with `SignedExpected` is tested, not proved.  On AArch64 (Graviton4, glibc 2.34, 2026-12-22): `littest strtod` 955,725 checks, 0 failures; fault line `littest-strtod`, all six variants detected.  Checked: `lake build` (507 jobs), `lake -d tests build` (1191 jobs), `lake -d tests test` (51,745,205 checks, 0 failures), `scripts/audit.sh` (20,895 theorems, 0 problems).
- **`printf` conversions (C11 7.21.6.1):** `Printf.format h cs rm x` (`IEEEFloat/Literal/Printf.lean`) prints `%a %A %e %E %f %F %g %G` with the flags `-`, `+`, space, `#`, `0`, a field width and a precision (`Printf.ConvSpec`, read by `ConvSpec.parse?`), correctly rounded in the current mode (Annex F.5): the digits are `roundToInt` of the exact quotient (`roundQ`, compiled through `Ref.roundDiv`, `roundQ_eq_impl`), the `%e` exponent is `⌊log₁₀⌋` of the exact value (`floorLog10_spec`; compiled from a binary-logarithm estimate, `floorLog10_eq_fast`).  Implementation-defined choices, glibc 2.34's on x86-64 observed as a black box: `%a` prints `0x1.…` for normal numbers of binary64 and binary128 and `0x0.…p` with the smallest normal exponent for subnormals, a precision carry kept as `0x2…`; the x87 `%La` prints the 64-bit significand (`0x8p-3` for `1.0`) and renormalises a carry; infinities and NaNs print `inf`/`nan` with the sign bit and no payload, padded with spaces under `0`; a `float` prints as the `double` it promotes to; an unsupported x87 encoding prints as a NaN.  `%a` rounds from the exact value of any `Num`: when the number has more bits than the layout's digits hold, more fraction digits are used (`HexForm.parts`, `parts_exact`; `1 + 2^-53` in the binary64 layout prints `0x1.00000000000008p+0`, and `%.13a` of it upward `0x1.0000000000001p+0`).  C views: `X86Float.C.formatDouble`, `formatFloat`, `formatLongDouble` (x87) and `AArch64Float.C.formatDouble`, `formatFloat`, `formatLongDouble` (binary128), each with a `…With rm` form, also exported by the narrow imports `X86Float.C` and `AArch64Float.C`.  They model the text only: `formatFloat` assumes the IEEE promotion to `double` (not `MXCSR.DAZ` or `FPCR.FZ`), and no exception flags are returned.  Tests: `lake -d tests test` block `printf` (`PrintfUnit`: known answers checked against glibc, `roundQ` against `roundToInt`, `floorLog10` against its inequalities, `parse?` of `render`, `Num.ofBits` against `Bits.toRat?`; 62,198 checks) and `printtest printf` against glibc's `snprintf` in the four modes, the whole output compared, for `double`, `float`, x87 `long double` and binary128 (`strfromf128` on x86-64, so only `%[.precision]conv` there): 321,976 checks in quick mode and 6,021,976 in full mode, 0 failures; fault line `printtest-printf`, all five variants detected (`zeronan` zero-pads an infinity or a NaN).  The probes must answer exactly, the host's native `long double` is required, and a `U` reply is an error.  Two glibc deviations, recorded in tests/ORACLES.md: glibc's `%Le`/`%Lf`/`%Lg` of an x87 pseudo-denormal with a nonzero fraction drop the integer bit, and are compared on the equal canonical normal; and when `%#g` rounding carries the exponent from `P − 1` to `P`, glibc prints no fraction digits (`%#.3g` of `999.5` is `1.e+03`; C11 7.21.6.1p8 gives `1.00e+03`, as ours does), accepted only in those cases (24 in quick mode, from 216 fixed queries at the carry).  On AArch64 (Graviton4, glibc 2.34, 2026-12-22): `printtest printf` 267,688 checks, 0 failures (binary128 `long double`; the x87 oracle is skipped); fault line `printtest-printf`, all five variants detected.  Checked: `lake build` (507 jobs), `lake -d tests build` (1191 jobs), `lake -d tests test` (51,785,901 checks, 0 failures), `scripts/audit.sh` (20,885 theorems, 0 problems).

## Definition of done

PLAN.md's *Definition of done*, item by item, at 43fdbdb (all twenty-one
milestones merged).

- **Testing passes on `main`.** Met, by one recorded local run of
  every job and step of `ci.yml` at 43fdbdb, which PLAN.md's *Definition
  of done* accepts in place of CI (the owner's decision, 2026-12-16).
  Every test step ran as written, with 0 failures: 3,219,509,862 checked
  cases in the counts below, and every fault-injection run detected.
  Setup differs from CI's: the GitHub checkout, elan installation and
  cache steps were replaced by local setup (each AWS job in a fresh
  checkout with a new `.lake` and `LAKE_ARTIFACT_CACHE=false`; the
  development host reused its existing `.lake` for `reference-libraries`);
  the stable leg's toolchain was resolved separately (to v4.37.0) and
  written as the workflow's `Select toolchain` step writes it; TestFloat
  and the tour page's Lake packages used sources pre-fetched at the pinned
  revisions; the `Kraken pin` output step, which only feeds a CI cache
  key, was not run.
  - Machines: x86-64 jobs on the AWS build box (c7a.16xlarge, AMD EPYC
    9R14, Zen 4); `hardware-a64` on an AWS Graviton4 (c8g.2xlarge,
    Neoverse V2, MIDR `410fd4f1`, FP16 and BF16 present, no FPCR trap
    enable supported, so `a64hwdiff --envs traps` is skipped as PLAN.md
    allows); `reference-libraries` and `consumers` on the
    development host (AMD EPYC, with network).
  - `build` (pinned v4.37.0): 499 library jobs; `gen-a64-ref-api.py
    --check` (the generated AArch64 API and `@[csimp]` lemmas are
    current); 1,076 test-exe jobs; `a64hwdiff-fixture-test.sh` and
    `a64sweep-fixture-test.sh` pass;
    `lake test` 47,392,670 checks; the audit (including every x87
    observation report on AMD and Intel); tiny-format fault injection
    92 of 92; `littest`/`printtest` for x86, x87 and f128 (205,422,
    118,940, 121,834 / 394,290, 75,118, 55,910); literal fault injection
    28 of 28; `f128-tests.sh quick x86` 91,182 (plus 1,978 binary16
    cases the `__float128` oracle reports unavailable, as designed) and
    its fault lines 12 of 12; `int128oracle` 356,384.
  - `build` (stable): the stable toolchain resolves to v4.37.0, the
    pinned one; its 21 test steps (the pinned leg's, without the three
    fault-injection steps CI runs on the pinned leg only) pass with the
    pinned counts, including the three standalone checks above.
  - `hardware`: `hw-tests.sh ci` 413,847,883; `bench --check`,
    the x87 floor and `litbench --check` pass; x87 harness 235,169,468;
    x87 arithmetic 660,136,195; the x87 C1 check 2,265,856; fault
    injection 67 + 7 + 36 + 70 of the same.
  - `half`: `half-tests.sh ci` 284,419,908; fault injection 75 of 75.
  - `testfloat`: 34,681,900 (sources pre-fetched at the pinned
    revisions; the script's pin checks pass); fault injection 34 of 34.
  - `site`: the tour page builds (1,490 jobs) and renders.
  - `hardware-a64`: `a64-hw-tests.sh ci` 1,532,015,354; `bench --check`
    on A64; `f128-tests.sh quick a64` 186,320; `littest f128` against
    `strtold` 121,834; `printtest --f128` 55,910; fault injection
    23 + 85 of the same.
  - `reference-libraries`: cross-checks 7,797,392; fault injection
    25 of 25.
  - `consumers`: `consumer-tests-selftest.sh` passes (6 of 6 rejection
    cases, among them a stale override, a modified Kraken checkout and an
    abbreviated pin); lean-verified-asm's end-to-end theorems hold against
    43fdbdb, with no axiom beyond `propext`, `Classical.choice` and
    `Quot.sound`.
  Earlier local runs:
  - Local, at 5fb2b78, on the AWS build box (AMD EPYC 9R14): `lake build`
    (499 jobs); `lake test` (47,392,670 checks, 0 failures);
    `scripts/audit.sh` (exit 0; every x87 observation report on AMD and
    Intel with 0 disagreements). A build from a fresh checkout
    (new `.lake`) of the library and all 21 `lean_exe` targets, then
    `lake test` and the audit, passes at 7f5d6de, the `f128diff`
    `srcDir` fix (box job 20261216T074441Z). `scripts/consumer-tests.sh`: lean-verified-asm's
    end-to-end theorems hold against 5fb2b78, with no axiom beyond
    `propext`, `Classical.choice` and `Quot.sound`.
  - On the Graviton4 (Neoverse V2), at unmodified 5fb2b78: `littest f128`
    against `strtold` (121,834 checks) and `printtest quick --f128`
    (55,910), 0 failures. `f128-tests.sh quick a64` (186,320 checks, 0
    failures) ran on 5fb2b78 with only the one-line `srcDir` fix of
    7f5d6de applied to `lakefile.toml`.
  - CI on `main` still runs on every push, as a backstop; its results are
    not tracked here.
  - Met (historical CI snapshot): every job of `ci.yml` passes on 5369407 (run 49294740385). That
    covers the oracle table, fault injection, hardware differential tests
    on x86-64 and AArch64 with at least 10^7 random inputs per operation,
    the tiny-format exhaustive tests, TestFloat, the reference libraries,
    literals and printing, the regression checks across the split, the
    performance baselines on both architectures, and the build on Lean
    stable.
  - Exhaustive sweeps: no longer in CI. PLAN.md (*Testing* item 4) now
    has each run once, locally, at low priority, at a recorded commit,
    and not required for done. The runs so far are
    in *Sweep evidence* below.
  - Met: Testing 8, the
    consumer boundary. The `ci.yml` job `consumers`
    (`scripts/consumer-tests.sh`) builds lean-verified-asm's end-to-end
    proofs against the commit under test, at the consumer revision pinned
    in `tests/consumers/pins.txt` (see *Available*). It passes locally
    against cc7213a with lean-verified-asm 4bd7a3c3.
- **Every theorem in Theory and Consumer requirements is proved.** Met
  for this library's theorems: the theory groups of PLAN.md on both
  architectures, the x86 consumer sequences and the AArch64 consumer
  facts, and the x87 and binary128 theory of milestones 20 and 21 (for
  `fcomi`, `fcomip`, `fucomi` and `fucomip` the theorems prove `C1`
  unchanged, as PLAN.md's comparison rules and *Theory* list say after
  decision 48). The audit passes (`scripts/audit.sh`, locally at 5fb2b78). The
  end-to-end proofs are lean-verified-asm commit 5f42cf0
  (lean-verified-asm#8, closed), in the default environment only (see
  *Available*).
- **Milestone 17's bridge theorems.** Met. Every operation core defines
  through its model is related at both widths, and no core result
  disagrees with IEEE 754 on a non-NaN input, so nothing is blocked on a
  core fix. The signed-conversion statements for `Float` and `Float32`
  are in the `…/LeanFloatSInt.lean` modules.
- **Milestones 18 and 19 are done.** Met: PR #48 (bf425c9) and PR #49
  (5369407).
- **`docs/SPEC.md` and `tests/ORACLES.md`.** Met. SPEC documents every
  operation, NaN rule and environment for both architectures (§1–§17 for
  x86-64 and the core, §18–§20 for AArch64, §21–§22 for core `Float` and
  the native path), and the `long double` formats (§23–§27 for x87, §28
  for binary128). ORACLES states each oracle's contract, and the fault
  lines it names are those of `tests/fault-matrix.txt` and
  `tests/fault-matrix-reflibs.txt`.
- **`README.md`.** Met: what the library is, how to depend on it, the
  naming scheme, where each format lives, the host FPU contract, how it is
  tested, and how to run the tests.
- **No `sorry`, `axiom`, `@[extern]` or `@[implemented_by]`; the axiom
  audit passes.** Met: `scripts/audit.sh` passes at 5fb2b78 (19,545 theorems, 0 problems).

### Sweep evidence

Not every slice has run yet: see the local runs below. The scripts are the
repository's; a run counts for a slice only if every shard passed, and an
A64 shard only if its summary line says `0 failed, 0 skipped`, since
`scripts/a64-sweep-tests.sh` skips an instruction the CPU lacks
(`FEAT_FP16`, `FEAT_BF16`) without failing.

GitHub nightly runs, before the sweep jobs were removed from
`nightly.yml`. In each of them all 16 A64 shards reported `0 failed,
0 skipped`. The unsliced sweeps (x86 binary32 unary, A64 `bfcvt`, and
x87 `fld m32fp` and `fild m32int`) passed in the same runs. The x87
sweep job only exists from ccc6b7d on, so #10 at 7ebb9d4 did not have it.

| Run | Commit | Slices covered |
|---|---|---|
| nightly #10 | 7ebb9d4 | A64 slice 2, half slice 2 |
| nightly #19 | ccc6b7d | A64 0, half 0 |
| nightly #20 | ccc6b7d | A64 1, half 1 |
| nightly #21 | b48f1f2 | A64 0, half 4 |
| nightly #22 | b48f1f2 | A64 1, half 5 |
| nightly #23 | b48f1f2 | A64 2, half 6 |


Local runs at 7090c28, for the three slices the nightlies never
completed:

- Half slice 3 (`SEED=3 ./scripts/half-tests.sh nightly <shard> 24 3 8`,
  shards 0–23): shards 0–15 passed (3,218,255,323 checks each, 0 failures, 0 skipped, on an AWS c7a.16xlarge), shards 16–23 not run. An earlier local attempt on a
  shared AMD EPYC 9R14 host passed shard 0 (10 sweeps, 1,789,569,710
  Ref-against-A checks, 0 failures) and was stopped in shard 1.
- Half slice 7 (`SEED=7 ./scripts/half-tests.sh nightly <shard> 24 7 8`,
  shards 0–23): not run.
- A64 slice 3 (`scripts/a64-sweep-tests.sh nightly <shard> 16 3 4 api`,
  AWS Graviton4 c8g.2xlarge, 8 vCPUs, MIDR 410fd4f1 (Neoverse V2), with
  `FEAT_FP16` and `FEAT_BF16`): incomplete. Shards 0–10 passed, each
  summary `0 failed, 0 skipped`: 13 sweeps per shard (shard 0 also the 200
  half unary sweeps), 38,399,377,408 cases, 0 mismatches, 8359 s in all
  (682–1258 s per shard). The instance was stopped from outside during
  shard 11, so shards 11–15 did not run.

The code under the sweeps changed after each of these runs: among others
`AArch64Float/Fast/Csimp.lean`, `AArch64Float/Fast/Basic.lean` and
`IEEEFloat/Fast/Conv.lean` after 7ebb9d4, and the compiled `F32.sqrtWith`
path of the binary32 `sweep` in 7090c28. A64 slice 3 and half slices 3
and 7 never finished. The sweeps are not required for the Definition of
done (PLAN.md), and no rerun at a later commit is planned; these runs are
the record.

### Exact library functions: check record (2026-12-22)

On branch `c-exact-libm`, rebased on 30d78d4 (#109), on the development host (AMD
EPYC, x86-64, glibc), with the existing `.lake`:

- `lake build`: 549 jobs, no warnings. `lake -d tests build`: 1,263 jobs,
  no warnings.
- `lake -d tests test`: 54,009,895 checks, 0 failures. Of these,
  `libm-tiny` checked 500,928 and `libm-kat` 200.
- `scripts/audit.sh`: 21,952 theorems, 0 problems. The four routing
  audits cover the new entry points.
- `scripts/libm-exact-tests.sh quick` (x86, seed 1): 962,752 checks against
  the host C library, 0 failures, 0 errors. The same run checked 479,018
  of the view's answers against the permitted predicates, with 0
  failures. The other 483,734 are outside the contract: the directed
  modes of `ldexp`, `scalbn`, `scalbln` and `fdim`, and unsupported x87
  operands. The host reports `LDBL_MANT_DIG` 64, `FP_ILOGB0` and
  `FP_ILOGBNAN` both `INT_MIN`, three `remquo` quotient bits, and a
  `frexp` exponent of 0 for infinities and NaNs. Counted, not failed:
  - NaN payloads: 89,316 agree and 468 differ (glibc's `nextafter`
    returns `y`'s NaN).
  - Flags with a signalling NaN operand: 37,364 agree and 0 differ.
  - `remquo` quotients: 30,472 equal, and 752 that agree only in the low
    three bits. Every nonzero host quotient had the sign of `x / y`, which
  is now checked whatever its low three bits.
  - Zero results of `remainderf` with the wrong sign, a glibc deviation:
    12.
  - Non-canonical x87 operands: 16,160 agree and 4,560 differ.
- Fault injection: each baseline passed and every variant was detected
  for every function, type and rounding mode it applies to
  (`undetected=0`; for `libm-tiny`, every function, format and mode). That
  is 6 of 6 runs for `libm`, 5 of 5 for `libm-contract`, 5 of 5 for
  `libm-contract-a64` and 6 of 6 for `libm-tiny`, the new `intout` fault
  (the integer output of `ilogb`, `frexp` and `remquo`) included.
  `libm-a64` skips on x86-64.
- AArch64 C library run, at 8d8ed56 (before the review fixes), on AWS
  Graviton4 (`MIDR_EL1` `0x410FD4F1`, kernel
  6.18.65-133.195.amzn2023.aarch64, glibc 2.34, GCC 11.5.0, Clang 15.0.7):
  `scripts/libm-exact-tests.sh quick a64` made 941,976 checks with 24
  failures, all of them `ilogb(±0)` for `float`, `double` and `long
  double`. glibc reports `FP_ILOGB0` as `-INT_MAX` and `FP_ILOGBNAN` as
  `INT_MAX` (`tests/libm/observations/ARM-0x41-0xd4f/exact-oracle-info.txt`),
  and the view had `INT_MIN`. `AArch64Float.C.ilogbConsts` is now
  `-INT_MAX` and `INT_MAX`. The contract check had 0 failures in 473,328.
  Counted, not failed: 1,040 NaN payload differences, all in
  `nexttoward`, and 24 zero remainders without the sign of `x` (the glibc
  deviation seen on x86-64). `libm-contract-a64` detected `swap`, `ulp`
  and `zerosign`. The `libm-a64` baseline failed on the same 24 `ilogb`
  cases. Neither the corrected `FP_ILOGB0`, nor the per-function fault
  detection, nor the new quotient sign check has run on AArch64 yet:
  that is `scripts/libm-exact-tests.sh quick a64` and
  `scripts/fault-injection.sh libm-a64` (both in the `hardware-a64` job).

## Available

- **Tour page** (published on GitHub Pages; the link is in `README.md`), built from `site/Demo.lean` (a Verso document in its own Lake package; `lake -d site exe demo-site --output _out`): the x86/A64 differences, theorems proved inline, C literals, Lean's own `Float`, performance, and the test story, with live, `#guard`-checked Lean blocks.

The x86 items are in `import X86Float` and the AArch64 items in
`import AArch64Float`; both import the `IEEEFloat` core they use. On both
architectures values are the value types `IEEEFloat.F64`, `F32`, `F16` and
`BF16` (structures around a `UInt64`, `UInt32` or `UInt16`); x87 values
are `X86Float.X87.Ext` (a `UInt64` significand and a `UInt16` sign and
exponent); the AArch64 binary128 `long double` is `IEEEFloat.F128` (two `UInt64`
halves).

The library uses the Lean module system: every file is a `module` with
`public import`s and `@[expose] public section`, so a consumer whose files
are `module`s can `import X86Float`. The API and specification
definitions are exposed, so they unfold (`rfl`, `unfold`, `decide +kernel`);
compiler-generated helpers such as derived `Repr` instances are not exposed.
Ordinary (non-module) files can import it too.

- `X86Float.F32` / `X86Float.F64`:
  - `add sub mul div sqrt fma fmadd132 fmadd213 fmadd231 min max`, with
    `…With rm` forms returning `(result, Flags)`;
  - `cmp ucomi comi cmpRflags eq lt le unordered`; classification, `sign`,
    `neg` and `abs` are the value types' own (`IEEEFloat.F64.isNaN`, …);
  - `cmpPred p a b` and `cmpPredWith signaling p a b`
    (`X86Float/CmpPred.lean`): the IEEE 754-2019 §5.11 comparison for a
    predicate `p : IEEEFloat.CmpPred` (`eq ne lt le gt ge ult ule ugt uge
    unordered ordered`; with the signalling choice, the 22 operations of
    §5.11, `CmpPred.ieeeName`), also `C.Double/C.Single.cmpPred`; see the
    AArch64 entry below for the theorems;
  - `ofInt32/64 ofUInt32/64 cvtt32/64 toInt32?/64? toUInt32?/64?`,
    `F32.toF64`, `F64.toF32With`.

  The default environment is used: round to nearest even, exceptions
  masked. The API is defined as the specification and runs the fast
  implementation through proved `@[csimp]` lemmas.
- `IEEEFloat.Spec.*` at `x86Policy`: the specification over `Rat`, generic
  in `Format`, with the x86-only definitions (`min`, `max`, the FMA3 forms,
  `rflags`, `cvttLo`/`cvttHi`) in `X86Float.SSE`; the reference is
  `IEEEFloat.Ref.*` at `x86Policy`. `docs/SPEC.md` documents them.
- `X86Float.Env` and `EnvOps.*` (also `F32/F64.…Env`): MXCSR rounding
  control, FTZ, DAZ, masks, sticky flags and unmasked-exception `Outcome`s.
  `F32/F64.…Env` run the fast operations (`X86Float/Fast/Env.lean`); the
  unbounded-exponent result, needed only with FTZ set or overflow or
  underflow unmasked, is computed by the reference implementation.
- `X86Float.C.Double` / `C.Single`: the C11 Annex F view, `fmin`/`fmax`
  and their exception contract `C.MinMaxFlagsOK`, both float-to-integer views
  (ordinary-C `toInt32?`… and Annex F `toInt32AnnexF`…`toUInt64AnnexF`), and
  `NaNRel`, sound only for the operations that respect it
  (`X86Float/C/NaNRel.lean`; not `signbit`, `copysign` or the invalid
  flag). Every function runs host or fast code (`X86Float/C/Fast.lean`,
  `X86Float/Native.lean`); the Annex F unsigned conversions run the integer
  kernel `IEEEFloat.Fast.toUIntAnnexFU`. `X86Float.C` re-exports the hooks
  with the definitions (`X86Float/C/Basic.lean`), so a narrow import of it
  compiles through them. `CViewCsimpCheck` (run by the audit) walks the
  compiled code of probe callers of every entry point under `import
  X86Float`, `X86Float.C` and `X86Float.C.Fast`, and allows no rational
  code at all: the binary32/binary64 square root (`Fast.sqrtSN`) and the
  conversions' zeros, infinities and NaNs (`Fast.convertZIN`) have integer
  special cases and no reference fallback.
- 128-bit integer to float: `F32`/`F64` `ofInt128`/`ofUInt128` (and
  `…With rm`) on x86 and AArch64, and `C.Double`/`C.Single`
  `ofInt128`/`ofUInt128` in both C views, `BitVec 128 → T`, correctly
  rounded to nearest even and compiled to integer code (no specification,
  no `Rat`, no reference fallback; `Int128CsimpCheck` checks this, also
  for callers compiled under the narrow imports `X86Float.C.Int128` and
  `AArch64Float.C.Int128`). The
  binary32 overflow threshold is `C.Single.ofUInt128_finite_iff`: finite
  exactly below `2^128 - 2^103`, `+∞` from there
  (`ofUInt128_eq_inf`), `FLT_MAX` just above `FLT_MAX`
  (`ofUInt128_eq_fltMax`); the other three never overflow. The C views
  treat every 128-bit value as in range for C11 6.3.1.4p2, so the
  conversions are always defined (C11 5.2.4.2.2p5 and F.1: with infinities,
  every real is in range), and there is no `ofUInt128Defined`. The stricter
  readings `C.Single.ofUInt128InRange` (`n ≤ FLT_MAX`) and
  `C.Single.ofUInt128RoundsFinite` (`n < 2^128 - 2^103`) are provided for
  consumers that adopt one. Not provided: `toInt128?`/`toUInt128?` and
  128-bit consumer
  sequences.
- `IEEEFloat.C.BinOp`/`UnOp`/`FmaPermitted`/`ConvertPermitted`, with the
  x86 evaluation in `X86Float.C` (`X86Float/C/Permitted.lean`): the results
  C permits. `-x`, `fabs`, `copysign` and a same-format conversion are
  exact (the sign-bit result, or the identity), signalling NaNs included.
  Otherwise a signalling-NaN operand permits anything (C11 F.2.1).
  `fmin`/`fmax` of `−0` and `+0` permit either zero. Otherwise (arithmetic, `sqrt`, `fma`, conversions,
  `fmin`/`fmax`) the result is the target-independent reference result
  (`IEEEFloat.C.BinOp.ref` and the rest), or any *quiet* NaN when that is a
  NaN (`QuietRel`; IEEE 754-2019 §6.2.1 quiet-bit encoding, as on x86).
  They come with evaluation functions `eval`, `eval_agree` (the x86 results
  agree with the reference), `eval_permitted` (resting also on
  `X86Float/Theory/QuietNaN.lean`), `permitted_iff` (with the instance
  `[f.IsWF]`), `Permitted.congr`
  (compositional under `NaNRel` on non-signalling operands, except for
  `-x`/`fabs`/same-format conversions), `Double/Single.x86_permitted`, and
  decidable format-specialised predicates (`Double.BinPermitted`, …,
  `Double.ToFloatPermitted`, `Single.ToDoublePermitted`).
- Literals:
  - `F64.ofCLiteral?`, `F32.ofCLiteral?`, `ofCLiteral`,
    `F64/F32.ofSignedLiteral?`;
  - `Literal.toHexString`, `Literal.toShortestDecimal`. Both round-trip
    through `F64/F32.ofSignedLiteral?` for every finite value, both zeros
    included; binary32 strings carry the `f` suffix (`suffix := true`).
    Minimality and closeness of the shortest decimal also hold over all
    decimal strings that the public parser accepts
    (`X86Float/Literal/Bridge.lean`).
- `X86Float.F16` / `X86Float.BF16`: the `F32`/`F64` operations except
  the FMA3 forms and `cvtt32/64` (which model x86 instructions that have
  no counterpart at these widths), including the integer conversions
  `ofInt32/64 ofUInt32/64` (with `…With rm`) and
  `toInt32?/64? toUInt32?/64?`, plus `toF32 toF64 ofF32 ofF64`.
- `X86Float.X87` (`X86Float/X87/`): the x87 80-bit extended format
  (`long double` on x86-64). Values are `X87.Ext`, a structure of the two
  machine words (`sig : UInt64`, `se : UInt16`), with bitwise
  `DecidableEq`, `Hashable`, `Inhabited` (+0), a `Repr` that reads back and
  `ToString` (shortest decimal); `toBits`/`ofBits` convert to the
  specification's 80-bit encoding `F80` (`BitVec 80`). The API is in
  `X87.Ext` (`X86Float/X87/API.lean`, `APIEnv.lean`), named as for
  binary64: `op`, `opWith rm` (result and `Status`) and `opEnv env`
  (every control word, `Option (Step _)`; no `fma` form); integers are `Int16`/`Int32`/`Int64`/`UInt64` (128-bit:
  `BitVec 128`), binary32/64 operands `IEEEFloat.F32`/`F64`. The tables
  below name the specification forms on `F80`; `docs/SPEC.md` §23 maps
  them to the API (`fld32` is `Ext.ofF32With`, `fist rm 32` is
  `Ext.cvt32With rm`, `arithReg` is `Ext.arithWith`, `execArithReg` is
  `Ext.arithEnv`, …).
  - Encodings: `IEEEFloat.XBits`, the generic explicit-integer-bit
    encoding, with `xdecode`/`xencode` (a bijection on every pattern), the
    classes `XClass` (the IEEE classes of canonical encodings, plus
    pseudo-denormal, unnormal, pseudo-infinity and pseudo-NaN) and
    `XBits.operand`. The values are those of `IEEEFloat.Format.x87 =
    ⟨15, 64⟩`.
  - Conversions, exceptions masked, each returning its result with a
    `Status` (the six flags and `C1`): `fld32 fld64` (exact), `fst32 rm`
    and `fst64 rm`, `fild w`, `fist rm w`, `fisttp w` (w = 16, 32, 64),
    `fchs` and `fabs`, and `ofInt rm`, `ofInt128With rm`, `ofUInt128With rm`. The
    specification forms `toInt16? … toUInt64? toInt128? toUInt128?`,
    `ofInt64` and `ofUInt64` return the value only.
  - `fxam` (the class, and `C1` = the sign), `rcMode`, `defaultCW`
    (`0x037F`), `indefinite`, and the policies `x87Policy` and
    `x87StorePolicy`.

  The `Ext` functions run a proved fast implementation on the two words
  through `@[csimp]` (`X86Float/X87/Fast/Csimp.lean`, `APIEnv.lean`), at more
  than 10^6 operations per second, the 128-bit `toInt128?` and
  `toUInt128?` included. The specification functions on `F80` run their
  definitions. Tests: the x87 hardware driver (`tests/hw/x87`, every
  instruction above under the four rounding controls, the flags of the
  result store included), with the C compiler's `long double` to
  `__int128` conversions as the oracle for `toInt128?` and `toUInt128?`
  where C defines them; exhaustive `fld m32fp` and `fild m32int` sweeps
  (run locally, *Sweep evidence*); TestFloat `extF80` vectors; exhaustive tiny explicit-bit
  formats; fault injection. The theorems about these operations are in
  `X86Float/X87/Theory/Basic.lean` and `IEEEFloat/Theory/Explicit.lean`. Proofs
  about `fstTo`, `fist`, `toInt?` and `toIntRound?` should rewrite with
  `fstTo_eq_fstOp` and its siblings: the kernel can't unfold their `match`
  on `x.operand` at the concrete format (`docs/SPEC.md` §23).
  `docs/SPEC.md` §23 documents the rules.
- `X86Float.X87` literals and printing (`X86Float/X87/Literal/API.lean`,
  `X86Float/X87/Literal/Print.lean`): `X87.Ext.ofCLiteral?`, `ofCLiteralWith? rm` and
  `ofSignedLiteral?` round `l`/`L` constants directly to the x87 format
  (`strtold`'s semantics) and return the canonical encoding with the flags;
  other suffixes give `ParseError.wrongType .longDouble`. They use
  `parseCFloat`/`parseSigned`, which give `CType.longDouble` for `l`/`L`. `X87.Ext.toHexString` and `X87.Ext.toShortestDecimal`
  print through the generic printers, with a `suffix` flag that appends
  `L`; a pseudo-denormal prints as its value, and an unnormal,
  pseudo-infinity or pseudo-NaN as the raw `[-]x87:0x…` form, which
  `X87.parseHexOutput` reads back. The round trips
  through `X87.ofSignedLiteral?`, minimality and closeness are proved as
  instances of the generic theorems (bit equality on canonical encodings,
  numerical equality for pseudo-denormals). Compiled code runs the
  bounded literal path (no Clinger fast path at this format) and a faster
  proved shortest search, `shortestCoreFast`. Worst cases: about 170 µs
  per 1000-character literal, 185 µs per shortest printing, 9 µs per hex
  printing. Tested against glibc `strtold`, `%La` and `%.*Le` in every
  rounding mode (`littest x87`, `printtest --x87`). `docs/SPEC.md` §24.
- `X86Float.X87` arithmetic and comparisons (`X86Float/X87/Spec/Arith.lean`,
  on `Ext`: `Ext.arithWith`, `arithF32With`, `addWith`, …): `fadd`, `fsub`, `fsubr`, `fmul`, `fdiv`,
  `fdivr` in their register, `m32fp`/`m64fp` and `m16int`/`m32int` forms
  (`arithReg`, `arithM32`, `arithM64`, `arithInt`, with `ArithOp`), `fsqrt`,
  the library's correctly rounded `fma`, and the comparisons `fcom`,
  `fcomM32`/`fcomM64`, `fucom`, `ftst`, `fcomi`, `fucomi` (condition codes
  returned as an update, `CmpOutcome`) and the IEEE predicates
  `cmpPredWith`/`cmpPred`, at precision control extended with exceptions
  masked, in the four rounding controls. An unsupported operand gives the
  indefinite with invalid; a pseudo-denormal or a subnormal memory operand
  raises DE under the SDM priority; a memory operand keeps a signalling NaN
  signalling. The theory (canonical results, `C1`, the codes, the class
  tables with the non-canonical operands, the masked precedence, policy
  independence) is in `X86Float/X87/Theory/Arith.lean`, with a generic
  reference in `Ref/Arith.lean`. Compiled code runs proved fast kernels
  (`X86Float/X87/Fast/`, hooks in `Fast/Csimp.lean`), at about 1.3 to 1.7·10^6
  operations per second for add, mul, div, sqrt and fma on the AMD EPYC
  9R14 (`bench --floor` in CI). `fcomi`, `fcomip`, `fucomi` and `fucomip`
  leave `C1` unchanged, as the AMD EPYC 9R14 and the Intel Xeon 8488C do,
  where the SDM's `FCOMI` page says cleared. Tested on
  hardware (every form, the four controls, the corpus and 10^7 random
  inputs per op in CI), against TestFloat `extF80`, glibc `fmal`/`sqrtl`,
  and exhaustively on tiny explicit-bit formats. `docs/SPEC.md` §25.
- The x87 environment, consumer sequences and `C.LongDouble`
  (`X86Float/X87/Env.lean`, `X86Float/Consumer/X87.lean`,
  `X86Float/C/LongDouble*.lean`): the control word and status word as a
  value-level API (operations outside precision control extended with
  exceptions masked return `none`; the full control word is below), with the environment
  theorems; the compilers' `uint64 ↔ long double` sequences and truncation
  through the control word, on `Ext` (`Consumer.u64ToExtWith`,
  `extToU64With`, `fistTrunc16Env` … `fistTrunc64Env`), proved and tested
  on hardware; and the C view `C.LongDouble.T = X87.Ext`
  of `long double` on x86-64, with its permitted-result theorems and the
  payload-agnostic NaN relation (unsupported encodings related only to each
  other). Compiled code runs the fast x87 kernels for the environment
  wrappers and for every `C.LongDouble` operation: the arithmetic, `sqrtl`,
  `fmal`, the conversions, and the signed and unsigned Annex F integer
  conversions. `fminl` and `fmaxl` compare two normal registers by their
  fields and any other pair by the encodings' sign-magnitude keys. None of
  these paths computes with rationals except through the named fallbacks
  of the x87 routing check (223 entry points, each compiled under every
  public module that provides it, in the audit), and the block
  `x87-paths` of `lake -d tests test` checks which inputs reach each fallback. On the AMD EPYC
  9R14 the environment and `C.LongDouble` rows of `bench --floor` run at
  about 1.1 to 2.9·10^6 operations per second. What the C view returns
  on unsupported encodings where no instruction decides (`fmin`, `fmax`,
  `fma`, classification) is the instruction rule (the indefinite with invalid for `fminl`, `fmaxl` and
  `fmal`; the classification macros call them NaNs). `docs/SPEC.md` §26.
- The full x87 control word (`X86Float/X87/Exec/PC.lean`, `Exec/Basic.lean`, `Theory/Exec.lean`). Precision
  control single and double round the seven affected operations by
  `round` at `⟨15, p⟩` with the extended exponent range, then widen.
  The `…Env` operations (`Ext.arithEnv`, `Ext.sqrtEnv`, …) return a `Step` (the value written or none, the
  status word with `ES` and `B`, whether a popping form pops) under every
  control word. They return `none` for the reserved precision control
  and with a fault already pending. Unmasked exceptions follow the
  observed priority, and an unmasked OE or UE to a register rebiases by
  2^∓24576. The masked case is §26's specification (the internal
  `X87.Masked` layer), with the relation proved. The theorems cover sticky flags, `ES` and `B` that
  never clear, no write on an unmasked exception, the priority, `C1`,
  the precision-control rounding (exact encoding, monotone, extended =
  the masked rounding) and the rebias range.
  Every line of the AMD and Intel observation reports (187,966 cases with
  `other.txt` and `cwseq.txt`, 1,584 skipped for `frndint`, which
  is out of scope) agrees with
  `Ext.…Env` (exe `x87obs`, in the audit), and the block `x87-pc-unmasked`
  of `lake -d tests test` holds 136 of them. `Env.fldcw` sets `ES` and `B` when
  it unmasks a set sticky flag, as observed
  (`tests/hw/x87/observations/note-3d-fldcw.txt`). Compiled
  code runs proved integer kernels (`Fast/PC*.lean`, `Fast/Exec.lean` and their hooks), at about
  1.6 to 1.9·10^6 operations per second for the precision-control
  arithmetic and 1.2·10^6 for `Ext.arithEnv` (`bench --floor`), with the
  routing check and the path counter `x87-pc-paths` covering them.
  Tested on hardware under 156 control words (`x87execdiff`, unmasked
  exceptions through `SIGFPE`) and against TestFloat `extF80` at
  rounding precision 32 and 64. `docs/SPEC.md` §27.
- x87 `fscale`, `fxtract`, `fprem` and `fprem1` with every exception
  masked, at precision control extended, in the four rounding controls
  (`X86Float/X87/Spec/Scale.lean`, `Ref/Scale.lean`, `Fast/Scale.lean`; the
  API and hooks in `X86Float/X87/Scale.lean`): `Ext.fscaleWith rm`,
  `Ext.fxtractWith` (the significand and the exponent, the two registers
  the instruction writes), `Ext.fpremWith`, `Ext.fprem1With` and the forms
  `Ext.fpremNWith`, `Ext.fprem1NWith` that take the partial-reduction
  choice `N` as a parameter. The remainders return `C2` and the quotient
  bits `C0 C3 C1` (`RemCodes`). On the AMD EPYC 9R14 `N = 32 + D mod 32`
  (`amdPartialN`, which the APM's `FPREM` and `FPREM1` pages state and the
  SDM leaves to the implementation), the partial case clears `C0 C3 C1`,
  and a NaN result leaves `C0` and `C3` unchanged. The rules the hardware
  settles are rows 17 to 25 of `docs/SPEC.md`, *Observed rules*, claimed
  for the AMD EPYC 9R14 and the Intel Xeon 8488C (EC2 m7i), with the
  committed reports
  `tests/hw/x87/observations/AuthenticAMD-0x19-0x11/scale.txt` and
  `tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt`
  (`scripts/x87-arith-tests.sh observe-scale`; header with CPU, microcode,
  kernel, glibc and compiler). `fprem1`'s ties to even and the `−∞` of
  `fxtract 0` are the APM's, where the SDM is vague. The fast `fscale` clamps the scale to
  `±2^16`, with the theorem that the clamp changes no result
  (`Fast.fscaleFin_clamp`). Reference and fast forms are proved equal to
  the specification for every `N`; compiled code reaches rational code
  only through `rndSlow` (the x87 routing check). Tested on hardware
  (`x87scalediff`, with the condition codes preset to 1 and to 0) and by
  the known answers of block `x87-scale-examples`. `docs/SPEC.md` §31.

  Check record, 2026-12-22, AMD EPYC 9R14, branch `x87-fscale-fprem`
  rebased on main at 82504fb, after the review of #112:
  `scripts/x87-arith-tests.sh ci` part `scale` checked 9,681,056 cases
  (eight stubs, four rounding controls, corpus and random) with 0
  failures; the same harness with `--assume-uncharacterized` (the
  comparison an uncharacterized CI runner gets) checked 6,643,144 and
  skipped 3,037,912, 0 failures; parts `arith` and `exec` checked
  658,550,900, 875,772 and 11,140,777 with 0 failures;
  `scripts/x87-arith-tests.sh observe-scale` wrote `scale.txt` (88 cases
  and 67,291 partial reductions, every one agreeing with the model; the
  field-based alternative to row 18 fails 920 and 915; differential run
  9,681,056 cases, 0 failures); `scripts/fault-injection.sh x87scale
  x87scale-random` detected each of the 20 fault runs in every stub it
  applies to (`undetected=0`); `lake -d tests test` checked 54,009,953
  cases with 0 failures; `scripts/audit.sh` passed (22,111 theorems, 0 problems).

  Check record, 2026-12-22, Intel Xeon 8488C (EC2 m7i.large, microcode
  `0x2b000670`, Linux 6.18.65-135.196.amzn2023), branch `x87-scale-intel`
  at cd9b8f4 (binaries built on the AMD host, glibc 2.34 on both):
  `observe-scale` wrote
  `tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/scale.txt`, whose
  lines after the header are the AMD report's (88 cases, 67,291 partial
  reductions agreeing, field-based `D` failing 920 and 915, differential
  run 9,681,056 cases, 0 failures); `x87scalediff --require-characterized`
  ran exact (2,001,056 cases, 0 failures). Locally, on the AMD EPYC 9R14:
  `lake build`, `lake -d tests build --wfail`, `x87scalediff --n 250000
  --seed 7` (9,681,056 cases, 0 failures) and `scripts/audit.sh` (22,111
  theorems, 0 problems) passed.
  The exact comparisons of the observed rules (rows 17 to 25) run only on
  a CPU with a committed report (`characterized`, from the driver's
  `header`); elsewhere `x87scalediff` prints a notice and compares what
  the SDM and the APM constrain, and the fault lines skip.
- `AArch64Float.F128` (`AArch64Float/F128/`): binary128, C's `long
  double` on AArch64, on the value type `IEEEFloat.F128`. The policy
  `f128Policy` (`F128/Policy.lean`) is written from black-box observation
  of the AArch64 runtime (libgcc's soft-float routines, glibc's `sqrtl` and
  `fmal`) on a Graviton4: A64 NaN selection, except that `fmal` takes the
  first quiet NaN of `x, y, z`; default NaN `0x7FFF_FFFF_…_FFFF`
  (`sqrtl`: A64's `0x7FFF_8000_…`); tininess before rounding; `FPCR.FZ`
  and `FPCR.DN` ignored; NaNs and out-of-range values convert to the
  integer bound on their sign side. The API (`F128/Basic.lean`): `add sub
  mul div sqrt fma`, the comparisons, `toF16/32/64` and `ofF16/32/64` (on
  `IEEEFloat.F16`/`F32`/`F64`), `ofInt32/64 ofUInt32/64` (on `Int32` …
  `UInt64`) and `ofInt128 ofUInt128` (on `BitVec 128`), C's truncating
  casts `truncInt32 … truncUInt128` and `toInt32? … toUInt128?`, each
  operation with a `…With` form that returns the flags (`…With rm` where it
  rounds); classification, `neg` and `abs` are the value type's own. Every function compiles to a
  proved integer implementation through `@[csimp]` (`F128/Fast/Csimp.lean`, on
  the `Nat` kernels `IEEEFloat/Fast/NatRound`, `NatSum`, `NatDiv`,
  `NatSqrt`), at 0.64M (div) to 3.8M (`lt`) operations per second
  on one core, against a target of 10^5. `F128/Theory.lean`
  relates it to A64 (`f128Policy_eq`, `addWith_eq_fadd` on non-NaN
  results, `sqrtWith_eq_fsqrt`, …). The C view `AArch64Float.C.LongDouble`
  (`C/LongDouble.lean` and `C/LongDouble/`, integer hooks in `C/LongDouble/Fast.lean`) with its
  Annex F contract (`C/LongDouble/Permitted.lean`). `L`-suffix literals
  (`ofCLiteral?`, `ofCLiteralWith?`, `ofSignedLiteral?`) and printing
  (`toHexString`, `toShortestDecimal`, `parseHexOutput`), with round-trip,
  minimality and closeness theorems (`F128/Literal/API.lean`, `F128/Literal/Print.lean`).
  Tests: the runtime oracle `tests/f128`
  (`f128diff --target a64` on AArch64, `--target x86` against
  `__float128`, non-NaN), the calibration recordings, known answers,
  TestFloat `f128`, the fast path against `Ref`, glibc `strtold`/`printf`
  on AArch64 and `strtof128`/`strfromf128` on x86-64, the routing check
  `F128CsimpCheck`, fault injection. `docs/SPEC.md` §28.
- The exact C library functions (`IEEEFloat/C/LibmSpec.lean`,
  `X86Float/C/Libm.lean`, `AArch64Float/C/Libm.lean`): `fmod remainder
  remquo frexp ldexp scalbn scalbln ilogb logb nextafter nexttoward fdim`
  (C11 7.12.6, 7.12.10–7.12.12, F.10) on `C.Double`, `C.Single` and
  `C.LongDouble` of both targets (x87 extended on x86-64, binary128 on
  AArch64), each with a `…With rm` form returning the flags, specified
  once over `Rat` for every format and policy. Each compiles to a proved
  integer implementation (`IEEEFloat/Fast/Libm.lean`). Theorems:
  exactness and range of `fmod` and `remainder`, exactness of `frexp`,
  the `scalbn` clamp, `nextafter` adjacency, and a permitted predicate for
  each function with its theorem on each view. `FP_ILOGB0` and
  `FP_ILOGBNAN` are parameters. Tests: the tiny exhaustive block
  `libm-tiny`, the known answers `libm-kat`, the black-box C library
  oracle `scripts/libm-exact-tests.sh` (run on x86-64, and on AArch64
  before the review fixes), fault injection, and the four routing audits.
  `docs/SPEC.md` §30 lists the choices C leaves open.
- `X86Float.Consumer.*`: the builtin instruction sequences, each proved
  equal to the specification. They cover:
  - uint64 → f64/f32;
  - f64/f32 → uint64 (the ordinary-C conversion only, on the domain of
    `toUInt64?`; not an Annex F conversion);
  - uint32 → f32/f64;
  - f32 → int via f64 (result-only equality: adds DE for subnormal inputs);
  - the fabs/fneg masks;
  - fmin/fmax (results exactly, and flags: invalid only for a signalling
    NaN, so the Annex F contract holds).
- Theory in `X86Float/Theory/`:
  - characterisation and uniqueness in every mode, of the value and of the
    full `(Value, Flags)` pair;
  - monotonicity and error bounds;
  - representability;
  - `scaleB`;
  - double rounding via round-to-odd;
  - class tables (with the finite rules `add_finite`, `mul_finite`,
    `fma_finite`, ...), comparisons, float→int and `NaNRel` compatibility;
  - arithmetic symmetry and sign laws (`X86Float/Theory/Identities.lean`,
    `SignLaws.lean`), also up to `NaNRel`;
  - the environment theorems.
- Libraries and policies:
  - three Lake libraries: `IEEEFloat` (the architecture-neutral core),
    `X86Float` (x86-64) and `AArch64Float` (AArch64). Names in the core
    are `IEEEFloat.*`.
  - `IEEEFloat.Tininess`, `roundWith t f rm q` and `roundBitsWith`
    (`roundWith .afterRounding = round` by `rfl`; `roundWith_eq`), with the
    reference `Ref.roundWith` (`Ref.roundWith_eq`).
  - `IEEEFloat.Policy` (NaN rules, `fmaZeroInfQNaN`, tininess,
    `denormalOperand`, per-format input and output flushing, `intInvalid`)
    and the generic operations `IEEEFloat.Spec.add sub mul div sqrt fma
    convert ofInt toInt` (the fields are listed in `docs/SPEC.md` §16). `X86Float.x86Policy` is the x86 instance;
    the x86 operations are the generic ones at `x86Policy`, unfolded to
    the x86 case split by `rfl` (`SSE.add_eq_cases`, …,
    `SSE.toInt_eq_toInt?`).
  - Further policy choices for AArch64: `exactTinyUnderflow` (an exact
    tiny result raises underflow, for trapped underflow; independent of
    output flushing; `Policy.isTiny`) and `convertHook` (a per-operand
    replacement of the generic conversion, enough to express A64
    alternative half precision).
  - `IEEEFloat.Fast.roundCoreWith`, the fast rounding core under a policy's
    tininess, exact-tiny underflow and output flushing, proved equal to
    `Policy.roundBits` (`roundCoreWith_eq`); at x86 it is `roundCore`.
  - Policy-aware comparisons in the core: `IEEEFloat.Spec.compare P f
    signaling a b` (unpacking with input flushing, the IEEE invalid rules,
    the policy's denormal flag) and `Spec.eq`, `lt`, `le`, `unordered`; the
    x86 `ucomi`/`comi`/`eq`/`lt`/`le`/`unordered` are their `x86Policy`
    instances by `rfl`.
  - Policy-generic reference operations in the core (`IEEEFloat.Ref.add P`,
    …, `ofInt P`), proved equal to the generic specification for every
    policy (`div_eq_spec`/`sqrt_eq_spec` assume NaN rules that answer for
    every NaN operand); the x86 reference is `IEEEFloat.Ref.*` at
    `x86Policy`.
  - The Annex F contract in the core, against a target-independent
    reference (`IEEEFloat.C.refPolicy`, `C.fmin`/`fmax`/`copysign`):
    `IEEEFloat.C.BinOp.Permitted`, `UnOp.Permitted`, `FmaPermitted`,
    `ConvertPermitted`, `CopysignPermitted` (exact, NaNs included) and
    `ToIntPermitted` (truncation; invalid and an unspecified value for NaN,
    infinity or out of range; no exception at all, inexact included, for
    an integral operand in range). `IEEEFloat/C/Conformance.lean` reduces the
    proof that an architecture's results are permitted to its policy
    rounding as the reference does (`Policy.SameRounding`,
    `IEEEFloat/Theory/PolicyBits.lean`); x86: `eval_agree`,
    `eval_permitted`, `x86_permitted`, `annexF_permitted`, with negative
    tests (raw `minsd 1.0, qNaN` is not a permitted `fmin`). The RFLAGS
    encoding `SSE.rflags` is in `X86Float`; `Flags.toNat`/`ofNat`
    (the MXCSR layout) are `IEEEFloat.Flags`.
  - Policy independence (`IEEEFloat.Theory.PolicyIndependence`): two
    policies that differ only in lawful NaN rules agree on non-NaN operands
    whenever the result is not a NaN (`Spec.add_indep`, `sub_indep`,
    `mul_indep`, `div_indep`, `sqrt_indep`, `fma_indep`), and always for
    `convert` of a non-NaN operand, `ofInt` and `toInt`; at x86,
    `x86Policy_nan_lawful` and `add_x86_indep`, …, `convert_x86_indep`.
    Result bits alone need only `Policy.SameRounding` (`Spec.add_bits`, …).
  - Literal conversion in a core-only program uses the exact bounded
    algorithm (`@[csimp]` in `IEEEFloat`), so huge exponents are fast
    without `X86Float`. The bounded scan of the significand digits is in
    the core too (`IEEEFloat/Literal/Bounded.lean`), with the string-to-bits
    entry `IEEEFloat.Literal.parseToBits f rm s`; a core-only test converts
    a 300000-digit significand. The final decimal rounding is a parameter
    (`LitConv.decDigitsWith`, `DLit.toBitsWith`), which
    `IEEEFloat/Literal/Clinger.lean` instantiates with the Clinger fast path
    (`DLit.toBitsFast`), so the x86
    string parsers keep it (`F64.ofCLiteral? "1.234567e-3"` about 1.2 µs);
    the audit walks their compiled call graph.
  - `IEEEFloat.Ref.toInt P f rm signed w a`, the policy-generic
    float-to-integer reference (`Ref.toInt_eq_spec`), which x86 runs at
    `x86Policy` (`Fast.cvttRef`).
- The AArch64 specification, reference implementation and testing
  (`import AArch64Float`, namespace
  `AArch64Float`; `docs/SPEC.md` §18):
  - `Env` (the modelled FPCR: `rmode : RMode`, `fz fz16 dn ahp`, trap
    enables `ioe dze ofe ufe ixe ide`; `AH`, `FIZ`, `NEP` fixed at 0),
    `Env.default`, `Env.ofFPCR`/`toFPCR`/`ofFPCR?` on the FPCR bit layout,
    `fpsrOfFlags`/`flagsOfFPSR` (`IOC DZC OFC UFC IXC IDC`; `IDC` is
    `Flags.denormal`);
  - `aarch64Policy env : IEEEFloat.Policy` (and `fcvtPolicy`, which ignores
    `FZ16`): signalling-before-quiet NaN selection, fused order `Va, Vn,
    Vm`, `DN` inside NaN processing, default NaN `+qNaN`, `0 × ∞ + qNaN`
    invalid, tininess before rounding, `FZ`/`FZ16` input and output
    flushing, exact tiny underflow under `UFE`, `AHP` through the
    conversion hook, saturating float-to-integer;
  - `AArch64Float.Spec.fadd fsub fmul fdiv fsqrt fnmul fmadd fmsub fnmadd
    fnmsub fneg fabs fmin fmax fminnm fmaxnm fcmp fcmpe fcvt bfcvt scvtf
    ucvtf toFixed fcvtzs … fcvtpu`, generic in the format, returning
    `(result, Flags)`; `EnvOps.*`, `Outcome` and `Outcome.Permitted` for
    trapped exceptions (implementation choices `TrapImpl`: `reportAll`,
    `writeUntrapped`, `restoreFPSR`; `finish_permitted`);
  - `AArch64Float.F16`/`F32`/`F64` on `IEEEFloat.F16`/`F32`/`F64`: `add sub
    mul div sqrt nmul madd msub nmadd nmsub min max minnm maxnm cmp cmpe
    eq lt le unordered toF16 toF32 toF64 ofInt32 ofInt64 ofUInt32 ofUInt64
    ofInt128 ofUInt128 cvt<k>32 cvt<k>64` (`k` in `zs zu ns nu as au ms mu
    ps pu`, integers as `Int32`/`Int64`/`UInt32`/`UInt64`) and
    `F32.toBF16`, each at FPCR = 0, with `…With rm` (result and flags in
    mode `rm`; no `rm` for an operation that does not round) and
    `…Env env` (the whole FPCR, an `Outcome`); `…Env_default` (`@[simp]`),
    `…Env_noTraps`. They are defined as the specification (so
    `decide +kernel` evaluates them) and run the fast implementation on
    the `bits` fields through proved `@[csimp]` lemmas
    (`AArch64Float/Fast/Csimp.lean`, 430 hooks, generated with
    `AArch64Float/Fast/API.lean` by `scripts/gen-a64-fast-api.py`);
  - comparison with a predicate argument (`IEEEFloat/CmpPred.lean`,
    `AArch64Float/CmpPred.lean`; docs/SPEC.md §5): `F16/F32/F64.cmpPred p a b`
    (default environment), `cmpPredWith signaling p a b` (with the
    `fcmp`/`fcmpe` flags) and `cmpPredEnv env signaling p a b` (the whole
    FPCR; `unordered` and `ordered` are quiet only, as in
    §5.11), and `C.Double/C.Single.cmpPred`. On both
    architectures: `cmpPred_eq_spec` (equal to `IEEEFloat.CmpPred.spec`, the
    predicate defined from `Spec.eq`/`lt`/`le`/`unordered` at the
    architecture's policy), `cmpPred_eq`, `cmpPred_ne`, …, `cmpPred_uge` (one
    equation per predicate), `cmpPred_of_isNaN` (a NaN operand: the ordered
    predicates false, `ne` and the unordered-or ones true), `cmpPred_not`,
    `cmpPred_swap`, `cmpPred_ge_iff`, `cmpPredWith_eq_spec`; in the core
    `CmpPred.spec_eq_holds`, `spec_of_isNaN`, `holds_unordered`. One
    comparison each in compiled code (`bench`: x86 f32 38M, f64 6.0M ops/s;
    A64 f16 12.7M, f64 4.8M); tests in `HardwareFloatTest.CmpPredTest` (`#guard`
    known answers and `lake -d tests test` block `cmppred`: every corpus pair and
    predicate, both flag forms, against the specification);
  - `AArch64Float.Ref.*` (`AArch64Float/Ref/Ops.lean`): every A64 operation in
    integer arithmetic through the core's `IEEEFloat.Ref` (`fadd` …
    `fcvtpu`, `fmin fmax fminnm fmaxnm`, `fcmp fcmpe` and `compare eq lt
    le unordered`, `fcvt bfcvt scvtf ucvtf toFixed`), each proved equal
    to the specification (`Ref.fadd_eq_spec` …), and `Ref.EnvOps.*`, proved
    equal to `EnvOps.*` (`Ref.EnvOps.fadd_eq_spec` …). The `AHP` conversion
    hook of the definitions is the policy's (rational) one, and compiled
    code runs an integer version (`AArch64Float/Ref/AHP.lean`);
  - theory: `nanRules_lawful`, `fadd_indep` … `fmadd_indep`,
    `fadd_dn_indep`, `fmadd_dn_indep` (format well-formedness by the
    instance `[f.IsWF]`), `Env.ofFPCR_toFPCR`,
    `EnvOps.finish_default`, `Outcome.permitted_default`; the generic
    reference operations at the A64 policy (`fadd_eq_ref` …
    `scvtf_eq_ref`, `toFixed_eq_ref` to `Ref.toInt`), the comparisons as
    the core `Spec.compare`/`eq lt le unordered` (`eq_fcmp` …), the trap
    model (`finish` writes the flags raised minus the enabled trappable
    exceptions, so a flush's `UFC` survives `UFE`), and
    `aarch64Policy_sameRounding` (with `FZ`, `FZ16`, `AHP` clear) and
    `fcvtzs_permitted`/`fcvtzu_permitted`;
  - tests: the 89 known answers of the A64 driver self-check (`lake -d tests test`
    block `a64-kat`), exhaustive tiny-format tests against an independent
    oracle (`a64-tiny`, with per-instruction selectors such as
    `--only a64-fcmp` or `--only a64-fcvtzs,a64-scvtf`), the bit examples
    (`a64-examples`), and positive and negative cases of the permitted trap
    outcomes (`a64-traps`); the fault variants act on the A64 result kinds
    (`flag` flips `IXC`; `swap` only two-operand instructions; `ulp` only
    finite and integer results; `nan` only NaN encodings, none under `AHP`);
    the reference implementation and the compiled API against the
    specification on every op without hardware (`a64-ref`);
  - hardware differential testing (`lake -d tests exe a64hwdiff`,
    `scripts/a64-hw-tests.sh ci|nightly`, CI job `hardware-a64` on
    `ubuntu-24.04-arm`): models `ref`, `spec`, `api`, `host` (Lean
    `Float`/`Float32` on the machine) and `kat`, over the corpus, the
    constructed rounding-boundary cases and seeded random operands, in
    every non-trap FPCR setting; run on Graviton4 with 10^7 random inputs
    per op in FPCR = 0, no mismatches;
  - Berkeley TestFloat with tininess before rounding
    (`testfloat --arch a64 [--model spec|ref]`) and the reference-library
    cross-check (`refcheck --arch a64 [--model spec|ref]`: softfloat-lean-code
    with an AArch64 specialization, FloatLib with UFC not compared).
- The AArch64 C view and consumer facts (`import AArch64Float`, or narrowly `AArch64Float.C`,
  `AArch64Float.C.Permitted`, `AArch64Float.Consumer`; `docs/SPEC.md` §19):
  - `AArch64Float.C.Double`/`Single` (`T := IEEEFloat.F64`/`F32`) at
    FPCR = 0: `add sub mul div sqrt fma neg fabs` (`fadd` … `fmadd`,
    `fneg`, `fabs`), `fmin`/`fmax` = `fminnm`/`fmaxnm`, `copysign`,
    `signbit isnan isinf isfinite isnormal fpclassify`, `eq ne lt le gt
    ge`, `toFloat`/`toDouble` (`fcvt`), `ofInt32 ofInt64 ofUInt32 ofUInt64`
    (`scvtf`/`ucvtf`), `toInt32?` … `toUInt64?` (C 6.3.1.4, `none` when
    undefined) and `toInt32AnnexF` … `toUInt64AnnexF` (`fcvtzs`/`fcvtzu`:
    saturating, invalid); `MinMaxFlagsOK`;
  - permitted results (`AArch64Float/C/Permitted.lean`): `binEval`,
    `unEval`, `fmaEval`, `convertEval` (the instruction in any `env`), with
    the premises each instruction reads (`NoFlush env f`: `FZ16 = 0` for
    half, `FZ = 0` otherwise): `fneg_permitted`, `fabs_permitted` (none);
    `fminnm_permitted`, `fmaxnm_permitted` (`NoFlush`, any rounding mode);
    `binEval_permitted`, `unEval_permitted`, `fmaEval_permitted`
    (`env.rmode = .rn`, `NoFlush`); `convertEval_permitted` (`.rn`,
    `FZ = 0`, `AHP = 0`, distinct formats), `convertEval_permitted_of_ne_half`
    (single/double: no `AHP` premise), `convertEval_permitted_widen`
    (single to double: `FZ = 0` only, any rounding mode); any `DN`, traps,
    `UFE`; `Double.a64_permitted`, `Double.annexF_permitted` (and
    `Single.…`); decidable `Double.BinPermitted`, `UnPermitted`,
    `FmaPermitted`, `ToFloatPermitted`; counterexamples for `FZ`, `FZ16`,
    `RMode`, `AHP` (`fz_not_permitted`, …);
  - the NaN relation: `IEEEFloat.C.NaNRel` and its target-independent
    facts are in the core (`IEEEFloat/C/NaNRel.lean`); `AArch64Float/C/NaNRel.lean`: the A64 arithmetic, `fneg`,
    `fabs` (any `env`), `fcvt` (`AHP = 0`), comparisons and Annex F
    conversions to integers respect it; `fminnm`/`fmaxnm` only on
    non-signalling operands (`nanRel_fminnm_counterexample`);
  - `fminnm`/`fmaxnm` (`AArch64Float/C/MinMax.lean`): equal to C
    `IEEEFloat.C.fmin`/`fmax` on non-signalling operands without flushing
    when `DN = 0` (`fminnm_fst`, any rounding mode, any `UFE`), `Agree`
    with it under `DN = 1` (`fminnm_agree`), flags exactly `{ invalid :=
    a.isSNaN || b.isSNaN }` when `UFE = 0` (`fminnm_snd`); NaN-operand
    lemmas of the A64 policy (`AArch64Float/Theory/QuietNaN.lean`: `add_isNaN`,
    `add_isSNaN`, …, `convert_isNaN` under `AHP = 0`);
  - consumer facts (`AArch64Float.Consumer`): `scvtf_ref`/`ucvtf_ref`
    (result and flags are the reference `Spec.ofInt refPolicy` in every
    environment, underflow included: a nonzero integer is never tiny),
    `Double.ofUInt64_eq` …; `toFixed_of_toInt?`,
    `toFixed_of_toInt?_none` (= `saturate`), `Double.toUInt64AnnexF_of_toUInt64?`
    … (`= u`, no invalid) and `Double.toUInt64AnnexF_of_none` …;
    `fminnm_eq_fmin`, `fmaxnm_eq_fmax`, `fminnm_flags`, `Double.fmin_eq` …;
    `eq_ref`, `lt_ref`, `le_ref`, `unordered_ref`; and the differences from
    x86 (`Double.zero_div_zero`, `toInt32AnnexF_nan`, `toInt32AnnexF_big`,
    `toUInt64AnnexF_neg_one`, `fmin_sNaN`);
  - compiled code (`IEEEFloat/C/Types.lean`, shared with x86): the
    ordinary-C `toInt32?` … `toUInt64?`, `signbit isnan isinf isfinite
    isnormal fpclassify`, `neg` and `fabs` of `C.Double`/`C.Single` have
    their own `@[csimp]` hooks to `UInt64` code (`IEEEFloat.C.Double.Fast.toInt32?`
    …, proved equal to the C view's definitions); the float-to-integer
    kernel is the core's `IEEEFloat.Fast.toIntOptU`
    (`IEEEFloat/Fast/ToIntOpt.lean`), proved equal to `Spec.toInt?` for every
    format with `Fast.Good f` and width `1 ≤ w ≤ 64` (`toIntOptU_eq`), which
    the x86 `F32`/`F64` `toInt32?` … `toUInt64?` also run. `bench a64`,
    ops/s on an x86-64 dev machine, generic code then the hooks: `C.Double.toInt32?`
    0.29M to 7.2M, `C.Single.toInt32?` 0.41M to 13.4M, `C.Double.isnan` 1.2M
    to 9.0M, `C.Double.fpclassify` 1.3M to 11.5M, `C.Double.neg` 2.3M to
    6.4M, `C.Double.fabs` 1.6M to 11.1M (x86 `bench api`: `F32.toInt32?`
    15.8M to 18.6M);
  - tests: `HardwareFloatTest.A64CView` (positive and negative contract
    examples, A64 against x86 side by side, and the compiled `lake -d tests test`
    block `a64-c`, the C view's results against the contract on special
    and random operands, and the integer to floating conversions against
    the reference, fault line `a64-c`), `A64CModuleUse`,
    `A64CNarrowImport`; the C view is compiled with the `@[csimp]` hooks
    visible, and `A64CsimpCheck` (run by the audit) checks that its 52
    wrappers, from a fixed list, are compiled and reach
    the A64 implementation (`AArch64Float.Fast.API`), and
    that the 24 wrappers with hooks of their own have them and that their
    replacements never reach the specification or the decoded-value layer;
    fault line `a64-c`: `swap ulp nan flag
    zerosign` (`nan` on the payload of `-x`/`fabs`).
  - `lake -d tests test` block `toint` (`HardwareFloatTest.ToIntEdge`): the compiled
    `toInt32?` … `toUInt64?` of the x86 API, the x86 C view and the A64 C
    view against `Spec.toInt?` at the integer boundaries (`±2^31`, `2^32`,
    `±2^63`, `2^64` and the integers and encodings next to them), `±0`,
    subnormals, NaNs, infinities, the corpus and random operands, with known
    answers; fault line `toint`: `ulp`.
  - `lake -d tests test` block `a64-classify` (`HardwareFloatTest.A64CClassify`): the
    compiled `signbit`, `isnan`, `isinf`, `isfinite`, `isnormal` and
    `fpclassify` of `C.Double` and `C.Single` (the hooks) against the
    generic `IEEEFloat.C` definitions, which have no hook, on the
    special-value corpus and random operands.
  - The hooks live in `IEEEFloat/C/Types.lean`, which `AArch64Float.C`
    imports, so
    code that imports only `AArch64Float.C` is compiled through them; the
    audit checks this on `HardwareFloatTest.A64CNarrowRuntime` (21 calls, `cmpPred` included).
    `A64CsimpCheck` walks on through implementation code, so a
    specification call behind a fast helper is reported (negative fixture
    `HardwareFloatTest.A64CsimpCheckFixture`).
- The AArch64 fast implementation and theory (`docs/SPEC.md` §18):
  - `AArch64Float.Fast.faddU` … `toFixedU` (`AArch64Float/Fast/Basic.lean`)
    on `UInt64` words, for binary16, binary32, binary64 and bfloat16,
    each proved equal to the specification (`Fast.faddU_spec`, …); the
    API runs them on the value types' fields (`Fast/API.lean`,
    `Fast/Values.lean`);
  - the kernels are shared with x86 and generic in the policy's rounding
    choices: `IEEEFloat.Fast.addFinW mulFinW divFinW sqrtFinW fmaFinW
    convertFinW ofMagW toIntFinW` with the whole operations `addUP` …
    `toIntUP`, proved equal to `Ref.add P` … for every policy with lawful
    NaN rules (`addUP_eq` …); the x86 kernels are their instances at the
    x86 choices; operand
    classes and the encoding comparison are in the core
    (`IEEEFloat/Fast/Classes.lean`, `Cmp.lean`); the A64 layer adds NaN
    operands without decoding, `fsqrt` of a negative operand, `fmin`
    family and `fcmp`/`fcmpe` on the encodings;
  - performance (`bench a64`, compiled API, FPCR = 0, random operands with
    special values, `tests/bench-a64-baseline.txt`, arm64 CI job), on
    Graviton4, ops/s: f64 add 2.54M, mul 2.48M, div 2.21M, sqrt 3.30M,
    fma 1.91M; f32 6.66M, 6.51M, 4.84M, 5.57M, 4.86M; f16 6.62M, 6.54M,
    4.82M, 6.39M, 4.98M (target 10^6 each);
  - theory (`AArch64Float/Theory/`): `Unpack` (input flushing, NaN
    selection, default NaN), `Compare` (`fcmp`/`fcmpe` as `NZCV` of `cmp`
    on the unpacked operands, the invalid and `IDC` rules, the IEEE
    predicates), `ToInt` (`toFixed` as the specification's rounding to an
    integer when in range, saturation with invalid otherwise, 0 for NaN,
    `fcvtpu` of a subnormal under `FZ`/`FZ16`), `ClassTables` (the
    special-value tables of `fadd fsub fmul fdiv fsqrt fmadd`, the negated
    fused forms, `fcvt` and the `fmin` family), `Identities` (sign laws,
    commutativity, `fsub_eq_fadd_fneg`); the policy-independent lemmas
    are in `IEEEFloat/Theory/{Compare,BitFields,ToInt}.lean`;
  - exhaustive sweeps against the hardware (`lake -d tests exe a64sweep`,
    `scripts/a64-sweep-tests.sh`, run locally): the
    binary32 unary instructions and `bfcvt` on all 2^32 inputs, every
    binary16 operand pair of the 11 native half instructions in the four
    rounding modes, every binary16 unary input in eight FPCR settings;
    fault-matrix lines `a64sweep-*`; the harness rules (trailing output,
    unexplained `U`, skips of ops the CPU lacks, the script's argument
    checks) against a stand-in driver, `scripts/a64sweep-fixture-test.sh`
    in CI. The exhaustive coverage is the sharded run in *Sweep evidence*
    (16 shards, four slices). One-off run on Graviton4 (8 vCPUs, model `api`),
    2^32 cases each, 0 mismatches: the ten binary32 unary sweeps
    (`fsqrt_s fcvt_s2d fcvt_s2h fcvtzs_s2w fcvtzs_s2x fcvtzu_s2w
    fcvtzu_s2x scvtf_w2s ucvtf_w2s bfcvt`, 771–2122 s each, 3.6 h) and the
    eleven binary16 pair sweeps in round to nearest (`fadd fsub fmul fdiv
    fnmul fmin fmax fminnm fmaxnm fcmp fcmpe`, 742–1999 s each, 3.2 h):
    21 of the 54 sweeps, 9.0·10^10 cases. Not run there: the 33 pair
    sweeps in the directed modes (projected 9.6 h on the same machine)
    and the binary16 unary sweeps (minutes).
- AArch64 `bfcvt`:
  - `AArch64Float/Theory/BFCvt.lean` (in `import AArch64Float`; theorems
    only, no new definitions): the FPCR interactions of `Spec.bfcvt` and
    `EnvOps.bfcvt` (FPConvertBF). Independence: `Spec.bfcvt_congr`
    (reads only `RMode`, `FZ`, `DN`, `UFE`), `bfcvt_fz16`, `bfcvt_ahp`,
    `bfcvt_trapEnables`, `EnvOps.bfcvt_congr` (adds the trap enables).
    `FZ`: `bfcvt_fz_subnormal` (a binary32 subnormal becomes a signed
    zero with only `IDC`), `bfcvt_fz_of_not_subnormal`, `bfcvt_noflush`
    (output flushing never fires: binary32 and bfloat16 share
    `emin = -126`), `bfcvt_underflow_fz`. `DN`: `bfcvt_nan`,
    `bfcvt_nan_dn` (`0x7FC0`), `bfcvt_dn_of_not_isNaN`. Rounding:
    `bfcvt_finite` (the bfloat16 rounding of the value in `env.mode`,
    with its flags, for every mode), `bfcvt_zero`, `bfcvt_inf`,
    `bfcvt_eq_cases`. Flags: `bfcvt_invalid` (`= a.isSNaN`),
    `bfcvt_divByZero`, `bfcvt_denormal`, `bfcvt_underflow` (tininess
    before rounding; exact tiny results raise `UFC` only when `UFE = 1`).
    Traps: `EnvOps.bfcvt_eq_finish`, `EnvOps.bfcvt_ok`. Bit examples
    (`decide +kernel`) in `AArch64Float.BFCvt.Examples`.
  - tests: an independent FPConvertBF/FPRoundBase oracle
    (`HardwareFloatTest.A64BFOracle`, imports nothing) and the harness
    `HardwareFloatTest.A64BFCvt`; `lake -d tests test` block `a64-bfcvt` (2.68M checks:
    the API, the environment API, the reference and the specification on
    structured operands in 32 FPCR settings, all trap settings, known
    answers); exe `a64bfcvt` (`spec` against the oracle on any range of
    binary32 operands in any FPCR, sharded; `hw` against the driver
    `sweep bfcvt`); `scripts/a64-bfcvt-tests.sh` (29 sweeps in 8 shards, run
    locally: every binary32 operand in RN, RP, RM, RZ and with all traps
    enabled, and the subnormal/NaN/edge set under FZ, DN, AHP, FZ16 and
    the trap enables); `scripts/a64-bfcvt-hw.sh` (the Graviton run:
    `scripts/a64-bfcvt-hw.sh all`, run on a Graviton4: no mismatches);
    fault lines `a64-bfcvt`,
    `a64bfcvt-hi`, `a64bfcvt-edge`, `a64bfcvt-hw-hi`, `a64bfcvt-hw-edge`.
- End-to-end consumer proofs. lean-verified-asm proves, in
  `X86Asm/Feasibility/Float.lean`, through the scalar SSE semantics of its
  x86 model:
  - `addsdReg_correct`, `addsdPool_correct` and `addssReg_correct`: the
    low lane becomes `X86Float.F64.add` (or `F32.add`) of the two low
    lanes, and the other bits of the register and the rest of the
    machine state are unchanged;
  - `cvttsd2siXmm0Eax_correct`: under `C.Double.toInt32? d = some n`,
    `%eax` is `n` and the upper half of `%rax` is zero.

  The scope is the default environment (round to nearest even, exceptions
  masked, no FTZ/DAZ, flags discarded): the x86 model has no MXCSR state,
  so the sticky flags cannot be stated there.

  `scripts/consumer-tests.sh` re-checks the four theorems, and that they
  use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`,
  against a checkout of this library, with lean-verified-asm at the commit
  in `tests/consumers/pins.txt` (the script's header describes how), and
  the `consumers` CI job runs it. It also checks the builtin sequences
  `u32ToFloat_spec`, `u64ToFloat_spec`, `floatToU32_spec`,
  `floatToU64_spec` and `minmax_spec`.
- Helper lemmas:
  - `F64.cvtt32_of_toInt32?`, `F64.cvtt64_of_toInt64?`,
    `F32.cvtt32_of_toInt32?`, `F32.cvtt64_of_toInt64?`: `toInt32? a = some n →
    cvtt32 a = n` (and `Int64`), and the same for the C view
    (`C.Double.cvtt32_of_toInt32?`, `C.Single.cvtt64_of_toInt64?`, …, and
    `C.Double.toInt32AnnexF_of_toInt32?`, …: `(toInt32AnnexF a).1 = n`).
    These, with `SSE.toInt?_eq_some_iff`, `SSE.cvtt_of_toInt?_some` and the
    rest of the specification/x86 agreement, are in the light import
    `X86Float.Theory.ToIntBasic`, which needs only `X86Float.API.Basic`,
    `X86Float.C.Basic` and `X86Float.C.Fast`, not `X86Float.Ref.Correct`.
    The truncation theorems are in `X86Float.Theory.ToInt`, which needs
    `X86Float.Ref.Correct`.
  - `F32/F64.…Env_default` (`@[simp]`, `X86Float/Theory/APIEnv.lean`), for
    `add sub mul div sqrt fma fmadd132 fmadd213 fmadd231 min max ucomi comi
    ofInt32 ofInt64 ofUInt32 ofUInt64 cvtt32 cvtt64` and `F32.toF64`/`F64.toF32`:
    the environment form under `Env.default` never faults and returns the
    default-environment result with its flags, e.g.
    `F64.addEnv Env.default a b = .ok (F64.add a b) (F64.addWith .nearestEven a b).2`.
- Specification lemmas for consumers:
  - invalid operations give the default NaN: with no NaN operand, a NaN
    result of `add sub mul div sqrt fma` is `P.nan.defaultNaN f` for any
    policy with lawful NaN rules (`IEEEFloat.Spec.add_eq_defaultNaN` …,
    `IEEEFloat/Theory/DefaultNaN.lean`), `NaN.default f` on x86
    (`X86Float.SSE.add_eq_default` …) and `defaultNaN f` on A64
    (`AArch64Float.fadd_eq_defaultNaN` …). The constants are
    `X86Float.NaN.default_binary64` (`0xFFF8000000000000`),
    `…_binary32` (`0xFFC00000`), `…_binary16`, and
    `AArch64Float.defaultNaN_binary64` (`0x7FF8000000000000`) and the rest;
  - rounding never gives a NaN in a well-formed format (`f.WF`; without it,
    `roundBits ⟨0, 3⟩ .towardZero 1` decodes as a NaN): `roundBits_isNaN`,
    `Spec.finite_isNaN`, `Policy.roundBits_isNaN`, `Policy.finite_isNaN`;
  - finite encodings are sign-magnitude ordered: `Spec.rat_decode_of_isFinite`
    (the value is `±(sig · 2^(max be 1 − 1)) · 2^(emin − (p − 1))`) and
    `Spec.cmp_of_finite_int` (`IEEEFloat/Theory/Compare.lean`);
  - truncation as a `Nat` quotient: `Spec.truncate_decode_of_isFinite`, and
    the dyadic floor `RatPow.floor_natCast_mul_two_zpow_neg`
    (`⌊n · 2^-k⌋ = n / 2^k`) and `RatPow.floor_natCast_div_two_pow`
    (`IEEEFloat/Theory/ToInt.lean`);
  - x86 division by an exact reciprocal is multiplication
    (`X86Float.SSE.div_eq_mul_of_mul_eq_one`), and `add`/`mul` commute,
    bits and flags, when at most one operand is a NaN (`SSE.add_comm`,
    `SSE.mul_comm`; `X86Float/Theory/Identities.lean`);
  - widening before truncation changes nothing (`X86Float.SSE.toInt?_convert`,
    used by `Consumer.cvtt_convert`);
  - converting a finite input rounds its value: generically
    `IEEEFloat.Spec.convert_of_isFinite` (no conversion hook, no input
    flushing), on x86 `SSE.convert_fst_of_isFinite`, and the integer
    corollaries `SSE.convert_ofInt_of_representable`, `SSE.convert_ofInt`
    (`|n| ≤ 2^p`, `p ≤ emax`) and `SSE.convert_ofInt_lt` (`|n| < 2^p`,
    `p − 1 ≤ emax`) (`X86Float/Theory/Representable.lean`).

- AArch64 hardware. The A64 hardware test driver (`tests/hw/a64`,
  `scripts/a64-hw-tests.sh`) self-check confirms the AArch64 rules on a
  Graviton4 (Neoverse V2). The hardware run of `bfcvt` on a
  Graviton4 found no mismatches: every binary32 operand in RN, RP, RM and
  RZ, the 2^25 edge operands in 15 FPCR settings, and `a64hwdiff --ops
  bfcvt` in every non-trap setting (no trap enable sticks on Graviton4).
- The full FPCR/FPSR environment: the environment theorems
  (`AArch64Float/Theory/Env.lean`; `…Env_noTraps` for every API operation
  in `Theory/Untrapped.lean`; docs/SPEC.md §18), the AHP conversions in
  integer arithmetic (`AArch64Float/Ref/AHP.lean`, installed by `@[csimp]`
  and checked by the audit's `A64AHPCheck`), and hardware testing on
  Graviton4 in all 64 non-trap FPCR settings (`--envs all`); the trap
  grid (`--envs traps`, every combination of the sticking enables with
  the controls) is skipped there, since no enable sticks, and the
  trap-reply rule is checked against the specification in `a64-ref` and
  end to end with the stand-in driver; fault line `a64hw-ahp`.

- The Lean core `Float` bridge (docs/SPEC.md §21): the
  format and encoding layer
  (`Format.toCore`, `unpack_eq`, `pack_ofValue`, `unpack_pack_unpack`;
  in `IEEEFloat/Format.lean`,
  `IEEEFloat/Spec/Value.lean` and `IEEEFloat/Core/Ops.lean`), core's rounding as round to
  nearest even (`IEEEFloat/Core/Round.lean`), and `add sub mul div sqrt fma`
  against the generic operations for every policy that does not flush and
  returns a NaN for a NaN operand (`IEEEFloat/Core/Ops.lean`,
  `Core/Sqrt.lean`), on every encoding, up to NaN canonicalisation
  (`Core.canon`), with the bit-equality form for `@[csimp]`
  (`eq_of_canon_eq`, `isNaN_of_canon_eq`). Comparisons `lt le beq` (IEEE
  `compareSignalingLess`, `compareSignalingLessEqual`, `compareQuietEqual`),
  `isNaN isInf isFinite`, `ofBits`/`toBits` (`canon`; the bits of a `Float`
  are canonical), `neg` and `abs` (`Core/Compare.lean`,
  `Core/LeanFloatCompare.lean`). IEEE 754-2019 `minimum`, `maximum`,
  `minimumNumber`, `maximumNumber`, specified in
  `IEEEFloat/Spec/Generic.lean`, against core's. Integer conversions
  (`Core/ToInt.lean`, `Core/LeanFloatInt.lean`): `toUInt8`…`toUInt64` and
  `toInt8`…`toInt64` are the generic saturating conversion toward zero, and
  the truncation when in range; `UInt8.toFloat`…`Int64.toFloat` are
  `Spec.ofInt`; `USize` and `ISize` at `System.Platform.numBits`
  (`Core/LeanFloatSize.lean`); both widths. `Float.ofScientific` and
  `Float32.ofScientific` (the literals), on core's exact-power fast path and
  on its model path, are `ofDecimal` in round to nearest even, and
  `ofNat`/`ofInt` are `Spec.ofInt` (`Core/OfScientific.lean`). Instantiated for `Float` and `Float32` at x86's
  default MXCSR (`X86Float/LeanFloat.lean`) and A64's default FPCR
  (`AArch64Float/LeanFloat.lean`): A64 `fmin`/`fmax` everywhere,
  `fminnm`/`fmaxnm` without signalling NaNs, `fcvtzs`/`fcvtzu` everywhere,
  `scvtf`/`ucvtf`; x86 `minsd`/`maxsd` on numbers not both zeros,
  `cvttsd2si` in range, `cvtsi2sd`. The signed conversions of `Float` are
  not exposed by core, so they are stated for the model and
  restated in the three `…/LeanFloatSInt.lean` modules, which `import all` core's. The audit
  allows only the bridge files and the native modules to mention `Float`,
  `Float32` and their models (every declaration may use core's pure model
  types), and no other
  declaration may reach them except through a native entry point. `lake -d tests test` block
  `core-float` runs every statement on compiled code, and fault injection
  (`swap`, `ulp`, `zerosign` on the model results) checks that it can fail.
  The audit also loads the `LeanFloatSInt` modules and rejects any `@[csimp]` lemma, scoped or
  not, that would route compiled code into the bridge. Exhaustive
  tiny-format comparison of core's `UnpackedFloat` operations with the
  specification found no disagreement, and no core result disagrees with
  IEEE 754 on a non-NaN input. Not covered: the operations core
  leaves opaque, with no model (`Float.toFloat32`, `Float32.toFloat`,
  `frExp`, `scaleB`, `floor`, `ceil`, `round`, the elementary functions).

- The native path (docs/SPEC.md §22). In the default
  environment these compile to
  Lean core's `Float` and `Float32` operations (`X86Float/Native.lean`,
  `AArch64Float/Native.lean`): the binary32 and binary64
  `add sub mul div sqrt` and fused multiply-add of both architectures, the
  conversions from `UInt32`, `UInt64`, `Int32` and `Int64`, the A64
  conversions to integers (`cvtzs32` … `cvtzu64`, which saturate like core's),
  and the x86 C view's arithmetic and conversions from integers. Each
  `@[csimp]` lemma is bit equality on every input, proved from the
  bridge theorems. A NaN operand goes to the integer implementation
  before any host operation, tested in integer code
  (`IEEEFloat.Fast.nan64`). A NaN result of the arithmetic also goes to the
  integer implementation. The signed conversions use
  `import all Init.Data.SInt.Float` and `Init.Data.SInt.Float32` for their
  proofs. The integer `@[csimp]` hooks stay in
  `X86Float/Fast/Csimp.lean`, `X86Float/C/Fast.lean` and
  `AArch64Float/Fast/Csimp.lean`, so a consumer importing only those keeps the
  fast integer path. The native modules import them, so their hooks win
  under the umbrella imports.
  These stay on the integer path: the `…With` and `…Env` operations, the
  other rounding modes, binary16, bfloat16, the A64 FZ, DN and AHP
  settings, comparisons, classification, and the x86 conversions to
  integers (core saturates where x86 returns the integer indefinite
  value). The comparisons measure faster as integer code. On an AMD EPYC
  9R14, x86 `F64.lt` runs at 5.9M calls/s and core's `Float.lt` with its bit
  casts at 4.9M. `F64.isNaN` runs at 10.9M against 9.1M. The Graviton4 shows
  the same order.
  Host contract: MXCSR control bits `0x1F80` with any sticky bits, FPCR 0
  with any FPSR; host sticky flags may change.
  Throughput of binary32 (calls per second, integer code, then native).
  AMD EPYC 9R14: x86 `F32.add` 8.0M to 21.7M, `F32.div` 6.7M to 23.1M,
  `F32.fma` 5.9M to 16.8M, `F32.ofInt32` 3.7M to 33.6M. Graviton4: A64
  `F32.add` 7.1M to 23.9M, `F32.madd` 5.2M to 18.7M, `F32.cvtzu32` 1.0M to
  17.2M. binary64 operands are `IEEEFloat.F64` values whose `UInt64` field
  the native code reads directly: Graviton4 `bench 4096000 nativens` on
  negative operands gives A64 `F64.add` 3.3 ns, `F64.madd` 4.2 ns and
  `F64.cvtzu64` 1.9 ns per call, the same as on positive operands.
  Tests: `lake -d tests test` block `native` compares the public functions, the C
  view and the entry points with the integer `…With` forms, NaN payloads
  included, and requires both branches to be taken. `hwdiff --model native`
  and `seqdiff` (the unsigned conversions on their whole domain) on x86, and
  `a64hwdiff --model native` on Graviton4, found no mismatches. Fault
  variant `native` (fault lines `native`, `hw-native`, `a64hw-native`,
  `seqdiff`).
  Audit: it lists the entry points, the core operations they may call, and
  the approved native `@[csimp]` substitutions (source and target). It
  checks the compiled call graph after `@[csimp]`
  (`tests/HardwareFloatTest/NativeCheck.lean`). Any other `@[csimp]` whose replacement
  reaches a host float or an entry point, in its kernel term or its compiled
  code, is rejected. No `…With`, `…Env`, binary16 or bfloat16 function, or
  conversion to or from a half format, reaches an entry point through its
  code, its active substitution, or its body where callers expand it. Each
  entry point with a float operand branches on its NaN test before any host
  float value. Narrow-import probes check that consumers of the integer
  hooks alone run the fast implementation. Negative fixtures cover each
  check. `scoped` and `local` `@[csimp]` stay forbidden.

- Core types (docs/SPEC.md §1, §21). Formats and decoding use Lean core's
  model types. `Format.toCore` (`IEEEFloat/Format.lean`) sends a
  well-formed format to core's `Float.Model.Format` with the same width
  (`numBits_toCore`, by `rfl`). It is injective, its image is the core
  formats with at least two stored mantissa bits (`exists_toCore_iff`), and
  `Format.ofCore` inverts it there. `decode` reads a NaN from the raw bits
  (sign, quiet bit and payload), reads every other encoding of a well-formed
  format through core's `UnpackedFloat.unpack` (`Value.ofUnpacked`), and
  reads a format that is not well-formed field by field. `encode` writes
  every valid non-NaN value of a well-formed format through core's `pack`
  (`Core.packValue`) and assembles the fields otherwise (`encodeFields`), so
  a NaN keeps its payload. `decode_eq_decodeFields` and
  `encode_eq_encodeFields` prove them equal to the field reading and
  assembly, and as `@[csimp]` lemmas they make compiled code run those;
  proofs that want the fields rewrite with them. `Core.ofValue`,
  `Core.sgn`, `Core.canon` and the `pack`/`unpack` lemmas are in
  `IEEEFloat/Spec/Value.lean`, and `pack_finite_eq` in
  `IEEEFloat/Core/Round.lean`. The source scan of `scripts/audit.sh`
  strips only the approved core model names (the list of
  `isCoreModelType`: `Format`, `UnpackedFloat` and `Sign`, `pack`,
  `unpack` and their parts), so `Float.Model.UnpackedFloat.add` or
  `round` outside the bridge is still reported, also as
  `UnpackedFloat.add` under `open Float.Model`;
  `tests/audit-scan/Bad.lean` and `Good.lean` check the scan. The check
  that literal conversion is compiled through the Clinger fast path is
  `tests/HardwareFloatTest/LiteralCsimpCheck.lean`. `lake -d tests test`
  block `core-types` compares compiled `decode` with `fieldRead`, an
  independent field reading, and checks `encode` and core's
  `unpack`/`pack`: every encoding of every format with `e ≤ 4`, `p ≤ 6`
  (well-formed or not), every binary16 and bfloat16 encoding, and
  binary32/binary64 edges plus random encodings, and `encode` against
  known answers on values it assembles from their fields. Fault line
  `core-types` (`nan`, `ulp`, `zerosign`).

- **Rounding to an integral value** (docs/SPEC.md §29; branch
  `round-integral`, not merged). `IEEEFloat.Spec.roundIntegral P f rm exact`
  (IEEE 754-2019 §5.9) with its theorems and the integer kernel
  `Fast.roundIntegralN` (`roundIntegralN_eq`, every policy); x86
  `F32.roundssWith`/`F64.roundsdWith` (immediate) and
  `cvt32With`/`cvt64With` (`cvtss2si`/`cvtsd2si`), with `…Env`; x87
  `X87.Ext.frndintWith` and `frndintEnv`; A64 `frintn frinta frintp frintm
  frintz frinti frintx` at `F16`, `F32`, `F64` and `frint32z frint32x
  frint64z frint64x` at `F32`, `F64`, in the default, `…With` and `…Env`
  forms; `AArch64Float.F128.roundIntegralWith`; the C functions `rint
  nearbyint trunc floor ceil round roundeven lrint llrint` (`fWith rm`,
  `f`) at `double`, `float` and `long double` on both architectures, the
  contract `IEEEFloat.C.RoundPermitted`/`LrintPermitted` and the
  `…_permitted` theorems. Every entry point is compiled through `@[csimp]`
  hooks to the integer kernel and is listed in the audit probes.
  Tests: `lake -d tests test` blocks `roundInt`/`roundIntN` (every tiny
  format with an integral binade and every binary16 encoding, against
  `TinyOracle.roundIntegral`) and 14 bit examples; `hwdiff` on
  `roundss`/`roundsd` (every `imm[3:0]`, and `imm[7:4]` set) and
  `cvtss2si`/`cvtsd2si` in every MXCSR setting; `x87arithdiff --family
  round` and `x87execdiff` on `frndint` (three precision controls, four
  rounding controls, 156 control words); `x87obs` now checks `frndint`
  and skips nothing; `libmround` (`tests/libm`, `scripts/libm-tests.sh`)
  on the host C library, checking the C library's and this library's
  answers against the contract; `hwdiff --model api-round` on the public
  x86 wrappers; fault lines `hw-round`, `hw-api-round`, `x87arith-round`,
  `libm-round`, `libm-round-view`. The A64 harness has the 29 `FRINT*` encodings
  (`tests/hw/a64`, gated on `FEAT_FP16` and `FEAT_FRINTTS`;
  `check-encodings.sh` passes on a clang-assembled `ops.S`, 162 stubs).
  Run on AArch64 hardware at d92185e (AWS Graviton4, MIDR_EL1 0x410fd4f1,
  kernel 6.18.65, glibc 2.34, gcc 11.5.0, 2026-12-22): `a64float-hw
  --selfcheck` (85 pass); `scripts/a64-hw-tests.sh ci` (10 runs, 0
  failures); `a64hwdiff --model ref --envs all` on the 29 `FRINT*` ops,
  every FPCR setting, results and flags (371,502,592 checks, 0 failures;
  no `FEAT_FP16` or `FEAT_FRINTTS` skips, so `frint32z`/`frint64z` raise
  IXC on an inexact in-range result on hardware); `scripts/libm-tests.sh
  ci` (2,167,920 checks, 0 failures); fault injection on `a64hw-ref`,
  `a64hw-spec`, `a64hw-api`, `a64hw-env`, `a64hw-kat`, `a64-examples`,
  `libm-round`, `libm-round-view`, `littest-strtod` and `printtest-printf`
  (57 of 57 runs, every variant detected).
  Checked 2026-12-22 on AMD EPYC 9R14, on `main` 2e63c9d with the review
  fixes (`frint32z`/`frint64z` raise IXC when inexact; proved `…Env` hooks
  and default forms after the hooks for `roundss`/`roundsd`/`cvt*2si`;
  `roundeven` permits no inexact; `libmround` checks the view's answers too;
  the x86 driver gates `roundss`/`roundsd` on SSE4.1; A64 `lrintl`/`llrintl`
  convert in `rm` as one operation, `Spec.toInt` at the binary128 policy,
  and `LrintPermitted` requires no inexact out of range, with known
  answers at `2^63 - 0.5` and `-2^63 - 0.5` in every direction): `lake build` (535
  jobs) and `lake -d tests build` (1239 jobs), no warnings; `lake -d tests
  test` (53,508,767 checks, 0 failures; 57 A64 bit examples, 15 of them
  `frint*`); `scripts/audit.sh` (21,375 theorems, 1,152 `@[csimp]` lemmas,
  0 problems; its binary128 part rerun after adding the `lrintFast`
  probe); `scripts/hw-tests.sh ci`
  (912,741,760 checks, 0 failures, with the new `api-round` model:
  3,533,376); `scripts/libm-tests.sh ci` on glibc 2.34 (2,167,776 checks, 0
  failures; `floor`, `ceil`, `trunc`, `round` and `roundeven` raise no
  inexact, out-of-range `lrint`/`llrint` give `0x8000000000000000`); fault
  injection `hw-round`, `hw-api-round`, `x87arith-round`, `libm-round`,
  `libm-round-view`, `a64-examples` (32 of 32 runs detected). The x87
  driver and models are unchanged since `scripts/x87-arith-tests.sh ci`
  passed before the rebase (658,550,900 arithmetic, 875,772 library and
  11,141,832 control-word checks, 0 failures), so it was not repeated.

## Waiting on

- Review of the PLAN.md milestones 22–25 (branch `plan-libm-text`):
  rounding to an integral value, the exact C library functions, the x87
  `fscale`, `fxtract`, `fprem` and `fprem1`, and the C text conversions.
  Work on them proceeds on topic branches meanwhile.
- lean-verified-asm#150 merging (held until lean-c-frontend and
  lean-verified-c-compiler can follow); then re-pin
  `tests/consumers/pins.txt` at the merged commit.

## Notes for consumers

- **`toShortestDecimal` on infinities and NaNs** (#104): `Literal.toShortestDecimal f b` keeps its type, `String`. An infinity or a NaN now prints as `toHexString f b` does (`inf`, `-inf`, `qnan:0x…`, `snan:0x…`), where it used to print a meaningless decimal. Callers that relied on the old output for those encodings must change; the theorems about the decimal output take `b.bexp ≠ f.maxBExp`.
- **AMD APM:** every x86 rule in `docs/SPEC.md` has been checked against the APM (Vol. 1 rev. 3.25, Vol. 4 rev. 3.27, Vol. 5 rev. 3.16), which is cited beside the SDM where it agrees. One rule moved from observed to specified: `fcomi` and `fucomi` raise DE for a denormal or pseudo-denormal operand, where the SDM contradicts itself and the APM's `FCOMI`/`FUCOMI` pages and Vol. 1 §6.3.3.3 state it. Disagreements between the SDM and the APM, where the specification follows the SDM: the upper bits of an FMA3 scalar destination (the APM says cleared; the SDM keeps them, and so does the AMD EPYC 9R14, `tests/hw/observations/AuthenticAMD-0x19-0x11/fma-upper.txt`); `#IA` for `fstp m80fp` (the APM's `FST` page does not except it); and `fld m32fp`/`m64fp` of a denormal with DE unmasked, which the note on the SDM's `FLD` page says still pushes the value, as both test machines do, where the APM's Vol. 1 Table 6-22 (and the SDM's own Vol. 1 §8.5.2) say `TOP` is unchanged. Disagreements where the specification follows the hardware against the SDM, with the APM on the hardware's side: the codes of an invalid `fcomi`/`fucomi` under unmasked IE (row 6; the APM's `FCOMI` page sets them with no condition on the mask). The APM disagrees with itself on `C1` after `fcomi`/`fucomi` (row 3) and on whether the next `fldcw` delivers a pending exception (row 7: Vol. 5 says yes, Vol. 1 §6.4.9 says no; the hardware does). The APM leaves the x87 NaN tie undefined, so it stays observed (row 1).
- **Provenance:** `docs/SPEC.md`, *Sources, and what was observed*, gives the order of authority (IEEE 754-2019, the Intel SDM, read beside the AMD APM, or the Arm ARM, C11 Annex F, then observation) and lists the 25 observed rules, each with its machines and evidence, the behaviour observed but not modelled, the 8 chosen rules, and the places where the sources disagree. An observed rule is claimed for the machines named in its row. The microcode revision is recorded only in `fma-upper.txt` and the two x87 `scale.txt` reports (AMD EPYC 9R14, `0xa10115b`; Intel Xeon 8488C, `0x2b000670`), and the kernel was not recorded on the Graviton4. Rows 17 to 25 (x87 `fscale`, `fxtract`, `fprem`, `fprem1`) are observed on the AMD EPYC 9R14 and the Intel Xeon 8488C (m7i), whose reports agree line for line apart from the header and the CPU line of the differential part. The x87 NaN tie (row 1) is observed on the AMD EPYC 9R14 for every arithmetic form, and on the Intel Xeon 8488C for the cases of `tests/hw/x87/observations/GenuineIntel-0x6-0x8f-m7i/check.txt`; kernel and microcode were not captured on that run.
- **Native path:** compiled default-environment binary32 and binary64 arithmetic runs on the host FPU through Lean core's `Float` operations, behind proved `@[csimp]` lemmas, with the same result bits. It assumes the default MXCSR (control bits `0x1F80`) or FPCR 0. A program that changes those through FFI should call the `…With` or `…Env` operations, which never use the host FPU. Host sticky flags may change.
- **Decoding:** `decode` reads every non-NaN encoding of a well-formed format through Lean core's `UnpackedFloat.unpack`, and `encode` writes every valid non-NaN value through core's `pack`. Proofs that want the fields rewrite with `IEEEFloat.decode_eq_decodeFields` or `IEEEFloat.encode_eq_encodeFields` and unfold `decodeFields`/`encodeFields`.
- **C contract on signalling NaNs:** `-x`, `fabs`, `copysign` and a same-format conversion are exact for every operand, signalling NaNs included: only the sign-bit result (or the operand itself) is permitted. Other operations permit anything for a signalling operand (C11 F.2.1). The x86 `convertEval_permitted` takes `src ≠ dst`; `convertEval_permitted_self` covers a same-format `convertEval` of a non-signalling operand (`convertEval` quiets a signalling NaN, which is not permitted; the identity is, `convertPermitted_self`).
- **`CType.longDouble`:** `IEEEFloat.CType` has three constructors; `parseCFloat` and `parseSigned` return `longDouble` for an `l`/`L` suffix. The `F64`/`F32` entry points give `ParseError.wrongType` on it, and `X86Float.ofCLiteral` gives `ParseError.longDouble`.
- **Release tags:** tags are named after the toolchain of the commit they mark: `v4.37.0-rc2` at 7090c28, `v4.37.0` at 1863eea and `v4.38.0-rc1` at 030807f. Each was made after a local `lake build`, `lake test` and `scripts/audit.sh` at that commit; the exhaustive sweeps (*Sweep evidence*) are not part of the release gate.
- **A64 FPSR after a trap:** `Outcome.Permitted` allows trapped flags to remain set in FPSR (`docs/SPEC.md` §18). Don't rely on them being clear.
- The Lake package is `hardwarefloat`, at `https://github.com/kim-em/lean-hardware-float`; the libraries are `IEEEFloat`, `X86Float` and `AArch64Float`.
- The project licence is Apache-2.0, copyright Lean FRO, LLC (`NOTICE` and every file header).
- From a `module`, `decide +kernel` evaluates the API on concrete bit
  patterns. Plain `decide` and `rfl` reduce some cases (classification,
  NaN results such as `∞ − ∞`) but usually get stuck in the rational
  arithmetic of finite results, with or without the module system.
  `#guard`/`#eval` of the API in a `module` also needs `meta import X86Float`
  (the module system's rule for code run at elaboration time);
  `tests/HardwareFloatTest/ModuleUse.lean` is such a module. Ordinary
  definitions in a `module` that call the API compile to the fast
  implementation (`tests/HardwareFloatTest/ModuleRuntime.lean`, timed against
  `Ref` by `lake -d tests test`).
- A consumer with no MXCSR state uses the default-environment API
  (`F64.add` etc.). `Env`, `EnvOps` and the `…Env` forms are for consumers
  that model MXCSR.
- `Spec.fma` follows the SDM (Vol. 1 Table 14-17): FMA `0 × ∞ + qNaN`
  returns the quiet NaN `z` and raises no invalid; invalid is raised only
  for a signalling `z`. AMD Zen 4 hardware agrees.
- Ordinary-C float to integer (`toInt32?`, `toInt64?`, `toUInt32?`,
  `toUInt64?`) runs fixed-width code everywhere it is offered: the x86
  `F32`/`F64` API and C view, and the A64 C view
  (`IEEEFloat.Fast.toIntOptU`). Classification, `neg` and `abs`
  are the value types' own and run `UInt64` code on both architectures.
- The core is the `IEEEFloat` library. `import X86Float` imports the core
  modules it is built on; their names are `IEEEFloat.*`. `#print` and
  error messages show the same names.
- The x86 operations are the generic `IEEEFloat.Spec` operations at
  `x86Policy`. Proofs that want the x86 case split rewrite with
  `SSE.add_eq_cases` (etc.).
- The x86 C lemmas `convertEval_permitted`, `BinOp.permitted_iff`,
  `UnOp.permitted_iff`, `fmaPermitted_iff`, `convertPermitted_iff` and
  `ConvertPermitted.congr` take the format well-formedness as a trailing
  instance argument `[f.IsWF]` (`IEEEFloat.Format.IsWF`), found for every
  named format, so at `binary16`/`binary32`/`binary64` the lemmas apply
  directly and as `simp` rules; for a variable format with `hf : f.WF`,
  write `haveI : f.IsWF := ⟨hf⟩`. The core statements against the
  target-independent reference are `IEEEFloat.C.BinOp.permitted_iff_ref`
  and the other `…permitted_iff_ref`.
- DAZ and FTZ are in `X86Float.Env`/`EnvOps`; `x86Policy` has no
  flushing. AArch64's `FZ`, `FZ16` and `DN` are part of the policy
  `aarch64Policy env`, computed from the FPCR (`docs/SPEC.md` §16 and
  §18).

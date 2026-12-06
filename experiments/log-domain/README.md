# log-domain

A logarithmic number system: a number is zero, or a sign and the base-2 logarithm of its magnitude in fixed point. Multiplication and division become integer addition and subtraction of the logarithms and are exact; addition and subtraction need a table of Gaussian logarithms and round. The experiment defines the representation and its exceptional cases, proves the semantics of the operations over ℝ with their error bounds, compares a multiplication-heavy kernel (a product of a list) with an addition-heavy one (a sum of a list), and emits the product and the quotient as Rust and WESL. The model, the tables and the programs use Lean core and evidentc only; the statements over ℝ use mathlib.

## Design

**Representation** (`LogDomain/Defs.lean`). A value (`Val`) is `zero`, or `nz neg e`: the sign `neg` and an integer exponent `e` that denotes `±2^(e/64)`. The base is 2, and the logarithm has 6 fractional bits, 64 steps per octave. A value is valid when `|e| ≤ 32767`, so the magnitudes range over `2^(-32767/64)` to `2^(32767/64)`, just inside `2^-512` and `2^512`. Zero has no logarithm and is a separate case without a sign. There is no infinity, no NaN and no negative zero.

**Exceptional cases.** An operation returns a `Res`: a value, or one of three reports. `overflow` is an exact exponent above `32767`, `underflow` one below `-32767` (a non-zero result is never replaced by zero), and `divByZero` a division by zero, also of zero. A kernel keeps the first report it meets (`Res.bind₂`).

**Word encoding** (`LogDomain/Kernel.lean`). A result is one `u32` word: `0` for zero, `sign · 2^16 + (e + 32768)` for `±2^(e/64)` (the biased exponent, `1` to `65535`, in the low 16 bits), and `0x80000000`, `0x80000001`, `0x80000002` for the three reports. Reading the word of a valid result back returns the result (`ofWord_toWord`).

**Operations.** With `d` the difference of the two exponents and `max` the larger one:

| Operation | Model | Over ℝ, when a value is returned | Theorem |
|---|---|---|---|
| `a · b` | signs combined by exclusive or, `ea + eb` | exact | `mul_exact` |
| `a / b` | `ea - eb`; a zero divisor is reported | exact | `div_exact`, `div_divByZero_iff` |
| `-a` | the sign flipped | exact | `neg_exact` |
| `a + b`, equal signs | `max + addTable[d]` | `r · (a + b)` with `2^(-1/128) ≤ r ≤ 2^(1/128)` | `add_error` |
| `a + b`, opposite signs | zero for `d = 0`, else `max - subTable[d]`, with the sign of the larger magnitude | the same | `add_error` |
| `a - b` | `a + (-b)` | `r · (a - b)`, `r` in the same range | `sub_error` |

`2^(1/128)` is half a step of the exponent; it is below `1.0055` (`halfStep_lt`). The sum is commutative (`add_comm`) and not associative (`sum_order_controls`).

**The tables.** `addTable[d]` is an integer nearest to `64 · log2(1 + 2^(-d/64))` and `subTable[d]`, for `d ≥ 1`, one nearest to `-64 · log2(1 - 2^(-d/64))`. Both have 484 entries, end with `0`, and are read as `0` beyond their end (`table_lengths`, `table_last`); no entry of `addTable` is above `64` and none of `subTable` above `418` (`table_bounds`). They are not trusted: with `L / 2^96 ≤ 2^(1/64) ≤ (L + 1) / 2^96` (`root_enclosure`: the 64th powers enclose `2`), every entry passes two inequalities between integer powers (`addTable_ok`, `subTable_ok`, evaluated by the kernel), from which `add_cert` and `sub_cert` derive, for every `d` including those beyond the tables, with `s = 2^(1/64)` over ℝ:

- `s^(2T-1) ≤ (1 + s^(-d))^2 ≤ s^(2T+1)` for the entry `T` that the sum reads;
- `s^(-2U-1) ≤ (1 - s^(-d))^2 ≤ s^(-2U+1)` for the entry `U` that the difference reads.

The theorems state these with the negative powers multiplied out. Read in logarithms they say that the entries are nearest integers; that reading is not stated in Lean.

**The emitted programs.** `lns_mul` and `lns_div` are programs of the `u32` IR of evidentc on two words. On the words of every two valid results they return the word of the model's result (`lnsMul_spec`, `lnsDiv_spec`), and the checked lowerings carry this to the Rust and WGSL ASTs (`rust_eval`, `wgsl_eval`). The emitted WESL:

```wgsl
fn lns_mul(a: u32, b: u32) -> u32 {
    let t = (a & 65535u) + (b & 65535u);
    let s = ((a >> 16u) ^ (b >> 16u)) << 16u;
    return select(select(select(select(select(select((t + 4294934528u) + s, 2147483648u, 98303u < t), 2147483649u, t < 32769u), 0u, b == 0u), 0u, a == 0u), b, 2147483647u < b), a, 2147483647u < a);
}

fn lns_div(a: u32, b: u32) -> u32 {
    let t = ((a & 65535u) + ((b & 65535u) ^ 4294967295u)) + 65537u;
    let s = ((a >> 16u) ^ (b >> 16u)) << 16u;
    return select(select(select(select(select(select((t + 4294934528u) + s, 2147483648u, 98303u < t), 2147483649u, t < 32769u), 0u, a == 0u), 2147483650u, b == 0u), b, 2147483647u < b), a, 2147483647u < a);
}
```

`t` is the sum of the two exponent fields (for the quotient, `a - b + 65536`, written as the wrapping sum `a + ~b + 65537`), tested against the range before the bias is removed. No code is emitted for the sum: it reads a table, and the scalar IR has no constant table.

## Multiplication-heavy and addition-heavy kernels

`prod` multiplies a list from the left, starting from `1`; `sum` adds a list from the left, starting from zero.

- **A product is exact, whatever its length.** Whenever `prod` returns a value, it denotes the product of what the factors denote (`prod_exact`).
- **A sum of `n` non-negative values is within `n - 1` half steps.** Whenever `sum` returns a value `c`, `2^(-(n-1)/128) · S ≤ c ≤ 2^((n-1)/128) · S` for the exact sum `S` (`sum_error`): the bound grows by a factor `2^(1/128)` with each addition. It is not shown to be reached.
- **The error of a sum accumulates and depends on the order.** `1 + 4 + 1` is `2^(166/64)` in the model, which is not a nearest exponent of `6` (`165` is), and `1 + 1 + 4` is `2^(165/64)` (`sum_order_controls`).
- **Small terms are absorbed, and with both signs there is no relative bound.** `1 + 2^(-482/64)` is `1`, because `addTable[482] = 0`. So `1 + 2^(-8) + (-1)` is `0` in the model, where the exact sum is `2^(-8)`, and `1 + (-1) + 2^(-8)` is `2^(-8)` (`absorption_controls`). The claim `signed_sum_relative_bound` is refuted by this.
- **An intermediate report hides a later zero.** `2^(30000/64) · 2^(30000/64) · 0` reports an overflow and `2^(30000/64) · 0 · 2^(30000/64)` is `0` (`prod_controls`).

So the trade is this: a kernel of products and quotients has no rounding error at all and pays only in range; a kernel of sums pays half a step for each addition, and loses everything in a cancellation.

## Conversion and target costs

- **Product and quotient on a target.** The static count of the emitted code (`cost.json`, compared with the generator's by `check.sh`) is, for one call of `lns_mul`, 3 `u32` additions, 2 `and`, 1 `xor`, 3 shifts, 6 comparisons and 6 selects, and for `lns_div` one more addition and one more `xor`. There is no multiplication and no division. Most of the count is the handling of zero and of the three reports. It is a count of the operations written, not a measurement of time: a binary32 product is one operation in the same count, so the count shows no saving on a target that has a multiplier. What the log domain gives there is exactness, and a division that costs what a product costs.
- **Sum on a target: not assessed.** No code is emitted for it (claim `sum_target_cost`, unknown). By construction the model's sum is one comparison of the exponents, one subtraction, one table read and one addition, and the two tables have 484 entries each, of at most 7 and 9 bits (`table_bounds`).
- **Conversion in.** `encode p q` gives the value nearest in the exponent to the rational `p / q`. Every result has passed the integer test `2^(2e-1) · q^128 ≤ p^128 ≤ 2^(2e+1) · q^128` (`encode_spec`), which puts `p / q` within half a step of `2^(e/64)` over ℝ (`nearestExp_real`, `encode_error`). It works on the 128th powers of `p` and `q` as integers of any size, so it is a specification and not target code. Whether it returns a result for every `p, q > 0` is not proven (claim `encode_total`).
- **Conversion out.** `2^(e/64)` is irrational unless 64 divides `e`. No conversion to a rational, to fixed point or to binary32 is defined (claim `conversion_cost`, unknown).

## Theorems

`LogDomain/Defs.lean`, `Table.lean`, `Controls.lean` and `Kernel.lean` depend on Lean core and evidentc; `LogDomain/Proof.lean` depends on mathlib. `lake env lean Axioms.lean` lists 61 names, 58 of this package and the 3 lowering theorems of evidentc that its proofs rely on, and `check.sh` accepts the 61 reports only if none depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (so none on `Lean.ofReduceBool`).

| Theorem | Statement |
|---|---|
| `ofWord_toWord`, `toWord_injective` | reading back the word of a valid result returns it; the encoding is injective on valid results |
| `fit_ok_iff`, `fit_overflow_iff`, `fit_underflow_iff` | the range test returns the value of `e` exactly when `|e| ≤ 32767`, and reports an overflow exactly above and an underflow exactly below |
| `div_divByZero_iff` | a quotient reports a division by zero exactly when the divisor is zero |
| `mul_valid`, `div_valid`, `add_valid` | a value returned by a product or a quotient, or by a sum of valid values, is valid |
| `mul_exact`, `div_exact`, `neg_exact` | over ℝ, a returned product, quotient or negation denotes the exact one |
| `root_enclosure`, `scaled_bounds` | `L^64 ≤ 2 · (2^96)^64 ≤ (L + 1)^64`, so `L ≤ 2^(1/64) · 2^96 ≤ L + 1` over ℝ |
| `addTable_ok`, `subTable_ok`, `addOk_real`, `subOk_real` | every entry passes its integer certificate; a pair that passes satisfies the two inequalities over ℝ |
| `add_cert`, `sub_cert` | the inequalities above for the entry read at every `d` |
| `add_error`, `sub_error`, `halfStep_lt` | a returned sum or difference is `r` times the exact one with `2^(-1/128) ≤ r ≤ 2^(1/128)`; `2^(1/128) < 1.0055` |
| `add_comm`, `add_nonNeg` | the sum is commutative; a returned sum of two non-negative values is non-negative |
| `prod_exact`, `sum_error` | the two kernels, above |
| `encode_spec`, `nearestExp_real`, `encode_error` | the conversion, above |
| `programs_checked`, `lnsMul_eval`, `lnsDiv_eval`, `mulWord_spec`, `divWord_spec`, `lnsMul_spec`, `lnsDiv_spec` | the two IR programs pass the IR check, compute `mulWord` and `divWord` on every two words, and these are the words of the model's results on the words of valid results |
| `rust_eval`, `wgsl_eval`, `wgsl_noConstArith` | the Rust and WGSL ASTs of a checked program return what it returns (`Evidentc.Ir.Program.toRust?_eval`, `Evidentc.Ir.Program.toWgsl?_eval`); the WGSL AST has no arithmetic on const-expressions (`Evidentc.Ir.Program.toWgsl?_noConstArith`) |

## Negative controls

Decided by the kernel (`decide` or `decide +kernel`), each with the value it evaluates to:

- `table_controls`: the certificates accept `addTable[0] = 64` and `subTable[1] = 418`, and reject `63`, `65`, `417` and `419` in their places.
- `range_controls`: `2^(32767/64) · 2^(1/64)` overflows, `2^(-32767/64) · (-2^(-1/64))` underflows, and the products `-2^(32767/64)` and `2^(-32767/64)` at the ends of the range are returned; `2^(32767/64) / 2^(-1/64)` overflows, `2^(-32767/64) / 2^(1/64)` underflows, and `1 / (-2^(32767/64))` is `-2^(-32767/64)`.
- `zero_controls`: `1 / 0` and `0 / 0` report a division by zero; `0 / x`, `0 · x` and `0 + x` for `x = -2^(5/64)` are `0`, `0` and `x`.
- `add_controls`: `1 + 1 = 2`, `1 + (-1) = 0`, `2 + (-1) = 1`, `1 + 2 = 2^(101/64)`, `1 + (-2) = -1`, and `2^(32767/64) + 2^(32767/64)` overflows.
- `sum_order_controls`, `absorption_controls`, `prod_controls`: the values of the section on kernels.
- `encode_controls`: the test accepts the exponent `101` for `3` and rejects `100` and `102`; it accepts `-101` for `1/3`, and `0` for `1` where it rejects `1`.

`check.sh` adds controls on the tests. Six vectors with a wrong result (`1 · 1` one step off, `1 / 0` as zero, `1 + 1` one step off, the sum of `1`, `4` and `1` as `2^(165/64)`, the product of `1` and `0` as `1`, and `3` converted one step off) must each fail `check_vectors.py` with exactly one mismatch, at the added line, with the expected word. Eight mutated copies of the emitted Rust must each fail `vectors_cpu.rs` on the vectors of the changed function only: in `lns_mul` the overflow threshold, the underflow threshold, the signs combined by `or`, the bias, and the operand returned for an exceptional first operand; in `lns_div` the report of a zero divisor, the constant `65537`, and the complement of the divisor's exponent field. All eight are detected. A mutant that changes the result only on words that encode nothing would be detected by no test, because every vector is an encoding, and no theorem covers such words either. The committed cost with one count changed must fail the cost check, and the manifest with one count changed must fail the verification of the tested claims.

## Claims

`lake exe generate manifest` lists every claim with its status, evidence and scope.

| Status | Claims |
|---|---|
| proven | `word_encoding`, `exceptional_cases`, `product_quotient_exact`, `tables_nearest`, `sum_within_half_step`, `kernels_compared`, `conversion_nearest`, `kernel_ir_programs`, `lowering_exact_rust`, `lowering_exact_wesl` |
| refuted | `signed_sum_relative_bound` |
| tested | `programs_match_model` (the compiled Lean programs against the model), `reference_matches_python` (the vectors against a model on Python's `int`), `rust_output_parses`, `wesl_output_validates`, `cpu_matches_reference` (the compiled Rust against the vectors and a reference on `i64` exponents), `cpu_mutants`, `target_cost_rust`, `target_cost_wesl` |
| assumed | `representation` and `programs_by_construction` (read from the definitions, not theorems), `lean_runtime_assumed`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` |
| unknown | `sum_target_cost`, `encode_total`, `conversion_cost`, `gpu_values`, `not_covered` |

The vectors are, for `lns_mul` and `lns_div`, every pair of 18 edge results (zero, both signs of the exponents `-32767`, `-32766`, `-1`, `0`, `1`, `32766` and `32767`, and the three reports) and 4000 pseudo-random pairs of values of the whole range; for the model's sum, the same edge pairs, 1000 pairs of the whole range and 6000 pairs of non-zero values whose exponents differ by at most 600, so that the tables are read; for `prod` and `sum`, the lists of the controls and 2000 pseudo-random lists of at most 8 values; and for `encode`, 15 chosen rationals and 500 pseudo-random ones. `check_vectors.py` shares no table with Lean: it recomputes each entry from an enclosure of `2^(1/64)` with denominator `2^160`. A test over these inputs says nothing about other inputs; the theorems do.

## Assumptions on the platform

- **Lean.** The theorems are about the definitions as the Lean kernel reads them. The vectors come from the definitions compiled by Lean to native code (`lean_runtime_assumed`); `check_vectors.py` compares them with an independent computation.
- **Rust and WGSL.** That the evaluators of the Rust and WGSL ASTs agree with rustc and with the WGSL specification on the emitted subset, and that the printers print those ASTs, is assumed (`rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl`). The emitted WGSL is validated by naga and not run on a GPU.
- **Python.** `check_vectors.py` trusts Python's `int` and `fractions`.

## Not proven

- **The model is home-made.** `Val`, `Res`, `fit`, the operations, the tables and `encode` are written in this package; neither Lean core, mathlib, evidentc nor another experiment has a logarithmic number system. What constrains its formulas is proven against mathlib's `Real.rpow`: the denotation `Val.toReal`, the exactness of the product, the quotient and the negation, and the half-step bound of the sum, the difference and the conversion.
- **The parameters are fixed.** Base 2, 64 steps per octave and exponents of magnitude at most 32767. The tables and their certificates are for these; no other base, step or width is treated, and nothing is parametric.
- **The logarithmic reading of the tables.** `add_cert` and `sub_cert` are inequalities between powers. That they are equivalent to `|T - 64 · log2(1 + 2^(-d/64))| ≤ 1/2` is not stated with `Real.logb`. Whether a tie can occur (two nearest integers) is not examined; the certificates accept either.
- **Sums of both signs.** `add_error` bounds one addition. For a sum of several values of both signs no bound relative to the exact sum holds (`absorption_controls`), and no absolute bound is proven. `sum_error` is for non-negative values, and its bound is not shown to be reached or to be the least.
- **Reports near the ends of the range.** A sum is reported as an overflow or an underflow from its rounded exponent; how that differs, within half a step of the ends of the range, from the report that the exact sum would give is not characterised. A difference of nearly equal values can underflow (the exponent drops by up to 418 steps); it is reported, not replaced by zero. A kernel keeps the first report, also when the exact result of the whole kernel is in range or zero (`prod_controls`).
- **Operands are not validated.** A `Val` with an exponent outside the range can be written, and the operations do not reject it; only results are tested. The theorems over ℝ hold for such operands too, and the validity theorems assume valid operands where they need to (`add_valid`). The programs do not reject words that encode nothing (bits 17 to 30 set, a sign with a zero exponent field, or bit 31 set in a word other than the three reports, such as `0x80000003` or `0x80010000`, which the programs return unchanged as they return a report), and their results on such words are not specified.
- **Division by zero in Lean.** `div_exact` is stated only where the model returns a value, which it never does for a zero divisor (`div_divByZero_iff`), so Lean's `x / 0 = 0` over ℝ plays no part.
- **No comparison with binary32 or fixed point.** The statements are about real numbers. No binary32 or fixed-point version of the kernels is built or measured, no conversion from or to binary32 is defined, and the comparison with binary32 in this document is by counting operations only.
- **What is not emitted.** The sum and the difference, the kernels `prod` and `sum`, and `encode` are models only. For the sum, the scalar IR has no constant table, and the indexed IR reads only the array that the program also updates.
- **`encode` may fail.** It returns `none` when the exponent computed from the bit lengths fails the test. No such input is known; that there is none is not proven.
- **Time.** Nothing is measured. The cost is a static count of the emitted code.
- **Values on a GPU.** No GPU run was made.

## Searched before writing

- Lean core v4.19.0 and mathlib v4.19.0: no logarithmic number system and no Gaussian logarithm (searched for `LNS`, `logarithmic number`, `Gaussian logarithm`). mathlib's `Real.rpow` is used for what a value denotes, and its `zpow` and order lemmas for the proofs.
- The shared evidentc library: the `u32` IR, its checked lowerings and `Evidentc.Cost` are reused. It has no log-domain value and no constant table. `Evidentc.Binary32` is not used: nothing here is a binary32 value.
- The other experiments (searched for `log-domain`, `logarithmic`, `LNS`, `log2`, `rpow`, `logb`): none has a log-domain representation. `fixed-point` has formats with fractional bits, rounding modes and overflow policies for values that are added exactly and multiplied with rounding, the opposite trade; the exponent here is a plain integer with a symmetric range and reports, so its formats are not reused. `exp-f32`, `binary32-real` and `reference-realization` bound or enclose `e^x` for binary32 inputs; they have no enclosure of `2^(1/64)` and no logarithm table. `decimal` and `runtime-interval` have no logarithm. `conversions` uses `Nat.log2` for binary32 rounding only.

## Running

```
bash experiments/log-domain/check.sh
```

`check.sh` builds evident-std, evidentc and this package (with the mathlib build cache), prints the axioms, generates `out/` (Rust, WESL, vectors, manifest, cost), compares the vectors with Python, checks the emitted files with rustc and naga, runs `vectors_cpu.rs` and the mutants, and verifies the tested claims. It needs the pinned rustc (`RUSTUP_TOOLCHAIN=1.97.1`), naga-cli 30.0.2 and python3. `out/` and `.lake/` are build output and are not committed.

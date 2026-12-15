# complex-pairs

Complex numbers as pairs `(re, im)` of scalars, with the scalar semantics a parameter. The experiment asks what a structured numeric domain inherits from the scalar realization it is built on, and what it adds: the same pair operations are read in mathlib's `ℂ` over exact real scalars, get error bounds for the sum and the product over IEEE 754 binary32, and are lowered to Rust and WESL component by component.

It is one structure, written out. It is not a composite type system: the shared IR has no structured type, and none is proposed here.

## Design

A complex number is a pair `(re, im) : F × F`. Every operation takes the scalar operations as an argument, the binary32 interface `Evidentc.Binary32Ops F` of the shared library (`+`, `-`, `*`, `/`), and where needed a scalar negation and a comparison of magnitudes, which that interface does not have. For `z = (a, b)` and `w = (c, d)` (`ComplexPairs/Defs.lean`):

| Operation | Definition |
|---|---|
| `add`, `sub` | componentwise |
| `neg`, `conj` | `(−a, −b)`, `(a, −b)` |
| `normSq` | `a·a + b·b` |
| `mul` | `(a·c − b·d, a·d + b·c)`: four products, one difference, one sum, no fused multiply-add |
| `divNaive` | the textbook formula `((a·c + b·d) / (c·c + d·d), (b·c − a·d) / (c·c + d·d))` |
| `divSmith` | Smith's algorithm (R. L. Smith, Algorithm 116, Comm. ACM 5 (8), 1962): if `\|d\| ≤ \|c\|` then `r = d / c`, `t = c + d·r`, `((a + b·r) / t, (b − a·r) / t)` (`smithC`), else `r = c / d`, `t = c·r + d`, `((a·r + b) / t, (b·r − a) / t)` (`smithD`) |

Two scalar semantics are used:

- exact real numbers (`ComplexPairs.realOps`, with mathlib): nothing is rounded;
- IEEE 754 binary32 with round-to-nearest-even on bit patterns (`Evidentc.Binary32.rne`), with `Evidentc.Binary32.neg` and the comparison `ComplexPairs.absLe`.

Each component of `add`, `mul`, `divNaive`, `smithC` and `smithD` is an `f32` program of the shared IR that takes the scalar components as parameters and returns one `f32`; the checked lowerings of the shared library turn it into a Rust and a WGSL function, ten of each. Smith's division with the choice is generated too (`ComplexPairs/Select.lean`, `complex_div_smith_re` and `complex_div_smith_im`): `divSmithSel` chooses `smithD` where `|c| < |d|` and `smithC` otherwise, with the `f32` comparison and choice of the shared IR (`Evidentc.Ir.FExpr.selectLt`) and each magnitude written with them (`absSel`: `0 − x` if `x < 0`, otherwise `x`). It reads `|c| < |d|` where `divSmith32` reads `absLe d c`; the two choose differently only where `c` or `d` is a NaN, and then both branches give the pair `(NaN, NaN)` of the model. Over `Evidentc.Binary32.rne`, `divSmithSel` has the bits of `divSmith32` on every input, NaNs, infinities, both zeros and the tie `|c| = |d|` included (`divSmithSel_eq_divSmith32`, `smithProgram_eq_divSmith32`; claim `smith_select_equals_model`), and is tested on the vectors as well (`smith_select_matches_model`). Both values of a choice are evaluated, by the IR and by WGSL's `select`: where the branch not chosen divides by zero or overflows (for one, `d = 0`), WGSL's Finite Math Assumption (§ 15.7.2) lets the result be an indeterminate value, so the WGSL functions are not claimed to compute the model there. Rust's `if` evaluates only the chosen value of the last division; the declarations of both branches (`rc`, `tc`, `rd`, `td`) are computed in Rust too.

A sequence of complex numbers has two layouts, modelled on lists: interleaved, a list of pairs (`mulInterleaved`), and split, a list of real parts and a list of imaginary parts (`mulSplit`). The generated functions take scalars, so they serve either layout.

## Theorems

Over exact real scalars (`ComplexPairs/Proof/Algebra.lean`), with `toC (re, im) = re + im·i`, mathlib's `Complex.equivRealProd`:

| Theorem | Statement |
|---|---|
| `toC_bijective` | `toC : ℝ × ℝ → ℂ` is a bijection |
| `toC_add`, `toC_sub`, `toC_neg`, `toC_conj`, `toC_mul` | `toC` takes `add`, `sub`, `neg`, `conj`, `mul` of pairs to `+`, `−`, negation, conjugation and `·` of `ℂ` |
| `normSq_eq` | `normSq` of a pair is `Complex.normSq` of its image |
| `toC_divNaive`, `toC_divSmith` | for a divisor `w ≠ (0, 0)`, the textbook formula and Smith's algorithm both give `toC z / toC w` |
| `toC_smithC`, `toC_smithD` | each branch of Smith's algorithm gives `toC z / toC w` for `w ≠ (0, 0)` where its pivot (`c`, or `d`) is not zero |

Over binary32 (`ComplexPairs/Proof/Error.lean`), with `u = 2^-24`, the real value `toReal` of a bit pattern from `experiments/binary32-real`, and inputs taken as exact:

| Theorem | Hypotheses | Statement |
|---|---|---|
| `add_error` | `a`, `b`, `c`, `d` finite; `\|a + c\|` and `\|b + d\|` below `2^128 − 2^103` | both components of the sum are finite, and each is within `u·\|s\|` of its exact sum `s` |
| `add_norm_error` | as `add_error` | `‖fl(z + w) − (z + w)‖ ≤ u·‖z + w‖` in `ℂ` |
| `mul_error_underflow` | finite; `\|a·c\| + \|b·d\| ≤ 2^127` and `\|a·d\| + \|b·c\| ≤ 2^127` | both components of the product are finite; `\|re − (a·c − b·d)\| ≤ (2u + u²)·(\|a·c\| + \|b·d\|) + (2 + 2u)·2^-150`, `\|im − (a·d + b·c)\| ≤ (2u + u²)·(\|a·d\| + \|b·c\|) + (2 + 2u)·2^-150` |
| `mul_error` | also each of the four exact products zero or at least `2^-126` in magnitude | the same without the terms `(2 + 2u)·2^-150` |
| `mul_norm_error` | as `mul_error` | `‖fl(z·w) − z·w‖ ≤ √2·(2u + u²)·‖z‖·‖w‖` in `ℂ` |
| `absLe_iff`, `absLe_eq_units`, `absLe_nan` | finite operands (`absLe_eq_units`: no NaN operand); a NaN operand | `absLe x y` is `\|x\| ≤ \|y\|` of the real values (`absLe_eq_units`: `units x ≤ units y`); it is false when either operand is a NaN |

Smith's division with the choice in the IR (`ComplexPairs/Proof/Select.lean`), over `Evidentc.Binary32.rne`, on every input:

| Theorem | Statement |
|---|---|
| `divSmithSel_eq_divSmith32` | `divSmithSel rne z w = divSmith32 z w`, bit for bit |
| `smithProgram_eq_divSmith32` | the programs of `complex_div_smith_re` and `complex_div_smith_im` evaluate to the components of `divSmith32` |
| `absSel_units`, `selectLt_eq_absLe` | where `x` is not a NaN, `absSel x` is not a NaN and its signed units are the units of `x`; where neither `c` nor `d` is a NaN, the comparison of `divSmithSel` is `!absLe d c` |
| `smithC_nan`, `smithD_nan` | where `c` or `d` is a NaN, both branches are `(nan, nan)` |

The componentwise bounds of the product are relative to `|a·c| + |b·d|` and `|a·d| + |b·c|`, not to the components: `mul_re_no_relative_bound` gives operands that meet every hypothesis of `mul_error` on which the computed real part is `0` and the exact real part is `2^-24`. The constant of `mul_norm_error`, `√2·(2u + u²)`, about `2.83·u`, is what the componentwise bounds give. It is not the least: Brent, Percival and Zimmermann (*Error bounds on complex floating-point multiplication*, Math. Comp. 76, 2007) prove `√5·u`, which is not proven here.

Layout (`ComplexPairs/Defs.lean`): `mulSplit_eq`, for every scalar interface and every two lists of pairs, the split product of the components of the lists is the components of their interleaved product.

Lowering (`ComplexPairs/Defs.lean`, `ComplexPairs/Proof/Lowering.lean`):

| Theorem | Statement |
|---|---|
| `addReRust_evalF32` and the nineteen like it (`addIm`, `mulRe`, `mulIm`, `divNaiveRe`, `divNaiveIm`, `smithCRe`, `smithCIm`, `smithDRe`, `smithDIm`, each for `Rust` and `Wgsl`) | the Rust or WGSL AST of the function returns the component of the pair operation over every binary32 interface |
| `wgsl_noConstArith` | no `+`, `-`, `*` or `/` of the WGSL ASTs is a const-expression |
| `rust_exact`, `wgsl_exact` | over exact real scalars the ASTs of the sum and the product return the components of `+` and `·` of `ℂ` |
| `rust_div_exact`, `wgsl_div_exact` | over exact real scalars, for a divisor other than `(0, 0)`, the ASTs of the textbook division return the components of `/` of `ℂ`, as do those of each Smith branch where its pivot is not zero |
| `rust_add_error`, `rust_mul_error`, `wgsl_add_error`, `wgsl_mul_error` | evaluated in `Evidentc.Binary32.rne`, the ASTs of the sum and the product return finite values within the bounds of `add_error` and `mul_error`, under their hypotheses |

## What binary32 does not keep

Each theorem of `ComplexPairs/Proof/Controls.lean` is decided by the kernel on concrete bit patterns (`decide +kernel`) and pins the values of both sides.

| Theorem | Operands | Result |
|---|---|---|
| `mul_re_cancels` | `(1 + 2^-12, 1) · (1 + 2^-12, 1 + 2^-11)` | computed real part `+0`; exact real part `2^-24` |
| `add_not_assoc` | `(1, 0)`, `(2^-24, 0)`, `(2^-24, 0)` | `(1, 0)` one way, `(1 + 2^-23, 0)` the other |
| `mul_not_assoc` | `(3, 1 + 2^-23)`, `(2, 7)`, `(2, 0.1)` (`0.1` rounded to binary32) | the imaginary parts `0x4237999A` and `0x42379999` |
| `mul_not_distrib` | `(0.1, 0.1) · ((1/3, −3) + (5, 2))` (`0.1` and `1/3` rounded to binary32) | `(0x3F222223, 0x3EDDDDDF)` against `(0x3F222222, 0x3EDDDDDD)` |
| `conj_mul_zero_sign` | `conj ((1, 1) · (1, −1))` against `conj (1, 1) · conj (1, −1)` | `(2, −0)` against `(2, +0)` |

Division:

| Theorem | Operands | `divNaive` | `divSmith32` |
|---|---|---|---|
| `naive_overflows` | `(2^70, 2^70) / (2^70, 2^70)` | `(NaN, NaN)`: `c·c` is `+∞` | `(1, +0)`, the exact quotient |
| `naive_underflows` | `(2^-80, 2^-80) / (2^-80, 2^-80)` | `(NaN, NaN)`: `c·c` is `+0` | `(1, +0)`, the exact quotient |
| `smith_ratio_underflows` | `(0, 2^120) / (2^60, 2^-100)` | `(2^-100, +∞)`: `b·c` overflows | `(+0, 2^60)`: `d / c` rounds to `+0`, and the exact real part is above `2^-101` |
| `div_by_zero` | `(1, 1) / (0, 0)` | `(NaN, NaN)` | `(NaN, NaN)` |

So Smith's algorithm avoids the overflow and the underflow of `c·c + d·d`, and is still not accurate on all finite operands: neither division dominates the other on the operands of `smith_ratio_underflows`. A robust division (scaling, or the correction of Smith's algorithm for an underflowing ratio of M. Baudin and R. L. Smith, *A robust complex division in Scilab*, 2012) is not defined here.

Mutations of the model: `wrong_sign_breaks` (the product with `a·c + b·d` returns `(11, 10)` for `(1, 2) · (3, 4)`, which is `(−5, 10)`) and `inverted_breaks` (Smith's algorithm with the branch condition inverted returns `(NaN, NaN)` for `(1, 1) / (2^100, 2^-100)`, where `divSmith32` returns `(2^-100, 2^-100)`).

## Which properties survive lowering

| Property | Model | Rust output | WGSL output |
|---|---|---|---|
| The AST computes the pair operation over every scalar interface | — | proven (`rust_ast_denotes_program`) | proven (`wgsl_ast_denotes_program`) |
| Over exact scalars, the operations are those of `ℂ` | proven | proven for the ASTs (`rust_exact`, `rust_div_exact`) | proven for the ASTs (`wgsl_exact`, `wgsl_div_exact`) |
| Error bounds of `+` and `·` in binary32 | proven | proven for the ASTs evaluated in `rne`; that Rust's `f32` is that interface is assumed, and tested on the vectors | proven for the ASTs evaluated in `rne`; that WGSL's `f32` is that interface is unknown, so the bounds are not claimed |
| Associativity, distributivity, the sign of a zero under conjugation | refuted in binary32 | not expected | not expected |
| The branch of Smith's algorithm | `divSmith32`; `divSmithSel` with the IR's comparison, equal to it on every input (proven) | composed by the caller from the two branches, and generated as `complex_div_smith_re`/`_im` (both tested in `vectors_cpu.rs`) | generated as `complex_div_smith_re`/`_im`; not claimed where the branch not chosen divides by zero or overflows |
| Layout independence of the product | proven on lists (`mulSplit_eq`) | no code for either layout | no code for either layout |

## Claims

`lake exe generate manifest` lists the 26 claims with their status and evidence; `scripts/tested-claims.py` checks the tested ones against `tested-claims.txt` and the logs of `check.sh`.

| Claim | Status | Scope and evidence |
|---|---|---|
| `algebraic_interpretation` | proven | `toC_bijective`, `toC_add`, `toC_sub`, `toC_neg`, `toC_conj`, `normSq_eq`, `toC_mul`; exact scalars only |
| `division_exact_scalars` | proven | `toC_divNaive`, `toC_divSmith`; divisor other than `(0, 0)` |
| `add_error_bound` | proven | `add_error`, `add_norm_error`, with `Binary32Real.add_err` |
| `mul_error_bound` | proven | `mul_error`, `mul_error_underflow`, `mul_norm_error`, with `Binary32Real.mul_err`, `add_err`, `sub_err` |
| `mul_re_not_relative` | proven | `mul_re_no_relative_bound`, `mul_re_cancels` |
| `field_laws_fail` | proven | `add_not_assoc`, `mul_not_assoc`, `mul_not_distrib`, `conj_mul_zero_sign` |
| `division_binary32_controls` | proven | `naive_overflows`, `naive_underflows`, `smith_ratio_underflows`, `div_by_zero` |
| `abs_le_compares_magnitudes` | proven | `absLe_iff`, `absLe_eq_units`, `absLe_nan`; finite operands, or a NaN |
| `smith_select_equals_model` | proven | `divSmithSel_eq_divSmith32`, `smithProgram_eq_divSmith32`; every input, in `rne` |
| `layouts_agree` | proven | `mulSplit_eq`; lists in the model |
| `model_mutations_fail` | proven | `wrong_sign_breaks`, `inverted_breaks` |
| `rust_ast_denotes_program`, `wgsl_ast_denotes_program` | proven | the twenty `…_evalF32` theorems, `wgsl_noConstArith` |
| `lowering_keeps_exact_meaning_rust`, `lowering_keeps_exact_meaning_wesl` | proven | `rust_exact`, `wgsl_exact`, `rust_div_exact`, `wgsl_div_exact` |
| `lowering_keeps_error_bounds_rust`, `lowering_keeps_error_bounds_wesl` | proven | `rust_add_error`, `rust_mul_error`, `wgsl_add_error`, `wgsl_mul_error`; for the ASTs evaluated in `rne` |
| `operations_as_written` | assumed | by construction of the definitions, not a theorem: they are the intended formulas, except what the two claims over exact scalars prove of them |
| `rust_f32_is_ieee_binary32` | assumed | the Rust reference; no fast-math |
| `wgsl_f32_is_ieee_binary32` | unknown | the WGSL specification does not guarantee it |
| `model_matches_python` | tested | `check_vectors.py`: the vectors against binary32 on Python's fractions, and the bounds on the lines with their hypotheses |
| `python_controls` | tested | four planted lines, each rejected with exactly one mismatch at the planted line |
| `rust_output_parses`, `wesl_output_validates` | tested | rustc and naga on the emitted files |
| `smith_select_matches_model` | tested | `generate smith-sel`: `divSmithSel` over `rne` against `divSmith32` on the vector inputs |
| `cpu_matches_reference` | tested | the compiled Rust against the vectors, `complex_div_smith_re`/`_im` against `divSmith32`, and Smith's division composed from its branches, under bit equality up to NaN (`scripts/f32_results.rs`; 3232 of the 3813 NaN words of the twelve functions have other bits than the model's NaN, so plain bit equality does not hold) |
| `cpu_mutants` | tested | twelve mutated copies of the emitted Rust, one for each function |
| `not_covered` | unknown | the list under "Not proven" |
| `gpu_values` | unknown | the WGSL is validated, not run |

The counts of the tested claims (lines, mismatches, versions) are in the manifest, where `check.sh` verifies them against what it observes.

### Tests and what they do not detect

- `check_vectors.py` computes every result word again from IEEE 754 on `fractions.Fraction` and shares no code with the Lean model. Its negative controls are four lines with one wrong word each, which must give exactly one mismatch at the planted line.
- The twelve mutants of the emitted Rust change an operator or the order of the operands of a `-` or a `/`, or, for `complex_div_smith_re` and `complex_div_smith_im`, exchange the operands of the comparison or replace `|d|` by `d`, one for each function. Each must fail on the vectors of its function and of no other.
- Not detected by any test, and not run as a mutant: swapping the two operands of one `+` or one `*`. IEEE 754 addition and multiplication are commutative up to the payload of a NaN, and every NaN is compared as a NaN. This is an argument in prose; no theorem of this experiment states it.
- The inverted branch of the composition by the caller is not a mutant of the emitted code (the mutant `smith-re-branch` inverts the generated choice). It is covered by `inverted_breaks` in the model and by the control of `vectors_cpu.rs`, where the inverted composition must differ from the vectors.

## Assumptions on the platform

- Rust: `f32` `+`, `-`, `*`, `/` are IEEE 754 binary32 with round-to-nearest-even and gradual underflow, evaluated as written (assumed; tested on the vectors with the rustc and host that the manifest names).
- WGSL: nothing is assumed. WGSL lets each operation round up or down, lets subnormals be flushed to zero and allows reassociation and fusion (§ 15.7.2, § 15.7.3, § 15.7.4, § 15.7.5), so the error bounds are not claimed for the WGSL output. A fused multiply-add in `a·c − b·d` changes the result.

## Operation counts

`cost.json` (checked against the generator by `scripts/cost-check.py`) counts the operations written in each function; the Rust and the WGSL counts are equal. It is a static count, not a benchmark.

| Function | `+`/`−` | `*` | `/` |
|---|---|---|---|
| `complex_add_re`, `complex_add_im` | 1 | 0 | 0 |
| `complex_mul_re`, `complex_mul_im` | 1 | 2 | 0 |
| `complex_div_naive_re`, `complex_div_naive_im` | 2 | 4 | 1 |
| each of the four Smith branch functions | 2 | 2 | 2 |
| `complex_div_smith_re`, `complex_div_smith_im` (and 3 `f32.lt`, 3 `select` each) | 6 | 4 | 4 |

Each component is a function of its own, so a caller that needs both components of a quotient evaluates the shared subexpressions (`c·c + d·d`, or `r` and `t`) twice unless the compiler merges them. Returning both components from one function would need a structured result, which the shared IR does not have.

## Not proven

- **Division in binary32.** No error bound of `divNaive` or of Smith's algorithm. The controls show that each fails on some finite operands; no robust division is defined.
- **The divisor `(0, 0)`.** Over exact scalars the theorems exclude it. Lean's `x / 0 = 0` makes both formulas `(0, 0)` there, which is a convention of the proof assistant; in binary32 both return NaNs on the operands of `div_by_zero`, and other dividends are not examined.
- **Outside the hypotheses.** The bounds of the sum and the product say nothing when an operand is infinite or a NaN, or when the exact sums or products exceed the stated limits (overflow). The results in those cases are those of `Evidentc.Binary32.rne`, tested against Python on the vectors only.
- **Real numbers against binary32.** `algebraic_interpretation` and `division_exact_scalars` are about exact real scalars only. Of the laws of `ℂ`, four are refuted in binary32 on concrete operands; commutativity of the binary32 pair operations is neither proven nor refuted here.
- **The constants.** `2u + u²` and `√2·(2u + u²)` are not the least constants; `√5·u` of the literature is not proven.
- **The comparison `absLe`.** It is defined in this experiment, not in the shared library, and is proven to be `|x| ≤ |y|` on finite operands and false on a NaN. On infinite operands it is not proven against the real values, which an infinity does not have; `absLe_eq_units` states it as the comparison of `Evidentc.Binary32.units` on every operand that is not a NaN, infinities included. No target code for it is generated.
- **The home-made parts.** The pair operations, `realOps` and `absLe` are this experiment's definitions. What constrains them: the theorems over exact scalars for the formulas, `absLe_iff` for the comparison, and the independent Python implementation for the binary32 results on the vectors. `Evidentc.Binary32.rne` itself is the shared library's model of binary32, not proven against a reference here.
- **Other arithmetics.** Subnormals flushed to zero, other rounding modes and a fused multiply-add are not covered.
- **Layout.** `mulSplit_eq` is about lists in the model. No code for arrays in either layout is generated, and nothing is claimed about memory, alignment or vectorization.
- **GPU.** The WGSL output is validated by naga and not run.
- **Composite types.** No structured type, record or tuple is added to the shared IR, and the experiment does not say how one should be.

## Searched before writing

- mathlib v4.19.0: `Complex.equivRealProd`, `Complex.normSq`, `starRingEnd ℂ`, `Complex.div_re`, `Complex.div_im`, `Complex.sq_norm` exist and are used. It has no complex number over a scalar interface, no Smith's algorithm and no floating-point error analysis.
- `experiments/binary32-real`: the reading of bit patterns over ℝ and the error of one rounded operation (`mul_err`, `add_err`, `sub_err`, `Rounded`), which are used.
- `experiments/adaptive-predicates`: proves that a rounded sum or difference of binary32 values has no underflow error (`rel_of_grid`, `add_grid`, `sub_grid`) and bounds a difference of two products of differences for its orientation predicate (`orient_err_real`). These are in the proof modules of that experiment and are not required here; `rounded_grid`, `add_abs` and `sub_abs` state the same fact again. One copy in `experiments/binary32-real` would serve both.
- `experiments/dimensioned-quantities`: instantiates the binary32 interface with exact rationals of its own (`Dimensioned.exactOps`). The reading in mathlib's `ℂ` needs `ℝ`, so `realOps` is defined here.
- `experiments/float-float`, `experiments/two-sum`, `experiments/exact-sum`: error-free transformations, double-word sums and products and dot products of scalars. They are not used: the pair product here is the plain formula, and a compensated one is not attempted.
- `experiments/forward-dual` (archived: kamiazya/takakazu at 0c83191dcdec797eaa2bcf5238eca55232cce838, path `experiments/forward-dual`): another pair structure over the scalars (a value and a tangent), for an expression language of its own; it has no multiplication of pairs as a complex product.
- Neither the experiments nor evidentc have a complex product, a complex division, or a comparison of binary32 magnitudes. evidentc has the comparison `<` of two binary32 values and the choice on it (`Evidentc.Binary32.lt`, `Evidentc.Ir.FExpr.selectLt`), from which `divSmithSel` writes the magnitudes.

## Running

```
bash experiments/complex-pairs/check.sh
```

`check.sh` fetches the mathlib build cache, builds the definitions, the controls and the generator under a bound of 3 GiB of resident memory and the proofs under 6 GiB (`scripts/lean-mem.py`), checks the axioms, emits `out/complex_pairs.rs`, `out/complex_pairs.wesl`, `out/vectors.txt`, `out/manifest.json` and `out/cost.json`, checks them (Python, rustc, naga, the cost file), runs `vectors_cpu.rs` and the 12 mutants, and verifies the tested claims. It needs rustc 1.97.1 (`RUSTUP_TOOLCHAIN=1.97.1`; the tested claims name the version) and naga-cli 30.0.2.

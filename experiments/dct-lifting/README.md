# dct-lifting

Two representations of a short signal other than a global Fourier basis, each with a proof of reconstruction under stated conditions: the orthonormal 8-point DCT-II with its inverse, the DCT-III (the block transform of image codecs), and two integer lifting schemes, the reversible LeGall 5/3 transform (JPEG 2000 Part 1, ITU-T T.800 Annex F) and the S-transform (the reversible Haar transform). The experiment keeps four things apart: an exact mathematical inverse (the DCT over ℝ), an exact integer inverse (lifting, on unbounded integers and on 32-bit words), a rounded realization with a proven error bound (a fixed-point DCT) and a rounded realization that is only measured (the DCT in binary32). The 5/3 transform of eight samples is generated as Rust and WESL through the shared IR; the DCT is a model only.

## Design

### The DCT, exactly

`C[k][n] = a(k) · cos((2n + 1) k π / 16)` for `k, n = 0, ..., 7`, with `a(0) = 1/√8` and `a(k) = 1/2` for `k > 0`: the DCT-II with the orthonormal scaling. Its inverse is its transpose, the DCT-III with the same scaling.

The identity `C · Cᵀ = 1` needs no real number. Every entry of `4 · C` is `2 cos(j π / 16)` for an integer `j` (`4 · C[0][n] = √2 = 2 cos(4π/16)`), and with `c = 2 cos(π/16)` these numbers satisfy `t(0) = 2`, `t(1) = c`, `t(j + 2) = c · t(j + 1) - t(j)`, where `c` is a root of `t(8) = c^8 - 8c^6 + 20c^4 - 16c^2 + 2` because `2 cos(8π/16) = 0`. So the identity can be computed with polynomials of degree below 8 in which `X^8` is replaced by `8X^6 - 20X^4 + 16X^2 - 2`: eight integers with a computable sum and product (`DctLifting.Cyc`), and the Lean kernel decides it in that arithmetic (`dct_rows`, `dct_cols`: `(4C)(4C)ᵀ = 16 · 1` and `(4C)ᵀ(4C) = 16 · 1`), in Lean core, with exact integer arithmetic. `Cyc` is meant as the quotient ring `ℤ[X] / (X^8 - 8X^6 + 20X^4 - 16X^2 + 2)`, but that it is that ring is not proven, and nothing needs it.

What that computation does not say is that the elements of `Cyc` are the cosines. That step uses ℝ and mathlib (`DctLifting/Proof/Real.lean`): the evaluation `X ↦ 2 cos(π/16)` is additive and multiplicative (`eval_mul`, from `c16_root`) and sends `t(j)` to `2 cos(j π / 16)` (`eval_twPair`, from the addition formula), so `4 · C[k][n]` is the value of the element of `Cyc` (`dct_entry`) and the two identities carry over: `dct_mul_transpose`, `dct_transpose_mul`, and `Cᵀ (C x) = x` for every real vector (`dct_reconstruct`). Both parts are kept: `Cyc` keeps the 128 sums of products out of the real-number proof, and ℝ gives the statement its meaning. The generator does not import the mathlib part.

### Lifting

A lifting scheme splits a signal into its even samples `s` and its odd samples `d` and alternates two steps: predict, `d[i] ← d[i] - P(s[i], s[i+1])`, and update, `s[i] ← s[i] + U(d[i-1], d[i])`. Each step changes one list by a function of the other, so the same step with `+` and `-` exchanged undoes it, whatever `P` and `U` compute and however they round. `liftInv_liftFwd` proves this once, for every `P`, `U`, every extension of the lists beyond their ends, all lists of every length, and every type whose `+` and `-` undo each other. Reconstruction is a property of the structure, not of the filter coefficients.

The reversible 5/3 transform is the instance on integers

```
d[i] = x[2i+1] - ⌊(x[2i] + x[2i+2]) / 2⌋
s[i] = x[2i]   + ⌊(d[i-1] + d[i] + 2) / 4⌋
```

and the S-transform the instance `d = b - a`, `s = a + ⌊d / 2⌋` on pairs, where `s` is the mean `⌊(a + b) / 2⌋`.

**Boundary condition.** Beyond the ends, each list repeats its end sample (`sym`): `s[|s|] = s[|s| - 1]`, `d[-1] = d[0]`, `d[|d|] = d[|d| - 1]`. On the interleaved signal of `N ≥ 2` samples this is the whole-sample symmetric extension `x[-j] = x[j]`, `x[N-1+j] = x[N-1-j]`, proven for both bands with `r` the reflection of an index into `0, ..., N-1` (`reflect`):

```
d[i] = h(2i+1),  h(m) = x[m] - ⌊(x[m-1] + x[r(m+1)]) / 2⌋        (analysis53_high_eq)
s[i] = x[2i] + ⌊(h(r(2i-1)) + h(r(2i+1)) + 2) / 4⌋                (analysis53_low)
```

A single sample has no neighbour to reflect, and these formulas do not describe it: there the transform is the identity, `analysis53 [a] = ([a], [])` (`analysis53_single`); it comes about because the update step reads the default `0` of the empty list `d`. The empty signal gives two empty bands (`analysis53_nil`). The S-transform reads no neighbour and has no boundary condition.

**Coefficient condition.** On unbounded integers there is none: `synthesis53 (analysis53 x) = x` for every integer signal of every length. On 32-bit words there are two statements, and they have different conditions:

- reconstruction holds for all words, whether or not an operation wraps (`winv53_wfwd53`), because a lifting step is undone in the ring of words;
- the words hold the integer coefficients when no operation overflows, which is proven for samples of magnitude at most `2^29 - 1` (`wfwd53_ofInt`; the coefficients then have magnitude at most `2^30 - 2`). At magnitude `2^29` the sum of the update step wraps (`overflow_at_2_pow_29`).

### Orthogonal, biorthogonal

Without the rounding of `P` and `U` a lifting transform is linear, and `DctLifting/Filters.lean` computes its matrices for eight samples exactly, with integers. The 5/3 analysis rows are the filters `(-1, 2, 6, 2, -1)/8` and `(-1, 2, -1)/2`, the synthesis filters `(1, 2, 1)/2` and `(-1, -2, 6, -2, -1)/8`; `S · A = 1` (`lin53_biorthogonal`), but the analysis rows are not orthogonal to each other and `S ≠ Aᵀ` (`lin53_not_orthogonal`): the transform is biorthogonal. The rows of the S-transform are orthogonal to each other with squared norms `1/2` and `2` (`haar_rows_orthogonal`, `haar_row_norms`): an orthogonal basis that is not orthonormal, since the orthonormal Haar transform needs the factor `√2`. Only the orthonormal DCT preserves the sum of squares. This is why, in the measurements below, the error after dropping coefficients is the norm of what was dropped for the DCT and not for the two lifting transforms.

### Rounded realizations of the DCT

**Fixed point, proven.** `Q` is the integer matrix nearest to `2^13 · C` (`qTable`). The transform `y[k] = round(Σ Q[k][n] x[n] / 2^13)` and its inverse `z[n] = round(Σ Q[k][n] y[k] / 2^13)`, with round-to-nearest-even (`FixedPoint.divRound` of `experiments/fixed-point`), are not reversible, and `fixed_roundtrip` proves `|z[n] - x[n]| ≤ 1` for all eight integer samples of magnitude at most `511`. With `r` and `r'` the two rounding errors,

```
2^26 · (z - x) = (QᵀQ - 2^26 · 1) x - Qᵀ r - 2^13 r'
```

and the three terms are at most `17168 · 511`, `21641 · 2^12` and `2^25`, whose sum is below `2 · 2^26`. The bound is attained (`fixed_not_exact`). The proof uses only the integers of `Q`: that they are close to `2^13 · C` is checked in floating point and not proven, and the distance of `y` from the real coefficients `C x` is not bounded.

**Binary32, measured.** No error bound is proven for the DCT in binary32. The exact statement over ℝ does not carry over by itself; the round trip is measured below.

### The kernel

The 5/3 transform of eight samples is two programs of the shared IR over eight `u32` words, the two's complement bits of `i32` samples, `lift53_fwd` and `lift53_inv`. The IR has a wrapping `-` but no arithmetic shift. `a - b` is written `a + ~b + 1` (`wsub`, equal to the wrapping difference by `wsub_eq`), the form that the word-level lemmas are about, and the floor of `t / 2^k` as `((t + 2^31) >> k) + 2^32 - 2^(31-k)` (`wAsr1_toInt`, `wAsr2_toInt`). The first lines of the emitted Rust:

```rust
pub fn lift53_fwd(x0: u32, x1: u32, x2: u32, x3: u32, x4: u32, x5: u32, x6: u32, x7: u32) -> [u32; 8] {
    let d0 = x1.wrapping_add((x0.wrapping_add(x2).wrapping_add(2147483648u32) >> 1u32).wrapping_add(3221225472u32) ^ 4294967295u32).wrapping_add(1u32);
```

`fwdProgram_eval` and `invProgram_eval` prove that the programs compute the transform on words; the lowering theorems of evidentc carry reconstruction and the no-overflow statement to the Rust and WGSL ASTs (`rust_inv_fwd`, `wgsl_inv_fwd`, `fwdProgram_int`). Signals of other lengths are covered by the model and by a hand-written loop in `vectors_cpu.rs`, not by generated code.

## Theorems

`lake env lean Axioms.lean` prints only `propext`, `Classical.choice` and `Quot.sound` for the 72 listed names. Concrete statements are decided by `decide +kernel`; nothing uses `native_decide`.

| Theorem | Statement |
|---|---|
| `liftInv_liftFwd`, `liftFwd_liftInv` | a predict step and an update step are undone exactly, for every `P`, `U`, extension, type with inverse `+` and `-`, and all lists |
| `synthesis53_analysis53`, `inv53_fwd53`, `fwd53_inv53` | the reversible 5/3 transform reconstructs every integer signal of every length, and is a bijection on pairs of lists |
| `clamp_even`, `clamp_odd`, `analysis53_high`, `analysis53_high_eq`, `analysis53_low` | for `N ≥ 2` samples, repeating the end samples of `s` and `d` is the whole-sample symmetric extension of `x`: both bands as formulas in `x` at reflected indices |
| `analysis53_single`, `analysis53_nil` | one sample is returned unchanged (the update step reads the default `0` of the empty high band); the empty signal gives empty bands |
| `invS_fwdS`, `sTransform_mean` | the S-transform reconstructs; its low-pass coefficient is `⌊(a + b) / 2⌋` |
| `winv53_wfwd53`, `inv_fwd_words` | reconstruction on 32-bit words, for all words; the IR programs invert each other on every eight words |
| `wfwd53_ofInt`, `wfwd53_toInt`, `fwd53_bound`, `fwdProgram_int` | for samples of magnitude at most `2^29 - 1` no operation overflows, and the words are the integer coefficients |
| `rust_eval`, `rust_inv_fwd`, `wgsl_eval`, `wgsl_inv_fwd`, `wgsl_noConstArith` | the Rust and WGSL ASTs return what the programs return |
| `dct_rows`, `dct_cols` | `(4C)(4C)ᵀ = 16 · 1` and `(4C)ᵀ(4C) = 16 · 1` in the arithmetic of `Cyc` |
| `dct_mul_transpose`, `dct_transpose_mul`, `dct_reconstruct` | over ℝ: `C · Cᵀ = 1`, `Cᵀ · C = 1`, `Cᵀ (C x) = x` |
| `dct_entry`, `eval_mul`, `eval_twPair`, `c16_root`, `scale_zero` | `4 · C[k][n]` is the value of the element of `Cyc` at `X = 2 cos(π/16)`; `√2 / 4 = 1/√8` |
| `dct_mirror` | `C[k][7-n] = (-1)^k · C[k][n]` |
| `fixed_roundtrip`, `fixed_not_exact` | the fixed-point DCT round trip is within `1` for `\|x[n]\| ≤ 511`, and not exact |
| `lin53_analysis`, `lin53_synthesis`, `lin53_biorthogonal`, `lin53_not_orthogonal` | the 5/3 filters; `S · A = 1`; not orthogonal |
| `haar_analysis`, `haar_rows_orthogonal`, `haar_row_norms` | the S-transform has orthogonal rows of unequal norms |

## Negative controls

Decided by the kernel on concrete inputs (`DctLifting/Controls.lean`, `DctLifting/Dct.lean`):

- **Wrong normalization.** Without the factor `1/√2` of its first row, the DCT-II has a first row of squared norm `2` (`unscaled_row0`), and on the constant vector `(1, ..., 1)` its transpose returns `(2, ..., 2)` (`unscaled_not_inverse`).
- **Mismatched rounding in the inverse.** For `x = (3, 1, 4, 1, 5, 9, 2, 6)`, an inverse whose update rounds toward zero returns `(2, 0, 3, 1, 5, 9, 2, 6)` (`mismatched_rounding_trunc`); one without the offset `+ 2` returns `(3, 2, 5, 2, 6, 10, 3, 7)` (`mismatched_rounding_offset`).
- **Wrong boundary extension in the inverse.** With zeros beyond the ends it returns `(2, 1, 4, 1, 5, 9, 2, 5)`, wrong at both ends and only there (`wrong_boundary_zero`); on a ramp of twelve samples only the last sample is wrong (`wrong_boundary_ramp`); with the periodic extension `(1, 0, 4, 1, 5, 9, 2, 5)` (`wrong_boundary_periodic`). The same extension in both directions reconstructs, whatever it is (`zero_extension_consistent`): the symmetric extension is the stated condition, not the only one under which lifting inverts.
- **Overflow.** For `(-2^29, 2^29, -2^29, 2^29)` the low-pass coefficients are `(0, 0)` and the words hold `(-2^30, -2^30)` (`overflow_at_2_pow_29`).
- **Emitted code.** Eight mutated copies of the emitted Rust each fail the vectors, and the WESL text with the offset `+ 2` of the update step changed to `+ 1` fails the reading by `wesl_eval.py` (`check.sh`).

## Claims

`lake exe generate manifest` prints the claims with their evidence; `tested-claims.txt` binds each tested claim to what `check.sh` observed.

| Claim | Status |
|---|---|
| `lifting_reconstruction`, `legall53_reconstruction`, `symmetric_extension`, `s_transform_reconstruction` | proven |
| `word_reconstruction`, `word_no_overflow` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact` | proven |
| `dct_orthonormal_exact`, `dct_orthonormal_real`, `dct_mirror_symmetry` | proven |
| `fixed_dct_roundtrip` | proven |
| `orthogonal_vs_biorthogonal`, `negative_controls` | proven |
| `signed_bits_assumed_rust`, `signed_bits_assumed_wesl`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `rust_output_parses`, `wesl_output_validates`, `wesl_text_matches_vectors`, `q_table_nearest`, `cpu_matches_vectors`, `cpu_mutants` | tested |
| `roundtrip_measured`, `sparsification_measured`, `dct_op_counts` | tested (measured) |
| `binary32_dct_error_bound`, `fixed_dct_accuracy`, `cpu_gpu_agreement`, `not_covered` | unknown |

## Measurements

Measured by `vectors_cpu.rs` (rustc 1.97.1, x86_64 Linux), not proven. `check.sh` fails unless this section quotes the lines that the program prints.

The measurements run hand-written binary64 code, not the model. The program ties its tables to the model before it measures, and fails otherwise: one level of its lifting steps on the eight unit vectors must give the matrices `lin53_analysis` and `haar_analysis` exactly, and its DCT matrix, scaled by `2^13` and rounded, must be `qTable` (192 entries). This compares the linear maps on eight samples; that the binary64 DCT matrix is `C` beyond that rounding, and the code for the smaller levels, the inverses and the selection of coefficients, are not compared with anything.

**Round trips**, on pseudo-random blocks of eight integer samples:

```
roundtrip: 1048576 blocks in [-511, 511]
roundtrip lifting: 0 blocks not reconstructed exactly
roundtrip fixed-point DCT: largest error 1, 622289 blocks not reconstructed exactly
roundtrip binary32 DCT: largest error 1.831e-4, 1048012 blocks not reconstructed exactly
```

The lifting kernel reconstructs every block, as proven. The fixed-point DCT changes a sample in more than half of the blocks, never by more than the proven `1`. The binary32 DCT is close and almost never exact.

**Sparsification.** Keep the `k` coefficients of largest magnitude (`k` = 1, 2, 4), set the others to zero, invert; the numbers are the root mean square errors over the eight samples, in binary64, for the orthonormal DCT-II (`dct`), three levels of the 5/3 lifting without rounding (`legall53`) and three levels of the S-transform without rounding (`haar`), each in its own scaling. The signals are `ramp` (0, 16, ..., 112), `step` (four 0, four 100), `parabola` (0, 48, 80, 96, 96, 80, 48, 0), `impulse` (100 at the fourth sample), `alternating` (±50) and `irregular` (3, -41, 27, 58, -9, -62, 14, 35).

```
sparse ramp: dct 36.661 3.986 0.287, legall53 45.143 16.774 0.000, haar 58.788 17.889 8.000
sparse step: dct 50.000 21.150 9.012, legall53 40.611 30.541 5.048, haar 50.000 0.000 0.000
sparse parabola: dct 36.661 8.392 0.000, legall53 55.999 54.503 11.963, haar 62.992 58.788 13.266
sparse impulse: dct 30.812 26.128 17.617, legall53 16.536 17.382 4.261, haar 25.000 17.678 0.000
sparse alternating: dct 21.150 13.936 0.000, legall53 42.848 34.799 0.000, haar 43.301 35.355 0.000
sparse irregular: dct 27.843 20.058 4.712, legall53 27.592 21.941 11.271, haar 30.304 21.641 13.107
```

No transform is sparser on every signal: the DCT has the smallest error on the parabola and on the alternating signal, Haar on the step from two coefficients on, the two wavelets on the impulse; on the ramp the DCT is ahead with one and two coefficients, and with four the 5/3 transform, whose high-pass filter is zero on a linear signal away from the ends. For the two lifting transforms, keeping more coefficients by magnitude can increase the error (`impulse`, `legall53`, from one to two coefficients), which cannot happen for an orthonormal transform. Six signals of eight samples are a scoped workload, not a ranking.

**Operation counts** of the 8-point DCT-II in binary64, as a matrix product and by the even/odd split (the sums and differences of mirrored samples, then two 4 × 4 products, which `dct_mirror` justifies):

```
ops direct: 64 multiplications and 56 additions per block; even/odd split: 32 multiplications and 32 additions per block; largest difference 4.547e-13
```

Counts of the operations of that code, not run time. `cost.json` holds the static cost of the emitted lifting functions (40 `u32` additions, 8 shifts and 4 xor per call, no multiplication).

## Not proven

- An error bound for the DCT in binary32, for the round trip or for the forward transform (`binary32_dct_error_bound`): measured only.
- The distance of the fixed-point coefficients from the real DCT coefficients, and that `Q` is the nearest integer matrix to `2^13 · C` (`fixed_dct_accuracy`): the round-trip bound does not need either.
- The even/odd split of the DCT as a theorem about the transform, and any further factorization (Loeffler-style, 11 multiplications and 29 additions in the literature): the split is measured against the direct product.
- A comparison with a DCT computed through an FFT, and any run time.
- Generated code for the DCT, for signals of other lengths than eight samples, for several levels and for two dimensions; the irreversible 9/7 transform; DCT sizes other than 8 and types other than II and III.
- That the 5/3 formulas of the model are those of ITU-T T.800 Annex F: checked by reading the standard only. No test vector of the standard and no independent implementation was compared.
- That `Cyc` is the quotient ring `ℤ[X] / (X^8 - 8X^6 + 20X^4 - 16X^2 + 2)`: the proofs use its sum and product as defined, and the evaluation to ℝ.
- Values computed on a GPU: the WESL module validates and its AST is proven to compute the IR program, and no GPU run was made (`cpu_gpu_agreement`).
- That rustc and WGSL implementations agree with the AST semantics, and that the printers print the ASTs (the assumed claims). `wesl_eval.py` reads the emitted WESL text with its own small evaluator and reproduces the vectors (`wesl_text_matches_vectors`); that is a test of the printed text on those vectors, not a proof about the printer, and not a WGSL implementation.

## Reuse

Searched before defining: Lean core (v4.19.0) and mathlib (v4.19.0) for a discrete cosine transform, a wavelet or lifting transform and the Haar transform, and found none; mathlib's `Polynomial.Chebyshev` has the recurrence that `tw` writes out on eight coefficients for the kernel. From this repository: `FixedPoint.divRound`, `divRound_err`, `dotInt` and `toInt_ofInt_32` (`experiments/fixed-point`) are used as they are; the shift written with a bias follows the arithmetic shift of `experiments/fixed-point` (`asrWord`), in a form with one read of its operand; `experiments/overflow-policy` (policies of the 32-bit sum), `experiments/conversions` and `experiments/binary32-real` were read and not needed, since the kernel is wrapping by design and nothing is proven about binary32 here.

## Running

```
bash experiments/dct-lifting/check.sh
```

needs `lake` (elan), `python3`, `rustc` (1.97.1 for the tested claims, `RUSTUP_TOOLCHAIN=1.97.1`) and `naga` (naga-cli 30.0.2), and network access for `lake exe cache get` on the first run. `lake exe generate (rust | wesl | vectors | manifest | cost | check SPEC)` prints the outputs; nothing generated is committed except `cost.json`.

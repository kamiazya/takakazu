# radix2-fft

A radix-2 fast transform over the residues modulo `m`, proven equal to the direct transform of
`experiments/ntt-convolution` for every length `2^s`, so that the direct transform, the inverse
and the convolution through them can be replaced by the fast one with the theorems carried
over. Also: the conventions of the inverse and of the correlation, the boundary between cyclic
and linear convolution (cropping, and that the padding condition cannot be weakened), the number
of butterflies, an iterative network with the bit-reversal permutation (tested, not proven), and
an 8-point program of the evidentc IR modulo `65521`, proven to return the words of the direct
transform and emitted as Rust and WESL.

The question, the hypotheses and the stopping rule were fixed before any code in
[PREREGISTRATION.md](PREREGISTRATION.md); the deviations are listed below.

Everything computed is an integer: no floating point occurs. A complex FFT in floating point and
its rounding error are not done here (claim `finite_precision_not_done`).

## Design

**What is reused.** The direct transform `ntt`, its inverse `intt`, the cyclic and linear
convolutions `cconv` and `lconv`, the admissible parameters `Admissible`, the sums `sum` and
their lemmas are those of `experiments/ntt-convolution` (namespace `NttConvolution`), required
by a Lake path dependency; nothing of them is redefined. The word operations of the program are
those of `experiments/modular-arithmetic` (`mulSmallE`, `addE`, `subE`), reached through
ntt-convolution. No mathlib: ntt-convolution does not use it, and its sums are what the proofs
need. `Evidentc/` is not changed.

**Why a new experiment and not new modules of ntt-convolution.** The repository already has
experiments that require another experiment by path (ntt-convolution requires
modular-arithmetic). The closure rules of the placement policy apply to the shared cores and
`shared-math`, not to `model-kernel`, the destination of both. Extending ntt-convolution would
change its manifest, its axiom count and its generated files, which this work does not need.

**Definitions** (home-made, see "Searched before writing"):

| Definition | Meaning |
|---|---|
| `fft m w s x k` | the radix-2 decimation-in-time recursion of length `2^s`: the transforms `E`, `O` of the even and odd terms with the root `w^2 % m`, then `(E k + w^k O k) % m` for `k < 2^(s-1)` and `(E k' + (m - w^k' O k')) % m` for `k = 2^(s-1) + k'` |
| `HalfTurn m s w`, `Turns m s w` | `w^(2^s) % m = m - 1`; the condition of `fft` of length `2^s` (none for `s = 0`) |
| `ifft m s winv ninv X k` | `ninv * fft m winv s X k % m` |
| `ccorr n a b k` | the cyclic correlation `Σ_i a i * b ((i + k) mod n)`, as a double sum with an indicator |
| `butterflies s` | `0` for `s = 0`, `2 * butterflies (s - 1) + 2^(s-1)` otherwise |
| `fftIter m w s xs` | the iterative network: bit-reversed input order, then `s` stages of in-place butterflies; `fftIterNoBitrev` without the permutation |
| `fftProg m w` (`fft8`) | the IR program of length 8, generated from the recursion of `fft`: 12 products `mulSmallE` by the constants `w^k % m`, 12 `addE` and 12 `subE` |

**Conventions.** The forward transform has no factor; the inverse has the factor `ninv = 1/n`
and the inverse root `winv = w^(n-1)`, the residue analogue of the conjugate root, as
`NttConvolution.intt`. The transform of the correlation is the transform of `a` with `winv`
times the transform of `b` with `w`: for real sequences in the complex case this is
`conj(A) · B`, with `a` the conjugated sequence.

## Theorems

In `Radix2Fft/`. `lake env lean Axioms.lean` lists 61 names: 46 of this package, and 9 of
`NttConvolution`, 3 of `ModularArithmetic` and 3 of `Evidentc` that the proofs or the claims
rely on. Each depends on axioms among `propext`, `Classical.choice` and `Quot.sound` only, which
check.sh checks (`scripts/check-axioms.py`).

| Theorem | Statement |
|---|---|
| `ntt_two_mul` | for every `m, h, w, x, k`: `ntt m (2h) w x k = (ntt m h (w^2 % m) (evens x) k + w^k % m * ntt m h (w^2 % m) (odds x) k % m) % m` |
| `fft_eq_ntt` | `0 < m`, `Turns m s w`, `k < 2^s`: `fft m w s x k = ntt m (2^s) w x k` |
| `halfTurn_of_admissible`, `turns_inv_of_admissible` (and `turns_of_admissible`, `halfTurn_inv_of_admissible`) | `1 < m`, `Admissible m (2^s) w ninv`: `Turns m s w`; with `winv % m = w^(2^s - 1) % m`, `Turns m s winv` |
| `ifft_fft` | `1 < m`, admissible, `winv = w^(n-1)`, `k < 2^s`: `ifft m s winv ninv (fft m w s x) k = x k % m` |
| `fftConv_cconv`, `fftConv_exact` | the same hypotheses: the inverse fast transform of the pointwise product of the fast transforms is `cconv (2^s) a b k % m`; and `cconv (2^s) a b k` when `a ≤ A`, `b ≤ B` and `2^s * (A * B) < m` |
| `ntt_ccorr` | `w^n % m = 1`, `0 < n`, `winv % m = w^(n-1) % m`: `ntt m n w (ccorr n a b) k = ntt m n winv a k * ntt m n w b k % m` |
| `fft_ccorr`, `fftCorr_ccorr` | the same for `fft`, and the inverse fast transform of that product is `ccorr (2^s) a b k % m` |
| `lconv_crop` | `a` zero from `la`, `b` from `lb`, `la + lb - 1 ≤ k`: `lconv n a b k = 0` |
| `lconv_lt_cconv_of_short`, `cconv_ne_lconv_of_short` | `a` zero from `la`, `b` from `lb`, `a (la-1) ≠ 0`, `b (lb-1) ≠ 0`, `la, lb ≤ n`, `n + 1 < la + lb`: `lconv n a b k < cconv n a b k` at `k = la + lb - 2 - n` |
| `two_mul_butterflies`, `butterflies_lt` | `2 * butterflies s = s * 2^s`; `butterflies s < 2^s * 2^s` |
| `fftW_toNat`, `fftProg_eval` | `fft8` returns the words of `fftW m w 3`, the recursion on words, on every eight words; on words below `0 < m ≤ 2^16`, `fftW` computes `fft` |
| `fftProg_ntt`, `fftProg_eq_fwdProg` | `1 < m ≤ 2^16`, `HalfTurn m 2 w`, eight words below `m`: `fft8` returns the words of `ntt m 8 w`, the same as `ntt8` of ntt-convolution |
| `kernel?_eq_some_iff`, `instance_accepts`, `kernel_instance`, `programs_checked` | `kernel?` returns `fft8` exactly for `1 < m ≤ 2^16` with `w^4 = m - 1`; the instance `65521`, `7669` is accepted; the emitted program is checked |
| `fft8_rust_ntt`, `fft8_wgsl_ntt` | the Rust and the WGSL AST of the emitted `fft8` return the words of `ntt 65521 8 7669` on eight words below `65521` (from `NttConvolution.rust_eval`, `wgsl_eval`) |

The sufficiency of padding (`la + lb ≤ n + 1` makes the cyclic convolution linear) is
`NttConvolution.cconv_eq_lconv_of_padded`, reused.

**What the lowering covers.** Every operation of `fft8` is covered by a theorem on residues of
`experiments/modular-arithmetic`: the product `mulSmallW_toNat` (two numbers below `2^16`, no
`u32` wrap, for `m ≤ 2^16`), `addW_toNat` and `subW_toNat` (for `m < 2^32`). Nothing about the
modular multiplication is assumed; the `assumed` claims are the usual ones on the semantics of
Rust and WGSL and on the printers.

## Negative controls

Decided by the kernel (`Radix2Fft.Controls`, `decide +kernel`), on `δ₁ = (0, 1, 0, …, 0)`:

| Condition dropped | What happens |
|---|---|
| the half turn: `w = 41224`, `41224^8 = 1` but `41224^4 = 1 ≠ 65520` | `fft` returns `(1, 41224, 65520, 24297, 65520, 24297, 1, 41224)`, the direct transform is `(1, 41224, 65520, 24297, 1, 41224, 65520, 24297)`; `kernel?` returns nothing (`wrong_twiddle`) |
| the convention of the root | `fft` with `57490 = 7669^7` returns the transform with `7669` at `-k` (`swapped_root`) |
| the bit-reversal permutation | `fftIter` returns the transform; `fftIterNoBitrev` returns `(1, 65520, 1, 65520, …)` (`missing_bitrev`) |
| enough padding | five ones and three zeros in both, through `fft` and `ifft` of length 8: `(2, 2, 3, 4, 5, 4, 3, 2)`, linear `(1, 2, 3, 4, 5, 4, 3, 2)` (`padding_short_fft`) |
| `m ≤ 2^16` for `fft8` | `372528824` turns half modulo `998244353`, and `kernel?` returns nothing (`rejected_large_modulus`) |

Counted on the vectors by the oracle (claim `control_counts`), which recomputes the two
transform controls itself (a plain recursive radix-2 transform; the butterfly network without
the bit-reversal permutation, checked against the direct transform with the permutation) and
fails unless each control line equals its recomputation: with `41224`, 38 of the 41
length-8 inputs differ from the direct transform; without bit reversal, 348 of 443 inputs of the
lengths 4 to 64 differ; with insufficient padding, 280 of 280 short pairs differ from the linear
convolution, as `lconv_lt_cconv_of_short` predicts.

check.sh adds three mutants of the emitted Rust, each detected by the vectors: a twiddle
constant changed, the sum and the difference of one butterfly swapped, and two inputs swapped as
with a wrong bit-reversal order. The oracle is checked by two copies of the vectors with one
result changed, each reported on exactly its line.

## Vectors and oracle

`lake exe generate vectors` prints 2885 lines and fails unless every value equals the model:
for the moduli `65521` (lengths 2 to 16, root `11938` of order 16, `11938^2 = 7669`), `17`
(lengths 2 to 16, root `3`) and `998244353` (lengths 2 to 64, root `3^((p-1)/64)`), with the
parameters checked by `Admissible` before use: 530 transforms (`fft` must equal `ntt` and
`fftIter`), 530 inverses, 280 convolutions of residues, 280 padded pairs, 280 short pairs, 280
correlations, 221 values of the program `fft8`, and the 484 control lines. `check_vectors.py`
recomputes every result with Python integers (`pow`, plain double loops), checks the parameters
of each line itself (for the padded and short pairs, also the bound `max(a) * max(b) * n < m`),
and counts the controls.

## Cost

Counted, not timed. The recursion has `(n/2) log2 n` butterflies (`two_mul_butterflies`), each
with one twiddle product, against `n^2` products of the direct transform. On the emitted code
(`cost.json`, `Evidentc.Cost`), `fft8` has 12 `u32` products and 12 `%`, against 64 products and
72 `%` of `ntt8` in ntt-convolution. But its sums and differences modulo `m` are the branch-free
`addE` and `subE` of modular-arithmetic, so `fft8` has 108 additions, 60 xors, 24 comparisons and
24 selects: 240 operations in all, against 192 for `ntt8`. At the length 8 and with these
operations, the fast program does fewer products and more operations in total. No timing was
made (`speed_unmeasured`).

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the
tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `fast_transform_exact`, `admissible_roots_turn_half`, `inverse_exact`, `convolution_through_fft`, `correlation_theorem` | proven |
| `padding_crop_and_necessity`, `butterfly_count`, `kernel_exact`, `negative_controls` | proven |
| `rust_lowering_exact`, `wgsl_lowering_exact` | proven |
| `definitions_home_made`, `rust_semantics_faithful`, `wgsl_semantics_faithful`, `printers_faithful_rust`, `printers_faithful_wesl` | assumed |
| `iterative_network_tested`, `rust_output_parses`, `wesl_output_validates`, `oracle_matches_vectors`, `control_counts`, `cpu_matches_vectors`, `cpu_mutants` | tested (check.sh) |
| `iterative_network_unproven`, `finite_precision_not_done`, `speed_unmeasured`, `gpu_values_unknown`, `not_covered` | unknown |

## Not proven

- The iterative network with the bit-reversal permutation for every input (tested only).
- A complex floating-point FFT, its rounding error, and its comparison with a direct
  floating-point DFT.
- Generated code other than the forward transform of length 8: no inverse, convolution or
  correlation program, no other length, no modulus above `2^16`.
- Radices other than 2, lengths that are not powers of two, the decimation-in-frequency form,
  the negacyclic convolution, signed sequences (the necessity of padding is for natural numbers,
  where nothing cancels).
- That the definitions are the Cooley-Tukey transform and the correlation of the literature,
  against an existing formal definition (`definitions_home_made`).
- Any speed, and any GPU run of the emitted WGSL.
- The assumptions on rustc, WGSL and the printers. No cryptographic property.

## Stopping rule

Lines counted with `wc -l` on whole modules (comments, docstrings, definitions and blank lines
included, so an upper bound on the proofs). The proofs of H1 to H7 (`Radix2Fft/Fft.lean`,
`Correlation.lean`, `Padding.lean` and `Cost.lean`) take 564 lines, against the 700 expected and
the stop at 1400 of the pre-registration. The proof of `fft8` (H8, `Radix2Fft/Kernel.lean`)
takes 213 lines, against its budget of 400. Not counted: `Controls.lean` (75 lines, the
negative controls), `Iter.lean` (47 lines, the iterative network, not proven) and `Main.lean`
(the generator). Every Lean process of check.sh runs under a bound of 3 GiB of resident memory
(`scripts/lean-mem.py`).

## Deviations from the pre-registration

- The correlation vectors are random pairs of residues only; the pre-registration listed padded
  and short pairs for the correlations too. The padded and short pairs are those of the
  convolution.
- The static count of `fft8` confirms the prediction of 12 products, but the pre-registration
  did not predict the total: it is larger than that of `ntt8` (see Cost).
- Added beyond the pre-registration: `fftProg_eq_fwdProg` (the fast program returns the words of
  `ntt8`) and `fftCorr_ccorr` (the correlation through the transforms and their inverse).
- `fftProg_eval` is proven by evaluation with `maxHeartbeats` raised to 4000000 (as
  `experiments/exp-f32` does), within the memory bound.
- `lake-manifest.json` was written by hand after the manifests of the other experiments that
  require an experiment, without `lake update`; `lake build` accepted it unchanged.

## Searched before writing

In this repository: `experiments/ntt-convolution` (the direct transform and everything reused
above; it defines no fast transform, its claim `fast_transform_unproven`) and
`experiments/modular-arithmetic` (the word operations). The search of Lean core, mathlib and the
other experiments recorded in the README of ntt-convolution (no transform over residues in Lean
core or in this repository; mathlib's `ZMod.dft` is over the complex numbers) was not repeated
here, and mathlib was not searched for a radix-2 FFT: whether it has one is not checked. This
package does not depend on mathlib.

## Running

```
bash experiments/radix2-fft/check.sh
```

# radix2-fft: pre-registration of a radix-2 fast transform over residues

This document was written before any definition, proof or code of the experiment. It fixes the
question, the scope, the definitions, the hypotheses, the acceptance criteria, the negative
controls, the test vectors, a prediction of the operation counts and the stopping rule, so that
the results in `README.md` can be read against it. It is not updated as the experiment changes;
a later deviation is recorded in `README.md` with its reason.

## 1. Question

`experiments/ntt-convolution` defines the direct (quadratic) number-theoretic transform over the
residues modulo `m`, its inverse, the cyclic and linear convolutions, and proves the inverse, the
convolution theorem and the padding condition for every length. It defines no fast transform
(its claim `fast_transform_unproven`). Can a radix-2 decimation-in-time transform (Cooley and
Tukey's butterflies) be defined on the same residues, proven equal to that direct transform for
every length `2^s`, so that the direct transform and the convolution through it can be replaced
by the fast one with the theorems of ntt-convolution carried over? And can its operation count,
the conventions of the inverse and of the correlation, and the boundary between cyclic and
linear convolution be stated and proven, with negative controls that fail when a condition is
dropped?

## 2. Scope

- Residues modulo `m` as in ntt-convolution: natural numbers reduced with `%`; sequences are
  functions `Nat → Nat` read on the indices below the length. Lengths `n = 2^s`.
- **No redefinition.** The direct transform `ntt`, the inverse `intt`, `cconv`, `lconv`,
  `Admissible`, `sum` and their lemmas are those of ntt-convolution, imported. What this
  experiment adds is the fast transform, its equivalence with `ntt`, and what follows.
- **Placement of the code.** A new experiment with a Lake path dependency on
  `experiments/ntt-convolution`, not new modules inside it. Reasons: the repository already has
  experiments that require another experiment by path (ntt-convolution itself requires
  `experiments/modular-arithmetic`); the placement policy's closure rules
  (`core.`, `std.`, `math.dependency-closure`) apply to the shared cores and `shared-math` only,
  not to `model-kernel`, the destination of ntt-convolution and of this experiment, so the path
  dependency does not make any assessment forbidden; and extending ntt-convolution would change
  its manifest, its axiom count and its generated files, which this experiment does not need to
  touch. One unit, `radix2-fft/package`, is added at the end of `governance/units.json`,
  proposed for `model-kernel`.
- **No mathlib.** ntt-convolution uses Lean core, evidentc and modular-arithmetic only, and its
  sums (`NttConvolution.sum` with `sum_comm`, `sum_ite_eq`, …) are what the proofs here need.
  Using mathlib would add a second notion of sum and a build of more than ten minutes, for no
  lemma that is needed. Every Lean process under 4 GiB of virtual memory; no `native_decide`,
  no `sorry`.
- **The IR is not changed.** `Evidentc/` is not edited. Generated code, if any (section 3.5),
  is a program of the existing IR, lowered by the existing checked lowerings to Rust and WGSL.
- **No floating point in this slice.** A complex FFT in f32 or f64 and its rounding error are
  not attempted: the residue transform is exact. The finite-precision part of the question is
  recorded as not done (claim of status unknown), not replaced by the exact case.

## 3. Definitions

### 3.1 The fast transform

`fft m w s x k`, for the length `2^s`, by recursion on `s`:

- `s = 0`: `x 0 % m`.
- `s + 1`, with `h = 2^s`, `E = fft m (w^2 % m) s (fun j => x (2 * j))` (the even terms) and
  `O = fft m (w^2 % m) s (fun j => x (2 * j + 1))` (the odd terms), and the twiddled odd term
  `t k = (w^k % m) * O k % m`: for `k < h`, `(E k + t k) % m`; for `h ≤ k`,
  `(E (k - h) + (m - t (k - h))) % m` (the butterfly: a sum and a difference).

It is the recursive form of the network, without a bit-reversal permutation. Its condition is
the half turn: `HalfTurn m s w` when `w^(2^s) % m = m - 1` (the root to the half length is
`-1`), for the length `2^(s+1)`.

### 3.2 The inverse and its convention

`ifft m s winv ninv X k = ninv * fft m winv s X k % m`: the forward network with the inverse
root `winv` (the residue analogue of the conjugate root `e^{+2πi/n}`) and the factor
`ninv = 1/n` modulo `m`, applied once, on the inverse side only. The forward transform has no
factor. This is the convention of `ntt`/`intt` in ntt-convolution.

### 3.3 Correlation

`ccorr n a b k = Σ_{i<n} Σ_{j<n} [(i + k) % n = j] a i * b j`, that is
`Σ_i a i * b ((i + k) mod n)`. Its convention: the transform of the correlation is the
transform of `a` with the inverse root times the transform of `b`; for real sequences in the
complex case, the transform with the conjugate root is the conjugate of the transform, so this
is `conj(A) · B`.

### 3.4 The iterative network

`fftIter m w s xs` on a list of `2^s` residues: the bit-reversal permutation of the indices,
then `s` stages of in-place butterflies with the twiddles `w^(j * 2^(s - stage))`. This is the
form an implementation uses. It is executable and tested, not proven (section 8).
`fftIterNoBitrev` is the same without the permutation (a negative control).

### 3.5 Cost and generated code

- `butterflies 0 = 0`, `butterflies (s + 1) = 2 * butterflies s + 2^s`: the number of
  butterflies of the recursion of 3.1. Each butterfly has one product by a twiddle (the products
  by `w^0 = 1` are counted) and two sums modulo `m`. The direct transform of ntt-convolution has
  `n` products for each of its `n` outputs.
- If the stopping rule allows it, an 8-point program `fft8` modulo `65521` with the root `7669`
  (the instance of ntt-convolution) in the IR: three stages of four butterflies, each butterfly
  `t = mulSmallE m o c`, `addE m e t`, `subE m e t` of `experiments/modular-arithmetic`, whose
  word semantics are proven there (`mulSmallW_toNat` for `m ≤ 2^16`, `addW_toNat`,
  `subW_toNat` for `m < 2^32`). Its static cost is counted with `Evidentc.Cost`.

## 4. Hypotheses

- **H1 (equivalence).** For every `m > 0`, `s`, `w` with `HalfTurn` at every level of the
  recursion, every `x` and `k < 2^s`: `fft m w s x k = ntt m (2^s) w x k`. One hypothesis on
  `w` suffices, because the half turn of `w` for `2^(s+1)` is the half turn of `w^2` for `2^s`.
- **H2 (admissible roots turn half).** For `m > 1` and admissible parameters
  `Admissible m (2^(s+1)) w ninv`: `HalfTurn m s w`; and with `winv % m = w^(n-1) % m`,
  `HalfTurn m s winv`. So H1 holds for every root ntt-convolution's theorems accept.
- **H3 (inverse).** For admissible parameters of the length `2^s` and `winv = w^(n-1)`:
  `ifft (fft x) k = x k % m` for `k < 2^s`, from `NttConvolution.intt_ntt` through H1.
- **H4 (convolution).** The inverse fast transform of the pointwise product of the fast
  transforms is `cconv n a b k % m`, and `cconv n a b k` under the bound `n * (A * B) < m`,
  from `NttConvolution.intt_mul_ntt` and `conv_exact` through H1.
- **H5 (correlation).** For every `m`, `n > 0`, `w` with `w^n % m = 1` and
  `winv % m = w^(n-1) % m`: `ntt m n w (ccorr n a b) k = ntt m n winv a k * ntt m n w b k % m`,
  and its fast form through H1.
- **H6 (cyclic and linear).** Reused: the cyclic convolution of length `n` is the linear one
  when `la + lb ≤ n + 1` (`NttConvolution.cconv_eq_lconv_of_padded`). New: cropping, the
  linear convolution of padded sequences is zero from the index `la + lb - 1` on; and
  necessity, for sequences of natural numbers zero from `la` and `lb` on, with
  `a (la - 1) ≠ 0`, `b (lb - 1) ≠ 0`, `la, lb ≤ n` and `n + 1 < la + lb`, the cyclic and the
  linear convolution differ at the index `la + lb - 2 - n`.
- **H7 (counts).** `butterflies s * 2 = s * 2^s`, that is `(n/2) log2 n` butterflies and as
  many twiddle products, against `n^2` products of the direct transform.
- **H8 (kernel, if done).** On eight words below `65521`, the IR program `fft8` returns the
  words of `ntt 65521 8 7669`, and its Rust and WGSL ASTs return what it returns (the existing
  lowering theorems for checked programs). Its static count is 12 `u32` products, against 64
  for ntt8 of ntt-convolution.
- **H9 (tests).** On the vectors of section 7: `fft`, `fftIter` and `ntt` agree; the Python
  oracle agrees with every result; the compiled Rust of `fft8`, if emitted, returns the vectors.

H1 to H7 are to be Lean theorems for every value of their parameters, not for samples.

## 5. Acceptance criteria

1. H1 to H7 are Lean theorems listed in `Axioms.lean`, depending on `propext`,
   `Classical.choice` and `Quot.sound` only (`scripts/check-axioms.py`).
2. The negative controls of section 6 that are stated in Lean are decided by the kernel
   (`decide +kernel`).
3. The generator prints the vectors and fails unless `fft` equals `ntt` and `fftIter` equals
   `ntt` on every one of them; it prints the counts of the controls.
4. A Python oracle on integers, written from sections 3 and 6 and not from the Lean code, checks
   every result (direct transforms with `pow`, convolutions and correlations as double loops) and
   the counts of the controls; two copies of the vectors with one result changed must fail with
   that line reported.
5. If `fft8` is emitted: rustc compiles the Rust, naga validates the WGSL, the compiled Rust
   returns the vectors, and mutated copies (a twiddle constant, a butterfly with sum and
   difference swapped, two inputs swapped as a broken bit reversal) each fail.
6. The tested claims of the manifest are verified by `scripts/tested-claims.py`, with a teeth
   check; `check.sh`, `python3 -I scripts/lint-experiments.py --strict .` and
   `experiments/placement-policy/check.sh` pass.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

- **Wrong twiddle (no half turn).** `w = 41224`, of order 4 modulo 65521, for the length 8:
  `41224^8 = 1` but `41224^4 = 1 ≠ 65520`. `fft` differs from `ntt` with the same `w` on a
  stated input (Lean), and the number of vectors on which it differs is counted.
- **Swapped convention.** The forward network with `winv` in place of `w` differs from
  `ntt` with `w` on a stated input (it is the transform at `-k`).
- **Missing bit reversal.** `fftIterNoBitrev` differs from `ntt` on a stated input, and on a
  counted number of vectors.
- **Insufficient padding.** A stated pair with `la + lb = n + 2` whose cyclic convolution differs
  from the linear one (Lean), the necessity theorem of H6, and the number of random padded pairs
  with `la + lb > n + 1` on which they differ (predicted: all of those with non-zero last terms).
- The oracle and, if emitted, the Rust mutants of criterion 5.

## 7. Test vectors

Moduli and roots, each checked by the oracle with its own arithmetic: `65521` with `7669`
(order 8), and its order-16 root, for the lengths 2, 4, 8, 16; `998244353` with
`3^((p - 1) / n)` for the lengths 2 to 64; `17` with `3` (order 16) for the lengths 2 to 16.
For each modulus and length: the zero, all-ones, all-`(m - 1)` and alternating sequences, every
delta of value 1 and `m - 1` up to the length 16, and pseudo-random sequences (a fixed xorshift32
seed), 20 for each length. Convolution and correlation pairs: random pairs and padded pairs
(`la + lb ≤ n + 1`) and short-padded pairs (`la + lb > n + 1`), 20 of each per length.

## 8. Stopping rule

- The proofs of H1 to H7 are expected under 700 lines. If they pass 1400 lines or a Lean process
  needs more than 4 GiB, the work stops; what is proven is reported and the rest is reported as
  not proven, not weakened.
- `fft8` (H8) is attempted only after H1 to H7, and stopped if its proof passes 400 lines or
  its evaluation in the kernel does not finish within the memory bound; it is then recorded as
  not done.
- `fftIter` equal to `fft` for every input is not attempted in this slice: it is tested only.

## 9. Out of scope

A complex floating-point FFT and its error bounds; radices other than 2, lengths that are not
powers of two, and the decimation-in-frequency form; a proof of the iterative network;
generated code for lengths other than 8; moduli above `2^16` in generated code; the negacyclic
convolution; any timing, on a CPU or a GPU; a GPU run of the WGSL.

## 10. What would refute the hypotheses

- H1 to H7: a counterexample, reported as such; the statement is then not weakened.
- H8: a proof that cannot be completed within the stopping rule is recorded as not done; a
  counterexample (a word on which `fft8` differs from `ntt`) refutes it.
- H9 and the predicted counts of section 6: a vector on which an agreement or a predicted
  difference fails is reported with the case.

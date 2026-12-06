# conv-cost-model: pre-registration of a proven selection among convolution realizations

This document was written before any definition, proof, code or measurement of the experiment.
It fixes the question, the scope, the definitions, the hypotheses, the acceptance criteria, the
negative controls, the cost model and its numeric predictions, the measurement protocol and the
stopping rule, so that the results in `README.md` can be read against it. It is not updated as
the experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

Several experiments realize the same cyclic convolution modulo `m` of length `n`:

- `experiments/ntt-convolution`: the direct convolution `cconv` (and `lconv`), the quadratic
  number-theoretic transform `ntt`/`intt` with the convolution theorem (`intt_mul_ntt`), and a
  generated 8-point program `conv8` modulo `65521` (`convProg_cconv`, accepted parameters
  `Accepts`, which include `m ≤ 2^16`);
- `experiments/radix2-fft` (on an open pull request, not on main when this was written): the
  radix-2 transform `fft`/`ifft`, proven equal to `ntt` for lengths `2^s` (`fft_eq_ntt`,
  `fftConv_cconv`), and the number of butterflies (`two_mul_butterflies`);
- `experiments/conv-fusion` (on an open pull request, not on main when this was written): the
  associativity of `cconv` (`cconv_assoc`), the fused form with a precomputed product spectrum
  (`fusedWith`, `fuse_run`), and closed forms of the counts of transforms and products for `s`
  fixed filters and `k` signals.

Each has its own count, but they share no cost model, so nothing chooses between them, and a
transform can be chosen where it is slower. conv-fusion proved, for instance, that with the
quadratic transform the fused form never costs fewer products than the direct convolution with
the filters combined first (`directCombined_lt_fused`).

Can a selector be defined and proven such that, for every request (modulus, length, `s` fixed
filters, `k` signals, cyclic or linear result) and every cost function, the candidate it selects
satisfies its applicability conditions and returns the same values as the direct convolution for
every input? And, separately from that proof: does one stated cost model, with transform length,
padding, precomputation, inverse transforms, reuse across signals and workspace, predict where
the radix-2 route becomes faster than the direct convolution with combined filters, as measured
on one CPU?

## 2. What exists, checked before writing this document

Read: the README, `cost.json` and pre-registration of `experiments/ntt-convolution`, and the
README, `cost.json` (radix-2 only) and pre-registration of the two experiments on open pull
requests named above. Results:

- `Admissible m n w ninv` (ntt-convolution) has a `Decidable` instance that evaluates `w ^ n`
  and `w ^ (i * e)` as natural numbers before `% m`. That is fine for the kernel on small
  instances, but not for the lengths up to `2048` and the modulus `998244353` measured here.
  ntt-convolution has `pow_mod`. No Boolean check by modular exponentiation with a reflection
  theorem was found.
- No experiment defines a choice between realizations, or a cost that compares a transform with
  a direct convolution, except the closed forms of conv-fusion for the quadratic transform.
- Generated code exists for `n = 8` only: `ntt8`, `intt8`, `conv8` (ntt-convolution, `u32`,
  `m ≤ 2^16`) and `fft8` (radix2-fft). Their static counts (`Evidentc.Cost`, per call):
  `conv8` 200 products, 224 `%`, 168 sums (592 operations); `fft8` 12 products, 12 `%`,
  108 sums, 60 xors, 24 comparisons, 24 selects (240 operations).

Nothing listed above is redefined here. `ntt`, `intt`, `cconv`, `lconv`, `Admissible`, `sum`,
`Accepts`, `convProg` are imported from `NttConvolution`; `fft`, `ifft`, `butterflies`,
`HalfTurn`/`Turns`, `lconv_crop` from `Radix2Fft`; `cconv_assoc`, `fusedWith`, `spec12`, `fuse`,
`runPlan`, `runChain` and the count closed forms from `ConvFusion`.

## 3. Scope

- **New experiment** `experiments/conv-cost-model`, a Lake package with path dependencies on
  `experiments/ntt-convolution` and `experiments/radix2-fft`. Implementation starts after
  radix2-fft is merged. If conv-fusion is merged when implementation starts, it is a path
  dependency too. If it is not, its fused form enters only as a cost formula: the candidates
  that need its theorems (the combined direct convolution and the fused quadratic form) are left
  out of the proven selector and kept in the cost tables and in the measurements, marked as
  such. Associativity and fusion are not proven again here; that would duplicate
  conv-fusion.
- Lean core, evidentc and those experiments only; no mathlib. Every Lean process under 4 GiB
  of virtual memory; no `native_decide`, no `sorry`. `Evidentc/` is not changed.
- Values are residues modulo `m` (natural numbers): no floating point. Every candidate returns
  residues modulo the same `m`, so they are compared by exact equality.
- **Measurements: CPU only, Rust**, run once by hand on a general (not dedicated) machine. No GPU
  and no data transfer cost. The measured Rust functions for general `n` are written by hand
  from the definitions (section 9). They are tested against the vectors of the Lean model, not
  proven. The generated `conv8` is measured at `n = 8` only.
- Nothing outside `experiments/conv-cost-model` changes, except one unit appended to
  `governance/units.json` (section 13).

## 4. Definitions (new, home-made)

**Request.** `Req`: a modulus `m`; a kind, `cyclic n` (result on indices below `n`) or
`linear la` (a signal of length `la`, result on indices below `la + Σ (l_i - 1)`); `s` fixed
filters with declared lengths `l_i` (each filter read on indices below `l_i`, zero after);
the number of signals `k` (used by the cost only); and a list of parameter sets
`(n_p, w, winv, ninv)` for the transforms, all with the modulus `m`. Signals and filters are
truncated to their declared lengths before use, so no applicability condition depends on the
values of an input.

**Reference.** `ref req x k`: the direct convolution, filter after filter, reduced once at the
end: for `cyclic n`, `cconv n` applied with `h_1`, …, `h_s` in turn, then `% m`; for `linear la`,
the same with `lconv` at a length that covers the result. This is the direct candidate, and the
fallback.

**Candidates** (`Cand`), each paired with a parameter set where it uses a transform:

| Candidate | Realization | From |
|---|---|---|
| `direct` | the reference: `s` direct convolutions per signal | ntt-convolution |
| `directCombined` | the filters combined once by direct convolution, then one direct convolution per signal | conv-fusion (`cconv_assoc`) |
| `nttStaged p` | per signal and filter: forward `ntt`, pointwise product with the precomputed filter spectrum, `intt` | ntt-convolution (`intt_mul_ntt`) |
| `nttFused p` | one forward `ntt` per signal, product with the precomputed product spectrum, one `intt` | conv-fusion (`fusedWith`, `fuse_run`) |
| `radix2Fused p` | the same with `fft` and `ifft` | radix2-fft (`fft_eq_ntt`, `ifft_fft`) and conv-fusion |
| `conv8 p` | the generated program `conv8` called once per signal and filter, on residues | ntt-convolution (`convProg_cconv`) |

If conv-fusion is not a dependency, `radix2Fused` is replaced by `radix2Staged p` (per filter,
as `nttStaged`, through `fftConv_cconv`), which needs radix2-fft only.

**Applicability** (`Applicable req c`, a `Prop`, and `applicableB req c`, a `Bool`):

- `direct`: always.
- `directCombined`: always for `cyclic`; for `linear`, `s = 1` or H5 (section 5).
- every transform candidate with `p`: `1 < m`, `Admissible m n_p w ninv` and
  `winv % m = w ^ (n_p - 1) % m`; for `cyclic n`, `n_p = n`; for `linear la`, enough padding,
  `la + Σ (l_i - 1) ≤ n_p` (for `s ≥ 2`, only if H5 is proven).
- `radix2Fused p` / `radix2Staged p` in addition: `n_p = 2 ^ t` for some `t`.
- `conv8 p`: `cyclic 8` and `Accepts m w winv ninv` (which includes `0 < m ≤ 2^16`).

`admissibleB` evaluates the three conditions of `Admissible` with modular exponentiation (powers
reduced at each step), so it runs on the measured lengths.

**Selector.** `select req cost`: the list of candidates, with `direct` first, filtered by
`applicableB`, then the first one of least `cost req c`. Because `direct` is always applicable,
the list is never empty and `select` is total (no `Option`). `selectNoFilter` is the same without
the filter (a negative control).

**Cost models**, closed forms of `n`, `s`, `k`, the lengths `l_i` and the parameter sets. Two are
fixed now:

- `costMul`: products only. A direct convolution of a sequence of length `a` by one of length `b`
  costs `a * b`; a quadratic transform of length `n` costs `n^2`, with the factor `ninv` folded
  into the constants of the inverse (as `invC` of ntt-convolution); a radix-2 transform costs
  `butterflies t` products, and its inverse `n` more for the factor `ninv`; a pointwise product
  costs `n`. `conv8` costs `200` per call (`Evidentc.Cost`).
- `costOps`: operations, with weights fixed in advance from the code forms: a direct product
  term costs 3 (product, `%`, sum); a quadratic transform `3 n^2` (as `ntt8`: 192 = 3 · 64); a
  butterfly 9 (product and `%` of the twiddle; a sum with a conditional subtraction; a
  difference with a conditional subtraction); a pointwise product 2; the factor `ninv` 2 per
  element. `conv8` costs `592` per call (`Evidentc.Cost`).

Precomputation (filter spectra, the product spectrum or the combined filter) is counted once per
request, and the per-signal terms `k` times. Padding enters through the transform length `n_p`:
a linear request pays the transforms of length `n_p`, not of the result length. **Workspace**
(words besides inputs and outputs: spectra, combined filter, twiddle table) is counted by a
closed form and reported. It is not used for ranking.

For full-length filters (`l_i = n`) of a cyclic request, the closed forms are:

| Candidate | `costMul` | `costOps` |
|---|---|---|
| `direct` | `s k n^2` | `3 s k n^2` |
| `directCombined` | `(s - 1 + k) n^2` | `3 (s - 1 + k) n^2` |
| `nttStaged` | `(s + 2 s k) n^2 + s k n` | `3 (s + 2 s k) n^2 + 2 s k n` |
| `nttFused` | `(s + 2 k) n^2 + (s - 1 + k) n` | `3 (s + 2 k) n^2 + 2 (s - 1 + k) n` |
| `radix2Fused` | `(s + 2 k) (n/2) t + (s - 1 + k) n + k n` | `9 (s + 2 k) (n/2) t + 2 (s - 1 + k) n + 2 k n` |
| `conv8` (`n = 8`) | `200 s k` | `592 s k` |

with `n = 2^t`. The `costMul` rows of `nttStaged`, `nttFused`, `direct` and `directCombined` are
conv-fusion's counts. These two models are predictions, not measurements: no weight is fitted
to timings in this slice.

## 5. Hypotheses

Proven hypotheses (H1 to H7), for every value of their parameters:

- **H1 (reflection).** `admissibleB m n w ninv = true ↔ Admissible m n w ninv`, and
  `applicableB req c = true ↔ Applicable req c`.
- **H2 (each candidate is sound).** For every request, every candidate with
  `Applicable req c`, every signal `x` and every index `k` below the length of the result:
  `run req c x k = ref req x k`. Each case is a composition of imported theorems: `cconv_assoc`,
  `intt_mul_ntt`, `fusedWith_batch`/`fuse_run`, `fft_eq_ntt`/`fftConv_cconv`, `convProg_cconv`
  on the residues `x i % m`, and `cconv_eq_lconv_of_padded` for linear requests with `s = 1`.
- **H3 (selector soundness).** For every request and every cost function `cost`:
  `Applicable req (select req cost)`, and `run req (select req cost) x k = ref req x k` for every
  `x` and `k` below the length of the result.
- **H4 (least modelled cost).** `cost req (select req cost) ≤ cost req c` for every applicable
  candidate `c`, and the selected candidate is the first of least cost. This is a statement about
  the model, not about time.
- **H5 (padding for a chain, `s ≥ 2`).** For a signal of length `la` and filters of lengths
  `l_i` with `la + Σ (l_i - 1) ≤ n`, the chain of `s` cyclic convolutions of length `n` equals the
  chain of linear ones on every index below `n` (by induction from `cconv_eq_lconv_of_padded` and
  `lconv_crop`). conv-fusion recorded the three-sequence case as unproven
  (`three_way_padding_unproven`). If H5 is not proven within the stopping rule, linear requests
  with `s ≥ 2` admit `direct` only, and that is recorded.
- **H6 (fallback).** `direct` is always applicable; when no other candidate is applicable,
  `select` returns `direct`.
- **H7 (model facts).** The closed forms of section 4 for every `n, s, k`; `directCombined` costs
  no more than `direct` in both models for `s, k ≥ 1`; `nttFused` costs more than
  `directCombined` in both models for `n, s, k ≥ 1`; and the crossovers of section 8 decided for
  `n = 2^t, 1 ≤ t ≤ 12` (`decide +kernel` on the closed forms). The generator checks that `200`
  and `592` are the `Evidentc.Cost` counts of the emitted `conv8`.

Tested and measured hypotheses (H8, H9), not proven:

- **H8 (tests).** On the vectors of section 10: the generator's `select` and `run` agree with a
  Python oracle that computes the reference by double loops, the applicability with its own
  `pow`, both cost models from the formulas of this document, and the selection by its own
  argmin with the same tie rule; the hand-written Rust functions return the reference.
- **H9 (measurement).** The predictions of section 8, on one machine.

## 6. Acceptance criteria

1. H1 to H7 are Lean theorems listed in `Axioms.lean`, depending on `propext`,
   `Classical.choice` and `Quot.sound` only (`scripts/check-axioms.py`).
2. The negative controls of section 7 stated in Lean are decided by the kernel
   (`decide +kernel`), each stating the values it evaluates to.
3. The generator prints the vectors and the selections, and fails unless `run` of every
   applicable candidate equals `ref` on every vector.
4. `check_vectors.py` (Python integers, written from this document and not from the Lean code)
   checks every value, every applicability, every cost and every selection. Two copies of the
   vectors with one result changed, and one with one selection changed, must fail with that line
   reported.
5. The hand-written Rust functions, compiled by rustc, return the vectors (check.sh). Mutated
   copies, each detected: a twiddle of the radix-2 transform changed; the bit-reversal
   permutation removed; the factor `ninv` dropped; the combined filter computed with one filter
   missing.
6. The tested claims are verified by `scripts/tested-claims.py` with a teeth check; `check.sh`,
   `python3 -I scripts/lint-experiments.py --strict .` and `experiments/placement-policy/check.sh`
   pass.
7. The timings (section 9) are recorded in `records/timing.json` with the machine description,
   and compared with the predictions of section 8 as stated there.

A criterion that is not met is reported as unmet, not relaxed.

## 7. Negative controls

Proven in Lean, on stated requests:

- **Length not a power of two.** `cyclic 12`, `m = 65521` (12 divides 65520), with a parameter
  set of length 12 whose admissibility is decided by the kernel (the root is computed before the
  proof and recorded): `applicableB` is `false` for `radix2Fused` and `true` for `nttStaged`.
- **Root not admissible.** `cyclic 16`, `m = 65521`, `w = 7669` (order 8, so `7669^16 = 1` but
  the root is not principal for 16): every transform candidate with this set is filtered out,
  and `select` returns a direct candidate.
- **Insufficient padding.** `linear 5`, `s = 1`, `l_1 = 5`, parameter set of length 8
  (`5 + 5 > 9`): the transform candidates are filtered out; with `l_1 = 4` (`5 + 4 = 9`) they are
  applicable. The values that differ are those of `padding_short_fft` (radix2-fft), reused.
- **Modulus bound of generated code.** `cyclic 8`, `m = 998244353`, `w = 372528824`,
  `winv = 509520358`, `ninv = 873463809` (admissible for 8; the `rejected` control of
  ntt-convolution): `conv8` is filtered out, `radix2Fused` and `nttStaged` are applicable.
- **Mutant selector without the filter.** On the request of the second control with `s = 2`,
  `k = 16` and full-length filters, `selectNoFilter req costOps` returns `radix2Fused` (it is the
  cheapest candidate by `costOps` at `n = 16`), and its result differs from `ref` on a stated
  input. That proves the filter is needed for H3. The exact values are recorded in `README.md`.
- **Mutant cost model: the filter spectra dropped.** `costOps` without the `s` forward
  transforms of the filters. On `cyclic 8`, `m = 998244353`, `s = 2`, `k = 2`, full-length
  filters: the model selects `directCombined` (576 operations, against 728 for `radix2Fused`,
  768 for `direct`, 1200 for `nttFused`, 1984 for `nttStaged`); the mutant selects `radix2Fused`
  (512 against 576). Both selections are decided by the kernel.

The oracle and the Rust mutants of criteria 4 and 5. Each control is a single input or a single
request: it shows that a condition or a term is used, not how often it matters.

## 8. Predictions

**Model predictions** (decided in Lean, H7). With `n = 2^t`, `1 ≤ t ≤ 12`, a cyclic request,
`s = 2` full-length filters, comparing `radix2Fused` with `directCombined`:

| `k` | `costMul`: radix-2 cheaper exactly when | `costOps`: radix-2 cheaper exactly when |
|---|---|---|
| 1 | `n ≥ 4` (at 4: 28 against 32) | `n ≥ 16` (at 8: 480 against 384; at 16: 1248 against 1536) |
| 16 | `n ≥ 4` (at 4: 268 against 272) | `n ≥ 16` (at 8: 4200 against 3264; at 16: 10848 against 13056) |

In both models, `nttFused` and `nttStaged` are never cheaper than `directCombined` (H7). For a
linear request with `s = 1`, `l_1 = 3`, `k = 16` and `la = 2^j`, `4 ≤ j ≤ 12` (the radix-2 length
is then `2 la`), both models select `direct` at every `la`. At `n = 8`, `m = 65521`, `s = 2`,
`k = 16`, `conv8` costs 18944 operations by `costOps`, against 3264 for `directCombined`.

**Measured predictions** (H9, on the machine of the run only):

- **P1 (crossover).** For `s = 2` and `k ∈ {1, 16}`, the measured crossover from
  `directCombined` to `radix2Fused` is at `n = 16` or `n = 32`. The crossover is read as follows.
  At each `n`, the two candidates are *separated* when the ranges `[min, max]` of their 31 timed
  runs do not overlap. `n_lo` is the largest measured `n` at which `directCombined` is separated
  and faster. `n_hi` is the smallest measured `n` from which `radix2Fused` is separated and
  faster at that `n` and at every larger measured `n`. P1 is supported when `n_lo ≥ 8` and
  `n_hi ≤ 32`. It is refuted when `n_hi ≤ 8` or `n_lo ≥ 32`, or when `radix2Fused` is not
  separated and faster at `2048`. Otherwise it is not decided, and the interval
  `(n_lo, n_hi]` is reported.
- **P2 (which model).** `costOps` is within one power of two of the measured crossover (its 16
  against `n_lo` and `n_hi`) and `costMul` (its 4) is not. That is, products alone
  underestimate the crossover. The part about `costOps` is refuted if P1 is refuted. The part
  about `costMul` is refuted if `n_hi ≤ 8`, since the measured crossover is then within one
  power of two of 4.
- **P3 (quadratic transforms).** At every measured `n ≤ 512`, for `s = 2` and `k ∈ {1, 16}`,
  `nttFused` and `nttStaged` are not separated and faster than `directCombined`. Refuted by one
  `n` at which either is.
- **P4 (small filter).** For the linear request with `l_1 = 3` above, `direct` is separated and
  faster than `radix2Fused` at every measured `la`. Refuted by one `la` at which it is not.
- **P5 (generated code).** At `n = 8`, `m = 65521`, `s = 2`, `k = 16`, the generated `conv8`,
  called `s k` times, is separated and slower than the hand-written `directCombined`.

These are claims about one machine, one compiler and the hand-written functions. They are never
recorded as proven, and they say nothing about other machines, compilers or targets.

## 9. Measurement protocol

- One Rust program (`bench_cpu.rs`) holds every measured function as a module of one crate:
  hand-written `direct`, `directCombined`, `nttStaged`, `nttFused` and `radix2Fused` (iterative,
  with bit reversal and a precomputed twiddle table, over `u64`, the modulus a `const` generic
  parameter, so that `%` by it is compiled as for a constant), and the generated `conv8`
  (`u32`, `m = 65521`). It is compiled by rustc with `-C opt-level=3`.
- Configurations: `m = 998244353` (root `3^((m - 1) / n)`), `s = 2`, `k ∈ {1, 16}`, full-length
  pseudo-random filters and signals from a fixed xorshift32 seed, `n = 2^t` for `1 ≤ t ≤ 11`
  (the quadratic candidates for `n ≤ 512` only); the linear request of P4 for `la = 2^j`,
  `4 ≤ j ≤ 11`; and `n = 8`, `m = 65521` for P5.
- One timed run evaluates the whole request (precomputation once, then the `k` signals), repeated
  `R` times. `R` is fixed per configuration from an untimed warm-up run, so that a timed run lasts
  at least 5 ms, and is recorded. Inputs are read through `std::hint::black_box`, and each
  result is passed to it. `std::time::Instant` measures each run.
- For each configuration: one untimed warm-up, then 31 timed runs, interleaved across the
  candidates. Reported per candidate: the time per request as the minimum, median, maximum and
  interquartile range of the 31 runs.
- Before timing, every candidate's result at that configuration is compared with `direct`; a
  mismatch stops the run.
- Recorded with the times (`records/timing.json`): a label for the machine (not its host name),
  the CPU model, the number of logical CPUs, the operating system and kernel version, the rustc
  version and flags, the date, and that the machine was not dedicated (other processes may have
  run; no CPU pinning or frequency control). The run is made once, by hand (`bench.sh`); CI does
  not time anything.
- The whole run is planned to take under 30 minutes. If a configuration makes it longer, that
  configuration is reduced or dropped, and that is recorded as a deviation.

## 10. Test vectors

The instances of the controls and: `m = 65521` with the lengths 2, 4, 8, 16 (roots of
ntt-convolution and radix2-fft) and 12; `m = 998244353` with `n = 2^t`, `1 ≤ t ≤ 6`;
`m = 17` with the lengths 2 to 16. For each: cyclic requests with `s ∈ {1, 2, 3}`,
`k ∈ {1, 2, 16}`, full-length and short filters; linear requests with padded and short lengths.
For each request: every candidate's applicability and both costs, both selections, and the result
of every applicable candidate on the zero, all-ones and all-`(m - 1)` signals, every delta up to
the length 16, and 10 pseudo-random signals.

## 11. Stopping rule

- Proof-size guide (whole modules, `wc -l`): H1 about 120 lines; H2 about 250 (mostly
  composition of imported theorems); H3, H4 and H6 about 100; H5 about 150; H7 and the
  closed forms about 100; controls about 120. About 850 in all. If H1 to H4, H6 and H7 pass
  1400 lines, or a Lean process needs more than 4 GiB, the work stops: what is proven stays, and
  the rest is reported as not proven, not weakened.
- H5 is stopped at 300 lines (then linear requests with `s ≥ 2` admit `direct` only). The
  `conv8` case of H2 is stopped at 250 lines (then `conv8` leaves the selector and stays in the
  cost tables and the measurements). Each such stop is recorded.
- The measurements are made only after H1 to H4 are proven and the vectors pass.

## 12. Out of scope

GPU execution, data transfer and layout costs; floating-point transforms and their error, and
error requirements in general (every candidate returns the same residues modulo `m`, so whether
they are the integers, `conv_exact`, is a property of the request, not of the choice); separable
(multidimensional) convolution; radices other than 2 and mixed-radix lengths for the fast
transform; a proof of the iterative radix-2 network or of the hand-written Rust; generated code
for lengths other than 8; fitting weights to timings (that is a separate question about the
static cost); run-time switching; workspace limits as an applicability condition; the
negacyclic convolution and correlation; any claim of speed on another machine.

## 13. Placement

One unit, `conv-cost-model/package`, is appended to `governance/units.json`, proposed for
`model-kernel`. It is not placed. The reason for that destination: the unit solves one problem,
the choice among realizations of the cyclic convolution modulo `m`, together with their proven
equivalence. It requires three model kernels (ntt-convolution, radix2-fft, conv-fusion), and no
other package imports it. It is not `test-infrastructure`, because it checks no responsibility
for other experiments. It is not `shared-math`, because it does not use mathlib and is not
required by another model.

## 14. What would refute the hypotheses

- H1 to H7: a counterexample, reported as such; the statement is then not weakened.
- H8: a vector on which a value, an applicability, a cost or a selection differs from the oracle,
  reported with the case.
- H9: the refutation conditions of P1 to P5 in section 8, on the recorded run. A refuted
  prediction stays refuted; the cost models are not changed after the measurement to fit it.
  A changed model would be a new prediction for a new run.

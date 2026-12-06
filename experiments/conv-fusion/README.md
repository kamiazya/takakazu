# conv-fusion

Two cyclic convolutions with fixed filters, each realized through the number-theoretic transform of `experiments/ntt-convolution`, return to the original domain after each one: forward transform, pointwise product, inverse transform, then forward transform again. This experiment proves when the chain may stay in the transformed domain (one forward transform of the signal, one pointwise product with a precomputed spectrum `H1 · H2`, one inverse transform) and still return exactly the same residues. It also proves, each with a concrete counterexample decided by the kernel, which steps between the two filters make that fusion wrong, and counts what the fusion saves. [PREREGISTRATION.md](PREREGISTRATION.md) fixed the question, hypotheses, controls, cost prediction and stopping rule before any definition or proof; deviations are listed below.

The values are residues modulo `m`, natural numbers: there is no floating point, so the fused and staged forms are equal, not close. No kernel is generated (no Rust or WGSL), so nothing is claimed about a lowering. The package depends on Lean core, evidentc, `experiments/modular-arithmetic` and `experiments/ntt-convolution` (a Lake path dependency, as `ntt-convolution` depends on `modular-arithmetic`); no mathlib.

## Design

**Reused, not redefined.** `ntt`, `intt`, `cconv`, `lconv`, `Admissible`, `sum`, `seq` and the instance constants `M`, `W`, `WINV`, `NINV` are those of `NttConvolution`. So are the theorems `intt_ntt`, `ntt_cconv`, `intt_mul_ntt`, `ntt_congr`, `intt_congr` and the sum lemmas. `ntt-convolution` proves no associativity or commutativity of `cconv`, so associativity is proven here.

**Definitions** (`ConvFusion.Fusion`), with `X i = ntt m n w x i`:

| Name | Meaning |
|---|---|
| `stage m n w winv ninv H y` | one operation that returns to the original domain: `intt (fun i => ntt y i * H i % m)` |
| `staged ... x h1 h2` | `stage (ntt h2) (stage (ntt h1) x)`: two forward, two products, two inverse transforms (filter spectra not counted) |
| `spec12 m n w h1 h2` | the precomputed spectrum `fun i => ntt h1 i * ntt h2 i % m` |
| `fusedWith ... H x` | `stage H x` for a spectrum `H` computed once and reused for every signal |
| `fused ... x h1 h2` | `fusedWith (spec12 h1 h2) x`: one forward, one product, one inverse transform |

**Compatibility.** Every fusion theorem uses one length `n`, one modulus `m`, one root `w`, one `winv` and one `ninv` for both stages and the fused form, with `Admissible m n w ninv` and `winv % m = w^(n-1) % m`. So fusion across different lengths, moduli or roots is excluded by the form of the statements. No control shows it wrong.

**Why the inverse-then-forward pair cancels.** `ntt_stage`: the forward transform of a stage with the spectrum of a filter is the pointwise product `ntt y i * ntt f i % m` on every index. The intermediate values are the convolution modulo `m` (`intt_mul_ntt`), and the transform reads them modulo `m` on the indices below `n` only (`ntt_congr`). No statement is made about the forward transform of the inverse transform of an arbitrary spectrum, and none is needed.

**Normalization.** The factor `1/n` (`ninv`) is applied once, by the one inverse transform of the fused form. The staged form applies it once per stage, which is right there because each stage has its own inverse transform. Applying both stages' normalizations to the fused form (an inverse with `ninv * ninv`) returns `ninv` times the result (`fused_norm_twice`, for every parameter).

**A chain as a rewrite** (`ConvFusion.Pipeline`). A chain is a list of steps:
- `filter h`, a `stage`;
- steps that act on the residue of each index: `crop c` (zero from index `c`), `clip b` (`min` with `b`), `square` (modulo `m`), `remod q` (modulo another number) and `halve` (floor of the half).

`fuse` rewrites a chain into a plan:
- each maximal run of consecutive filters becomes one `spectral` step whose spectrum is the product of their spectra;
- every other step is kept in order as a `point` step.

Proven for every chain: the `point` steps of the plan are the non-filter steps of the chain, in their original order (`fuse_points`), and the plan has exactly one spectral step per maximal run of consecutive filters (`spectral_eq_runs`).

This is the form a later linear shift-invariance check could connect to; nothing here depends on another experiment's code.

## Theorems

`lake env lean Axioms.lean` lists 57 names:
- 54 of this package;
- 3 of `NttConvolution` that the claims name (`intt_ntt`, `ntt_cconv`, `intt_mul_ntt`).

Each depends only on axioms among `propext`, `Classical.choice` and `Quot.sound`, which check.sh checks (`scripts/check-axioms.py`). The controls and `instances_ok` depend on no axiom.

| Theorem | Statement |
|---|---|
| `cconv_assoc` (`cconv_assoc_left`, `cconv_assoc_right`) | for every `n`, `a b c`, `k`: `cconv n (cconv n a b) c k = cconv n a (cconv n b c) k` over `Nat`, no modulus; both are the sum of `a p * b q * c j` over `(p + q + j) % n = k` |
| `stage_eq` | admissible, `winv = w^(n-1)`, `k < n`: `stage (ntt f) y k = cconv n y f k % m` |
| `ntt_stage` | admissible, `winv = w^(n-1)`, every `i`: `ntt (stage (ntt f) y) i = ntt y i * ntt f i % m` |
| `staged_eq_fused` | admissible, `winv = w^(n-1)`, every `k`: `staged x h1 h2 k = fused x h1 h2 k` |
| `fused_eq_conv`, `staged_eq_conv` | `k < n`: `fused x h1 h2 k = cconv n x (cconv n h1 h2) k % m`, `staged x h1 h2 k = cconv n (cconv n x h1) h2 k % m` |
| `fusedWith_batch` | `k < n`, every list of signals: `fusedWith (spec12 h1 h2)` on each is the staged chain on it |
| `fused_norm_twice`, `fused_norm_twice_conv` | every parameter: an inverse with `ninv * ninv` gives `ninv * fused ... k % m`; for admissible ones, `ninv * cconv n x (cconv n h1 h2) k % m` |
| `stage_congr`, `mul_mod_assoc3` | a stage reads its spectrum and signal below `n` only; `a * b % m * c % m = a * (b * c % m) % m` |
| `fuse_run` | admissible, `winv = w^(n-1)`, every chain, signal and `k < n`: `runPlan (fuse ss) y k = runChain ss y k` |
| `stage_merge` | a filter followed by a spectral step is one spectral step with the product spectrum, on every index |
| `fuse_points` | every chain `ss`: `pointSteps (fuse ss) = nonFilters ss`, the `point` steps of the plan are the non-filter steps of the chain, in order |
| `spectral_eq_runs`, `fuse_filter_head` | every chain `ss`: `spectralCount (fuse ss) = runs ss`, one spectral step per maximal run of consecutive filters (`runs` counts each run at its last filter); the plan of a chain that starts with a filter starts with a spectral step |
| `planTransforms_eq` | every chain `ss`: `planTransforms ss = 2 * runs ss + filterCount ss`, where `planTransforms ss = 2 * spectralCount (fuse ss) + filterCount ss` counts, for one signal, a forward and an inverse transform per spectral step and one forward transform per filter spectrum |
| `spectral_le_filters`, `fuse_filters` | the plan has at most one spectral step per filter; a chain of `s ≥ 1` filters only becomes one spectral step |
| `Step.run_congr`, `Plan.run_congr`, `runPlan_congr`, `runChain_congr` | a step, a plan or a chain reads its signal below `n` only, for the indices below `n` |
| `Count.times_eq`, `stagedRecomputed_eq`, `stagedPre_eq`, `fusedPre_eq`, `directStaged_eq`, `directCombined_eq` | the closed forms of the counts (see Cost) for every `n, s, k` |
| `fused_le_stagedPre` | `s, k ≥ 1`: fused transforms and pointwise products ≤ those of staged with precomputed spectra |
| `fused_transforms_eq_iff` | `s, k ≥ 1`: equal transforms ↔ `s = 1` |
| `directCombined_lt_fused` | `n, k ≥ 1`, every `s`: direct convolution with the filters combined first costs fewer products than the fused plan with direct transforms |
| `counts_8_2_4` | the predicted numbers for `n = 8, s = 2, k = 4` |
| `instances_ok`, `instances_fuse` | the six instances of the vectors are admissible with `winv = w^(n-1)` (`decide +kernel`); on each, staged = fused on every input |
| `runChainL_eq`, `runPlanL_eq`, `lconvL_eq`, `seq_map_range`, `lconv_congr`, `staged_chain`, `fused_plan` | the tabulated evaluation of the generator gives the values of the definitions below `n` (below `L` for `lconv`) |
| `sum_eq_zero`, `Count.add_def` | helpers |

## Negative controls (rejected fusions)

**Decided by the kernel** (`ConvFusion.Controls`, `decide +kernel`).

Setting: the instance `m = 65521, n = 8, w = 7669, winv = 57490, ninv = 57331` and `h1 = h2 = (1, 1, 0, …)`. Each control compares three things, given in this order in the table:
- the chain `filter, step, filter`;
- the fused form (the step dropped);
- the fused form followed by the step (the step moved after the chain).

The chain differs from both in every control.

| Step | Input `x` | Chain | Fused | Fused, then step |
|---|---|---|---|---|
| crop at 4 (`crop_rejected`) | `1, …, 8` | `9, 12, 8, 12, 7, 0, 0, 0` | `24, 12, 8, 12, 16, 20, 24, 28` | `24, 12, 8, 12, 0, 0, 0, 0` |
| clip at 15 (`clip_rejected`) | all `10` | all `30` | all `40` | all `15` |
| square (`square_rejected`) | `1, 2, 0, …` | `1, 10, 13, 4, 0, …` | `1, 4, 5, 2, 0, …` | `1, 16, 25, 4, 0, …` |
| remod 256 (`remod_rejected`) | all `200` | all `288` | all `800` | all `32` |
| halve (`halve_rejected`) | `1, 0, …` | all `0` | `1, 2, 1, 0, …` | `0, 1, 0, …` |

**Padding** (`padding_rejected`, `padding_enough`). This is not a control where fusion alone is wrong: it compares cyclic with linear convolution, and the staged form wraps the same way as the fused one (`staged_eq_fused`).
- *Insufficient padding.* The intended result is the linear convolution of four, four and three ones: `1, 3, 6, 9, 10, 9, 6, 3, 1`. The fused cyclic convolution of length 8 wraps index 8 onto index 0: `2, 3, 6, 9, 10, 9, 6, 3`.
- *Enough padding.* With four, three and three ones (`4 + 3 + 3 = 8 + 2`), both are `1, 3, 6, 8, 8, 6, 3, 1`, and the linear one is `0` at index 8.

**Normalization per stage** (`norm_twice_rejected`). With `x = h1 = h2 = (1, 0, …)`, the inverse with `ninv * ninv` gives `57331, 0, …` where the fused form gives `1, 0, …`.

Each is a single input. A step control shows that a fusion across the step is wrong, not how often.

**Controls counted.** These are sampled observations, not guarantees. On 104 case vectors per instance (4 edge triples and 100 pseudo-random triples of residues), each cell is the number of vectors on which the chain with the step differs from the fused values. Two more columns:
- *norm2*: the number of vectors on which the inverse with `ninv * ninv` differs from the fused values.
- *pad*: the number of padding vectors on which the linear convolution modulo `m` differs from the fused cyclic one below `n`. The lengths are `n/2+1, n/2, n/2` for *pad*, and `n/2+1, n/2, 1` (sum `n + 2`) for *padok*.

| `m-n` | crop `n/2` | clip `m/2` | square | remod 256 | halve | norm2 | pad | padok |
|---|---|---|---|---|---|---|---|---|
| 17-1 | 87 | 33 | 79 | 0 | 87 | 0 | 0 of 0 | 0 of 0 |
| 17-4 | 102 | 91 | 102 | 0 | 103 | 103 | 42 of 50 | 0 of 50 |
| 17-8 | 102 | 100 | 102 | 0 | 103 | 103 | 50 of 50 | 0 of 50 |
| 257-16 | 102 | 100 | 102 | 4 | 103 | 103 | 50 of 50 | 0 of 50 |
| 65521-8 | 102 | 100 | 102 | 100 | 103 | 103 | 50 of 50 | 0 of 50 |
| 65-4 | 102 | 95 | 102 | 0 | 103 | 103 | 49 of 50 | 0 of 50 |

Some zeros come from a step that does nothing on that instance:
- *remod 256* is the identity on residues below 256, so it never changes anything for `m ≤ 256`. For `m = 257` it changes 4 vectors, those with an intermediate residue of 256.
- For `n = 1`, `ninv = 1`, so the normalization applied twice changes nothing.
- For `n = 1`, there are no padding vectors.

The generator's statistics (`generate stats`), which also count the comparison with the step moved after, must equal those that the oracle computes from the vectors.

## Cost

These are counts of the plans as written, not of executed code, and not timings. A direct (quadratic) transform of length `n` counts as `n * n` products. There are `s` filters and `k` signals. Each formula below is proven for every `n, s, k`:

| Plan | Transforms | Pointwise products | Products, `n = 8, s = 2, k = 4` |
|---|---|---|---|
| staged, filter spectra recomputed per signal | `3 s k` | `s k n` | 24 transforms, 64 pointwise products, 1600 products |
| staged, filter spectra precomputed | `s + 2 s k` | `s k n` | 18, 64, 1216 |
| fused, `spec12` precomputed | `s + 2 k` | `(s - 1) n + k n` | 10, 40, 680 |
| direct convolution per filter | 0 | `s k n²` direct products | 512 |
| direct, filters combined first (`cconv_assoc`) | 0 | `(s - 1 + k) n²` | 320 |

All numbers agree with the prediction, and so do the predicted inequalities:
- Fused never uses more transforms or pointwise products than staged with precomputed spectra. Its transforms are equal exactly when `s = 1` (`fused_le_stagedPre`, `fused_transforms_eq_iff`).
- With direct transforms, fusion never beats direct convolution with the filters combined first (`directCombined_lt_fused`).

So the saving of fusion is real against the staged transform realization, but at these lengths and without a fast transform the cheapest realization is not a transform at all (claim `fast_transform_unproven`).

**Numerical error.** In this integer model, staged and fused are equal residues (`staged_eq_fused`), so the error is zero. Fusion of floating-point (FFT) convolutions and its error against the staged form are not studied (claim `floating_point_error_unknown`).

## Vectors and the oracle

`lake exe generate vectors` prints 1124 vectors for the six instances `(m, n, w, winv, ninv)`:
- `(17, 1, 1, 1, 1)`, `(17, 4, 4, 13, 13)`, `(17, 8, 2, 9, 15)`, `(257, 16, 249, 32, 241)`, `(65521, 8, 7669, 57490, 57331)`;
- the composite modulus `(65, 4, 57, 8, 49)`.

There are 624 case vectors and 500 padding vectors. The values come from the compiled Lean model, evaluated on lists (`runChainL`, `runPlanL`, `lconvL`, proven equal to the definitions).

`check_vectors.py` checks every value with Python integers and shares nothing with the generator:
- the cyclic convolution is the plain double loop with `(i + j) % n`, reduced modulo `m` after each stage;
- it computes no transform at all;
- it uses its own step parameters.

It requires:
- staged = `(x * h1) * h2` and fused = `x * (h1 * h2)` modulo `m`;
- every chain, every step moved after, and the normalization twice;
- the linear convolution as the double loop over `i + j < 2n`.

Result: 0 mismatches. Two copies of the vectors, each with one value changed (a fused value, a chain-crop value), must make it fail and report exactly that line.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status. The tested ones are verified against what check.sh observed (`tested-claims.txt`, with two teeth controls).

| Claim | Status |
|---|---|
| `convolution_associative`, `fusion_exact`, `normalization_once`, `chain_rewrite_exact` | proven |
| `static_counts`, `instances_admissible`, `tabulation_exact`, `negative_controls` | proven |
| `definitions_home_made` | assumed |
| `oracle_matches_vectors`, `control_counts` | tested (check.sh) |
| `three_way_padding_unproven`, `fast_transform_unproven`, `floating_point_error_unknown`, `speed_unmeasured`, `not_covered` | unknown |

## Deviations from the pre-registration

- **H5, the count of transforms.** The pre-registration stated "the number of transforms of its result is the number of maximal filter runs times two plus the number of filters". The registered statement does not define how transforms are counted. Here the count is the definition `planTransforms` (a forward and an inverse transform per spectral step, one forward transform per filter spectrum, for one signal, as in `ConvFusion.Cost`), and `planTransforms_eq` proves it equal to `2 * runs + filters` for every chain. The substantive part is `spectral_eq_runs`. The exactness of the rewrite (`fuse_run`) and "never merges across a non-filter stage", as `fuse_points` (the point steps are the non-filter steps, in order) together with `spectral_eq_runs`, are proven. No theorem states which filters' spectra each spectral step multiplies; `fuse_run` constrains it only through the values.
- **The oracle.** Section 3 said the oracle would use `pow` for transforms. The oracle computes no transform at all. It checks the transform-domain values against double-loop convolutions in the original domain, and uses `pow` only to check `w^n = 1` and `winv = w^(n-1)` for each instance.
- **Not in the pre-registration:**
  - the tabulation theorems (`ConvFusion.Tab`), needed so that the compiled generator does not recompute nested functions and its values are still those of the definitions;
  - the comparison of each chain with the step moved after the fused form (allowed by section 6 as the natural misreading).
- **Padding vectors.** The lengths of the padding vectors were not fixed in the pre-registration. They are `n/2+1, n/2, n/2` (insufficient) and `n/2+1, n/2, 1` (sum `n + 2`). There are none for `n = 1`.
- **Instances.** All six pre-registered instances were accepted by the kernel; none was replaced. `3^16 % 257 = 249`, `ninv = 241`.

Sizes against the stopping rule:

| Part | Lean lines | Guide |
|---|---|---|
| H1 to H4 (`Assoc`, `Fusion`, `Cost`, `Controls`, `Instances`) | 569 | about 600 |
| H5 (`Pipeline`) | 266 | about 300 |
| Tabulation (`Tab`) | 85 | — |

## Not proven

- The fused cyclic convolution is the linear convolution of three sequences when `la + lb + lc ≤ n + 2` (`three_way_padding_unproven`). This is only observed (padok vectors, `padding_enough`). `cconv_eq_lconv_of_padded` of `ntt-convolution` is for two sequences.
- Integer results of a chain beyond one modulus: no bound for the chain is proven.
- The forward transform of the inverse transform of an arbitrary spectrum.
- Fusion across different lengths, moduli or roots (excluded by the form of the theorems).
- Commutativity of `cconv` (not needed).
- Generated code for the fused form, its lowering, a fast transform, and any timing (`speed_unmeasured`).
- Floating-point fusion and its error.
- Negacyclic convolution and correlation.

## Searched before writing

In this repository, `cconv` occurs only in `experiments/ntt-convolution`. That experiment has no associativity, no commutativity and no forward-after-inverse identity. `experiments/transform-composition` composes compiler passes, not convolutions. The sum lemmas of `NttConvolution.Sum` (named after mathlib's `Finset` lemmas) are used, not reproven. mathlib is not used.

## Placement

One unit, `conv-fusion/package`, is proposed for `model-kernel` in `governance/units.json`. It is not placed. The reason for that destination: the unit solves one mathematical problem, the fusion of a chain of fixed-filter convolutions, together with its realization in the transform domain. It is not a shared core or shared mathematics, and no other package imports it. It requires `ntt-convolution` and, through it, `modular-arithmetic`, both model kernels, as `ntt-convolution` itself requires `modular-arithmetic`.

## Running

```
bash experiments/conv-fusion/check.sh
```

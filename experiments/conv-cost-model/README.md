# conv-cost-model

A selector among realizations of the cyclic convolution modulo `m` (and of the linear one, with
padding) for `k` signals and `s` fixed filters, proven to choose an applicable realization and to
return the values of the direct convolution, for every request, every cost function and every
input. The realizations are those of other experiments: the direct convolution, the quadratic
number-theoretic transform and the generated 8-point program `conv8` of
`experiments/ntt-convolution`, and the radix-2 transform of `experiments/radix2-fft`. Two static
cost models rank them; which one is fastest is a separate claim, measured once on one CPU.

The question, the hypotheses, the predictions and the stopping rule were fixed before any code
in [PREREGISTRATION.md](PREREGISTRATION.md); the deviations are listed below.

Everything computed is a residue modulo `m`: no floating point occurs, and every realization
returns the same residues, so they are compared by equality.

## What is proven and what is not

| Kind | What |
|---|---|
| Proven (every request, cost function and input) | the selected candidate is applicable and returns the direct convolution, filter after filter, modulo `m`, on every index of the result; its modelled cost is at most that of every applicable candidate; direct convolution is the fallback |
| Proven | with enough padding, a chain of cyclic convolutions of any number of filters is the chain of linear ones; the closed forms of the costs and the model crossovers |
| Proven (single cases, kernel) | the negative controls below |
| Tested | the vectors against an independent oracle; the hand-written Rust against the vectors; four Rust mutants caught |
| Assumed | that the weights of `costOps` describe a machine; that the definitions are the usual ones |
| Measured, one machine | the timings and crossovers below: "on this machine", never proven |
| Not proven here | that combining the filters first, or the fused forms, return the reference (they need `experiments/conv-fusion`, not a dependency); they are costed and measured only |

## Design

**Reused, not redefined.** `ntt`, `intt`, `cconv`, `lconv`, `Admissible`, `sum`, `Accepts`,
`convProg` and their theorems are those of `NttConvolution`; `fft`, `ifft`, `butterflies`,
`fftConv_cconv`, `turns_inv_of_admissible` and `lconv_crop` those of `Radix2Fft`, both required by
Lake path dependencies. No mathlib, and `Evidentc/` is not changed.

**Requests** (`ConvCostModel.Select`). A request has a modulus `m`, a kind (`cyclic n`, or
`linear la` for a signal of length `la`), the declared lengths `l_i` of the filters (a filter is
read below its length, `trunc`), the number of signals `k` (read by the costs only) and a list of
parameter sets `(n, w, winv, ninv)`. The reference `ref` is the chain of `cconv n`, or of
`lconv L` with `L = la + Σ (l_i - 1)`, filter after filter, reduced modulo `m` at the end.

**Candidates of the selector.**

| Candidate | Realization | Applicable when |
|---|---|---|
| `direct` | the reference | always |
| `nttStaged p` | per filter: `ntt`, pointwise product with the filter's spectrum, `intt` | `1 < m`, `Admissible m n w ninv`, `winv = w^(n-1)` mod `m`, and the length: `n` of a cyclic request, or `la + Σ (l_i - 1) ≤ n` with all lengths at least 1 for a linear one |
| `radix2Staged p` | the same with `fft`, `ifft` of length `2^lg2 n` | the same, and `n` a power of two |
| `conv8 p` | the generated `conv8`, once per filter, on the residues | a cyclic request of length 8 and `Accepts m w winv ninv` (which includes `m ≤ 2^16`) |

`applicableB` evaluates these conditions; `admissibleB` evaluates `Admissible` with modular
exponentiation by squaring (`powMod`), so that it runs on large moduli.

**Selector.** `select r cost`: the candidates in the order `direct`, then for each parameter set
`nttStaged`, `radix2Staged`, `conv8`; those that `applicableB` accepts; the first of least cost.
`selectNoFilter` is the same without the filter (a negative control).

**Cost plans and models** (`ConvCostModel.Cost`). The plans are the four candidates and three
plans that are costed only: `directCombined` (the filters convolved together once, then one
convolution per signal), `nttFused` and `radix2Fused` (the product of the filter spectra once,
then one transform pair per signal). `planCost W spectra r plan` counts, with weights `W`:

- a direct convolution of a sequence of length `a` by a filter of length `l` as `a * min l c`
  product terms, `c` the length of the result; its result has length `min c (a + min l c - 1)`;
- a quadratic transform of length `n` as `n * n` (the factor `1/n` folded into the inverse's
  constants, as ntt-convolution's `invC`), a radix-2 transform as `butterflies (lg2 n)`, a
  pointwise product as `n`, the factor `1/n` of the radix-2 inverse as `n`, a call of `conv8`
  as 1;
- the precomputation (filter spectra, product spectrum, combined filter) once, the per-signal
  work `k` times; with `spectra = false` the `s` transforms of the filters are dropped (the
  mutant model).

`wMul` = products only (1, 1, 1, 1, 1, 200 per `conv8`); `wOps` = operations (a product term 3,
a quadratic transform `3 n^2`, a butterfly 9, a pointwise product 2, the factor `1/n` 2 per
element, 592 per `conv8`). The 200 products and 592 operations of `conv8` are its
`Evidentc.Cost` counts, which the generator checks. Workspace (spectra, combined filter,
twiddles) is counted by `workspace` and printed with the costs; it is not ranked.

For full-length filters of a cyclic request (`full_costs`):

| Plan | costed as (weights `W`) |
|---|---|
| `direct` | `W.term * k * (s n^2)` |
| `directCombined` | `W.term ((s - 1) n^2) + W.term k n^2` |
| `nttStaged` | `s T + k s (2 T + W.point n)`, `T = W.quad n^2` |
| `nttFused` | `s T + (s - 1) W.point n + k (2 T + W.point n)` |
| `radix2Staged` | `s B + k s (2 B + W.point n + W.ninv n)`, `B = W.bfly butterflies (lg2 n)` |
| `radix2Fused` | `s B + (s - 1) W.point n + k (2 B + W.point n + W.ninv n)` |
| `conv8` | `W.conv8 s k` |

**Evaluation by the generator** (`ConvCostModel.Eval`). Compiled code would recompute a step of a
chain at every index it is read at, so the generator evaluates each candidate on arrays
(`runA`, `refA`: each intermediate result and each spectrum once); `runA_eq` and `refA_eq` prove
these have the values of `run` and `ref`.

## Theorems

`lake env lean Axioms.lean` lists 54 names: 49 of this package, and 5 of `NttConvolution` and
`Radix2Fft` that the claims name. Each depends on axioms among `propext`, `Classical.choice` and
`Quot.sound` only, which check.sh checks (`scripts/check-axioms.py`).

| Theorem | Statement |
|---|---|
| `select_sound` | for every request `r`, cost function, filters `hs`, signal `x` and `k < r.outLen`: `run r (select r cost) hs x k = ref r hs x k` |
| `select_applicable`, `applicableB_iff`, `admissibleB_iff`, `powMod_eq` | the selected candidate satisfies `Applicable`; the Boolean checks are the conditions |
| `run_sound` | `Applicable r c` → `run r c hs x k = ref r hs x k` for every `k < r.outLen` |
| `nttStep_eq`, `fftStep_eq`, `conv8Step_eq`, `chainWith_mod`, `chain_sound`, `cconv_mod_congr` | each step is the cyclic convolution modulo `m` below its length (from `intt_mul_ntt`, `fftConv_cconv`, `convProg_cconv`), and so is a chain of them |
| `chain_cconv_lconv`, `lconv_extend` | signal zero from `la ≥ 1`, filters of lengths `l_i ≥ 1`, `la + Σ (l_i - 1) ≤ L ≤ n`: the chain of `cconv n` equals the chain of `lconv L` on every index, for any number of filters |
| `select_le`, `argminFirst_le`, `argminFirst_mem` | the selected candidate's cost is at most that of `direct` and of every applicable candidate |
| `select_fallback` | `direct` is always applicable, and is selected when no other candidate is |
| `full_costs`, `terms_full` | the closed forms of the table above, for every `n, s ≥ 1, k` and weights |
| `combined_le_direct` | `s, k ≥ 1`: combining first never costs more than direct convolution per filter |
| `combined_lt_quad` | `W.term ≤ W.quad`, `1 ≤ W.quad`, `n, s, k ≥ 1`: `nttFused` and `nttStaged` cost more than combining first (both models) |
| `crossover_ops`, `crossover_mul`, `crossover_numbers` | `s = 2`, `k ∈ {1, 16}`, `n = 2^t`, `1 ≤ t ≤ 12`: `radix2Fused` costs less than `directCombined` exactly when `n ≥ 16` (`costOps`) and `n ≥ 4` (`costMul`); the pre-registered numbers |
| `small_filter_direct` | linear, one filter of length 3, `k = 16`, `la = 2^j` (`4 ≤ j ≤ 12`), transforms of length `2 la`: `direct` costs less than every transform plan and no more than combining, both models |
| `runA_eq`, `refA_eq`, `chainArr_val`, `chainArr_eq`, `chainWith_tab`, `fft_congr`, `*_reads` | the generator's evaluation has the values of the definitions |

## Negative controls

Decided by the kernel (`ConvCostModel.Controls`, `decide +kernel`):

| Control | What happens |
|---|---|
| length not a power of two (`length_not_power_of_two`) | length 12 modulo 65521, root `53059`: `nttStaged` applicable, `radix2Staged` and `conv8` not |
| root not admissible (`root_not_admissible`) | length 16 modulo 65521 with `7669` (order 8): no transform candidate applicable; `select` returns `direct` by `costOps` and `costMul` |
| insufficient padding (`padding_insufficient`) | linear, lengths 5 and 5, transforms of length 8: none applicable; lengths 5 and 4: `nttStaged` and `radix2Staged` applicable, `conv8` not (linear) |
| modulus bound of generated code (`generated_modulus_bound`) | length 8 modulo 998244353, admissible: `conv8` not applicable, the transforms are |
| mutant selector (`mutant_selector`) | length 16 modulo 65521 with `7669`, one filter, `k = 1`: `selectNoFilter` by `costMul` returns `radix2Staged` (128 against 256 for `direct`), whose value at index 2 for the filter and signal `δ₁` is `0` where the reference is `1`; `select` returns `direct` |
| mutant cost model, plans (`mutant_cost_plans`, pre-registered case) | cyclic 8 modulo 998244353, `s = 2`, `k = 2`, `costOps`: `directCombined` 576, `nttStaged` 1984, `nttFused` 1200, `radix2Staged` 1208, `radix2Fused` 728, `conv8` 2368, `direct` 768: the cheapest plan is `directCombined`; without the filter spectra `radix2Fused` (512) |
| mutant cost model, selector (`mutant_cost_select`) | cyclic 16 modulo 65521, `s = 1`, `k = 1`: `select` by `costOps` returns `direct` (768 against 928); without the filter spectra `radix2Staged` (640) |

Each is one case: it shows that a condition or a term is used, not how often.

check.sh adds four mutants of `bench_cpu.rs`, each caught by the vectors: a twiddle of the
radix-2 transform changed, the bit-reversal permutation removed, the factor `1/n` of the radix-2
inverse dropped, the combined filter computed with one filter missing. The oracle is checked by
three copies of the vectors, one with a value of a run line changed, one with the `costOps` of a
cost line changed and one with a selection changed, each reported on exactly its line, and by a
fourth copy with one cost line deleted, reported for exactly its request.

## Vectors and oracle

`lake exe generate vectors` prints 312 requests: moduli 65521 (lengths 2, 4, 8, 12, 16), 17
(2, 4, 8, 16) and 998244353 (2 to 64), each with every parameter set of its modulus; cyclic
requests of every length with 1 to 3 filters of full or half length and `k ∈ {1, 2, 16}`; linear
requests `(la, lens)` = (3, [2]), (5, [4]), (5, [5]), (4, [3, 2]), (6, [3, 3]), (10, [4, 4]),
(20, [10, 5, 3]) with `k ∈ {1, 16}`. For each: the applicability of every candidate, the costs of
every plan in the three models, the selections, the mutant selection, and, for `k = 1`, the
values of every applicable candidate on the zero, all-ones and all-`(m - 1)` signals, the deltas
up to the length 16 and 10 pseudo-random signals (4 above the length 16): 7335 run lines. The
generator fails unless every applicable candidate returns the reference on every input.

`check_vectors.py` recomputes everything with Python integers and shares nothing with the
generator: its own admissibility with `pow`, its own costs, its own selection, and the
convolutions as plain loops. It also checks that each request has exactly one `app` line per
candidate, one `cost` line per plan, one `select` line per model and one `select-nofilter` line.
Result: 0 mismatches. Selections by `costOps`: `direct` 276,
`radix2Staged` 36; by `costMul`: `direct` 204, `radix2Staged` 108. The quadratic route and `conv8`
are never selected.

`bench_cpu.rs check` runs the hand-written Rust plans (direct, combined first, quadratic and
radix-2, staged and fused, over `u64` with the modulus a const generic) and the emitted `conv8`
on the 2304 direct run lines: 15334 evaluations, 0 mismatches.

## Measurements (one run, this machine only)

`bench.sh`, by hand, 2026-12-06: rustc 1.97.0 with `-C opt-level=3`, CPU "Intel(R) Xeon(R)
Processor" (as `/proc/cpuinfo` names it), x86_64 Linux 6.18.44, 4 logical CPUs, a general
virtual machine that was not dedicated (no CPU pinning or frequency control). Each configuration:
one untimed run, then 31 timed runs interleaved across the plans, each repeating the whole
request (precomputation once, then the `k` signals) for at least 5 ms. `records/runs.json` has
the minimum, quartiles, median and maximum of every plan; `records/timing.json` the values the
manifest states.

**P1 (crossover, cyclic, `s = 2`, modulo 998244353).** Median ns per request, and the range
`[min, max]` where it decides:

| `n` | `k = 1`: combined | `k = 1`: radix-2 fused | `k = 16`: combined | `k = 16`: radix-2 fused |
|---:|---:|---:|---:|---:|
| 4 | 111 [110, 115] | 285 [283, 290] | 1148 [1048, 1250] | 1691 [1524, 1910] |
| 8 | 240 [234, 449] | 378 [368, 636] | 2164 [2073, 3377] | 2196 [2137, 3417] |
| 16 | 722 [707, 1496] | 583 [566, 957] | 6446 [6213, 6620] | 3876 [3801, 4218] |
| 32 | 2856 [2820, 2886] | 1046 [1038, 1059] | 24688 | 7617 |
| 2048 | 8966508 | 127443 | 75182853 | 839134 |

Read as pre-registered (separated: the ranges do not overlap): `k = 1`, `n_lo = 4`, `n_hi = 32`;
`k = 16`, `n_lo = 4`, `n_hi = 16`. **P1 is not decided** for either `k`: the pre-registration
supports it when `n_lo ≥ 8` and `n_hi ≤ 32`, and at `n = 8` the ranges overlap because of slow
outlier runs (maxima 449 and 636 for `k = 1`). The crossover lies in `(4, 32]` (`k = 1`) and
`(4, 16]` (`k = 16`) on this machine. Not pre-registered: by the medians alone, the radix-2 plan
is faster from `n = 16` on for both `k`, which is the `costOps` crossover.

**P2 (which model).** Not decided, as P1: `costOps` (16) lies in both intervals; `costMul` (4) is
outside them (`n_lo = 4`: combining is separated and faster at 4), but whether the crossover is at
8, within one power of two of 4, is not decided. Its refutation condition (`n_hi ≤ 8`) is not met.

**P3 (quadratic transforms).** Supported: at no measured `n ≤ 512` is `nttStaged` or `nttFused`
separated and faster than combining first, for `k = 1` and `k = 16`.

**P4 (small filter).** Supported: for one filter of length 3 and 16 signals of length `la` from 16
to 2048, `direct` is separated and faster than `radix2Fused` at every `la` (for example 41895 ns
against 330920 ns at `la = 512`).

**P5 (generated code).** Supported: at `n = 8` modulo 65521, `s = 2`, `k = 16`, the emitted
`conv8` called `s k` times takes 5308 ns [5215, 7624], combining first 2246 ns [2198, 2932].

These are one run of hand-written and generated functions on one machine; they say nothing about
other machines, compilers or targets, and none of them is a proven claim.

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the
tested ones are verified against what check.sh observed and what bench.sh recorded
(`tested-claims.txt`).

| Claim | Status |
|---|---|
| `selector_sound`, `selector_least_modelled_cost`, `selector_fallback`, `linear_chain_padding` | proven |
| `cost_closed_forms`, `model_crossovers`, `evaluation_exact`, `negative_controls` | proven |
| `definitions_home_made`, `cost_weights_chosen` | assumed |
| `oracle_matches_vectors`, `cpu_matches_vectors`, `cpu_mutants`, `cpu_timing` | tested |
| `conv_fusion_not_proven_here`, `not_covered` | unknown |

## Not proven

- That combining the filters first and the fused forms return the reference: they need the
  associativity and fusion theorems of `experiments/conv-fusion`, which is not a dependency
  (`conv_fusion_not_proven_here`). They are costed and measured only, as pre-registered for
  that case.
- That ties go to the earlier candidate (tested by the oracle only).
- That the hand-written Rust and the iterative radix-2 network compute the definitions (tested
  only), and any statement of speed beyond the recorded run.
- GPU execution and data transfer, floating point and error requirements, separable
  convolution, radices other than 2, generated code for lengths other than 8, weights fitted to
  timings, workspace limits as an applicability condition.

## Stopping rule

Lines counted with `wc -l` on whole modules. H1 to H4, H6 and H7 with the controls
(`Select.lean` 396, `Cost.lean` 274, `Controls.lean` 97): 767 lines, against the guide of about
850 and the stop at 1400. H5 (`chain_cconv_lconv`, `lconv_extend` in `Chain.lean`, 158 lines in
all with the chains and tabulation): under its stop at 300. The `conv8` case of H2 (`conv8Step_eq`,
`conv8Step_reads`) under its stop at 250. Not counted in the pre-registration: `Eval.lean`
(146 lines), the evaluation by the generator. Every Lean process of check.sh runs under a bound
of 3 GiB of resident memory (`scripts/lean-mem.py`).

## Deviations from the pre-registration

- Section 3 says "Implementation starts after radix2-fft is merged." It did not wait: the
  radix2-fft branch (commit e99cae7, pull request #437), not yet on main, was merged into this
  branch as 5e5229b, and the implementation was built on it. Once #437 is on main, main will be
  merged into this branch, so that the diff against main is this experiment only.
- conv-fusion is not merged, so the rule of section 3 applies: `directCombined`, `nttFused` and
  `radix2Fused` are not candidates of the selector; the candidates are `direct`, `nttStaged`,
  `radix2Staged` (in place of `radix2Fused`) and `conv8`.
- `mutant_selector` uses `costMul` with `s = 1`, `k = 1`, not `costOps` with `s = 2`, `k = 16`:
  with `costOps` and without the filter, `conv8` (inapplicable at length 16) is cheaper than the
  radix-2 route, so the control would show `conv8`, not the inadmissible root. The pre-registered
  mutant cost case is kept on the plans (`mutant_cost_plans`, where `radix2Fused` is a plan), and a
  case on the selector is added (`mutant_cost_select`).
- The tie rule of H4 ("the first of least cost") is tested, not proven.
- Run lines of the quadratic route are printed up to the length 16 only, and 4 random signals
  instead of 10 above the length 16: the model's `ntt` computes `w ^ (j * k)` as a natural number
  before reducing it, which made the generator run for more than 30 minutes at the length 64
  modulo 998244353. Its applicability and costs are printed at every length.
- The vector set is not the pre-registered one in detail: section 10 gives the lengths 2 to 16
  for `m = 17`, while the generator (`moduli` in `Main.lean`) uses only 2, 4, 8 and 16 (and for
  `m = 65521` 2, 4, 8, 12 and 16, as section 10 gives); the cyclic requests use full and
  half-length filters, and `k ∈ {1, 2, 16}` for the costs, with runs for `k = 1` (the values do
  not depend on `k`).
- In the measurements, the linear configuration (P4) times the radix-2 plans and the direct ones,
  not the quadratic ones, and goes up to `la = 2048`, as section 9 said (`4 ≤ j ≤ 11`); the model
  theorem covers `j ≤ 12`.
- The summary of the record was recomputed from the same log after the run, with no new timing:
  two keys for P2 written by a first summary were removed (P2 is read in this README), and the
  median crossover, which is not pre-registered, was added. The host string keeps the kernel
  version without its build suffix.
- The rustc version of check.sh is not part of the tested claims (a CI image may have another).
- Added beyond the pre-registration: `Eval.lean` (the generator's evaluation, proven), the
  workspace counts, and `combined_le_direct`.

## Searched before writing

See section 2 of the pre-registration. In addition, no experiment of this repository defines a
modular exponentiation with a proof usable by the kernel, a structural `log2`, or a chain of
convolutions with declared filter lengths; `Nat.log2` of Lean core is defined by well-founded
recursion, which the kernel does not evaluate in `decide`, so `lg2` is written here.

## Placement

One unit, `conv-cost-model/package`, is proposed for `model-kernel` in `governance/units.json`.
It is not placed. The reason: it solves one problem, the choice among realizations of the
convolution modulo `m`, with their proven equivalence; it requires model kernels
(`radix2-fft`, `ntt-convolution`, through them `modular-arithmetic`), and nothing requires it.

## Running

```
bash experiments/conv-cost-model/check.sh
bash experiments/conv-cost-model/bench.sh   # by hand: the timings, records/*.json
```

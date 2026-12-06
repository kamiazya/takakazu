# conv-fusion: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria, the negative controls, the cost
prediction and the stopping rule, so that the results in `README.md` can be read against it.
It is not updated as the experiment changes; a later deviation is recorded in `README.md` with
its reason.

## 1. Question

`experiments/ntt-convolution` realizes one cyclic convolution modulo `m` through the direct
number-theoretic transform: a forward transform of each operand, a pointwise product, an
inverse transform. Each such operation returns to the original domain. A chain of two
convolutions with fixed filters, `(x ⊛ h1) ⊛ h2`, realized operation by operation, therefore
performs an inverse transform immediately followed by a forward transform of the same values.

Under which stated conditions may the chain stay in the transformed domain, with one forward
transform of the signal, one pointwise product by a precomputed spectrum `H12 = H1 · H2`, and
one inverse transform, and return exactly the residues of the staged computation? Which steps
between the stages make that fusion wrong, shown by a proven counterexample each? And what does
the fusion save, counted, for `k` signals with the same fixed filters, compared with the staged
realization and with direct convolution?

## 2. Check of existing lemmas (done before writing this document)

Searched: every `.lean` file under `experiments/` for `cconv` and for associativity or
commutativity lemmas about it. `cconv` occurs only in `experiments/ntt-convolution`
(`NttConvolution/Transform.lean`, `Kernel.lean`, `Controls.lean`, `Axioms.lean`, `Main.lean`).

Result: that package proves `cconv_eq`, `cconv_le`, `ntt_cconv` (convolution theorem),
`intt_ntt` (inverse after forward is the identity modulo `m` on indices below `n`),
`intt_mul_ntt`, `conv_exact`, `cconv_eq_lconv` and `cconv_eq_lconv_of_padded`, with the sum
lemmas `sum_congr`, `sum_mod_congr`, `sum_add`, `mul_sum`, `sum_mul`, `sum_const`, `sum_comm`,
`sum_ite_eq`, `sum_le`, and `ntt_congr`, `intt_congr`, `ntt_lt`, `mul_mod_congr_left`,
`mul_mod_congr_right`. It proves **no associativity and no commutativity of `cconv`**, and no
forward-after-inverse identity (`ntt` of `intt` of an arbitrary spectrum). `modular-arithmetic`
has no convolution. `experiments/transform-composition` composes compiler passes, not
convolutions, and is not used.

So associativity is proven here, from the existing sum lemmas; all the lemmas listed above are
used where they apply and none is reproven. `ntt`, `intt`, `cconv`, `lconv`, `Admissible` and
`sum` are imported from `NttConvolution`, not redefined.

## 3. Scope

- New experiment `experiments/conv-fusion`, a Lake package that requires
  `experiments/ntt-convolution` by a path dependency (as `ntt-convolution` requires
  `modular-arithmetic`), and through it evidentc. No mathlib. Nothing outside
  `experiments/conv-fusion` changes, except one unit appended to `governance/units.json`:
  `conv-fusion/package`, proposed for `model-kernel` (one mathematical problem, the fusion of a
  chain of fixed-filter convolutions, and its realization; it is not a shared core and adds
  nothing that another package must import). It is proposed, not placed.
- The model only: no generated Rust or WGSL kernel in this slice, so no lowering fidelity is
  claimed. Values are residues modulo `m` (natural numbers); there is no floating point.
- Vectors are produced by the Lean model (`lake exe generate vectors`) and checked by an
  independent Python oracle (`check_vectors.py`, Python integers, the double loop over
  `a[i] * b[j]`, `pow` for transforms; it imports nothing from the generator).

## 4. Definitions (new, home-made)

With `X i = ntt m n w x i` and likewise `H1`, `H2`:

| Name | Meaning |
|---|---|
| `stage m n w winv ninv y H` | one operation that returns to the original domain: `intt m n winv ninv (fun i => ntt m n w y i * H i % m)` |
| `staged ... x h1 h2` | `stage (stage x H1) H2`: forward, product, inverse, forward, product, inverse |
| `spec12 ... h1 h2` | the precomputed spectrum `fun i => H1 i * H2 i % m` |
| `fused ... x h1 h2` | `intt m n winv ninv (fun i => X i * spec12 h1 h2 i % m)`: one forward, one inverse |
| an operator form (optional, H5) | a list of stages (`filter h`, `crop c`, `clip b`, `square`, `remod m'`, `halve`), its staged evaluation, and a rewrite that merges each maximal run of consecutive `filter` stages into one |

## 5. Hypotheses

The parameters are those of `ntt-convolution`: `Admissible m n w ninv` and
`winv % m = w^(n-1) % m`. **Compatibility is a hypothesis of every fusion theorem by its form:
both stages use the same length `n`, the same modulus `m`, the same root `w` and the same
`winv`, `ninv`.** Results are stated on indices `k < n`.

- **H1 (associativity, exact).** For every `n`, every `a b c` and `k < n`:
  `cconv n (cconv n a b) c k = cconv n a (cconv n b c) k` over the natural numbers (no
  modulus), and hence modulo every `m`. Commutativity `cconv n a b k = cconv n b a k` is proven
  only if a later proof needs it.
- **H2 (transform-domain fusion).** For admissible parameters of every length and modulus:
  `staged x h1 h2 k = fused x h1 h2 k` (one forward and one inverse transform replace two of
  each), and both equal `cconv n (cconv n x h1) h2 k % m = cconv n x (cconv n h1 h2) k % m`.
  The step that removes the inverse-then-forward pair is proven from `intt_ntt`, `ntt_congr`
  and `ntt_cconv`, because the intermediate spectrum is the transform of a signal; a general
  `ntt (intt X) = X` for arbitrary `X` is not needed and not claimed.
- **H3 (normalization).** The factor `1/n` (`ninv`) is applied once, by the single inverse
  transform of the fused form; the staged form applies it once per stage, which is correct
  there because each stage has its own inverse transform. Applying it once per fused stage
  (an inverse with `ninv * ninv`) returns `ninv * fused x h1 h2 k % m`, proven for every
  admissible instance, and differs from `fused` on a stated input unless `n % m = 1`
  (concrete control).
- **H4 (amortization).** For `k` signals and fixed filters, `spec12` is computed once and
  reused; the fused result for each signal is that of H2. The cost counts of section 7 are
  proven as closed forms of a counting function if cheap (by `rfl`/`omega`/induction), else
  computed by the generator and checked.
- **H5 (optional, operator form).** The merging rewrite preserves the staged evaluation of
  every list of stages (on indices `k < n`, modulo `m`), never merges across a non-filter
  stage, and the number of transforms of its result is the number of maximal filter runs
  times two plus the number of filters. This is meant to connect later to a linear
  shift-invariance verdict; it depends on no other experiment's code. Dropped if it exceeds
  the stopping rule; its absence is then recorded.

## 6. Rejected fusions (negative controls)

Each is a theorem decided by the kernel (`decide +kernel`) on a stated input at
`m = 65521, n = 8, w = 7669, ninv = 57331` (the instance of `ntt-convolution`), stating the
values of both sides, and showing that the staged result with the step between the two stages
differs from the fused result (`fused x h1 h2`, or the step moved after the fused chain where
that is the natural misreading). Expected outcome for every one: **they differ on at least
one index**. Exact values are recorded in `README.md` after the run.

1. **Crop**: keep indices `< 4` of the first stage's output, zero the rest. Input
   `x = (1, 2, 3, 4, 5, 6, 7, 8)`, `h1 = h2 = (1, 1, 0, 0, 0, 0, 0, 0)`.
2. **Clip**: `min(y, 15)` after the first stage. Input `x` all `10`, `h1 = h2 = (1, 1, 0, …)`
   (first stage output `20` everywhere).
3. **Insufficient padding for an intended linear convolution**: intended result
   `lconv 16 (lconv 16 x h1) h2` (three sequences of lengths `4, 4, 3`, total `4 + 4 + 3 > 8 +
   2`); the fused cyclic result at `n = 8` wraps and differs. Positive twin: lengths `4, 3, 3`
   (`= 8 + 2`) agree on every index.
4. **Nonlinear step**: pointwise square modulo `m` after the first stage. Input
   `x = (1, 2, 0, …)`, `h1 = h2 = (1, 1, 0, …)`.
5. **Reduction to a different modulus**: the first stage's residues reduced modulo `256`
   (narrowing to a byte) before the second stage. Input with a first-stage coefficient
   `≥ 256`: `x` all `200`, `h1 = h2 = (1, 1, 0, …)`.
6. **Integer rounding**: floor halving `y / 2` after the first stage (a fixed-point rescale).
   Input `x = (1, 0, …)`, `h1 = h2 = (1, 1, 0, …)` (an odd intermediate coefficient).
7. **Normalization per stage** (H3): `ninv * ninv` on the fused inverse. Input
   `x = (1, 0, …)`, `h1 = h2 = (1, 0, …)`.

Vectors also **count** the controls: for each step and each instance in section 8, the number
of sampled inputs on which the step changes the result. These counts are sampled
observations, not guarantees, and say nothing about inputs not sampled.

## 7. Cost prediction (static counts, no timing)

Units: a direct (quadratic) transform of length `n` costs `n^2` products and is counted as one
transform; a pointwise product of two spectra costs `n` products. `s` filters, `k` signals:

| Realization | Transforms | Pointwise products |
|---|---|---|
| staged, filter spectra recomputed per call | `3 s k` (`2 s k` forward, `s k` inverse) | `s k n` |
| staged, filter spectra precomputed | `s + 2 s k` | `s k n` |
| fused, `spec12` precomputed | `s + 2 k` | `(s - 1) n + k n` |
| direct convolution, per stage | `0` | `s k n^2` (direct products) |
| direct, filters combined by H1 first | `0` | `(s - 1) n^2 + k n^2` |

Predicted numbers for `s = 2, n = 8`: per signal, fused saves one forward and one inverse
transform. For `k = 4`: staged recomputed `24` transforms and `64` pointwise products;
staged precomputed `18` and `64`; fused `10` and `40`. In products with quadratic transforms:
`1600`, `1216`, `680`; direct per stage `512`; direct with combined filters `320`.

Prediction stated in advance: fused uses at most the transforms and pointwise products of the
staged precomputed form for every `s ≥ 1, k ≥ 1`, with equality of transforms exactly when
`s = 1`. With quadratic transforms, transform-domain fusion is **not** cheaper than direct
convolution with filters combined by associativity, for any `s, k, n ≥ 1`; a saving over
direct computation would need a fast transform, which is not defined or proven here.

## 8. Instances for vectors

Each instance is checked admissible by the kernel in Lean before use:
`m = 17, n = 1, w = 1, ninv = 1`; `m = 17, n = 4, w = 4, ninv = 13`;
`m = 17, n = 8, w = 2, ninv = 15`; `m = 257, n = 16, w = 3^16 % 257`, its `ninv`;
`m = 65521, n = 8, w = 7669, ninv = 57331`; and the composite modulus
`m = 65 = 5 * 13, n = 4, w = 57, ninv = 49` (expected admissible since `57` has order 4
modulo `5` and modulo `13`; if the kernel refuses it, that is recorded, not hidden). If an
instance is refused it is reported and replaced by none.

## 9. Acceptance criteria

- H1–H4 (and H5 if kept): theorems for every admissible instance and every input, listed in
  `Axioms.lean`, depending on `propext`, `Classical.choice` and `Quot.sound` only (no
  `native_decide`, no `Lean.ofReduceBool`), checked by `check.sh` through
  `scripts/check-axioms.py`.
- Every control of section 6 is a kernel-decided theorem stating both values.
- `check.sh` runs the generator and the oracle; the oracle must report zero mismatches on the
  vectors, and two copies of the vectors with one result changed must make it fail and name
  the changed line. The control counts are reported by the oracle.
- The manifest lists each claim with status proven, tested, assumed or unknown; the tested
  ones are verified with `scripts/tested-claims.py`, including its teeth control.
  `scripts/lint-experiments.py --strict` passes.

## 10. Stopping rule

Proof-size guide: H1 about 100 lines, H2 and H3 about 100 lines together, controls about 100,
counts about 60, H5 up to about 250. If the Lean of H1–H4 exceeds about 600 lines, or H5
exceeds about 300, the excess part is stopped: what is proven stays, the unproven statement
is recorded as unknown in the manifest and `README.md`, and nothing is weakened to fit. A
refuted hypothesis stays refuted and is reported as such.

## 11. Out of scope (stated as unknown or not claimed)

- Floating-point transforms and their rounding error (claimed unknown); the error of the
  integer model is zero by H2, as residues modulo `m`.
- Recovering integers from residues beyond `conv_exact` of `ntt-convolution` (the combined
  bound for a chain is not proven here).
- Fast (butterfly) transforms, generated code, measured performance on any target.
- Fusion across different lengths, moduli or roots, other than as excluded by the form of the
  theorems; reconstruction from several moduli; negacyclic convolution; correlation.
- That the operator form is the one a later linear shift-invariance check will use.

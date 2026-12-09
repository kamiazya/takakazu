# separable-conv: pre-registration

This document was written before any definition, proof, script or code of the experiment it
describes, and is committed alone. It fixes the question, the definitions, the hypotheses, the
predictions, the controls, what would refute each hypothesis, the stopping rule and the records,
so that the results in `README.md` can be read against it. It is not updated as the work changes;
a later deviation is recorded in `README.md` with its reason. The skeleton of the experiment
(`scripts/new-experiment.py separable-conv`, library `SeparableConv`) and its unit file
`governance/units/separable-conv/package.json` are committed after this document, not with it.
Line numbers cited as `path:line` are those of the main branch at 191a3b8.

Notation: **kernel-decided** means proven by `decide` or `rfl` in the Lean kernel; it excludes
`#guard` (which is evaluated by the compiled program, not checked by the kernel) and
`native_decide` (`Lean.ofReduceBool`), which is not used anywhere in the experiment. The word is
used in this sense only. **Prediction (made now)** marks a prediction made in this document,
before any definition or measurement. `K`, `u`, `v` are functions `Nat → Int` (or
`Nat → Nat → Int` for `K`) read below their declared sizes; `u ⊗ v` is the outer product,
`(u ⊗ v) p q = u p * v q`.

## 1. Question

Issue #210 (separable and low-rank operators have no verified realization, so multidimensional
operations pay the full direct cost; part of #201, related to #85): a two-dimensional convolution
with a `k1 × k2` kernel costs `k1 * k2` products per output when computed directly. When the
kernel is an outer product `u ⊗ v` of a column `u` and a row `v` (rank one), the same values can
be computed by two one-dimensional passes, `k1 + k2` products per output. Nothing in the
repository states when this is allowed, checks it, or counts it: `experiments/conv-cost-model`
lists separable convolution as not covered (`experiments/conv-cost-model/README.md:233-234`), and
`experiments/lsi-witness` lists separability and several dimensions as not attempted
(`experiments/lsi-witness/README.md:116`).

This experiment asks: can a kernel be accepted as separable by a small checker that is proven
sound, so that an accepted certificate `(u, v)` guarantees that the separable computation returns
exactly the direct two-dimensional convolution for every input, under both boundary conventions
fixed below; can the search for a certificate (the finder) be kept outside the trusted part, with
its completeness on rank-one integer kernels stated and tested separately; does every
non-separable kernel get rejected whatever certificate is offered; how many operations do the two
forms take, including the one-off work on the kernel and the intermediate storage, and does the
cost model of `experiments/conv-cost-model` predict those counts; and do generated `u32` programs
of both forms return the same words on every input, overflow included?

Out of scope: low-rank approximation (decision 1); floating point; the "valid" (cropped)
boundary convention and mixed conventions (cyclic along one axis, linear along the other); more
than two dimensions; transform (NTT or FFT) realizations of the two-dimensional convolution; any
timing; any change to `Evidentc/`, `std/` or another experiment.

### 1.1 Decisions of the maintainer reflected here

Three questions were settled before writing. Each is stated with the answer chosen.

1. Scope of the first experiment. Question: does the first experiment of #210 cover exact
   separability only, or also low-rank approximation (singular value decomposition, the
   Eckart–Young–Mirsky theorem, an error bound in a norm)? Answer: exact separability only: a
   kernel factored as the outer product of a column and a row (rank one), accepted by a
   certificate checker. Low-rank approximation is a separate, later experiment, not this one
   (section 8 lists what is left to it).
2. Type of the numbers. Question: which numbers do the kernel, the input and the output take?
   Answer: integers. At review the maintainer settled the reading: `Int` from the first
   experiment, so that Sobel and difference kernels are included (also the plain reading of
   "integers"); words two's complement. The model is over `Int`; the generated programs are over
   `u32` words (`BitVec 32`, as `experiments/ntt-convolution/NttConvolution/Kernel.lean:71-77`)
   read as two's complement, with wrapping arithmetic (section 3.5). ntt-convolution's model is
   over the natural numbers `Nat` (its `sum`, `cconv` and `lconv`,
   `experiments/ntt-convolution/NttConvolution/Sum.lean:20`,
   `experiments/ntt-convolution/NttConvolution/Transform.lean:209`, `:214`), so those are not
   reused for values here (section 2).
3. What is compared. Question: which realizations are compared, and against what prediction?
   Answer: the direct two-dimensional convolution and the separable form (two one-dimensional
   passes), and, for both, the prediction of the cost model of `experiments/conv-cost-model`
   (section 3.4, H4).

### 1.2 Choices made by this document, not by the maintainer

These are fixed now so that the hypotheses can be stated; none of them is a decision of the
maintainer, and each may be questioned at review before work starts.

- Boundary conventions: cyclic along both axes, in the form of `cconv` of ntt-convolution and as
  the whole of `experiments/conv-fusion`; and full linear (zero-padded) along both axes, in the
  form of `lconv` of ntt-convolution. Both are written here over `Int` (section 3.2). Not "valid",
  not mixed (section 3.2).
- An `Int` sum `isum` with its lemmas, written in this experiment (section 3.2).
- The certificate is a pair `(u, v)` with `K = u ⊗ v` exactly on the kernel's support; it carries
  no common scale factor (section 3.3, with the argument).
- The pass order of the separable form: rows first (filter `v` along the second index), then
  columns (filter `u` along the first index).
- Generated code: one size, a 4 × 4 cyclic image and a 3 × 3 kernel, two fixed kernels
  (section 3.5).
- A Lake path dependency on `experiments/conv-cost-model`, so that its cost functions are
  evaluated, not copied (section 3.4). They count operations in `Nat` and are used as they are.

## 2. Searched before writing

- `experiments/ntt-convolution/NttConvolution/Sum.lean:20`: `sum n f`, with the lemmas
  `sum_congr`, `mul_sum`, `sum_mul`, `sum_comm`, `sum_ite_eq`, `sum_le` (`:24`, `:47`, `:52`,
  `:63`, `:73`, `:87`). It is over `Nat`: reused for the operation counts of section 3.4, which
  are natural numbers, and not for the values, which are over `Int` (section 3.2).
- `experiments/ntt-convolution/NttConvolution/Transform.lean:209-215`: `cconv n a b k`, the sum of
  `a i * b j` over `i, j < n` with `(i + j) % n = k`; `lconv n a b k`, the same with `i + j = k`.
  `cconv_eq` (`:218`), `cconv_le` (`:241`), `cconv_eq_lconv` (`:307`). Over `Nat`; the
  one-dimensional passes of this experiment have the same form over `Int` (section 3.2).
- `experiments/ntt-convolution/NttConvolution/Kernel.lean:162-165`, `:186-192`: a program of
  rows (`rowsProg`), all results in `results`, and its evaluation proven by `rfl` after the
  parameter check (`rowsProg_eval`); `:347` (`programs_checked`, kernel-decided); `:356-366`
  (`rust_eval`, `wgsl_eval`, `wgsl_noConstArith`, from the library's lowering theorems). The
  generated code of this experiment follows the same pattern.
- `experiments/ntt-convolution/README.md:93-102`: the static counts of the emitted functions by
  `Evidentc.Cost` (`cost.json`), and the observation that at length 8 the transform route does not
  reduce the number of products. `experiments/conv-fusion/README.md:120-136`: counts of plans as
  written, with the conclusion that at those lengths the cheapest realization is direct.
- `experiments/conv-cost-model/ConvCostModel/Cost.lean:63`, `:65`: the weights `wMul` (products
  only) and `wOps` (a product term 3, and so on); `:69-71`: `terms c a ls`, a direct convolution
  of a sequence of length `a` by a filter of length `l` as `a * min l c` product terms, `c` the
  length of the result; `:83`: `directCost W r = W.term * r.k * terms r.outLen r.startLen r.lens`.
  `ConvCostModel/Select.lean:109-121`: `Req` (`m`, `kind`, `lens`, `k`, `params`) and
  `Req.outLen` (`n` for `cyclic n`, `la + growth lens` for `linear la`);
  `ConvCostModel/Chain.lean:30` (`trunc l f`), `:43-45` (`growth`). The model is one-dimensional:
  it has no two-dimensional request and no separable plan
  (`experiments/conv-cost-model/README.md:233-234`).
- `experiments/lsi-witness/README.md:3`, `:15-16`: a checker whose positive verdict carries a
  witness with a soundness theorem, and whose negative verdicts are checked before they are
  returned. The checker/finder split of this experiment follows the same principle.
- `Evidentc/Ir.lean:979-990`: `ArrayProgram` (`params`, `body`, `results`) and its evaluation;
  `:1046` (`ArrayProgram.checked`); `:184-189`: `add`, `sub`, `mul` are modulo `2^32`.
  `Evidentc/Ir/RustLower.lean:466` (`Ir.ArrayProgram.toRust_eval`),
  `Evidentc/Ir/WgslLower.lean:618`, `:637` (`toWgsl_eval`, `toWgsl_noConstArith`).
  `Evidentc/Target/Cost.lean:275`, `:297` (`ofRustArray`, `ofWgslArray`, the static counts).
- Mathlib is not needed and not used. `lakefile.toml` of every package reused states no mathlib,
  and `lake-manifest.json` of ntt-convolution lists only path packages
  (`experiments/ntt-convolution/lakefile.toml:1-3`, `experiments/conv-cost-model/lakefile.toml:1-5`,
  `experiments/radix2-fft/lakefile.toml:1-6`, `experiments/ntt-convolution/lake-manifest.json:4-23`;
  evident-std, which evidentc requires, `lakefile.toml:1-9`, `std/lakefile.toml:2-4`).
  `experiments/conv-fusion` (`experiments/conv-fusion/lakefile.toml:1-4`) and
  `experiments/radix2-fft` are not imported: no fusion and no transform is used here.
- No outer product, rank, two-dimensional convolution or separable form exists in the repository
  (searched, case-insensitive: `separab`, `outer product`, `rank.one`, `low.rank`, `conv2`,
  `2D convolution`); the only matches are the "not covered" lines cited above.

## 3. Definitions fixed now

All definitions are in the namespace `SeparableConv`. Kernels, images and certificates are
functions from natural-number indices to `Int`, read below declared sizes, as sequences are in
ntt-convolution; concrete ones are written as lists (`getD … 0`).

### 3.1 Numbers

Every entry is an integer, `Int` (decision 2); words are two's complement. Difference and Sobel
kernels are in scope. In the generated programs the words are `u32`, read as integers by
`BitVec.toInt` (two's complement), and every sum and product wraps modulo `2^32`
(`Evidentc/Ir.lean:184-189`); overflow is in scope there and is stated, not excluded (H5,
control C7).

### 3.2 The two-dimensional convolutions and the separable forms

Sizes: an image `x` of `n1 × n2`, a kernel `K` of `k1 × k2`.

- `isum n f = f 0 + … + f (n - 1)` over `Int`, with the lemmas `isum_congr`, `mul_isum`,
  `isum_mul`, `isum_comm`, `isum_ite_eq` and `isum_add`, written in this experiment because
  ntt-convolution's `sum` and its lemmas are over `Nat` (section 2).
- `cconv`, `lconv` and `trunc` below are this experiment's `Int` definitions, of the same form as
  ntt-convolution's `cconv` and `lconv` (`NttConvolution/Transform.lean:209`, `:214`, with `isum`
  in place of `sum`) and conv-cost-model's `trunc` (`ConvCostModel/Chain.lean:30`).
- `cconv2 n1 n2 k1 k2 x K a b`: the sum of `x i j * K p q` over `i < n1`, `j < n2`, `p < k1`,
  `q < k2` with `(i + p) % n1 = a` and `(j + q) % n2 = b` (cyclic on both axes).
- `lconv2 n1 n2 k1 k2 x K a b`: the same with `i + p = a` and `j + q = b` (full linear; the result
  has `(n1 + k1 - 1) × (n2 + k2 - 1)` entries).
- `sepC n1 n2 k1 k2 u v x a b`: rows first, `y i = cconv n2 (x i) (trunc k2 v)` for each row
  `i < n1`, then columns, `cconv n1 (fun i => y i b) (trunc k1 u) a`.
- `sepL n1 n2 k1 k2 u v x a b`: the same with `lconv (n2 + k2 - 1)` on `trunc n2 (x i)` and
  `trunc k2 v`, then `lconv (n1 + k1 - 1)` on `trunc n1 (fun i => y i b)` and `trunc k1 u`.
- The direct forms are the definitions `cconv2` and `lconv2` themselves.

The cyclic statements assume `k1 ≤ n1` and `k2 ≤ n2` (a kernel no larger than the image); without
it, `trunc` of a one-dimensional pass reads the kernel below `n` only, and the two forms differ
(control C5).

### 3.3 Certificate, checker and finder

- `outer u v p q = u p * v q`.
- **Checker (trusted).** `check k1 k2 K u v : Bool`: for every `p < k1` and `q < k2`,
  `K p q == u p * v q` (`List.range` and `List.all`, so that `decide` reduces it). Nothing else is
  trusted: H1 proves that acceptance means `K = u ⊗ v` on the support, and H2 that this suffices
  for the separable form to equal the direct one on every input.
- `Rank1 k1 k2 K`: every 2 × 2 minor is zero, `K p q * K p' q' = K p q' * K p' q` for all
  `p, p' < k1` and `q, q' < k2`; decidable, as a `Bool` of the same form.
- **Finder (untrusted).** `find k1 k2 K : List Int × List Int`, fixed now: if every entry is `0`,
  return `u = 0`, `v = 0`. Otherwise take the first non-zero entry `(p0, q0)` in row-major order
  (so `K p0 q0` is also the first non-zero entry of row `p0`); `g` = the gcd of the row `p0`
  (`Int.gcd` folded over `q < k2`, a positive natural number); `s` = the sign of `K p0 q0`
  (`1` or `-1`); `v q = s * (K p0 q / g)` (`Int` division, exact since `g` divides every entry
  of the row), so that `v` is primitive and its first non-zero entry, `v q0 = |K p0 q0| / g`, is
  positive; `u p = K p q0 / v q0` (`Int` division; exact on every `Rank1` kernel by the argument
  below, and not relied on elsewhere). The finder may return a wrong pair: nothing about it is
  trusted.
- `separate? k1 k2 K`: `some (find …)` if `check` accepts it, else `none`. This is the only route
  from the finder to a separable computation.

**Why no scale factor.** Over `Int`, a kernel with `Rank1` that is not zero has every row a
rational multiple of the first non-zero row `r`; dividing `r` by the gcd of its entries, and
fixing the sign so that its first non-zero entry is positive, gives a primitive row `v`, and an
integer row that is a rational multiple of a primitive row is an integer multiple of it, so
`K = u ⊗ v` with integer `u` and `v`; the argument is the same as over the natural numbers.
The certificate therefore carries no common scale factor (no `K = (u ⊗ v) / d`, no
`d · K = u ⊗ v`), and the finder's divisions are exact on every `Rank1` kernel. This argument
is not proven here (it needs the integer-combination argument that a primitive row has); it is
what H3's completeness test checks. The gcd step is needed: a finder that takes the first
non-zero row itself as `v` fails on `(2, 3) ⊗ (1, 1)` (control C4).

### 3.4 Counts and the cost model of conv-cost-model

Counts are of the definitions as written, as in conv-fusion: one product per term
`x i j * K p q` (or per term of a one-dimensional pass) whose indices are in range, and one
addition per term after the first of each output. Constants equal to `1` and `0` are not removed.
The counts are Lean functions into `Nat` (summed with ntt-convolution's `sum`): `nMulC2 n1 n2 k1
k2 a b` is `cconv2`'s nested sum with each term replaced by `if cond then 1 else 0`, `cond` being
the sum's own condition together with the bounds of every `trunc` it reads (`p < k1`, `q < k2`, and
in `sepL` also `i < n1`, `j < n2`); likewise for
`sepC`, `lconv2`, `sepL`. The closed forms of the table are theorems about these functions (H4).

| Form | Products | Additions | Intermediate words |
|---|---|---|---|
| cyclic direct | `n1 n2 k1 k2` | `n1 n2 (k1 k2 - 1)` | 0 |
| cyclic separable | `n1 n2 k2 + n1 n2 k1` | `n1 n2 (k2 - 1) + n1 n2 (k1 - 1)` | `n1 n2` |
| linear direct | `n1 n2 k1 k2` | output entries' terms minus one each, counted by the definition | 0 |
| linear separable | `n1 n2 k2 + n1 (n2 + k2 - 1) k1` | counted by the definition | `n1 (n2 + k2 - 1)` |

One-off work on the kernel (preprocessing), counted separately and once per kernel, not per
image: `check` takes `k1 k2` products and `k1 k2` comparisons; `find` takes `k2 - 1` gcd steps and
`k1 + k2` divisions (and `k2` sign products) after the scan for the first non-zero entry (at most
`k1 k2` comparisons). These preprocessing counts are stated, not claimed (section 10): they are
not part of H4.

**The prediction of conv-cost-model (decision 3).** That model is one-dimensional
(section 2). Its prediction for the two forms is read, fixed now, as its `directCost` applied to
the one-dimensional passes each form consists of, with `wMul` and with `wOps`:

- separable, cyclic: `directCost W ⟨0, .cyclic n2, [k2], n1, []⟩ +
  directCost W ⟨0, .cyclic n1, [k1], n2, []⟩` (`n1` row signals, then `n2` column signals);
- separable, linear: `directCost W ⟨0, .linear n2, [k2], n1, []⟩ +
  directCost W ⟨0, .linear n1, [k1], n2 + k2 - 1, []⟩`;
- direct: the direct two-dimensional convolution is `n1 * k1` one-dimensional convolutions, one
  per pair of an image row and a kernel row, so `directCost W ⟨0, .cyclic n2, [k2], n1 * k1, []⟩`
  (cyclic) and `directCost W ⟨0, .linear n2, [k2], n1 * k1, []⟩` (linear).

The direct reading is this document's mapping, not something conv-cost-model states; a departure
from it is recorded. conv-cost-model counts neither additions nor intermediate storage of this
kind; `wOps` weighs a product term as 3 operations of residue arithmetic (product, sum, `%`),
while here there is no `%` in the model and none in the generated code, so `wOps` is reported
beside `wMul`, not taken as a count of this experiment's operations.

### 3.5 Generated programs

Two fixed kernels, both `3 × 3` and accepted: **A** `= (1, 2, 1) ⊗ (1, 2, 1)` (binomial) and
**B** `= (3, 1, 4) ⊗ (1, 5, 9)` (not symmetric, so that a transposed pass is caught). For each, two
`Ir.ArrayProgram`s on a `4 × 4` cyclic image (16 parameters `x00 … x33`, 16 results):

- `direct2d_K`: each result is the sum of the nine products `x((a - p) mod 4, (b - q) mod 4) * K p q`,
  constants in the program, each emitted as the word `BitVec.ofInt 32 c`;
- `sep2d_K`: 16 declarations of the row pass (three products each, with `v`), then 16 results of
  the column pass (three products each, with `u`), reading the declarations.

`Expr.add` and `Expr.mul` wrap modulo `2^32`: with `BitVec.ofInt 32`, they form a ring
homomorphism from `Int` to the integers modulo `2^32`, so both programs compute the convolution of
the inputs read as two's complement (`BitVec.toInt`), modulo `2^32`. Rust (`wrapping_add`,
`wrapping_mul`, as ntt-convolution emits) and WGSL are printed by the library's lowerings, and
their agreement with the IR comes from `Ir.ArrayProgram.toRust_eval` and `toWgsl_eval`
(`Evidentc/Ir/RustLower.lean:466`, `Evidentc/Ir/WgslLower.lean:618`) once `checked` is
kernel-decided, as in ntt-convolution.

## 4. Hypotheses

Planned statuses are those of section 10. Modules are listed in section 9.

- **H1 (checker soundness; proven).** For every `k1`, `k2`, `K`, `u`, `v`:
  `check k1 k2 K u v = true ↔ ∀ p < k1, ∀ q < k2, K p q = u p * v q` (`check_iff`; the forward
  direction is soundness, the backward one says the checker accepts every correct certificate);
  `Rank1 k1 k2 (outer u v)` (`outer_rank1`); hence `check … = true → Rank1 k1 k2 K`
  (`rank1_of_check`), so a kernel without `Rank1` is rejected with every certificate
  (`check_false_of_not_rank1`). Kernel-decided on C1 (its `Rank1` and `check` parts;
  `separate? = none` belongs to H3 (b)), C2 and the acceptance half of C3
  (`checkEdges` accepts `K1`; the impulse comparison of C3 belongs to H2, so that
  `SeparableConv/Conv2.lean` is not counted toward H1).
  Modules: `SeparableConv/Certificate.lean`, `SeparableConv/Controls.lean`, the root module.
- **H2 (separable equals direct, for every input, both conventions; proven).** For every sizes,
  `u`, `v`, image `x` and index in range:
  `sepC n1 n2 k1 k2 u v x a b = cconv2 n1 n2 k1 k2 x (outer u v) a b` for `a < n1`, `b < n2`,
  under `k1 ≤ n1`, `k2 ≤ n2` (`sepC_eq`); `sepL n1 n2 k1 k2 u v x a b =
  lconv2 n1 n2 k1 k2 x (outer u v) a b` for `a < n1 + k1 - 1`, `b < n2 + k2 - 1` (`sepL_eq`);
  and, composed with H1, for every `K` with `check k1 k2 K u v = true`, the same with `K` in place
  of `outer u v` (`accepted_sepC`, `accepted_sepL`). The convolutions read the kernel only below
  `k1 × k2` (`cconv2_congr`, `lconv2_congr`). Kernel-decided: the controls C3 (the impulse
  comparison), C5 and C8.
  Modules: `SeparableConv/Conv2.lean` (with `isum` and its lemmas), `SeparableConv/Controls.lean`,
  the root module.
- **H3 (the finder: failure proven, completeness tested).**
  (a) Proven, for every kernel: `separate? k1 k2 K = some (u, v) → check k1 k2 K u v = true`, so
  by H1 and H2 the separable form equals the direct one on every input (`separate?_sound`); and
  `¬ Rank1 k1 k2 K → separate? k1 k2 K = none` (`separate?_none`).
  (b) Kernel-decided, on the named kernels of section 7.1 and the controls C1 and C4.
  (c) Tested (completeness on the rank-one kernels of the listed sets, the weaker claim):
  `separate?` returns `some` on every `Rank1` kernel of the following sets, evaluated by the
  compiled generator and checked by the independent oracle of section 7.2: every `2 × 2` kernel
  with entries `-8 … 7` (65536 kernels); every `3 × 3` kernel with entries in `{-1, 0, 1, 2}`
  (`4^9 = 262144`; signed entries, so that the sign normalization of `find` is tested beyond the
  Sobel kernel);
  every `u ⊗ v` with `u, v ∈ {-2, …, 3}^3` (46656, with repeats; signed, so that a negative
  first entry and a gcd above 2 are normalized); every `1 × k` and `k × 1` kernel
  with `k ≤ 5` and entries `0 … 3`. A proof of completeness is not attempted (section 3.3); if
  one is found anyway, `README.md` reports it, and this claim stays `tested`.
  Modules: `SeparableConv/Finder.lean`, `SeparableConv/Controls.lean`, `Main.lean`, the root
  module.
- **H4 (counts, and conv-cost-model's prediction; proven, kernel-decided).** The closed forms of
  section 3.4 for every size, as theorems about the counting functions of section 3.4
  (`nMulC2` and the others; `counts_cyclic`, `counts_linear`, with `k1, k2 ≥ 1`, and `k1 ≤ n1`,
  `k2 ≤ n2` for `counts_cyclic`); per output in
  the cyclic case, `k1 k2` products directly against `k1 + k2` separably; per output, for
  `k1, k2 ≥ 1`, the cyclic separable form has strictly fewer products exactly when
  `(k1 - 1) (k2 - 1) > 1`, equal when `k1 = k2 = 2`, more when `k1 = 1` or `k2 = 1`
  (`sep_lt_direct_iff`, a case where direct is preferable, as #201 asks); the conv-cost-model
  readings of section 3.4 with `wMul` equal these product counts for every size with
  `1 ≤ k1 ≤ n1`, `1 ≤ k2 ≤ n2` (cyclic) or `k1, k2, n1, n2 ≥ 1` (linear) (`costModel_wMul`), and
  with `wOps` equal three times them (`costModel_wOps`); kernel-decided on the table of section 5.
  Modules: `SeparableConv/Cost.lean`, the root module.
- **H5 (generated code; proven, kernel-decided, tested).** For kernels A and B:
  the four programs are `checked` (kernel-decided); for every 16 words, `sep2d_K` and
  `direct2d_K` return the same 16 words, and the result is
  `BitVec.ofInt 32 (cconv2 4 4 3 3 (fun i j => (w i j).toInt) K a b)` for the input words `w`
  (proven; overflow included: the IR's add and mul with `BitVec.ofInt 32` form a ring
  homomorphism from `Int` to the integers modulo `2^32`, and constants are emitted as
  `BitVec.ofInt 32 c`); when `(Σ|u|)(Σ|v|) · X < 2^31`, `X` a bound on `|(w i j).toInt|`, the
  `.toInt` of the result equals the integer result
  `cconv2 4 4 3 3 (fun i j => (w i j).toInt) K a b` (proven); the Rust and WGSL ASTs return what
  the programs return (proven, by the library's theorems); the compiled Rust of the four functions
  returns the vectors of section 7.1 (tested); the WGSL passes `naga` validation (tested); the
  static counts of `Evidentc.Cost` of the four Rust functions are those predicted in section 5
  (tested, `cost.json` against the generator, as in ntt-convolution).
  Modules: `SeparableConv/Kernel.lean`, `Main.lean`, the root module.

What every hypothesis rests on besides its proof or test is **assumed**, as elsewhere in the
repository: the Rust and WGSL AST semantics agree with rustc and WGSL implementations on the
emitted subset (`u32` wrapping sums and products, `let`, an array of 16 `u32` results); the
printers print the ASTs; the self-defined `isum`, `cconv`, `lconv`, `trunc`, `cconv2`, `lconv2`
and `outer` are the usual definitions.

## 5. Predictions made now

**Prediction (made now), H4.** Per output of a cyclic `k × k` kernel: `k²` products directly,
`2k` separably; `3 × 3`: 9 against 6; `5 × 5`: 25 against 10. Whole images:

| Image, kernel, convention | Direct products | Separable products | Intermediate words |
|---|---|---|---|
| `4 × 4`, `3 × 3`, cyclic | 144 | 96 | 16 |
| `4 × 4`, `3 × 3`, linear | 144 | 48 + 72 = 120 | 24 |
| `8 × 8`, `5 × 5`, cyclic | 1600 | 640 | 64 |
| `4 × 4`, `2 × 2`, cyclic | 64 | 64 | 16 |
| `4 × 4`, `2 × 2`, linear | 64 | 32 + 40 = 72 | 20 |
| `4 × 4`, `1 × 3`, cyclic | 48 | 64 | 16 |

The rows `2 × 2` and `1 × 3` are cases where the separable form is not cheaper; the linear
`2 × 2` case is more expensive separably because the row pass widens the image.
conv-cost-model with `wMul` predicts the same product counts in every row (H4); with `wOps`,
three times them. Preprocessing for a `3 × 3` kernel (stated, not claimed; section 3.4): 9
products in `check`; against a saving of 48 products per `4 × 4` cyclic image, it is repaid by
the first image.

**Prediction (made now), H5.** The `Evidentc.Cost` count of each `direct2d_K` is 144 products
(`wrapping_mul`) and 128 additions (`wrapping_add`); of each `sep2d_K`, 96 and 64; no other
arithmetic operation. On the image with every word `2^31 - 1` (the largest positive `.toInt`) and
kernel A, both programs return `4294967280` (`2^32 - 16`, `.toInt` `-16`) at every index, while
the integer convolution is `34359738352` (`16 · (2^31 - 1)`); the row pass already wraps there.
On the image with every word `2^32 - 1` (`.toInt` `-1`), they return the same word
`4294967280`, which is exact there: its `.toInt`, `-16`, is the integer convolution (inside the
bound of H5).

**Prediction (made now), H3.** No `Rank1` kernel of the sets of H3 (c) is rejected, the signed
`3 × 3` set included: the number of kernels on which the verdict of `separate?` disagrees with
`Rank1` is 0 in every set; every non-`Rank1` kernel is rejected (this half is proven, the count
is reported).

## 6. Controls

Kernel-decided, in `SeparableConv/Controls.lean` unless stated:

- **C1 (non-separable kernel).** `K1 = [[1,2,1],[2,4,2],[1,2,2]]` (kernel A with one entry
  changed, rank two): `Rank1` is false; `check` rejects the certificates `((1,2,1),(1,2,1))` and
  `((1,2,1),(1,2,2))`, and every certificate by `check_false_of_not_rank1`; `separate? K1 = none`.
  Also `[[1,0,0],[0,1,0],[0,0,0]]` (rank two, mostly zero): the same.
- **C2 (wrong certificates for a separable kernel).** For kernel A: `((1,2,1),(1,2,2))`, the
  doubled `((2,4,2),(1,2,1))` and the empty `((0,0,0),(0,0,0))` are rejected. For kernel B: the
  transposed certificate `((1,5,9),(3,1,4))` is rejected; `((3,1,4),(1,5,9))` is accepted.
- **C3 (mutant checker).** `checkEdges`, which compares row 0 and column 0 only, accepts `K1` with
  `((1,2,1),(1,2,1))`; with that certificate, on the impulse image `δ(0,0)` of `4 × 4`, the cyclic
  separable form gives `1` at `(2,2)` and the direct form `2` (the changed entry). This shows that
  every entry has to be compared.
- **C4 (mutant finder).** `findNoGcd`, which takes the first non-zero row itself as `v`, returns
  on `[[2,2],[3,3]] = (2,3) ⊗ (1,1)` the pair `((1,1),(2,2))`, which `check` rejects, while `find`
  returns `((2,3),(1,1))`, accepted. This shows that the gcd step is used, and that without it a
  scale factor would be needed.
- **C5 (boundary and size).** For the `4 × 4` all-ones image and the `3 × 3` all-ones kernel, the
  cyclic result is `9` everywhere and the linear one is `1, 2, 3, 3, 2, 1` along each axis
  (products of these), so the two conventions are not interchangeable. For `n2 = 2`, `k2 = 3`
  (kernel wider than the image), `sepC` and `cconv2` differ on a stated input: the hypothesis
  `k2 ≤ n2` is used.
- **C6 (zero and degenerate kernels).** The zero `3 × 3` kernel, a kernel with one zero row and
  one zero column (`(1,0,2) ⊗ (3,0,1)`), and `1 × 3` and `3 × 1` kernels are accepted by
  `separate?`, with the certificates stated.
- **C7 (overflow; in `SeparableConv/Kernel.lean`).** The image with every word `2^31 - 1` and
  kernel A: both generated programs return `4294967280` (`.toInt` `-16`) at every index
  (kernel-decided by evaluation of the programs), against the integer `34359738352`: the two
  forms agree as words, and the words are not the integer convolution. This is the case outside
  the bound of H5.
- **C8 (mutant written as correlation).** `sepCorr`, the separable form with its passes written
  as correlation instead of convolution (index `j + q` in place of `j - q`), which amounts to
  reversing the kernel along each axis, with a shift of `k - 1`: on the Sobel kernel
  `(1,2,1) ⊗ (1,0,-1)` and a stated input, `sepCorr` differs from `cconv2` (or `lconv2`), so a Sobel comparison detects it. The comparison
  is fixed now: the full linear form `lconv2` (zero-padded) with the Sobel kernel and the 3 × 3
  input `x i j = j`, a ramp along the axis of `(1,0,-1)`, where `lconv2` gives
  `(1,3,4,3,1)ᵀ · (0,1,2,-1,-2)` and `sepCorr` gives the rows `(-8,4,8,0,0)`, `(-6,3,6,0,0)`,
  `(-2,1,2,0,0)` and two zero rows. Along the axis of `(1,0,-1)`, a cyclic width of 4 does not
  distinguish the two for any input, since `(1,0,-1,0)` reversed modulo 4 is itself; only the
  `(1,2,1)` axis would. The control uses the linear form.

Tested, in `check.sh`:

- **C9 (Rust mutants).** Three mutants of the emitted Rust, each a change inside one function:
  a constant of the column pass of `sep2d_B`; the row-pass declaration read at the wrong column
  (a cyclic shift by one) in `sep2d_A`; a constant of `direct2d_A`. The vectors of that function
  must fail and those of every other function pass.
- **C10 (oracle teeth).** Two copies of the vectors with one value changed, and one copy of the
  finder lines with one verdict flipped, must make `check_vectors.py` fail and report exactly that
  line.

## 7. Tests

### 7.1 Vectors and the Rust check (H3, H5)

Images (fixed now): zero; all ones; every word `2^32 - 1`; every word `2^31 - 1`; the 16
impulses `δ(i,j)`; 64 images from a xorshift32 generator with seed `0x2545F491`, each word the
full 32-bit output; 64 images with every word below `2^8`. Kernels: A and B for the programs.
Named kernels for H3 (b): A, B, the `5 × 5` binomial `(1,4,6,4,1) ⊗ (1,4,6,4,1)`, the `3 × 3`
box, `(6,12,6) ⊗ (1,2,1)` (first row not primitive), Sobel `(1,2,1) ⊗ (1,0,-1)`, and those of C1,
C4 and C6. The
generator (`lake exe generate`) prints the vectors from the Lean model
(`BitVec.ofInt 32 (cconv2 … (fun i j => (w i j).toInt) K a b)`), the Rust and WGSL of the four
programs, `cost.json`, the finder lines of H3 (c) (kernel, verdict, certificate) and the manifest.
`vectors_cpu.rs` (hand-written, no crates) compiles with the emitted functions and compares every
result word with the vectors.

### 7.2 The oracle (H2, H3, H5)

`check_vectors.py` shares nothing with the generator: the two-dimensional cyclic convolution as
four nested loops over Python integers, each word read as two's complement, reduced modulo
`2^32`; for the finder lines, `Rank1` by
the 2 × 2 minors (not by any gcd), requiring that a kernel is accepted exactly when it has rank at
most one, and that an accepted certificate's outer product is the kernel. It reports the number of
kernels of each set and of each verdict.

## 8. The "done when" items of #210, as this experiment reads them

1. "Prove an exact separable factorization case": H1 and H2, for every size, input and both
   conventions; the generated case, H5.
2. "a scoped approximate low-rank error bound in an appropriate norm": not here (decision 1). Left
   to the later low-rank experiment: singular value decomposition, Eckart–Young–Mirsky, the norm
   and the bound.
3. "distinguish factorization discovery from certificate checking": section 3.3; the checker is
   H1 (proven sound, the trusted part), the finder H3 (untrusted, its output used only through
   `separate?`; its completeness tested, not proven).
4. "compare direct, separable, low-rank and FFT realizations including preprocessing and
   intermediate storage": direct and separable here, as counts (H4), with intermediate storage
   (H4) and conv-cost-model's prediction; the preprocessing counts are stated, not claimed
   (section 3.4). Low-rank and FFT (and NTT) realizations of the two-dimensional convolution, and
   any timing, are left to the later experiment. `README.md` records this item as "unmet
   (timing, low-rank, FFT)".
5. "include nonseparable and ill-conditioned cases": non-separable kernels here (C1, C3, H3 (a)).
   Over exact integers nothing is ill-conditioned: a near-separable kernel (C1) is simply
   rejected. The integer counterpart of a numerical hazard is overflow of `u32` words (C7, H5).
   Ill-conditioned cases in the low-rank sense (close singular values, a truncation error that
   is large against the kernel) are left to the later experiment.
6. "Complement #85": for the candidate "a separable filter in place of a 2D one", this experiment
   gives the condition of validity (an accepted certificate), the equivalence (proven, over the
   integers and modulo `2^32`; no rounding error arises) and the cost (H4).

## 9. Design and placement

- A new experiment `experiments/separable-conv` (library `SeparableConv`): Lean core, evidentc,
  `experiments/ntt-convolution` and `experiments/conv-cost-model` by Lake path dependencies (and,
  through them, `experiments/modular-arithmetic`, `experiments/radix2-fft` and evident-std,
  `std/`, which comes in through evidentc and modular-arithmetic). No mathlib: none
  of these requires it (section 2), so nothing here is required by a package that must avoid
  mathlib through this one.
- Modules, by hypothesis (fixed now; the counting convention of section 13 uses this list):
  - H1: `SeparableConv/Certificate.lean` (`outer`, `check`, `Rank1`), `SeparableConv/Controls.lean`;
  - H2: `SeparableConv/Conv2.lean` (`isum` and its lemmas, the `Int` `cconv`, `lconv`, `trunc`,
    and `cconv2`, `lconv2`, `sepC`, `sepL`), `SeparableConv/Controls.lean`;
  - H3: `SeparableConv/Finder.lean` (`find`, `separate?`), `SeparableConv/Controls.lean`, `Main.lean`;
  - H4: `SeparableConv/Cost.lean`;
  - H5: `SeparableConv/Kernel.lean` (the programs, their theorems, C7), `Main.lean`;
  - every hypothesis: the root module `SeparableConv.lean`;
  - not Lean: `vectors_cpu.rs` (H5), `check_vectors.py` (H2, H3, H5), `check.sh`; not counted:
    `Axioms.lean`, `lakefile.toml`.
- `check.sh` builds, searches for `native_decide`, runs the shared axiom check (allowed: `propext`,
  `Classical.choice`, `Quot.sound`), runs the generator, compiles and runs the Rust check and its
  mutants, runs the oracle and its teeth, compares `cost.json` with the generator, validates the
  WGSL with `naga`, and runs every Lean process, the package's `lake build` included, under the
  memory bound of 4 GiB (`ulimit -v`), as ntt-convolution does
  (`experiments/ntt-convolution/check.sh:79-97`).
- **Placement (proposed, not decided).** One unit, `separable-conv/package`, proposed for
  `model-kernel` (`docs/placement-policy.md:36`): it solves one mathematical problem, the
  two-dimensional convolution with a rank-one kernel and its separable realization, with its
  claims and generated code, as `ntt-convolution`, `conv-fusion` and `conv-cost-model` are
  proposed (`governance/units/ntt-convolution/package.json`,
  `governance/units/conv-fusion/package.json`). It is not proposed for `evidentc-core`: it
  requires other experiments, which `core.dependency-closure` forbids
  (`docs/placement-policy.md:58`, `:81`). It is not `shared-math`: it uses no mathlib, and
  `math.dependency-closure` would exclude evidentc (`docs/placement-policy.md:35`). No mathlib
  experiment is reused, so mathlib does not affect the placement. The checker alone might later
  be assessed separately; that is not proposed here. Admission would be by incubation, the
  assessment following `docs/placement-policy.md`; counts and tested results are evidence of
  their own status, and observations never change an assessment (`docs/placement-policy.md:171`).

## 10. Claims and status (planned)

| Claim | Planned status | Basis |
|---|---|---|
| `check` accepts exactly the correct certificates; a non-`Rank1` kernel is rejected with every certificate (H1) | proven | Lean theorems, every size and kernel |
| separable equals direct, cyclic and linear, for `outer u v` and for every accepted kernel (H2) | proven | Lean theorems, every size, input and index |
| `separate?` is sound and returns `none` on every non-`Rank1` kernel (H3 a) | proven | Lean theorems |
| `separate?` on the named kernels (H3 b) | proven | kernel-decided |
| `separate?` complete on the rank-one kernels of the listed sets (H3 c) | tested | compiled generator, Python oracle |
| `separate?` complete on every rank-one integer kernel | unknown | not attempted |
| closed forms of the counts, `sep_lt_direct_iff`, conv-cost-model readings (H4) | proven | Lean theorems, every size; kernel-decided table |
| generated programs checked; equal as words on every input; the integer convolution under the bound (H5) | proven | kernel-decided and Lean theorems |
| Rust and WGSL ASTs return the programs' values (H5) | proven | library theorems |
| compiled Rust matches the vectors; WGSL valid; `Evidentc.Cost` counts (H5) | tested | `check.sh` |
| controls C1–C8 | proven | kernel-decided |
| controls C9, C10 | tested | `check.sh` |
| AST semantics and printers match rustc and WGSL; the definitions are the usual ones | assumed | as elsewhere in the repository |
| preprocessing counts of `check` and `find` (section 3.4) | stated, not claimed | |
| low-rank approximation, transform realizations in two dimensions, timing | not claimed | |

`scripts/tested-claims.py` checks that each tested claim states what the check observed.

## 11. What would refute

- **H1**: no proof of a statement as written, or a decided counterexample (a kernel and a
  certificate accepted with `K p q ≠ u p * v q`, or a correct certificate rejected).
- **H2**: an image, sizes and index in range where the separable and direct forms differ, or no
  proof. A proof that needs an extra hypothesis (beyond `k ≤ n` for the cyclic case) is recorded
  as a deviation with that hypothesis, and the statement as written is recorded `unknown`.
- **H3**: (a) a kernel for which `separate?` returns a certificate that `check` rejects, or
  `some` on a non-`Rank1` kernel; (c) one `Rank1` kernel of the listed sets that `separate?`
  rejects, in particular one with a negative entry in the signed `3 × 3` set. Such a kernel would
  also refute the argument of section 3.3 that no scale factor is
  needed; it is recorded, and the finder is not changed to pass.
- **H4**: a count other than the closed forms, or a conv-cost-model reading with `wMul` that
  differs from them; a predicted number of section 5 missed.
- **H5**: a program that is not checked; a word on which `sep2d_K` and `direct2d_K` differ; a
  vector that the compiled Rust does not return; WGSL that `naga` rejects; an `Evidentc.Cost`
  count other than predicted.
- **A control not detected** (C1–C10): the check it controls is too weak, and the corresponding
  claim is not made until it is fixed.

## 12. Points left open

1. The direct reading of conv-cost-model's prediction (section 3.4) is this document's mapping;
   conv-cost-model itself states nothing about two dimensions. Agreement of this reading with H4
   is arithmetic, not an independent prediction.
2. Timing is not planned: decision 3 names counts and a cost model, and #201 asks that measured
   performance be reported separately from counts. A timing run would be a later addition with
   its own pre-registered protocol.

## 13. Stopping rule

**Counting convention.** Counted: the physical lines (comments and blank lines included) of the
`.lean` files written for this experiment, except `Axioms.lean` and `lakefile.toml`.

1. Each hypothesis counts only the lines of the modules written for it, as listed in section 9.
2. A hypothesis does not count the modules it imports, whether of this experiment or of any other
   package.
3. The root module `SeparableConv.lean` counts toward every hypothesis by its own lines only; its
   imports are not followed.
4. A module that serves two or more hypotheses counts in full toward each (`Controls.lean` toward
   H1, H2 and H3; `Main.lean` toward H3 and H5).
5. A definition goes in the module of the first hypothesis, in the order H1–H5, that uses it. If
   that rule is broken, the whole file that holds the definition counts toward every hypothesis
   that uses anything in it. This rule overrides rule 2.
6. Lines are counted and logged in `README.md` when each module is first written, before the next
   module is started, not after the build.

There is no clause that takes "the larger reading where ambiguous". A case that this convention
does not cover is recorded in `README.md` as a departure, with the count under each reading the
case allows, and the hypothesis is recorded `unknown` if any of those counts passes its cap.

**Caps** (each includes the root module's own lines). Lean: H1 400 (`Certificate.lean`,
`Controls.lean`); H2 750 (`Conv2.lean`, `Controls.lean`; about 150 lines above the 600 first
planned, for `isum` and its lemmas, written here because ntt-convolution's are over `Nat`);
H3 650 (`Finder.lean`, `Controls.lean`, `Main.lean`); H4 300 (`Cost.lean`); H5 800
(`Kernel.lean`, `Main.lean`). Guide about 1200 Lean lines in all; package cap 2400 Lean lines,
twice the guide. The package cap binds the whole; the hypothesis caps are not meant to be
reached together. Non-Lean: `vectors_cpu.rs` 250 lines, `check_vectors.py` 250 lines. Any Lean
process needing more than 4 GiB, the package's `lake build` included, is a cap too.

**At a cap.** Work on that hypothesis stops at once; its statement stays as written and is
recorded `unknown`; what is proven or tested of it is reported. A hypothesis that depends on it
(H2's accepted forms on H1; H3 on H1 and H2; H5 on H1 and H2; H4 on the definitions of H2) is
stated with the unknown one as an explicit premise, or recorded `unknown` with it. At the package
cap, the remaining hypotheses are recorded "not done". No cap is raised after the work starts.

## 14. Records

- `README.md`: the line counts per module, logged as each module is first written (section 13);
  the results against each hypothesis and prediction; every departure.
- `records/build.json`: one run of `check.sh`'s build from a state with no build output, committed
  once (wall time, peak resident set size and its method, exit code, toolchain, CPU, date,
  revision). `check.sh` writes its own outputs to `out/`, which is not tracked.
- `cost.json`: the `Evidentc.Cost` counts of the four emitted Rust functions, checked against the
  generator by `check.sh`.
- `tested-claims.txt`: the tested claims and what `check.sh` observed (vectors, mutants, oracle
  teeth, the finder sets with their counts of kernels and verdicts, `naga`).

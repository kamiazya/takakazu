# separable-conv

A two-dimensional convolution with a `k1 × k2` kernel costs `k1 k2` products per output when it is
computed directly. When the kernel is an outer product `u ⊗ v` (rank one), two one-dimensional
passes give the same values with `k1 + k2` products per output. This experiment, fixed in advance
by [PREREGISTRATION.md](PREREGISTRATION.md), makes that step checkable over the integers:

- a small trusted checker `check k1 k2 K u v` accepts a certificate `(u, v)` exactly when
  `K p q = u p * v q` on every index of the kernel (H1);
- the separable form equals the direct two-dimensional convolution for every size, image and
  index, cyclic (for `k1 ≤ n1`, `k2 ≤ n2`) and full linear (no condition), with `u ⊗ v` and with
  every kernel that the checker accepts (H2);
- an untrusted finder proposes `(u, v)`; `separate?` returns it only when `check` accepts it, and
  returns none on every kernel without rank one (proven); that it finds a certificate for every
  rank-one kernel is tested on finite sets, not proven (H3);
- operation counts of the definitions as written, with the cost model of
  `experiments/conv-cost-model` evaluated on the passes of each form (H4);
- generated `u32` programs on a `4 × 4` cyclic image for two `3 × 3` kernels, direct and
  separable, proven to return the same words on every input, overflow included, with Rust and WGSL
  printed by the library's checked lowerings (H5).

Lean core, the shared evidentc library, `experiments/ntt-convolution` (its `sum` over `Nat`, for
the counts) and `experiments/conv-cost-model` (its `directCost`, `wMul`, `wOps`), by Lake path
dependencies. No mathlib.

## Definitions

Kernels, images and certificates are functions from natural-number indices to `Int`, read below
their declared sizes; concrete ones are lists (`ofRows`, `ofList`). `isum n f = f 0 + … + f (n - 1)`
over `Int` with its lemmas is written here because the `sum` of ntt-convolution is over `Nat`.

- `cconv2 n1 n2 k1 k2 x K a b`: the sum of `x i j * K p q` over `i < n1`, `j < n2`, `p < k1`,
  `q < k2` with `(i + p) % n1 = a` and `(j + q) % n2 = b`; `lconv2` the same with `i + p = a`,
  `j + q = b` (full linear, `(n1 + k1 - 1) × (n2 + k2 - 1)` outputs).
- `sepC`, `sepL`: rows first (`v` along the second index, `cconv`/`lconv` of each row with
  `trunc k2 v`), then columns (`u` along the first index).
- `check`, `Rank1` (every `2 × 2` minor zero; `rank1` is the same as a `Bool`), `find`,
  `separate?` as in section 3.3 of the pre-registration.

## Results against the hypotheses

| Hypothesis | Outcome | Evidence |
|---|---|---|
| H1 checker soundness | proven | `check_iff`, `rank1_iff`, `outer_rank1`, `rank1_of_check`, `check_false_of_not_rank1`; kernel-decided C1, C2, C3 |
| H2 separable equals direct | proven | `sepC_eq`, `sepL_eq`, `accepted_sepC`, `accepted_sepL`, `cconv2_congr`, `lconv2_congr` (usual forms `cconv2_eq`, `lconv2_eq`); kernel-decided C3, C5, C8 |
| H3 (a) finder sound, none without rank one | proven | `separate?_sound`, `separate?_none`, `separate?_sepC`, `separate?_sepL` |
| H3 (b) named kernels | proven (kernel-decided) | `named_kernels`, `c1_rejected`, `c4_no_gcd`, `c6_degenerate` |
| H3 (c) completeness on the listed sets | tested | `generate finder` against `check_vectors.py`, table below |
| H4 counts and conv-cost-model | unknown: the direct counts and the cost-model readings are proven; the separable counts are proven in reading (i) and refuted in reading (ii) (Departure 2) | `counts_cyclic`, `counts_linear`, `nMulC2_eq`, `nMulC1_eq`, `sep_lt_direct_iff`, `costModel_wMul`, `costModel_wOps`, `table` (kernel-decided) |
| H5 generated code | proven and tested | `direct2d_conv`, `sep2d_conv`, `kernels_conv`, `exact_under_bound`, `kernel_sums`, `programs_checked`, `rust_eval`, `wgsl_eval`, `wgsl_noConstArith`, `c7_overflow`; vectors, mutants, naga, `cost.json` |

No cap was reached. H4 is recorded `unknown`, not `proven`: section 3.4's counting rule, applied to
the nested expression of `sepC`, gives reading (ii), under which the separable rows of the table
are refuted, while the closed forms of section 3.4's table and section 5 are those of reading (i),
under which every row is as predicted (Departure 2). No other hypothesis was refuted. The theorems
of H5 are proven for every `3 × 3` kernel (`direct2d_conv`) and every pair `(u, v)` (`sep2d_conv`,
`exact_under_bound`), not only for A and B; the two programs agree on a kernel `K` when
`K = outer u v`, that is, for a certificate the checker accepts; for the emitted kernels A and B, `kernels_conv` gives that both programs return
`BitVec.ofInt 32 (cconv2 4 4 3 3 (fun i j => (w i j).toInt) K a b)` on every 16 words, and
`kernel_sums` that the bound `X (Σ|u|)(Σ|v|) < 2^31` reads `16 X < 2^31` for A and `120 X < 2^31`
for B.

Every theorem of `Axioms.lean` (80) depends on `propext`, `Classical.choice` and `Quot.sound` at
most (`scripts/check-axioms.py`); none uses `Lean.ofReduceBool`, and no Lean file contains
`native_decide`. Kernel-decided statements use `decide +kernel`.

### Predictions

- H4 (section 5): every row of the table is as predicted, kernel-decided by `table`: products
  direct/separable and intermediate words `144/96/16`, `144/120/24`, `1600/640/64`, `64/64/16`,
  `64/72/20`, `48/64/16`; `directCost` with `wMul` gives the same product counts in every row, and
  with `wOps` three times them (`costModel_wOps`, every size; the `3 × 3` rows also in `table`).
- H5: `Evidentc.Cost` counts each `direct2d_*` at 144 `wrapping_mul` and 128 `wrapping_add`, each
  `sep2d_*` at 96 and 64, no other operation, in Rust and WGSL (`cost.json`), as predicted. On the
  image of words `2^31 - 1` and kernel A both programs return `4294967280` everywhere while the
  integer convolution is `34359738352`; on words `2^32 - 1` they return `4294967280`, whose `.toInt`
  `-16` is the integer convolution (`c7_overflow`), as predicted.
- H3: 0 disagreements in every set, as predicted:

| Set | Kernels | Rank at most one (oracle) | Accepted | Rejected | Disagreements |
|---|---|---|---|---|---|
| `2 × 2`, entries `-8 … 7` | 65536 | 1986 | 1986 | 63550 | 0 |
| `3 × 3`, entries in `{-1, 0, 1, 2}` | 262144 | 808 | 808 | 261336 | 0 |
| `u ⊗ v`, `u, v ∈ {-2, …, 3}^3` (with repeats) | 46656 | 46656 | 46656 | 0 | 0 |
| `1 × k` and `k × 1`, `1 ≤ k ≤ 5`, entries `0 … 3` | 2728 | 2728 | 2728 | 0 | 0 |

The oracle builds each set itself and requires the generator's lines to be that multiset of
kernels. This is a test of these sets; completeness on every rank-one integer kernel is `unknown`
(not attempted).

### Counting reading

The counts are Lean functions into `Nat` (`NttConvolution.sum`): `nMulC2` and `nMulL2` per output
of `cconv2` and `lconv2`, and `nMulC1`, `nMulL1` per output of one pass of `sepC` and `sepL`. The
separable totals count each output of the row pass once (the row pass is stored: `n1 × n2`
intermediate words cyclic, `n1 × (n2 + k2 - 1)` linear) and each output of the column pass once.
The cyclic closed forms (`counts_cyclic`) hold for `k1 ≤ n1`, `k2 ≤ n2`; the linear ones
(`counts_linear`) for `k1, k2 ≥ 1` and every `n1`, `n2`, zero included (with `n2 = 0`, for instance,
`mulSepL` is `n1 (k2 - 1) k1`), as section 4 states them.
Additions are one per term after the first of each output; their closed forms are proven for the
cyclic forms, and for the linear forms they are the functions `addL2`, `addSepL` (no closed form is
claimed, as planned).

Preprocessing, stated and not claimed (section 3.4): `check` on a `k1 × k2` kernel takes `k1 k2`
products and `k1 k2` comparisons (9 and 9 for `3 × 3`); `find` takes at most `k1 k2` comparisons
to find the first non-zero entry, then `k2` gcd steps (the fold starts from 0), `k2` divisions and
`k2` sign products for `v`, and `k1` divisions for `u`. Against a saving of 48 products per `4 × 4`
cyclic image with a `3 × 3` kernel, the 9 products of `check` are repaid by the first image.

### Controls

C1 to C8 are kernel-decided (`SeparableConv/Controls.lean`, C7 in `SeparableConv/Kernel.lean`), each
detected as planned. C9 (check.sh): the three mutated copies of the emitted Rust (a column-pass
constant of `sep2d_b`, a row-pass declaration read at the next column in one result of `sep2d_a`, a
constant of `direct2d_a`) each make `vectors_cpu.rs` fail on the vectors of that function only
(134, 132 and 132 of 148 vectors). C10 (check.sh): two copies of the vectors with one result changed
and one copy of the finder lines with one verdict flipped each make `check_vectors.py` fail and
report exactly that line.

### The items of the issue

1. An exact separable factorization case: H1, H2 for every size, input and both conventions; H5 for
   the generated case.
2. A low-rank approximation error bound: not here; left to a later experiment.
3. Discovery separated from checking: the checker is H1 (trusted, proven sound), the finder H3
   (untrusted, used only through `separate?`).
4. Direct, separable, low-rank and FFT realizations with preprocessing and intermediate storage:
   unmet (timing, low-rank, FFT). Direct and separable are compared as counts (H4) with intermediate
   storage and conv-cost-model's prediction; preprocessing is stated above, not claimed.
5. Non-separable and ill-conditioned cases: non-separable kernels are rejected (C1, C3, H3 (a)); over
   exact integers nothing is ill-conditioned, and the integer counterpart of a numerical hazard is
   `u32` overflow (C7, H5).
6. A separable filter in place of a two-dimensional one: valid exactly when the certificate is
   accepted (H1, H2), equal over the integers and modulo `2^32` (H5), at the cost of H4.

## Assumed and not covered

Assumed, as elsewhere in the repository: the Rust and WGSL AST semantics agree with rustc and WGSL
implementations on the emitted subset (`u32` wrapping sums and products, `let`, an array of 16
`u32` results); the printers print the ASTs; the self-defined `isum`, `cconv`, `lconv`, `trunc`,
`cconv2`, `lconv2` and `outer` are the usual definitions. Not tested: the values of the WGSL on any
GPU or driver (validated by `naga` only); any timing. Not attempted: low-rank approximation,
transform realizations in two dimensions, the valid and mixed boundary conventions, more than two
dimensions, generated code for other sizes.

## Departures

1. **Function names.** The pre-registration writes `direct2d_K`, `sep2d_K`, `sep2d_A`, `sep2d_B`,
   `direct2d_A`. The emitted functions are `direct2d_a`, `sep2d_a`, `direct2d_b`, `sep2d_b`: an
   upper-case letter in a Rust function name is a `non_snake_case` warning, which the shared checker
   (`-Dwarnings`) rejects.
2. **Counts of the separable form.** Section 3.4 defines the counting functions "likewise for
   `sepC`, `sepL`", by its rule: the nested sum with each term replaced by `if cond then 1 else 0`,
   `cond` the sum's own condition and the bounds of the `trunc`s it reads. The readings give
   different separable counts. (i) As implemented, per output of each pass with the row pass stored
   (`nMulC1`, `nMulL1`): `n1 n2 k2 + n1 n2 k1`, 96 products for a `4 × 4` image and a `3 × 3`
   kernel. (ii) The rule applied to the nested expression of `sepC` per output `(a, b)`, a row
   value counted only inside a term of the column pass whose condition holds: `k1 (k2 + 1)` products
   per output (for `k1 ≤ n1`, `k2 ≤ n2`), 192 in the example. (iii) Every row value of the column
   pass recomputed for each output: `n1 k2 + k1` per output, 240 in the example. (The three numbers
   are computed by `records/count-readings.py`, a script of nested loops, not by a Lean theorem.
   In (iii) the column pass can read the row value of each of the `n1` rows, hence `n1`, not `k1`.)
   Under reading (ii) or (iii), the separable rows of the H4 table (section 5) are refuted. The
   pre-registration does not leave the reading open: its rule gives (ii), while its table of closed
   forms (section 3.4) and its predictions (section 5) are those of (i). The two disagree, and H4
   is recorded `unknown` for that reason. The manifest's claim `counts_and_cost_model` stays `proven`: it states
   reading (i) in its own words ("the row pass of the separable form stored"), and is a theorem in
   that reading. `Cost.lean` implements (i); it was written in that form
   before the counts were evaluated, but no record of that order exists other than the running log
   below.
3. **The second random image set** (64 images with every word below `2^8`) is not given a seed by
   the pre-registration; it uses xorshift32 from `0x1B873593`, each word the output modulo 256.
4. **`1 × k` and `k × 1` kernels** are taken for `1 ≤ k ≤ 5`, both orientations for every `k`, so the
   16 `1 × 1` kernels occur twice (2728 lines).
5. **C6** names no particular `1 × 3` and `3 × 1` kernels; those used are `(2, 4, 6)` (certificate
   `((2), (1, 2, 3))`, a gcd above 1) and `(-2, 4, 6)ᵀ` (certificate `((-2, 4, 6), (1))`).
6. **The bound of H5** is stated with `Int.natAbs`: `X * ((Σ_p |u p|) * (Σ_q |v q|)) < 2^31` with
   `|(w i j).toInt| ≤ X` for every `i`, `j` of the function `w` (any 16 words are such a `w`, zero
   outside the image).
7. **`check_vectors.py`** takes the vectors and the finder lines as two files; `vectors_cpu.rs` reads
   the vectors only.
8. **`records/build.json`** records the build of the package (which builds the dependency
   experiments) after evident-std and evidentc were built by the preceding steps of the same run,
   from a state with no build output of any of them. Its revision is the commit before the fixes of
   the review with the working tree's changes (`revision` says so); the files of that run are the
   ones in this directory.
9. **C9's row-read mutant** changes one read of one result of `sep2d_a` (`y00` read as `y01` in the
   first result), narrower than "the row-pass declaration read at the wrong column (a cyclic shift
   by one)", which could also be read as every read of the column pass shifted.
10. **`counts_linear`** was first written with the extra hypotheses `1 ≤ n1`, `1 ≤ n2`, which
   section 4 does not have; the review found it, and they were removed (`pass_total` now needs
   `k ≤ N` only when `n > 0`). `costModel_wMul` keeps `n1, n2 ≥ 1` for the linear case, as section 4
   states it.

## Stopping rule as applied

Counted as section 13 says (the narrow reading): each hypothesis counts the physical lines of its
own modules of section 9 and of the root module, not of what they import. The root module was
written first, with its final imports. Running log, each row when the module was first written,
before the next was started:

| Module | UTC | Lines | H1 (400) | H2 (750) | H3 (650) | H4 (300) | H5 (800) | Package (2400) |
|---|---|---|---|---|---|---|---|---|
| `SeparableConv.lean` (root) | 2026-12-07T02:23Z | 23 | 23 | 23 | 23 | 23 | 23 | 23 |
| `SeparableConv/Certificate.lean` | 2026-12-07T02:23Z | 89 | 112 | 23 | 23 | 23 | 23 | 112 |
| `SeparableConv/Conv2.lean` | 2026-12-07T02:25Z | 274 | 112 | 297 | 23 | 23 | 23 | 386 |
| `SeparableConv/Finder.lean` | 2026-12-07T02:28Z | 68 | 112 | 297 | 91 | 23 | 23 | 454 |
| `SeparableConv/Cost.lean` | 2026-12-07T02:30Z | 220 | 112 | 297 | 91 | 243 | 23 | 674 |
| `SeparableConv/Controls.lean` | 2026-12-07T02:35Z | 145 | 257 | 442 | 236 | 243 | 23 | 819 |
| `SeparableConv/Kernel.lean` | 2026-12-07T02:37Z | 229 | 257 | 442 | 236 | 243 | 252 | 1048 |
| `Main.lean` | 2026-12-07T02:40Z | 218 | 257 | 442 | 454 | 243 | 470 | 1266 |
| `SeparableConv/Cost.lean`, review fix of `counts_linear` | 2026-12-07T02:58Z | 231 | 257 | 448 | 456 | 254 | 472 | 1285 |

The last row also takes in two changes made while the proofs were completed, between the rows of
02:40Z and 02:58Z and not logged on their own: `Conv2.lean` 274 → 280 (H2) and `Main.lean`
218 → 220 (H3, H5). Each of these is within its cap at every point.

Final counts, after the proofs were completed: root 23, `Certificate.lean` 89, `Conv2.lean` 280,
`Finder.lean` 68, `Cost.lean` 231, `Controls.lean` 145, `Kernel.lean` 229, `Main.lean` 220. Per
hypothesis: H1 257 of 400, H2 448 of 750, H3 456 of 650, H4 254 of 300, H5 472 of 800; package 1285
of 2400. Non-Lean: `vectors_cpu.rs` 80 of 250, `check_vectors.py` 172 of 250. Every definition is in
a module of the first hypothesis that uses it (kernels A and B and `ofRows`, `ofList` in
`Certificate.lean`, used first by C2; `indices` in `Finder.lean`), so rule 5 changes no count.
Every Lean process ran under `ulimit -v` of 4 GiB; none failed.

## Records

- `records/build.json`: one run of the build of check.sh (wall time, peak resident set size by
  `getrusage`, exit code, toolchain, CPU, date, revision). check.sh writes its own run to
  `out/build.json`, never to `records/`.
- `cost.json`: the `Evidentc.Cost` counts of the four emitted functions, compared with the generator
  by `scripts/cost-check.py`.
- `tested-claims.txt`: the tested claims and the values check.sh observes (`out/tested-claims.json`).

## Running

```sh
RUSTUP_TOOLCHAIN=1.97.1 bash experiments/separable-conv/check.sh
```

It needs lake, python3, rustc 1.97.1 and naga-cli. Generated files go to `out/`, which is not
tracked: `lake exe generate (rust | wesl | vectors | finder | manifest | cost | check SPEC)`.

## Correction of the pre-registration's attribution (2026-12-07)

Section 1.1 of `PREREGISTRATION.md` is headed "Decisions of the maintainer reflected here", and
its item 2 says that "at review the maintainer settled the reading: `Int`". Both overstate who
made these decisions. The three answers of section 1.1, including the reading `Int` of item 2,
were settled under the maintainer's standing delegation of design choices by the agents that
wrote and reviewed the pre-registration (the reading `Int` by its reviewer, written in by its
author), and were reported when made. The maintainer did not record them, and the
repository holds no record of the maintainer choosing `Int`. The pre-registration itself is not
edited after its acceptance. This note corrects its attribution only; none of the answers, the
hypotheses or the results changes.

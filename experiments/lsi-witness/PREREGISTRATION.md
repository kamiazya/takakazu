# lsi-witness: pre-registration

This document was written before any definition or proof of the experiment. It fixes the
question, the scope, the hypotheses, the acceptance criteria and the negative controls, so
that the results in `README.md` can be read against it. It is not updated as the experiment
changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

`experiments/ntt-convolution` proves that a cyclic convolution modulo `m` can be computed
through a number-theoretic transform (`intt_mul_ntt`). Nothing in the repository says when a
given computation *is* a cyclic convolution, so the choice of the transform route would rest
on the surface form of an expression. Can a small reified language of operators on sequences
be analysed by a checker whose positive verdict carries a witness (an impulse response `h`)
with a theorem that the operator is the cyclic convolution with `h` on every input, whose
negative verdicts carry counterexamples proven to break linearity or shift invariance, and
which says `unknown` instead of guessing, with the cases where it says `unknown` about an
operator that is in fact linear and shift invariant shown explicitly?

## 2. Existing representations checked first, and why none is used

Before defining a language, the following were read for a representation with the same role
(an expression over whole sequences that an analysis can inspect and that has a denotation as
a function of sequences):

| Candidate | What it is | Why it does not fit |
|---|---|---|
| `Evidentc.Ir.Expr`, `Ir.Program`, `Ir.ArrayProgram` (`Evidentc/Ir.lean`) | scalar `u32` expressions and straight-line programs of named words, with one or several result words | the values are `BitVec 32` with wrapping arithmetic modulo `2^32`; arithmetic modulo `m` is only an explicit `%` inside a scalar expression, so linearity over the residues modulo `m` is not a property of the semantics; there is no sequence-valued term, so a shift or a convolution exists only as `n` separate scalar expressions, and recognizing it would mean recovering structure from unrolled scalar code, which is the surface-pattern problem itself; the length is fixed by the number of parameters |
| `Ir.IndexedProgram` (`Evidentc/Ir/Indexed.lean`) | in-place updates of one array of `u32` words with indices proven in range | it is imperative (loads, stores, loops), not a term over sequences; it states explicitly that no index wraps ("Boundary rule"), so cyclic indexing would be written as clamped or explicit index arithmetic on `u32`; the same `2^32` arithmetic as above |
| `Ir.Let`, `Ir.Loop`, `Ir.Horner`, `Ir.Exp`, `Ir.U64`, the `F32` variants (`Evidentc/Ir/*.lean`) | lets, loops, polynomial evaluation, `u64` pairs and `f32` expressions over the same words | same reasons: scalar words, no sequence term, no residue semantics |
| `ModelFrontend.Exp`, `Body`, `Model` (`experiments/model-frontend`) | a well-scoped term language over `BitVec 32` variables, translated to `Ir.Program` | scalar `BitVec 32` terms only; no sequences, no shift, no residues modulo `m` |
| `TransformComposition` passes (`experiments/transform-composition`) | a contract for semantics-preserving passes between program languages | it relates whole programs of two languages; it has no operator terms and no analysis of properties of one program |
| `ModularArithmetic.Poly` (`experiments/modular-arithmetic`) | `+` and `*` over two scalar inputs and constants, evaluated on naturals and on residues | scalar, two variables; no sequence, no shift |
| `NttConvolution` (`experiments/ntt-convolution`) | `ntt`, `intt`, `cconv`, `lconv` as Lean functions on `Nat → Nat` | these are the denotations to compare with, not a reified language: a Lean function cannot be inspected by an analysis |

None has a term for a sequence-valued operator with a residue semantics, so a small language
is defined here (section 3). It reuses the sequence model of `experiments/ntt-convolution`
(sequences as `Nat → Nat` read on the indices below `n`) and its definitions `cconv`, `ntt`,
`intt` and `sum` with their lemmas, through a Lake path dependency on that experiment; none of
them is redefined.

## 3. The language and the checker

**Operators.** `Op` is an inductive type; `eval n m op x` is the output sequence, a function
`Nat → Nat` whose values on the indices `i < n` are residues below `m` (the value at other
indices is not used). `x` is the input sequence.

| Constructor | Output at index `i < n` |
|---|---|
| `input` | `x i % m` |
| `shift k a` | `a ((i + n - k % n) % n)`: cyclic delay by the constant `k` |
| `scale c a` | `c * a i % m` |
| `add a b` | `(a i + b i) % m` |
| `mul a b` | `a i * b i % m`: pointwise product of two operator outputs |
| `addConst c a` | `(a i + c.getD i 0) % m`, for a list `c` of naturals: adds a constant sequence |
| `square a` | `a i * a i % m`: a pointwise nonlinear operation |
| `zshift k a` | `a (i - k)` if `k ≤ i`, else `0`: zero-padded (non-cyclic) delay |
| `trunc l a` | `a i` if `i < l`, else `0`: truncation to the first `l` indices |

There is no subtraction; `a - b` is `add a (scale (m - 1) b)`.

**Properties.** For `n` and `m`, with sequences compared on the indices `i < n` and input
sums and multiples formed as natural numbers:

- `Linear n m op`: for all `x`, `y`, `c` and `i < n`, `eval (x + y) i = (eval x i + eval y i) % m`
  and `eval (c • x) i = c * eval x i % m`.
- `ShiftInvariant n m op`: for all `x`, `s` and `i < n`, `eval (cshift s x) i = cshift s (eval x) i`,
  where `cshift s x i = x ((i + n - s % n) % n)`.

**Checker.** `analyze n m op : Verdict` with

| Verdict | Meaning |
|---|---|
| `lsi h` | `h` (a list of length `n`) is an impulse response: the operator is the cyclic convolution with `h` |
| `notLinear w` | `w` is a counterexample to additivity (`x`, `y`, `i`) or to homogeneity (`c`, `x`, `i`), inputs as lists |
| `notShiftInvariant w` | `w` is a counterexample (`x`, `s`, `i`) |
| `unknown` | none of the above was established |

`analyze` first tries a structural recognition: `input` has `h = δ_0`; `shift k a` has
`cshift k h_a`; `scale c a` has `c * h_a % m`; `add a b` has `(h_a + h_b) % m`. Any other
constructor, or a child without an impulse response, gives no structural result. It then
searches a fixed finite probe set (the zero sequence, the impulses `δ_j` for `j < n`, the
all-ones sequence and the ramp `i + 1`; scalars `2` and `m - 1`; shifts `1 .. n - 1`) for a
counterexample to linearity, then to shift invariance, and returns a negative verdict only
with a counterexample that it has checked by evaluating the whole operator. If neither step
succeeds it returns `unknown`. Children are never refuted on their own: a non-linear child
does not make its parent non-linear (`scale 0 (square input)` is the zero operator).

## 4. Hypotheses

- **H1 (soundness of recognition).** For every `n ≥ 1`, `m ≥ 1`, operator `op` and list `h`:
  if `analyze n m op = lsi h`, then for every input `x` and every `k < n`,
  `eval n m op x k = cconv n (h.getD · 0) x k % m`, with `cconv` the definition of
  `experiments/ntt-convolution`. Proven for every operator, not for examples.
- **H2 (soundness of refutation).** If `analyze n m op = notLinear w`, then `w` refutes
  linearity when evaluated, and `¬ Linear n m op`; if it returns `notShiftInvariant w`, then
  `w` refutes shift invariance when evaluated, and `¬ ShiftInvariant n m op`. Proven for every
  operator. It is also proven that a cyclic convolution modulo `m` is linear and shift
  invariant, so an operator with the verdict `lsi h` is `Linear` and `ShiftInvariant`, and a
  positive and a negative verdict cannot both be correct for one operator.
- **H3 (completeness on a fragment, and its limit).** For every operator built from `input`,
  `shift`, `scale` and `add` only, `analyze` returns `lsi h` for some `h` (proven). Outside
  that fragment the checker is incomplete, and this is shown by theorems, each stating both
  that the operator is the cyclic convolution with a given `h` on every input (so it is
  linear and shift invariant) and that `analyze` returns `unknown` on it (decided by the
  kernel for `n = 4`, `m = 17`):
  1. `addConst [1,1,1,1] (addConst [16,16,16,16] input)`: the constants cancel modulo 17; it
     is the identity, `h = δ_0`.
  2. `mul input (addConst [3,3,3,3] (scale 0 input))`: a product with a sequence that is
     constant; it is `3 x`, `h = 3 δ_0`.
  3. `scale 0 (square input)`: zero times a nonlinear operator; `h = 0`.
  4. `add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))`: the
     zero-padded parts cancel, leaving the cyclic shift; `h = δ_1`.
  5. `zshift 0 input` and `trunc 4 input`: boundary operators whose parameters make them the
     identity; `h = δ_0`.
- **H4 (transform route).** If `analyze n m op = lsi h` and the parameters are admissible in
  the sense of `experiments/ntt-convolution` (`Admissible m n w ninv`, `winv` the inverse
  root), then for every `x` and `k < n`, `intt (fun i => ntt h i * ntt x i % m) k = eval op x k`:
  the substitution of the transform route for the operator is exact. Proven as a corollary of
  H1 and `intt_mul_ntt`, and evaluated on the vectors for the instance `n = 8`, `m = 65521`
  (`instance_accepts` of that experiment).

## 5. Acceptance criteria

- H1, H2, H3 (the fragment theorem and the five incompleteness theorems) and H4: theorems in
  `Axioms.lean`, each depending on `propext`, `Classical.choice` and `Quot.sound` only (no
  `native_decide`, no `Lean.ofReduceBool`), checked by `scripts/check-axioms.py`. Every theorem
  that a proven claim of the manifest names is in `Axioms.lean`, which `check.sh` checks.
- Vectors: `lake exe generate vectors` prints, for `n ∈ {4, 8, 16}` and `m ∈ {17, 65521}`,
  200 operators per pair (1200 in total) drawn by a fixed deterministic generator of depth at
  most 3, plus the named controls of section 6, each with the verdict and its witness. An
  oracle in Python (`check_vectors.py`, run with `python3 -I`), sharing no code with the
  generator, parses each operator, evaluates it with its own evaluator, and:
  - for every `lsi h`: compares the operator with the plain double-loop cyclic convolution
    with `h` on 20 random inputs; **expected mismatches: 0**;
  - for every negative verdict: re-evaluates the witness and requires it to break the stated
    property; **expected invalid witnesses: 0**;
  - for every operator of the fragment of H3: **expected verdicts other than `lsi`: 0**;
  - for every `unknown`: searches 20 random inputs, scalars and shifts for a counterexample
    and reports two counts, refuted by sampling (a refutation the checker missed) and not
    refuted (possibly linear and shift invariant; sampling proves nothing). These counts, and
    the number of each verdict, are reported, not predicted; they are not pass criteria.
  - for `n = 8`, `m = 65521`: for every `lsi h`, the transform route (`pow`-based transforms
    in Python) equals direct evaluation on the same inputs; **expected mismatches: 0**.
- The manifest states the counts and tool versions that `check.sh` observed, verified by
  `scripts/tested-claims.py`, with a teeth control.

## 6. Negative controls

Each must be rejected, as a theorem decided by the kernel or as a failing step that
`check.sh` requires to fail:

1. **Nonlinear operators are refuted.** `square input` and `addConst [1,0,0,0] input`
   (`n = 4`, `m = 17`) give `notLinear` with a witness; `mul input input` likewise.
2. **Incompatible boundaries are refuted.** `zshift k input` for `k = 1, 2, 3` and
   `trunc l input` for `l = 1, 2, 3` (`n = 4`, `m = 17`) give `notShiftInvariant` with a
   witness (they are linear, so not `notLinear`). The same for `n = 8`, `m = 65521`,
   `zshift 3` and `trunc 5`.
3. **A mutated checker is caught.** Three mutants of `analyze`, each selectable in the
   generator, must each make the oracle fail with exit code 1 (and the unmutated run pass):
   (a) `addConst c a` recognized with the impulse response of `a` (the constant dropped);
   (b) `zshift k a` recognized as `shift k a`; (c) the first probe returned as a `notLinear`
   witness without checking it. For each, a theorem also shows on one concrete operator that
   the mutant's verdict violates H1 or H2.
4. **A changed vector is caught.** A copy of the vectors with one impulse response changed
   must make the oracle fail and report exactly that line.
5. **Wrong tested value.** The manifest with a wrong count fails the verification of the
   tested claims (`tested-claims.py teeth`).

## 7. Claims of the manifest (planned)

- proven: `recognition_sound` (H1), `refutation_sound` (H2), `fragment_complete` (H3,
  fragment), `incompleteness_examples` (H3, the five theorems), `transform_route_exact` (H4),
  `negative_controls` (controls 1 to 3 as theorems).
- tested: `oracle_matches_vectors` (the counts of section 5), `mutants_caught`.
- assumed: `definitions_home_made` (that `Linear` and `ShiftInvariant` are the usual
  notions; the oracle is written independently).
- unknown: `approximate_properties` (section 8), `completeness_beyond_fragment` (which
  operators outside the fragment are linear and shift invariant is not decided by the
  checker), and any other structural property.

## 8. Stopping rule and out of scope

**Stopping rule.** The proofs are budgeted at about 800 lines of Lean for H1 to H4 together,
and each Lean process at 4 GiB of virtual memory, as in `experiments/ntt-convolution`. If H1
or H2 cannot be proven within about twice that budget, the work stops and the hypothesis is
recorded as unknown with the obstacle; the checker is not narrowed after the fact to make a
proof go through without recording that change as a deviation, and no hypothesis is restated
as tested. If a decided example of H3 needs more than the kernel's default resources at
`n = 4`, it may use a smaller `n` (recorded as a deviation), not `native_decide`.

**Out of scope.** Approximation: every value here is an exact residue, so no
floating-point or other approximate property is analysed; whether an operator is linear or
shift invariant up to a rounding error is an unknown claim, not a result. Other structural
properties named in the issue (separability, symmetry, periodicity, sparsity, low rank),
multi-dimensional sequences, non-cyclic (linear) convolution with padding as a recognized
form, operators with several inputs, composition of operators with each other (other than
through the constructors above), recognition from `Ir` programs or from unrolled scalar code,
generated Rust or WGSL, cost and timing, and choosing between the direct and the transform
route. That the checker can be extended to any of these is a hypothesis for later work.

**Placement.** One unit, `lsi-witness/package`, proposed for `model-kernel`: it solves one
problem (recognizing cyclic convolution in one small operator language, with its claims), and
it requires other experiments (`ntt-convolution`, and through it `modular-arithmetic`), which
the closure rules of the shared cores and of `shared-math` exclude but `model-kernel` does not
constrain. It is proposed for assessment, not placed.

# lsi-witness

A small reified language of operators on cyclic sequences of residues modulo `m`, and a checker that decides, with a witness, whether an operator is a cyclic convolution. Its positive verdict carries an impulse response `h` with a theorem that the operator is the cyclic convolution with `h` on every input; its negative verdicts carry a counterexample, proven to break linearity or shift invariance; otherwise it says `unknown`. The convolution and the transforms are those of `experiments/ntt-convolution`, through a Lake path dependency; nothing of that experiment is redefined. The proofs use Lean core, evidentc (for the manifest) and that experiment only, no mathlib.

Everything here is an exact residue: no floating point occurs, and no approximate property is analysed (claim `approximate_properties`, unknown).

The question, the hypotheses, the controls and the stopping rule were fixed before any definition or proof, in [PREREGISTRATION.md](PREREGISTRATION.md); departures from it are listed under "Deviations from the pre-registration".

## Question

Can an operator be recognized as a cyclic convolution, so that the transform route of `experiments/ntt-convolution` can replace it, from a checkable witness rather than from the surface form of an expression; can operators that are not convolutions be rejected with a counterexample; and where does such a checker have to say `unknown` about an operator that is in fact a convolution?

## Result

- **Recognition is sound** for every length `n`, modulus `m` and operator (`recognition_sound`): if `analyze n m op = lsi h`, then `eval n m op x k = cconv n (ofList h) x k % m` for every input `x` and every `k < n`. Such an operator is linear and shift invariant (`lsi_linear`, `lsi_shiftInvariant`).
- **Refutation is sound** for every operator (`refutation_sound_linear`, `refutation_sound_shift`): a `notLinear` or `notShiftInvariant` verdict carries a witness that breaks the property when the whole operator is evaluated on it, and the property does not hold.
- **Complete on a fragment, incomplete outside it.** Every operator of `input`, `shift`, `scale` and `add` is recognized (`fragment_complete`). Six operators outside that fragment are proven to be cyclic convolutions on every input and get `unknown` (the `unknown_*` theorems, below).
- **The transform route is exact** for every recognized operator under admissible parameters (`transform_route`), in particular for `n = 8` and the instance of `experiments/ntt-convolution` (`transform_route_instance`).
- **Tested** on 1217 operators (17 named controls and 1200 drawn at random for `n` in 4, 8, 16 and `m` in 17, 65521) against an oracle in Python that shares nothing with the generator: 0 failed lines. Verdicts: `lsi` 713, `notLinear` 359, `notShiftInvariant` 72, `unknown` 73. Random sampling refuted none of the 73 `unknown` verdicts; that proves nothing about them.

## Design

**Sequences and operators.** A sequence is a function `Nat → Nat` read on the indices below `n`, as in `experiments/ntt-convolution`. `Op` has one input `x`; `eval n m op x` is the output, whose values below `n` are residues:

| Constructor | Output at the index `i < n` |
|---|---|
| `input` | `x i % m` |
| `shift k a` | `a ((i + n - k % n) % n)`: cyclic delay by `k` |
| `scale c a`, `add a b` | `c * a i % m`, `(a i + b i) % m` |
| `mul a b`, `square a` | `a i * b i % m`, `a i * a i % m` |
| `addConst c a` | `(a i + c[i]) % m`, for a list `c` (zero past its end) |
| `zshift k a` | `a (i - k)` for `k ≤ i`, else `0`: zero-padded delay |
| `trunc l a` | `a i` for `i < l`, else `0` |

**Properties.** `Linear n m op`: additive and homogeneous on the indices below `n`, modulo `m`, for every input (sums and multiples of inputs formed as natural numbers). `ShiftInvariant n m op`: `eval (cshift s x) i = cshift s (eval x) i` for every `x`, `s` and `i < n`, with `cshift s x i = x ((i + n - s % n) % n)`.

**Checker.** `analyze n m op` first tries `structural`, which builds an impulse response from `input` (`δ_0`), `shift` (the response delayed cyclically), `scale` and `add`, and gives nothing for any other constructor or for a child without a response. It then searches a fixed set of probes for a counterexample, to linearity first (every ordered pair of probes for additivity, the scalars `2` and `m - 1` for homogeneity), then to shift invariance (every probe and delay `1` to `n - 1`), at every index. The probes are zero, the impulses `δ_j`, all ones and the ramp `1, ..., n`. A counterexample is returned only after it is checked by evaluating the whole operator (`LinWitness.breaks`, `SiWitness.breaks`). Children are never refuted on their own: `scale 0 (square input)` has a nonlinear child and is the zero operator.

## Theorems

In `LsiWitness/`; `lake env lean Axioms.lean` lists 47 names, 44 of this package and 3 of `NttConvolution` that the proofs rely on. Each depends on axioms among `propext`, `Classical.choice` and `Quot.sound` only, which check.sh checks (`scripts/check-axioms.py`).

| Theorem | Statement |
|---|---|
| `recognition_sound` | `analyze n m op = lsi h` → `∀ x, ∀ k < n, eval n m op x k = cconv n (ofList h) x k % m` |
| `structural_sound` | the same for `structural`, with the usual form `cv n h x k = Σ_{j<n} h j * x ((k + n - j) % n)` |
| `cv_shift`, `sum_rotate` | delaying the impulse response delays the output; a sum over the indices below `n` is invariant under a rotation of the index |
| `cv_linear`, `cv_shiftInvariant`, `lsi_linear`, `lsi_shiftInvariant` | an operator that is the convolution with some `h` modulo `m` on every input is `Linear` and `ShiftInvariant`; so is every operator with the verdict `lsi h` |
| `refutation_sound_linear`, `refutation_sound_shift` | `analyze = notLinear w` → `w.breaks = true ∧ ¬ Linear`; `analyze = notShiftInvariant w` → `w.breaks = true ∧ ¬ ShiftInvariant` |
| `fragment_complete` | `op.basic = true` (only `input`, `shift`, `scale`, `add`) → `∃ h, analyze n m op = lsi h` |
| `unknown_const_cancel`, `unknown_const_product`, `unknown_zero_nonlinear`, `unknown_boundary_cancel`, `unknown_boundary_identity` | for `n = 4`, `m = 17`: the operator is `cconv 4 (ofList h) x k % 17` on every input (for every `x`), and `analyze` returns `unknown` (decided by the kernel); see "Incompleteness" |
| `transform_route`, `transform_route_instance` | `Admissible m n w ninv`, `winv % m = w^(n-1) % m`, `analyze n m op = lsi h`, `k < n` → `intt m n winv ninv (fun i => ntt m n w (ofList h) i * ntt m n w x i % m) k = eval n m op x k`; for `n = 8`, `m = 65521`, `w = 7669`, `winv = 57490`, `ninv = 57331` with no hypothesis left |
| `refuted_nonlinear`, `not_linear_controls`, `refuted_boundary`, `not_shiftInvariant_controls`, `zshift_linear`, `trunc_linear` | the refutation controls below |
| `mutant_dropConst_wrong`, `mutant_zshiftCyclic_wrong`, `mutant_uncheckedWitness_wrong` | each mutant of the checker is wrong on one operator |

The proofs take no hypothesis on `n` or `m`: for `n = 0` the statements over `k < n` are empty, and for `m = 0` the reduction `% 0` is the identity.

## Incompleteness

Each of these operators is, for `n = 4` and `m = 17`, the cyclic convolution with the given `h` on every input (proven for every input, by reducing it pointwise to a recognized operator), and `analyze` returns `unknown` on it:

| Operator | What it is | Why the checker misses it |
|---|---|---|
| `addConst [1,1,1,1] (addConst [16,16,16,16] input)` | the identity, `h = δ_0` | the constants cancel modulo 17; `addConst` is not recognized, and on the probes the operator is linear and shift invariant |
| `mul input (addConst [3,3,3,3] (scale 0 input))` | `3 x`, `h = 3 δ_0` | a product with a sequence that is constant |
| `scale 0 (square input)` | zero, `h = 0` | zero times a nonlinear operator |
| `add (zshift 1 input) (add (shift 1 input) (scale 16 (zshift 1 input)))` | the cyclic delay by one, `h = δ_1` | the zero-padded parts cancel |
| `zshift 0 input`, `trunc 4 input` | the identity | boundary operators whose parameters make them trivial |

These are the limits of a syntactic recognizer with probe-based refutation: it decides no cancellation, no product with a constant sequence and no parameter that makes a boundary operator trivial. Which operators outside the fragment are convolutions is not decided (claim `completeness_beyond_fragment`, unknown).

## Vectors, oracle and controls

`lake exe generate vectors` prints each operator with its verdict and witness: the 17 named controls, then 200 operators of depth at most 3 for each of the six pairs of `n` in 4, 8, 16 and `m` in 17, 65521, drawn with a fixed xorshift32 sequence; the even ones from `input`, `shift`, `scale` and `add` only, the odd ones from every constructor. `check_vectors.py` (Python integers, run with `python3 -I`) parses each operator and evaluates it with its own evaluator:

| Check | Count | Failures |
|---|---|---|
| every `lsi h` against the double-loop cyclic convolution with `h`, on 20 random inputs below `2m` | 713 | 0 |
| every negative verdict's witness breaks the stated property | 431 (359 `notLinear`, 72 `notShiftInvariant`) | 0 |
| every operator of `input`, `shift`, `scale` and `add` only has the verdict `lsi` | 713 | 0 |
| for `n = 8`, `m = 65521`: the transform route with `pow` and the root `7669` (whose order 8 the oracle checks) equals direct evaluation on the same inputs | 121 | 0 |
| every `unknown`: 20 random trials each of additivity, homogeneity and shift invariance | 73 | refuted 0, not refuted 73 |

The oracle's counts of the verdicts must equal the generator's (`generate stats`), which check.sh requires.

Negative controls:

| Control | Expected and observed |
|---|---|
| nonlinear operators (`n = 4`, `m = 17`): `square input`, `addConst [1,0,0,0] input`, `mul input input` | `notLinear`, with the additive witnesses `(δ_0, δ_0, 0)`, `(0, 0, 0)` and `(δ_0, δ_0, 0)`; not `Linear` (`refuted_nonlinear`, `not_linear_controls`) |
| incompatible boundaries: `zshift k input` for `k = 1, 2, 3` and `trunc l input` for `l = 1, 2, 3` (`n = 4`, `m = 17`); `zshift 3 input` and `trunc 5 input` (`n = 8`, `m = 65521`) | `notShiftInvariant`, each with the witness input `δ_0`; not `ShiftInvariant`; they are `Linear` for every `n` and `m` (`zshift_linear`, `trunc_linear`), so they are not refuted as nonlinear (`refuted_boundary`, `not_shiftInvariant_controls`) |
| a mutated checker: `drop-const` (`addConst c a` recognized as `a`), `zshift-cyclic` (`zshift` recognized as `shift`), `unchecked-witness` (the first probe returned as a `notLinear` witness unchecked) | the oracle fails on each, exit code 1, with 46, 36 and 354 failed lines; a theorem shows each wrong on one operator (`mutant_*_wrong`) |
| a copy of the vectors with one impulse response changed | the oracle fails with exactly that line reported |
| the manifest with a wrong count of the operators | `tested-claims.py teeth` fails the verification |

## Claims

The manifest (`lake exe generate manifest`) lists each claim with its status and evidence; the tested ones are verified against what check.sh observed (`tested-claims.txt`).

| Claim | Status |
|---|---|
| `recognition_sound`, `lsi_properties`, `refutation_sound`, `fragment_complete`, `incompleteness_examples`, `transform_route_exact`, `negative_controls` | proven |
| `definitions_home_made` | assumed |
| `oracle_matches_vectors`, `mutants_caught` | tested (check.sh) |
| `approximate_properties`, `completeness_beyond_fragment`, `not_covered` | unknown |

## Scope

One input sequence, one dimension, cyclic indexing, residues modulo `m`, and the two properties linearity and shift invariance. Recognition is of the cyclic convolution only, from the reified operator, not from programs of the evidentc IR or from scalar code.

## Limitations

- Approximation: linearity or shift invariance up to a rounding error, of operators on floating-point numbers, is not analysed (`approximate_properties`).
- Completeness outside the fragment of `input`, `shift`, `scale` and `add` (`completeness_beyond_fragment`); the incompleteness is shown by the six theorems above.
- The probes are a fixed finite set: a `notLinear` or `notShiftInvariant` verdict is proven correct when given, but an operator that breaks a property only on other inputs gets `unknown`. On the 73 `unknown` verdicts of the vectors, random sampling found no such case; sampling is not a proof.
- Separability, symmetry, periodicity, sparsity, low rank, several dimensions or inputs, the linear convolution with padding as a recognized form, composition of operators beyond the constructors, generated Rust or WGSL, cost and timing, and the choice between the direct and the transform route (`not_covered`).
- That `Linear` and `ShiftInvariant` are the usual notions is assumed (`definitions_home_made`); `cv_linear` and `cv_shiftInvariant` and the independent oracle constrain them.

## Deviations from the pre-registration

- H1 was registered for `n ≥ 1` and `m ≥ 1`; the theorems hold with no hypothesis on `n` or `m`, so none was added.
- The planned manifest claims of section 7 are kept; two are added: `lsi_properties` (the statement of H2 that a convolution is linear and shift invariant, a separate proven claim) and `not_covered` (the out-of-scope list of section 8, unknown).
- Section 5 fixed 200 operators per pair drawn by a deterministic generator; the generator alternates between the fragment and every constructor, so that both the fragment check and the other verdicts have many cases. This is a choice of the drawing, fixed before the vectors were first checked; the counts above are what it gave.
- The random inputs of the oracle are below `2m`, so that inputs that are not residues are exercised too; section 5 did not fix their range.
- The two sampling counts of the `unknown` verdicts are the oracle's, not the generator's; the manifest states them as constants in `Main.lean` (`unknownRefuted = 0`, `unknownOpen = 73`), and tested-claims.txt requires them to be what check.sh observes.
- Proof size: the five modules of `LsiWitness/` have 790 lines with their definitions and comments, within the budget of section 8.
- Section 5 says that the manifest states the counts and the tool versions that check.sh observed. The manifest states the counts only; the versions of Lean (from `lean-toolchain`) and Python are not in it.

## Searched before writing

The existing representations were checked before the language was defined (PREREGISTRATION.md, section 2): `Evidentc.Ir.Expr`, `Ir.Program`, `Ir.ArrayProgram`, `Ir.IndexedProgram` and the other IR families (scalar `u32` words with wrapping arithmetic, no sequence-valued term, no residue semantics, no wrapping index); `ModelFrontend.Exp` (scalar `BitVec 32` terms); the passes of `experiments/transform-composition` (relations between program languages); `ModularArithmetic.Poly` (two scalar inputs). None has a sequence-valued operator with a residue semantics. From `experiments/ntt-convolution` this package uses `sum` and its lemmas (`sum_congr`, `sum_mod_congr`, `sum_add`, `mul_sum`, `sum_ite_eq`), `cconv`, `cconv_eq`, `ntt`, `intt`, `Admissible`, `intt_mul_ntt` and the instance (`M`, `W`, `WINV`, `NINV`, `instance_accepts`). The rotation of the index of a sum (`sum_rotate`) is not in that experiment or in Lean core v4.19.0, and is proven here.

## Placement

One unit, `lsi-witness/package`, is proposed for `model-kernel` in `governance/units.json`: it solves one problem (recognizing the cyclic convolution in one small operator language) with its claims, and it requires another experiment, which the closure rules of the shared cores and of `shared-math` exclude and `model-kernel` does not constrain. It is proposed for assessment, not placed.

## Running

```
bash experiments/lsi-witness/check.sh
```

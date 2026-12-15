# Pre-registration: conformance-harness

Written before the harness was run on any model. Later changes to this file are listed at the end, with the reason, and do not replace the text above them.

## Question

The experiments check generated code against their models with programs of their own: a `vectors_cpu.rs` per experiment, a `check_vectors.py` per experiment, and one GPU program per experiment in `experiments/gpu-conformance`. Each mixes four things: the test specification (inputs, expected outputs, which outputs are compared), the invocation of a target (how inputs are encoded and a function is called), the comparison of observations (exact bits, equality up to NaN, a tolerance) and the evidence (counts printed for `scripts/tested-claims.py`). Can these be separated so that a model supplies only a specification, a target supplies only an adapter, and the comparison, the outcome kinds and the evidence are shared, without weakening any existing check?

## Hypotheses

- H1. A test specification can be data: which fields of an existing vectors file are inputs, which are the expected outputs of which operation, and which comparator contract applies to each operation. The same specification can then be given to every target.
- H2. A runner shared by every model can classify each case as passed, failed, unsupported, skipped or unavailable, and decide a verdict that is never `pass` when no case was applicable, when a case was skipped or unavailable, or when a required operation has no passed case. The decision rule can be stated and proven in Lean, and the Rust runner can be checked against a table that the Lean definitions print.
- H3. For two models with existing vectors (two-sum and splitmix64), a Rust adapter of a few dozen lines per model reproduces the counts that the experiments' own `vectors_cpu.rs` report on the same vectors: the number of compared words, of words that are NaN on both sides, of those with different NaN bits, and of mismatched words (0 for both models at the time of writing).
- H4. The expected values come from the Lean model's vectors, and the runner uses them only after the experiment's own independent oracle (its `check_vectors.py`, written from IEEE 754 or from the reference C code, not from the Lean model) has accepted the same file. Agreement between two targets is reported but never counted as a pass.

## Acceptance criteria

The experiment supports the hypotheses only if all of these hold in `check.sh`:

1. The Lean theorems about comparator contracts and verdicts build without `sorry` and depend on Lean's three standard axioms only (`scripts/check-axioms.py`).
2. The Rust runner's decisions equal the decisions printed by the Lean definitions on every row of that table.
3. For each of the two models, the Rust adapter's counts equal the counts of the experiment's own `vectors_cpu.rs` on the same vectors file (H3), and every required operation has at least one passed case.
4. Each run is recorded with `scripts/tested-claims.py` (no new record format), with the SHA-256 digests of the specification, the vectors, the oracle script and the emitted target source, and a record verifier accepts the fresh record.
5. Every negative control below is rejected, for the reason stated.

A count that differs from the experiment's own check, or a negative control that is accepted, refutes the corresponding hypothesis for this prototype; it is reported as such and the criterion is not changed to pass.

## Negative controls

Each must be rejected (nonzero verdict or a refused record), and the reason of the rejection must be the stated one:

| Control | How it is made | Expected rejection |
| --- | --- | --- |
| stale record | a record verified after the vectors file changed by one word | the verifier reports a digest mismatch |
| fabricated record | a fresh record with one count changed | the verifier reports that the verdict or the counts disagree, or `tested-claims.py same` reports a difference from a rerun |
| wrong comparator | a specification whose contract for an operation is changed | the verifier reports a digest mismatch of the specification; and a contract too weak for the model (a wide tolerance) accepts a mutant that the declared contract rejects, which shows why the contract belongs to the specification |
| skipped checks | a run that skips some cases | verdict not `pass`, reason: skipped cases |
| wrong encoding | an adapter that encodes inputs wrongly (halves of a 64-bit state exchanged; operands exchanged where the operation is not symmetric) | verdict `fail`, failed cases |
| missing coverage | a target without the capability for one required operation; and a vectors file with no lines | verdict not `pass`, reason: an operation without a passed case, or no applicable case |
| unavailable target | a target that cannot run on the machine | verdict not `pass`, reason: unavailable cases |
| mutant agreeing across targets | the emitted Rust changed in one operation, built as two targets (unoptimized and optimized) whose observations are identical | the targets agree, and the verdict against the model's vectors is `fail` |

## What this does not test

- WGSL. A WGSL adapter needs a Vulkan driver (Mesa lavapipe in `experiments/gpu-conformance`); the machine on which this experiment was first run has none, so that adapter is not part of this registration's acceptance.
- Random inputs. The existing checks also test relations on 2^24 pseudo-random inputs; the harness here runs the vectors only, and those checks stay where they are.
- Whether the independent oracles are correct. They are reused, not re-examined.

## Changes after registration

None.

# conformance-harness

Can the conformance checks of generated code be split into parts that a model, a target and a shared runner each supply once, without weakening the checks that exist? This experiment prototypes that split on two models with existing vectors, two-sum and splitmix64, with a Rust target. The hypotheses, the acceptance criteria and the negative controls were written down before the first run, in [PREREGISTRATION.md](PREREGISTRATION.md).

## The split

| Part | Supplied by | Here |
| --- | --- | --- |
| test specification: inputs, expected words, contract per operation | the model, once for every target | `specs/<model>.spec`, a few lines that map the fields of the model's existing vectors file to operations |
| independent oracle: why the expected words are right | the model, once | each model's own `check_vectors.py` (written from IEEE 754, or from the reference C code, not from the Lean model), run on the same vectors file before any target |
| target invocation: encoding of inputs, the call, decoding of results; capabilities; availability | the target, once per model | `runner/rust_<model>.rs`, an implementation of the trait `Target` |
| comparison, outcomes, verdict, coverage, report | shared | `runner/harness.rs`, which uses `scripts/f32_results.rs` for equality up to NaN |
| evidence | shared | the run's counts and the SHA-256 digests of every file it used, recorded with `scripts/tested-claims.py` and checked by `verify_record.py` |

A comparator contract is one of `exact-bits`, `nan-equal` (the equality of `scripts/f32_results.rs`), `ulps:K` (at most K steps apart on the ordered line of binary32 values, never a NaN) and `declared-failure` (the model declares that the call fails, and the target must report a failure). The contract belongs to the specification, not to the adapter. Each case ends in one of five outcomes: `unavailable` (the target cannot run here), `unsupported` (the target lacks the operation), `skipped` (not executed), `failed` and `passed`. A run's verdict is `fail` when a case failed, `pass` only when every case passed and every operation of the specification has a passed case, and `incomplete` otherwise. So a run with no case, a skipped case, an unavailable target or an operation that no case covered never passes.

Agreement between two targets is reported (`agree`) but is not an input of a verdict: two targets can agree on a result that the model rejects.

## Inventory of the existing checks

Counted from the files of `experiments/` (the presence of a file, or a word in `check.sh`; not from reading each check):

| What | Experiments |
| --- | --- |
| `vectors_cpu.rs`: emitted Rust against vectors printed by the Lean model | 42 |
| `check_vectors.py`: an independent Python implementation checked against the Lean vectors | 31, no two identical; all but contract-shrinking and runtime-monitor also have a `vectors_cpu.rs` |
| `check.sh` mentions mutants or mutated programs | 40 (counted by the word only) |
| a committed GPU record of `experiments/gpu-conformance` named in `tested-claims.txt` | 20: block-scan, conversions, derive-rayleigh, evident-kernels, exact-sum, exp-f32, fixed-point, float-float, heat-grid, overflow-policy, posterize-f32, prefix-xor, scalar-params, splitmix64, storage-lowering, swar-byte-eq, tile-pattern, two-sum, vector-length, wave-grid |
| a program that includes `scripts/f32_results.rs` | 9: binary-format, complex-pairs, exact-sum, exp-f32, float-float, forward-dual, posterize-f32, two-sum, vector-length |

How the existing programs divide the four concerns:

- A `vectors_cpu.rs` holds all four in one program: it parses the vectors (specification), calls the emitted functions with `from_bits` and `to_bits` (invocation), compares with `f32_results.rs` or `==`, chosen in its code (comparison), and prints lines that `check.sh` reads with `tested-claims.py grab` (evidence). All words of a line are compared in one counter; operations are not counted on their own. Many also test relations on pseudo-random inputs in the same program.
- A `check_vectors.py` is the independent oracle and only that: it checks the model's vectors, not a target.
- Each program of `experiments/gpu-conformance` requests its own adapter and builds its own pipeline (invocation), and compares the GPU's words with the emitted Rust on the CPU, that is with another target (comparison); exact-sum also compares with the model's vectors, and several also compare with a native implementation, a formula or relations checked on the GPU's results. Each prints the lines of a committed record (evidence). Where agreement with the CPU is the only comparison, the oracle of the GPU run is the CPU target.
- `scripts/tested-claims.py` (the evidence format) and `scripts/f32_results.rs` (the NaN equality) are already shared. This experiment reuses both and adds no record format.

## Claims

Proven, in Lean (`ConformanceHarness/Contract.lean`, `ConformanceHarness/Verdict.lean`); every theorem depends on `propext` and `Quot.sound` only, checked by `scripts/check-axioms.py` over `Axioms.lean`:

- `nan-equal` is reflexive and symmetric (`sameUpToNaN_refl`, `sameUpToNaN_symm`), is bit equality where one word is not a NaN (`eq_of_sameUpToNaN`), and never equates a NaN with a value (`sameUpToNaN_nan_value`); a tolerance never accepts a NaN (`withinUlps_nan`) and grows with its bound (`withinUlps_mono`).
- A contract never accepts word lists of different lengths (`accepts_value_length`); what `exact-bits` accepts, `nan-equal` accepts (`accepts_exactBits_nanEqual`); a declared failure is never met by a value (`declaredFailure_rejects_value`), and only a declared failure accepts a failure (`accepts_failure`).
- A case is `passed` only if the target was available, supported the operation, selected the case, made an observation and the contract accepted it (`classify_passed`); a case that was not executed is never `passed` (`classify_none`).
- `verdict` is `pass` exactly under its stated conditions (`verdict_pass_iff`); a passing run covers every required operation with a passed case (`verdict_pass_covers`) and has a passed case (`verdict_pass_nonempty`), so no run of zero cases passes (`verdict_nil`); it contains no failed, skipped or unavailable case (`verdict_pass_outcomes`, `verdict_skipped`); and a failed case makes the verdict `fail` (`verdict_failed`).

These are statements about the Lean definitions. That the Rust runner and `verify_record.py` implement them is tested, not proven.

Tested, by `check.sh` with rustc 1.97.1 on x86_64 Linux (the values that the check records in `out/tested-claims.json`):

- The Rust runner decides every row of the table that the Lean definitions print (`lake exe table`, 204 rows) alike, and rejects the table with one decision changed. This compares the two implementations on these rows only.
- two-sum, on the 20576 lines of its vectors, accepted first by its `check_vectors.py`: 123456 cases in six operations, all passed, verdict `pass`. The counts of compared words (123456), of words that are NaN on both sides (4367) and of mismatched words (0) equal those of `experiments/two-sum/vectors_cpu.rs` on the same file and the same emitted crate.
- splitmix64, on the 1017 lines of its vectors, accepted first by its `check_vectors.py`: 2034 cases in two operations, all passed, verdict `pass`; 1017 lines matched, as by `experiments/splitmix64/vectors_cpu.rs`.
- Every negative control below gives the stated result.

Refuted, for this prototype: that the adapter reproduces the count of NaN words with different bits that `vectors_cpu.rs` reports (part of criterion 3 of the pre-registration). The adapter observes 4089, `vectors_cpu.rs` 4081, on the same vectors and the same emitted crate. The bits of a NaN result depend on code generation (`scripts/f32_results.rs`), and the two programs call the functions from different code; under `nan-equal` the difference changes no outcome. Which operations account for it was not determined.

Unknown:

- A WGSL adapter. The machine of the first run has no Vulkan driver, so none was written; the programs of `experiments/gpu-conformance` are unchanged.
- Whether the split reduces the work of adding a model or a target. The two adapters have 54 and 48 lines and the specifications 14 and 9, against 249 and 107 lines of the two `vectors_cpu.rs`; but those also test relations or a native implementation on pseudo-random inputs, so the numbers do not measure the same work.
- Whether `check.sh` passes in CI, where it builds the generators of two-sum and splitmix64 in its own job.

## Negative controls

| Control | How | Result |
| --- | --- | --- |
| stale record | the vectors changed by one word after the run | rejected by `verify_record.py`: the digest of the vectors differs |
| fabricated record | one count raised; one passed case turned into a failed one while the verdict says `pass` | rejected by `verify_record.py` (the counts do not add up; the verdict differs from the counts) and by `tested-claims.py same` against the fresh record |
| wrong comparator | the specification with `exact-bits` for `two_sum_err` | rejected by `verify_record.py`: the contract and the digest of the specification differ. A run under `exact-bits` fails on NaN words with other bits, the reason `nan-equal` is declared |
| too weak a comparator | `ulps:4294967296` for `fast_two_sum_err`, on the two-sum mutant below | not wholly rejected: the tolerance hides all but 176 of the 20403 failures that `nan-equal` reports. This is why the contract belongs to the specification and is checked with the record |
| skipped checks | every second case selected | verdict `incomplete`, skipped cases |
| wrong encoding | operands exchanged (two-sum); halves of the state exchanged (splitmix64) | verdict `fail` |
| missing coverage | the target without `fma_err`; an empty vectors file | verdict `incomplete`: an operation without a passed case; no case |
| unavailable target | the target reports that it cannot run | verdict `incomplete`, unavailable cases |
| mutant that targets agree on | FastTwoSum with `z = s - b`; SplitMix64 with the carry of the lower sum dropped; each built unoptimized and optimized, as two targets | the two targets agree on every case, and each run's verdict against the model is `fail` (20403 and 982 failed cases) |

## What it does not detect

- An error in a model's independent oracle, or in the Lean model where the oracle agrees with it: the expected words are trusted once `check_vectors.py` accepts them.
- Faults outside the vectors: the runner runs no random inputs and no relations; those stay in each experiment's own check.
- A fabricated record whose counts are consistent, unless it is compared with a rerun or with a committed record.
- Target-specific semantics (the accuracy rules of WGSL, flushed subnormals, synchronization): a specification states what the model requires, and a target that may differ needs a contract or a test of its own.

## Running

```sh
bash experiments/conformance-harness/check.sh
```

It needs Lean (through elan), Python 3 and rustc. It runs the generators of `experiments/two-sum` and `experiments/splitmix64`, building their packages if needed.

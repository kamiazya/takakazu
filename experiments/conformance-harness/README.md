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

A comparator contract is one of `exact-bits`, `nan-equal` (the equality of `scripts/f32_results.rs`), `ulps:K` (at most K steps apart on the ordered line of binary32 values, never a NaN) and `declared-failure` (the model declares that the call fails, and the target must report a failure). The contract belongs to the specification, not to the adapter. Each case ends in one of five outcomes: `unavailable` (the target cannot run here), `unsupported` (the target lacks the operation), `skipped` (not executed), `failed` and `passed`. A run's verdict (`verdict`, given the operations that are required) is `fail` when a case failed; `pass` when at least one operation is required, every case passed or is unsupported for an operation that is not required, and every required operation has a passed case; and `incomplete` otherwise. The runner requires every operation of the specification, so there a run passes only when every case passed. A run with no case, a skipped case, an unavailable target or a required operation that no case covered never passes.

Agreement between two targets is reported (`agree`) but is not an input of a verdict: two targets can agree on a result that the model rejects.

## Inventory of the existing checks

Counted at commit d43a0e1369d38bef470222fe5bc003b7644b6de9, where this experiment was added, from the files of `experiments/` (the presence of a file, or a word in `check.sh`; not from reading each check):

| What | Experiments |
| --- | --- |
| `vectors_cpu.rs`: emitted Rust against vectors printed by the Lean model | 42 |
| `check_vectors.py`: an independent Python implementation checked against the Lean vectors | 31, no two identical; all but contract-shrinking and runtime-monitor also have a `vectors_cpu.rs` |
| `check.sh` mentions mutants or mutated programs | 40 (counted by the word only) |
| a committed GPU record of `tests/gpu-conformance` named in `tested-claims.txt` | 20: block-scan, conversions, derive-rayleigh, evident-kernels, exact-sum, exp-f32, fixed-point, float-float, heat-grid, overflow-policy, posterize-f32, prefix-xor, scalar-params, splitmix64, storage-lowering, swar-byte-eq, tile-pattern, two-sum, vector-length, wave-grid |
| a program that includes `scripts/f32_results.rs` | 9: binary-format, complex-pairs, exact-sum, exp-f32, float-float, forward-dual, posterize-f32, two-sum, vector-length |

How the existing programs divide the four concerns:

- A `vectors_cpu.rs` holds all four in one program: it parses the vectors (specification), calls the emitted functions with `from_bits` and `to_bits` (invocation), compares with `f32_results.rs` or `==`, chosen in its code (comparison), and prints lines that `check.sh` reads with `tested-claims.py grab` (evidence). All words of a line are compared in one counter; operations are not counted on their own. Many also test relations on pseudo-random inputs in the same program.
- A `check_vectors.py` is the independent oracle and only that: it checks the model's vectors, not a target.
- Each program of `tests/gpu-conformance` requests its own adapter and builds its own pipeline (invocation), and compares the GPU's words with the emitted Rust on the CPU, that is with another target (comparison); exact-sum also compares with the model's vectors, and several also compare with a native implementation, a formula or relations checked on the GPU's results. Each prints the lines of a committed record (evidence). Where agreement with the CPU is the only comparison, the oracle of the GPU run is the CPU target.
- `scripts/tested-claims.py` (the evidence format) and `scripts/f32_results.rs` (the NaN equality) are already shared. This experiment reuses both and adds no record format.

## Claims

The claims are in the manifest that `lake exe generate manifest` prints (`Main.lean`), each with its status: proven (with the theorem names), tested, assumed, refuted or unknown. `check.sh` verifies every tested claim, and the refuted one, against what the run observes (`tested-claims.txt`, `scripts/tested-claims.py verify`): the counts, the rustc version and the host that a claim states must be the observed ones, and a manifest with one count changed must fail. In short:

- proven (`contract_properties`, `outcomes_and_verdict`): the properties of the contracts, of `classify` and of `verdict` stated above, of the Lean definitions. Every theorem named depends on `propext` and `Quot.sound` only (`scripts/check-axioms.py` over `Axioms.lean`).
- assumed (`rust_runner_is_a_port`, `oracles_trusted`): the Rust runner and `verify_record.py` follow the Lean definitions by hand, and the expected words are trusted once a model's own oracle accepts them.
- tested (`runner_matches_lean`, `two_sum_rust`, `splitmix64_rust`, `negative_controls`, `agreeing_mutants`): the runner decides the rows of the Lean table alike; on the vectors of two-sum and splitmix64 every case passes, and the counts of compared, NaN and mismatched words equal those of the experiments' own `vectors_cpu.rs`; the negative controls below give their stated results.
- refuted (`nan_bits_reproduced`): that the adapter reproduces the count of NaN words with different bits that `vectors_cpu.rs` of two-sum reports. The bits of a NaN result depend on code generation (`scripts/f32_results.rs`), and the two programs call the functions from different code; under `nan-equal` the difference changes no outcome. `check.sh` fails when the two counts become equal, so that the claim is revised.
- unknown (`not_shown`): a WGSL adapter; random inputs and relations through the runner; whether the split reduces the work of adding a model or a target.

## Negative controls

| Control | How | Result |
| --- | --- | --- |
| stale record | the vectors changed by one word after the run | rejected by `verify_record.py`: the digest of the vectors differs |
| record without digests | `verify_record.py` without `--file`, or without one of the six files | refused (usage error): every record is checked against all of its files |
| fabricated record | one count raised; one passed case turned into a failed one while the verdict says `pass` | rejected by `verify_record.py` (the counts do not add up; the verdict differs from the counts) and by `tested-claims.py same` against the fresh record |
| wrong comparator | the specification with `exact-bits` for `two_sum_err` | rejected by `verify_record.py`: the contract and the digest of the specification differ. A run under `exact-bits` fails on NaN words with other bits, the reason `nan-equal` is declared |
| too weak a comparator | a tolerance of 2^32 steps for `fast_two_sum_err`, on the two-sum mutant below | not wholly rejected: the tolerance hides most of the failures that `nan-equal` reports, which is why the contract belongs to the specification and is checked with the record |
| skipped checks | every second case selected | verdict `incomplete`, skipped cases |
| wrong encoding | operands exchanged (two-sum); halves of the state exchanged (splitmix64) | verdict `fail` |
| missing coverage | the target without `fma_err`; an empty vectors file | verdict `incomplete`: an operation without a passed case; no case |
| unavailable target | the target reports that it cannot run | verdict `incomplete`, unavailable cases |
| mutant that targets agree on | FastTwoSum with `z = s - b`; SplitMix64 with the carry of the lower sum dropped; each built unoptimized and optimized | the two builds agree on every case, and each run's verdict against the model is `fail` |

The two builds of a mutant come from one compiler and one source, so they are not independent targets. The control shows that agreement between targets is not an input of the verdict, not how often independent targets share a fault.

The counts of these runs are in the claims `negative_controls` and `agreeing_mutants`.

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

# contract-shrinking

A shrinker of counterexamples that is checked against the contract. A counterexample of a contract is an input that satisfies the precondition and on which the subject violates the postcondition. Shrinking replaces it by a smaller one, for a person to read. A shrinker that looks only at the violation can move to an input outside the precondition, where the contract says nothing; one that looks only at the precondition can move to an input on which nothing fails. Both are shown here on fixed inputs, as theorems. The shrinker of this experiment accepts a candidate only when it satisfies the precondition and still fails, and the experiment proves what follows from that and what does not.

It is a research experiment: one generic shrinker with its proofs, one instance, and one Rust harness. It is not a testing library.

## Design

**The shrinker** (`ContractShrinking.Shrink`, Lean core only, no import). A `Problem α` is a precondition `pre : α → Bool`, a failure predicate `fails : α → Bool`, a candidate function `shrinks : α → List α`, whose order is the order in which candidates are tried, and a number `runs` (1 unless given), the number of runs behind a verdict of `fails`, which the shrinker only copies into its report. Both predicates are computed, so the search is a function that the kernel evaluates.

- `Problem.step x` is the first candidate of `shrinks x` that satisfies `pre` and `fails`.
- `Problem.search fuel x n` makes at most `fuel` steps and returns the input reached, the number of steps, and why it stopped: `Stop.localMinimum` (no candidate is accepted) or `Stop.fuelExhausted` (the fuel is used up and a candidate would still be accepted). The recursion is structural in the fuel, so the search is bounded without any measure. A measure is a separate hypothesis of the theorems that need one.
- `Problem.shrink fuel id x` checks the reported input first. Its `Outcome` is `outsideDomain x`, `notReproduced x`, or `shrunk r` with a `Report`: the original input, the shrunk input, the number of steps, the reason to stop, the number of runs behind a verdict, and an `Identity` (a target and a build, two strings). Every outcome keeps the original input.

**Runs that disagree** (`ContractShrinking.Runs`, Lean core only). A subject that is run need not give the same verdict twice. The model is an oracle `α → Nat → Bool`: whether the failure is observed on an input in the run with a given index. `verdict oracle k x` is `reproduced` when `k ≠ 0` and each of the runs `0, …, k - 1` fails, `flaky` when some fail and some do not, and `notReproduced` otherwise. `shrinkRuns` accepts a candidate on `k` agreeing runs, rejects a candidate whose runs disagree, and returns an input whose runs disagree as `Outcome.flaky`, not shrunk.

**Contracts** (`ContractShrinking.Contract`). The contracts are the specifications of `experiments/contract-vacuity` (`ContractVacuity.Spec`: a precondition on the input, a postcondition on the input and the output), used as they are. `Problem.ofSpec s f shrinks` is the problem of a specification with decidable conditions and a subject `f` that is a Lean function.

**The instance** (`ContractShrinking.Kernel`). The kernel `bounded_u32_try` of `experiments/bounded-u32` takes a candidate `r` and a bound and returns the value `r % bound` and whether the candidate is accepted. Its contract here has a real precondition: for a bound that is not `0`, the result has two words and the value is below the bound. With the bound `0` the postcondition fails for every output (`post_bound_zero`), so an input with the bound `0` violates the postcondition without being a counterexample of anything. The failing subject is a mutant with a planted fault: the divisor of the value is `bound + 1`. It is a program of the IR of the shared library and is lowered to Rust by the checked lowering:

```rust
pub fn bounded_u32_try_mutant(r: u32, bound: u32) -> [u32; 2] {
    [r % (if bound.wrapping_add(1u32) == 0u32 { 1u32 } else { bound.wrapping_add(1u32) }), if r < ((bound ^ 4294967295u32).wrapping_add(1u32) % (if bound == 0u32 { 1u32 } else { bound })) { 0u32 } else { 1u32 }]
}
```

Inputs are pairs `(r, bound)`. The candidates of a word `w` are `0`, `w / 2` and `w - 1`, those of them below `w`; the candidates of a pair replace `r` first, then the bound. The measure is `r + bound`. `shrinkInput` gives the search a fuel of the measure of the input.

A second problem over the same inputs, mutant and candidates (`exactProblem`) has the contract whose postcondition is "the output is the output of the reference" (`exactSpec`). On `(6, 5)` the predecessor `w - 1` of the candidate is the first candidate that still fails (`predecessor_first`). The problem is there to exercise that candidate; see [Negative controls](#negative-controls).

**The harness** (`shrink_cpu.rs`). The shrinker ported by hand to Rust, calling the emitted function of the mutant. `check.sh` is the adapter: it compiles, records the identity of the target and the build, runs, and compares. The Lean core does no IO and knows no tool.

One line of the harness's output, for the input `(0xDEADBEFF, 0xFF)`:

```
report original=(3735928575, 255) shrunk=(29186941, 1) steps=14 stop=local-minimum runs=1 target=sha256:b40dfc88b8657d81512533a0a0590ccb15f57a519a31696dd3a9f764bcd0d423 build=rustc 1.97.1 --edition=2021 -O
```

## What is proven

Every theorem is in the namespace `ContractShrinking`. The first seven rows hold for every input type, every pair of predicates and every candidate function, with no other hypothesis. The eighth and ninth hold for the same, under the hypothesis of a measure that every candidate decreases. The tenth holds for every `ContractVacuity.Spec` with decidable conditions, every subject that is a function and every candidate function.

| Statement | Theorem |
|---|---|
| A step goes to a candidate that satisfies the precondition and fails | `Problem.step_eq_some` |
| From an input that satisfies the precondition and fails, the search ends, whatever the fuel, at an input that satisfies the precondition and fails | `Problem.search_accept` |
| A report is made only of an input that satisfies the precondition and fails; its original input and its identity are the given ones; its shrunk input satisfies the precondition and fails; its number of steps is at most the fuel | `Problem.shrink_sound` |
| An input that satisfies the precondition and fails always gets a report, that of the search from it; an input outside the precondition gets `outsideDomain`, and one inside it that does not fail gets `notReproduced` | `Problem.shrink_eq`, `Problem.shrink_outsideDomain`, `Problem.shrink_notReproduced` |
| A step goes to the first accepted candidate in list order: every candidate before it is rejected. There is no step if and only if no candidate is accepted | `Problem.step_first`, `Problem.step_eq_none_iff` |
| A report says `localMinimum` if and only if no candidate of the shrunk input satisfies the precondition and fails | `Problem.shrink_localMinimum_iff` |
| The search makes at most `fuel` steps | `Problem.search_steps` |
| With a measure into ℕ that every candidate decreases: the measure of the shrunk input plus the number of steps is at most the measure of the original | `Problem.shrink_size` |
| With such a measure and a fuel of at least the measure of the input, the fuel is never used up: every report says `localMinimum` | `Problem.shrink_of_measure` |
| For a `ContractVacuity.Spec` and a subject that is a function: the original and the shrunk input of a report satisfy the precondition and the output violates the postcondition on both, so a report refutes `Spec.Sound`; a subject for which the specification is sound gets no report | `Problem.ofSpec_counterexample`, `Problem.ofSpec_not_sound`, `Problem.ofSpec_sound` |

For the instance: the contract is sound for the reference (`reference_sound`); the mutant program is `BoundedU32.tryProgram` with the first result `r % divisor` replaced by `r % mutantDivisor` (`mutantProgram_eq`), keeps the second word of the reference (`mutant_accept`), returns `mutantWords` on every input (`mutantProgram_eval`), and so does its Rust AST (`mutantRust_eval`); on an input in the precondition it violates the postcondition if and only if `bound + 1 < 2^32` and `r mod (bound + 1) = bound` (`mutant_fails_iff`). Every candidate of a pair decreases the measure (`shrinkPair_decreasing`), so for every input a report of `shrinkInput` holds a counterexample of the contract that is a local minimum, with measure plus steps at most the measure of the original (`shrinkInput_sound`).

All of these are statements about the two predicates as given. That `fails` is what a target does when run is not among them; see [Kinds of evidence](#kinds-of-evidence).

## Locally minimal is not minimal

The result of a shrink is *locally* minimal: none of its candidates is a counterexample. That is all the search establishes, and it is relative to the candidate function. It is not the smallest counterexample:

- `shrinkInput_11_5`: `(11, 5)` shrinks to `(2, 2)` in three steps. `local_not_global`: no candidate of `(2, 2)` is a counterexample, and `(1, 1)` is a counterexample with a strictly smaller measure.
- `shrinkInput_deadbeff`, `deadbeff_not_global`: `(0xDEADBEFF, 0xFF)` shrinks in fourteen steps to `(29186941, 1)`, a local minimum whose measure is `29186942`; the measure of `(1, 1)` is `2`.

The greedy search takes the first accepted candidate and never goes back, and a counterexample of this mutant needs `r ≡ bound (mod bound + 1)` (`mutant_fails_iff`). Nothing here bounds the distance between a local and the global minimum.

## Negative controls

Theorems on the fixed input `(11, 5)`, with the same candidates and the same search:

- `failsOnly_leaves_domain`: the shrinker that accepts a candidate by the violation alone reports `(0, 0)`, which does not satisfy the precondition.
- `preOnly_loses_violation`: the shrinker that accepts a candidate by the precondition alone reports `(0, 1)`, on which the mutant satisfies the postcondition.
- `fuel_exhausted`: with a fuel of `2` the report holds `(5, 2)` after two steps and says `fuelExhausted`; `(5, 2)` still has the accepted candidate `(2, 2)`. A bounded search that runs out says so; its result is a counterexample (`Problem.shrink_sound`) and is not claimed to be a local minimum.

In the second problem, on the fixed input `(6, 5)`:

- `predecessor_first`: the candidates of `(6, 5)` are `(0, 5)`, `(3, 5)`, `(5, 5)`, `(6, 0)`, `(6, 2)`, `(6, 4)`, in this order, and the first accepted one is `(5, 5)`, the predecessor. `shrink_exact_6_5`: `(6, 5)` shrinks to `(2, 2)` in three steps.
- `noPredecessor_stuck`: with candidates that lack the predecessor, the shrink of `(6, 5)` makes no step.

In the first problem the predecessor candidate is not observed by the tests when every input's runs agree: the harness without it gives the same outcome on every vector line of the modes `checked`, `fails-only`, `pre-only`, `constant`, `fading` and `alternating` (the `no-predecessor` mutant of `check.sh`, which must differ in the modes `exact` and `parity` and in no other). Whether some input of the first problem needs it under such an oracle is not known; the theorems about the first problem hold for the candidates as defined, with it.

`check.sh` adds controls with planted mismatches for each tested comparison (below).

## Flaky outcomes

What the rule of `k` agreeing runs gives, and what it does not:

- With an oracle that does not depend on the run, and any `k ≠ 0`, `shrinkRuns` is the shrinker of the predicate, with `k` recorded as the number of runs (`shrinkRuns_deterministic`).
- In general a report states that the original and the shrunk input each failed in every run below `k`, that `k ≠ 0`, and that the shrunk input satisfies the precondition (`shrinkRuns_sound`). The precondition is a function of the input and does not depend on a run.
- The outcome is `flaky`, with the input unchanged and nothing shrunk, if and only if the input is in the precondition and its runs disagree (`shrinkRuns_flaky_iff`, `verdict_flaky_iff`). With `k = 0` nothing is observed and an input in the precondition is `notReproduced` (`shrinkRuns_zero`).
- **A candidate whose runs disagree is not taken.** `parity_rejects_flaky_candidate`: under an oracle that fails in every run when `r` is odd and in run 0 only when `r` is even, the shrink of `(11, 5)` with two runs is at `(5, 2)` on its way; the first candidate that the predicate accepts there is `(2, 2)`, whose two runs disagree, and the shrink goes to `(5, 1)` instead. For every oracle, a report's shrunk input failed in every run below `k` (`shrinkRuns_sound`).
- **No guarantee that the violation persists.** `fading_not_persisting`: under an oracle whose failures stop after three runs, three agreeing runs report `(2, 2)` for `(11, 5)`, and run 3 of `(2, 2)` does not fail. `alternating_flaky`, `alternating_one_run`: under an oracle that fails in the runs with an even index, `(11, 5)` is `flaky` with two runs, and with one run it is taken for a reproduced failure and shrunk to `(2, 2)`, whose next run does not fail.

A larger `k` is more observations, not a probability. No confidence that a later run fails is claimed for any `k`: that needs a model of how runs vary (independence, a failure rate), and this experiment has none.

## The record

A report keeps the original counterexample beside the shrunk one (`Problem.shrink_sound`: `r.original = x`), with the number of steps, the reason to stop and the number of runs. The number of runs and the identity are recorded, not verified: the Lean theorem says only that the report carries the `runs` of the problem and the identity it was given (`r.runs = p.runs`, `r.identity = id`). For `shrinkRuns` the recorded number is the `k` of the rule, and the report's inputs did fail in the runs below it (`shrinkRuns_sound`); for a `Problem` built by hand nothing ties `runs` to `fails`. In `check.sh` the target identity is the SHA-256 of the emitted Rust file of the mutant, and the build identity is `rustc --version` with the options; the script passes both to the harness and afterwards checks every report as a whole line (`check_vectors.py reports`): the original input, the shrunk input, the number of steps, the reason to stop and the number of runs must be those of its vector line, and the target and the build must be the hash of the file and the build string of the same run. Controls: another file content and another build string must each fail on every report, and one report with a changed shrunk input must fail on that report only. `check.sh` also requires that the sample report above is a line of this README and of the output. That the binary that ran was built from that file by that compiler is trusted to the build commands of `check.sh`.

## Kinds of evidence

| Kind | What it is here |
|---|---|
| Mathematical proof | The theorems above, for every input (generic statements) or by evaluation in the kernel (fixed inputs). They are about Lean definitions. |
| Conditional guarantee | Local minimality without exhaustion is conditional on a measure that every candidate decreases and on a fuel of at least the measure. The link to a contract is conditional on the subject being a Lean function (`Problem.ofSpec`). For a target that is run, everything is conditional on the oracle being the target's behaviour, which nothing here proves. |
| Statistical inference | None. No claim of this experiment is statistical, and the number of agreeing runs is not turned into a confidence. |
| Sampled target observations | The Rust harness on the vectors: one build, one host, finitely many inputs. The outcomes of the compiled port equal those of the model on those inputs; nothing is said of other inputs, builds or hosts. |

The manifest (`lake exe generate manifest`) lists each claim with its status.

## Tested

`check.sh` runs these; the counts are checked against what the run observes (`tested-claims.txt`).

- **Model against Python.** `lake exe generate vectors` prints the outcome of the model (compiled Lean) for 316 inputs, each in nine lines: the checked shrinker with the measure as fuel and with a fuel of 0 to 3, the two unchecked shrinkers, the rule of agreeing runs under four oracles with different numbers of runs (one of them with runs that disagree on inputs with an even `r` only), and the checked shrinker of the second problem with a fuel of at most 40 (there a shrink can take about as many steps as the bound is large). `check_vectors.py` recomputes every outcome with Python's `int` from the statement of the experiment, sharing no code with Lean, and requires that the vectors cover every outcome, both reasons to stop, and the two failures of the unchecked shrinkers. Control: six added lines with a wrong outcome (the result of each unchecked shrinker given as that of the checked one, a result that is not a local minimum, a flaky input given as shrunk, the result of taking a candidate whose runs disagree, the result of a search without the predecessor candidate) must each give exactly one mismatch, at the added line.
- **Rust harness against the model.** `shrink_cpu.rs` must give the outcome of each vector line. Control: seven mutated copies must each fail with mismatches in exactly the expected modes: the checked shrinker without the precondition, and without the violation (mode `checked` only); the candidates of the bound tried first (every mode but `pre-only`: the vectors do not detect a changed search order in that mode); the rule of agreeing runs reading run 0 only (modes `fading`, `alternating` and `parity` only); the subject without the planted fault (every mode but `pre-only`, which does not look at the failure); the rule of agreeing runs taking a candidate whose runs disagree (mode `parity` only); and the candidates without the predecessor (modes `exact` and `parity` only).
- **Reports and identity.** As described under [The record](#the-record).

The port in `shrink_cpu.rs` is written by hand. No theorem is about it, and it is not emitted through a proved lowering; only the function of the mutant is.

## Scope, trust and resources

- **Scope.** One generic greedy shrinker; one instance over pairs of `u32` words; a subject that is a function (Lean) or a compiled function called in the same process (Rust). No WESL is emitted and there is no GPU run.
- **Trusted.** The Lean kernel, for the theorems (axioms: `propext`, `Classical.choice`, `Quot.sound` at most; no `native_decide`). The Lean compiler and runtime, for the vectors. That `Evidentc.Rust.ArrayFnDef.eval` and the printer agree with rustc on the emitted function. `rustc`, `sha256sum`, Python and `check.sh`, for the harness and the identity.
- **Resource exhaustion.** In the model, the only resource is the fuel, and its exhaustion is an explicit result (`Stop.fuelExhausted`), never a silent stop. The number of oracle calls is not recorded: a step tries up to six candidates, each with `k` runs. Time and memory limits of a real target (a timeout, a crash of the runner) are not modelled; an adapter would have to map them to a verdict, and that mapping is not designed here. Every Lean process of `check.sh` runs under a bound of 3 GiB of resident memory (`scripts/lean-mem.py`).

## Prior work and reuse

- **`tests/ir-fuzz`**, the fuzzer of this repository, generates programs from a fixed seed and requires that rustc and naga accept what the checked lowerings print. It has no failing input to minimise and no shrinker. From it this experiment takes two habits, not code: a deterministic run from fixed inputs, and teeth (controls that must be rejected). Its subject is not reused, because shrinking a program of the IR needs a candidate function and a measure for programs and an oracle that runs rustc and naga through an adapter; neither is built here. `Problem` is generic in the input type, so such an instance would supply `pre` (the lowering's check), `fails` and `shrinks`.
- **`experiments/contract-vacuity`**: `ContractVacuity.Spec` and `Spec.Sound` are the contract and its soundness; required as a Lake dependency. `Evident.Verification.Contract` of evident-std is not used: it is a closed vocabulary over functions from one `BitVec 32` to one `BitVec 32`, and the instance has a pair as input and two words as output.
- **`experiments/bounded-u32`**: `BoundedU32.tryWords`, `tryProgram` and `divisor` are the reference, the program that the mutant changes, and its divisor; required as a Lake dependency. The mutant's second result is that of the reference.
- **Lean core** (Init, Std) has no shrinker or notion of shrink candidates (searched for `shrink` and `Shrinkable`: only `Array.shrink` and `Vector.shrink`, which truncate). `List.find?` and its lemmas are used for the step.
- **[Plausible](https://github.com/leanprover-community/plausible)** (Lean; `Plausible/Sampleable.lean`, `Plausible/Testable.lean`, as read when this was written). `Shrinkable.shrink : α → List α` gives candidates; `minimizeAux` takes the first candidate on which the property fails and continues from it, as `Problem.step` does. A hypothesis of the property that is a decidable guard makes a candidate outside it a `gaveUp` result, which is not a failure, so a precondition written as a guard is respected by the shrink. The differences: `minimizeAux` is a `partial` function with no measure in its type and no fuel, and no theorem states what its result satisfies; here the search is total, the preservation of the precondition and of the violation is a theorem, and exhaustion is reported. Plausible generates inputs, derives instances and handles nested quantifiers; none of that is here.
- **[QuickChick](https://github.com/QuickChick/QuickChick)** (Coq; `src/Checker.v`, `src/Test.v`, as read when this was written). `shrinking` builds a lazy tree of the property at the candidates, to a depth of 1000, and `localMin` walks it to the first failing child, skipping rejected results (those of `==>` with a false condition) and results with a different tag. The name `localMin` makes the same distinction as this experiment. QuickChick also has `shrinkingNondet` for properties that are not deterministic, which was not examined. Its foundational work (Paraskevopoulou et al., *Foundational Property-Based Testing*, ITP 2015) proves generators and checkers correct against their specifications; as far as was found, it has no theorem about the result of `localMin`.
- No code is copied from either, and neither is a dependency.

## Not proven, not investigated

- **A target that is run.** The oracle of the theorems is a function. The oracle of the harness is a compiled function called in the same process, which is deterministic; the oracles that differ between runs are functions of a run index, in Lean, Python and Rust alike. No flaky target was run, and no adapter for one (process, timeout, retry) exists.
- **Statistics.** No probability or confidence that a failure seen `k` times is seen again.
- **Global minimality**, or how far a local minimum can be from it. Refuted on two inputs; nothing more.
- **Reachability.** No theorem states that the shrunk input is reached from the original through a chain of candidates, each a candidate of the one before. It is how `Problem.search` is defined, and `Problem.step_eq_some` says it of one step; the statement for the whole search is not proven.
- **The predecessor candidate in the first problem.** With oracles whose runs agree on every input, no test observes it (see [Negative controls](#negative-controls)).
- **Other shrinkers.** Candidates for lists, trees or programs of the IR and their measures; a search that backtracks or keeps several candidates; the number of oracle calls.
- **The Rust port** is tested against the vectors, not proven: a port emitted through a proved lowering would need loops and candidate lists in the IR.
- **The identity** is not bound to the binary: it is recorded by the script that builds, and compared in the same run.
- **Generation.** Where a counterexample comes from (a generator, its coverage) is outside this experiment; the vectors' inputs are fixed or pseudo-random and only spread the cases.
- **Typed evidence.** A report is a Lean structure and a line of text. It is not a record of structured test evidence with an oracle identity and a policy over it.
- **GPU.** No WESL is emitted and no GPU run was made.

## Reproduce

```sh
bash experiments/contract-shrinking/check.sh
```

Requires Lean (the version of `lean-toolchain`), Python 3, `sha256sum`, rustc and naga-cli (the last for the self-test of the shared checker of emitted code). CI runs it with rustc 1.97.1 and naga-cli 30.0.2, the versions pinned in the experiments workflow; the tested claims name that rustc and fail with another. Generated files go to `out/`, which is not committed: `lake exe generate rust`, `lake exe generate vectors` and `lake exe generate manifest` print the Rust function of the mutant, the vectors and the claims.

`claims.pin` is one line per claim record of the manifest (id, status, digests of the evidence and scope texts, and of the other fields). `check.sh` fails unless the committed file equals what the generator gives (`scripts/claims-pin.py verify`), so a replaced evidence, a dropped record (a refuted one included) or a changed status changes a committed file. After an intended change of the claims, in this directory: `python3 -I ../../scripts/claims-pin.py verify claims.pin --update out/manifest.json`, then review the diff of `claims.pin`. The manifest is a deterministic function of the committed source, so the pin changes only when that source does. It does not detect a generator and a pin changed together (the diff shows the change; only review judges it), nor evidence whose text is unchanged while what it names changed (the digest is of the text). Only the member `claims` of the manifest is pinned, not `model`, and the records say `table=absent` without anything checking that the generator has no assumption table.

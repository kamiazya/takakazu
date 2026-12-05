# end-to-end-reuse

`end-to-end-request` states a strict compilation request over the model frontend, the pass
contract, the open Rust and WGSL adapters and the comparator contracts, and demonstrated it on
the three functions that `model-frontend-models` had already read. This experiment applies the
request, unchanged, to four existing models it was not designed with, and counts what each
model and each target costs, which models it refuses and why, and what it does not keep. Issue
#373 asks for reuse to be measured by model-specific translation and proof effort, target
adapter effort, independent consumers and regression evidence, not by code volume or the number
of experiments. [PREREGISTRATION.md](PREREGISTRATION.md) fixes the models, the quantities, the
hypotheses and the refutation criteria; it was committed before any definition here.

Nothing under `Evidentc/`, `std/`, `scripts/` or another experiment changes.

## Models and outcomes

| Model | Outcome | Where |
| --- | --- | --- |
| integer-prng: the xorshift32 step `IntegerPrng.step` | compiles for Rust and WGSL; the ASTs return `IntegerPrng.step` on every input (proven); Rust run passes on 100064 inputs, WGSL validated by naga (tested) | `EndToEndReuse/Models.lean`, `xorshiftRust_e2e`, `xorshiftWgsl_e2e` |
| crc16: CRC-16/CCITT-FALSE `Crc16.crcMagicId` | compiles for Rust and WGSL; the ASTs return `Crc16.crcMagicId` on every input (proven, trusting `Lean.ofReduceBool` through crc16's `bv_decide` lemmas); Rust run passes on 1006 inputs, WGSL validated by naga (tested) | `crcRust_e2e`, `crcWgsl_e2e`, `crc_eq_reference` |
| splitmix64: `Splitmix64.mix`, `Splitmix64.next` | refused by `model_frontend`: the result type `BitVec 64`, and `BitVec 64 × BitVec 64` (tested, `#guard_msgs`) | `EndToEndReuse/Refused.lean` |
| two-sum: the TwoSum error term on `Binary32.rne` | refused by `model_frontend`: the call `TwoSum.twoSumErr Binary32.rne a b` is outside the fragment (tested, `#guard_msgs`) | `EndToEndReuse/Refused.lean` |

The refused models were not made to fit. Measuring them would need a frontend for 64-bit words
(the shared IR has `U64` pairs in `ArrayProgram`, which the request does not reach), several
results, and binary32 operations (family `F32Program`), with adapters for those families; that
is an extension of the request, not done here (PREREGISTRATION.md, section 2).

## What each model and target costs

Counted by `count.py` of `end-to-end-request` on the declarations of [reuse.txt](reuse.txt)
(lines of a `def`, `theorem`, `abbrev` or `model_frontend` and its indented lines, without doc
comments; `inductive`, `structure` and `instance` not counted), recorded by `check.sh` and
verified against the claim `reuse_counts`:

| | Before: the model's experiment, reference to Rust and WGSL | After: this package | Lemmas about the reference that after cites |
| --- | --- | --- | --- |
| xorshift32 step | 247 lines, 25 theorems, 43 declarations (a lower bound: its own IR's inductive types are not counted) | 32 lines, 4 theorems, 10 declarations | none (the definition is `IntegerPrng.step` by `rfl`) |
| CRC-16 | 80 lines, 12 theorems, 20 declarations | 55 lines, 4 theorems, 10 declarations | 16 lines, 2 theorems, 4 declarations (`stepU32`, `xU32`, `stepU32_eq`, `bytes_eq`) |

- **Target adapter effort.** Lean declarations of a `Target` added here: 0; the Rust and WGSL
  targets of `end-to-end-request` are used as they are. Rust runner adapters, one per model:
  28 (xorshift32) and 30 (CRC-16) non-comment lines, against 29 and 28 in `end-to-end-request`.
  integer-prng had no independent oracle in the runner's format: `xorshift_vectors.py` (44
  non-empty lines, its docstring included) recomputes xorshift32 in Python and converts the
  oracle file. The report's `Suite`, `spec`, `source` and `describe` repeat those of
  `end-to-end-request` (19 lines), whose `Main.lean` cannot be imported.
- **Independent consumers.** Experiments other than `end-to-end-request` that require it: 0 at
  `6a8d9da`, 1 now (this one). Rust files outside `conformance-harness` that include its runner
  (`#[path = "../../conformance-harness/runner/harness.rs"]`): 2 at `6a8d9da`, 4 now. Counted
  once with `git grep -l -F` at `6a8d9da` and `grep -l` on this branch over
  `experiments/*/lakefile.toml` and the Rust files of `experiments/`, not by `check.sh` (see the
  deviations). All are written by the author of the request; they are separate packages, not
  independent users.
- **Regression evidence.** (a) The experiments this one requires, `Evidentc/`, `std/` and
  `scripts/` are unchanged since `6a8d9da` (`git diff --quiet 6a8d9da -- ...`, exit code 0,
  run once on this branch). (b) Each compiled model's vectors are accepted by an independent
  oracle before any run (crc16's `check_vectors.py` with Python's `binascii.crc_hqx`; xorshift32
  in Python). (c) The Rust runs pass under `exact-bits`, and the mutant's run fails. (d)
  `bash experiments/end-to-end-request/check.sh` exited 0 on this branch, with rustc 1.97.1 and
  naga-cli 30.0.2 on x86_64 Linux, run once.

## Hypotheses

| Hypothesis | Outcome |
| --- | --- |
| H1, compilation by composition | holds (proven): four instance theorems by `compile_ok`, `compile_sound`, `denote_eq` and one theorem per model to the reference; no theorem about a program or an AST, no change to a required experiment, no target. The boundary: `xorshift32Step_ok` and `crc_ok` evaluate the frontend's check `toChecked` on the concrete model in the kernel (by `rfl`), and the `rfl` given to `compile_ok` evaluates the check of the guarantee; these compute a check on one program, they do not reason about it |
| H2, effort | holds for both models in lines and theorems (32 < 247 and 4 < 25; 55 < 80 and 4 < 12), and for the targets (0 declarations). With the cited lemmas about the reference, CRC-16's after is 71 lines and 6 theorems, still fewer than before |
| H3, refusal | holds (tested): the three definitions are refused before a model exists. Deviation: `Splitmix64.mix` is refused for its result type, not its parameter (the command checks the result first) |
| H4, execution | holds (tested) for Rust; WGSL validated by naga only, not executed |
| H5, consumers and regression | holds: 0 to 1 and 2 to 4; (a) to (d) above |

## Claims

`lake exe report manifest` prints the manifest; `check.sh` checks that every theorem a proven
claim names is in `Axioms.lean` and verifies the tested claims against what it observed.

- **Proven** (`instances_by_composition`, `mutant_agreement`): the four instance theorems, the
  theorems to the references, the `denote_eq` theorems, and the mutant's agreement of targets
  and difference from the reference. They depend on `propext`, `Classical.choice` and
  `Quot.sound`; `crc_eq_reference`, `crcRust_e2e` and `crcWgsl_e2e` also on `Lean.ofReduceBool`,
  through `Crc16.stepU32_eq` and `Crc16.bytes_eq` (`bv_decide`), and are named with `--native`
  in `check.sh`.
- **Tested** (`refusals`, `execution`, `mutant_control`, `reuse_counts`), with
  Lean 4.19.0, rustc 1.97.1 and naga-cli 30.0.2 on x86_64 Linux: the refusals; the Rust runs on
  100064 xorshift32 inputs (64 boundary inputs and 100000 from seed 20240601) and 1006 CRC
  inputs, all passed; the mutant, 100063 of 100064 failed; the counts above. One run on these
  inputs, not a statement about others.
- **Assumed** (`rust_semantics_faithful`, `wgsl_semantics_faithful`): the semantics and printers
  of the Rust and WGSL ASTs agree with rustc and WGSL.
- **Unknown** (`not_shown`): see the unsupported cases below; also whether the counts measure the
  work of adding a model, and whether four models represent the experiments.

## Negative controls

| Control | Result |
| --- | --- |
| The xorshift32 step with the last shift 6 | compiles for both targets, whose ASTs agree on every input (`xorshiftMutant_agree`); differs from the reference on 1; Rust run verdict `fail` (100063 of 100064) |
| The three refused definitions | `#guard_msgs` requires each error; `check.sh` replaces the two-sum definition by `a + b` and requires the block to fail |
| A wrong count | `tested-claims.py teeth` with before 248 lines instead of 247 |

## Unsupported cases

- 64-bit words, several results and binary32 operations (splitmix64, two-sum): refused at the
  frontend. The refusal is an elaboration error, not a value of `EndToEndRequest.Unsupported`;
  a caller that builds requests in code cannot inspect it, and its text names the fragment
  (`BitVec 64` is not `BitVec 32`), not the missing capability.
- integer-prng's nonzero contract (`stepContract`) and its safe API (`NonZeroU32`): a request's
  guarantee is a comparator contract, so the contract cannot be asked for, and the safe API stays
  integer-prng's. Not tested; it follows from the type of `CompilationRequest`.
- WGSL execution: the WGSL artifacts are validated by naga, not run on a GPU and not evaluated in
  Lean. The Lean evaluation of `end-to-end-request` (`lean-run`) is in its executable root and
  cannot be imported.

## Architectural tradeoffs

- **The baseline is not one model.** integer-prng's own IR and lowerings (`rustStepOf`,
  `wgslStepOf`) are proven for every list of xorshift operations, so its 247 lines serve a family
  of models; the after serves one function. The per-model ratio overstates the saving for a
  family and understates it for a model that would otherwise need its own IR.
- **The specification proof moves, it does not vanish.** crc16's proof that the branch-free
  update is the bitwise CRC (`stepU32_eq`, `bytes_eq`) is still needed and still trusts
  `Lean.ofReduceBool`. What disappears is the proof about the program (environments, statement
  by statement); `crc_eq_reference` repeats the last steps of `crcProgram_eval`.
- **The frontend fixes the shape of the program.** It generates one `let` per binding and never
  reassigns, so the CRC artifact has 18 `let`s where crc16's kernel declares 2 variables and
  reassigns them; the existing lowering theorems about the hand-written program do not apply,
  and the shape of the emitted code differs. Its cost was not measured.
- **Types do not separate families.** two-sum's parameters are `BitVec 32`, as the fragment
  requires; it is refused only because its operations are calls outside the fragment. A frontend
  that unfolded calls would have to refuse binary32 operations by their meaning, not their type.
- **Glue is repeated.** The report code of `end-to-end-request` and its Lean evaluation of WGSL
  are in an executable root; reusing them needs them moved into its library.

## Deviations from the pre-registration

- H3 expected `Splitmix64.mix` to be refused for its parameter of type `BitVec 64`; it is refused
  for its result type `BitVec 64`, which the command checks first.
- Section 3 said that check (a) of the regression evidence is a check of `check.sh`. It is run
  once and recorded above instead: `check.sh` cannot rely on the commit `6a8d9da` existing after
  the branch is merged. Check (d) is run once, as registered.
- Section 3 said that the consumers are counted by `check.sh`. They are counted once and
  recorded above: a `check.sh` that reads every experiment is refused by
  `scripts/lint-experiments.py` (`E-reach`), since the selection of experiments in CI would then
  take this one to depend on all of them.
- Section 3 puts the suites of the report in after.M. The suites of each model
  (`xorshiftRustSuite`, `xorshiftWgslSuite`, `crcRustSuite`, `crcWgslSuite`) are in its after
  (the mutant's declarations, a control, are in no group), but `suites`, the one
  declaration that lists the suites of both models and of the mutant by name, is in `glue`: it
  cannot be split between after.integer-prng and after.crc16. Its lines are in the glue count;
  added whole to either model's after, they leave that after below its before in lines.
- Section 3 said that the vectors script is counted in non-comment lines; it is counted in
  non-empty lines, its docstring included, an upper bound.

## Retain record

- **Question.** What does the strict compilation request of `end-to-end-request` cost per model
  and per target on existing models it was not designed with, which does it refuse, and why?
- **What was tried.** integer-prng and crc16, read by the frontend and compiled for Rust and WGSL
  with the targets of `end-to-end-request`, executed through the runner of
  `conformance-harness`; splitmix64 and two-sum given to the frontend; counts by `count.py` of
  `end-to-end-request`.
- **Result.** As in the tables above, with the statuses of the claims: proven, the instances;
  tested, the refusals, runs and counts; assumed, the AST semantics; unknown, `not_shown`.
- **Why it stays.** It is a measurement of the request, spanning four model experiments, and it
  holds instances for named models; it is neither a model kernel nor a reusable check.
  The closure rule of `evidentc-core` forbids it; the run is recorded under Placement below.
- **What would change that.** If the request moved into a shared core and the model kernels
  obtained their programs through it, the instances here would move to those kernels and this
  package would be removed rather than proposed for another destination.

## Placement

Proposed for `retain` only (PREREGISTRATION.md, section 8). Run once on this branch, with
Lean 4.19.0, from the repository root: `python3 -I scripts/placement-collect.py graph .
end-to-end-reuse/package evidentc-core` exited 0 with a graph of 15 packages, and `lake exe
assess` of `governance/` on that graph exited 1 with the verdict `forbidden`, caused by the 12
experiment packages the closure reaches (`conformance-harness`, `crc16`, `end-to-end-request`,
`integer-prng`, `model-frontend-models`, `model-frontend`, `splitmix64`, `swar-byte-eq`,
`target-capabilities`, `transform-composition`, `two-sum`, `xoshiro128-output`). For `retain`,
`model-kernel` and `test-infrastructure` the graph is produced (exit code 0) and `assess` exits
2 with `the destination ... has no dependency-closure rule`. Not run by `check.sh`. This is the
closure only; no assessment of the unit's criteria was run.

## Running

```sh
bash experiments/end-to-end-reuse/check.sh
```

It needs Lean (through elan), Python 3, rustc and naga-cli at the versions CI pins
(`RUSTUP_TOOLCHAIN=1.97.1`, naga-cli 30.0.2). It builds the generators of
`experiments/integer-prng` and `experiments/crc16` for their vectors.

# batch-failures

A scalar computation can return a declared success or a declared failure
([failure-outcomes](../failure-outcomes/README.md)). A batch runs many of them, on a GPU
concurrently and in no fixed order, and cannot stop every invocation at the first failure.
This experiment asks what a batch observes, which observations are faithful to a sequential
reference for every permitted schedule, when partial success is valid, how a failure
propagates to a dependent computation, and which aggregations of several failures are lawful.
It answers that question with the observation model, the aggregation laws and the controls.
The parts of the question it leaves out are listed under Deferred.

The hypotheses, the scope, the acceptance criteria and the falsification controls were fixed
before the definitions and proofs in [PREREGISTRATION.md](PREREGISTRATION.md).

The package depends on Lean core and the shared evidentc library only, by path. From evidentc
the modules of the first phase import `Evidentc.Outcomes` only, the scalar `Outcome`, `Decl`,
`Decl.Admits`, `Satisfies` and `checkAt` of failure-outcomes; those of the second phase (see
[Second phase](#second-phase-a-lowered-batch)) also import the indexed IR and its lowerings
(`Evidentc.Ir.Indexed`, `Evidentc.Ir.IndexedLower`), and the generator the claims and JSON of
the manifest (`Evidentc.Claim`, `Evidentc.Json`). No mathlib. `check.sh` enforces the
boundary. The Rust driver and the Python oracle of the second phase are written here; nothing
is used from another experiment. The summary of a group and the fold lemmas the grouping theorem needs
(`summary`, `op_foldl`, `op_summary`) are proven in `Laws`. No second scalar error
language is defined: an element's result is `Evidentc.Outcomes.Outcome`, its failure identity
the name and its payload the payload of that type.

## The model

| Definition | Module | Meaning |
|---|---|---|
| `reference f xs` | `Batch` | the sequential reference: `f` on every element in input order |
| `invoke`, `run f xs σ` | `Batch` | a schedule `σ : List Nat` is the order in which invocations complete; each writes only its own cell; an index past the batch writes nothing |
| `Covers xs σ` | `Batch` | the schedule holds each index of the batch (any order, any grouping by `List.flatten`, repetitions allowed) |
| `observe st n` | `Batch` | per-element observation; `none` is a cell no invocation wrote |
| `allOrNothing rs` | `Batch` | all values, or the failure at the smallest failing input index: `Outcome.err name (index, payload)` |
| `earlyExit f k xs` | `Batch` | the sequential loop that stops at the first failure |
| `Cell`, `Scope`, `underScope s rs` | `Scope` | a cell is `done outcome` or `invalidated cause`; scope `element`, `group g` or `dispatch` |
| `gather`, `stage deps h rs m` | `Scope` | a dependent stage: output `j` reads the inputs `deps j` of the previous stage |
| `orOp`, `unionOp`, `satAdd cap`, `minOpt`, `firstOp` | `Laws` | the aggregation operations |
| `anyError`, `satCount`, `failureSet`, `minFailingIndex`, `minSentinel` | `Aggregate` | the aggregates of a batch |
| `Realizes q p` | `Aggregate` | the contract `q` is a function of the observation `p` |

Concurrency is modelled as in [storage-lowering](../storage-lowering/README.md): by sequential
orders of whole invocations, each writing only its own cell. This is the first assumption
listed under Assumed below (sequentially modelled invocations); it is not a GPU memory model.

Three precedences are distinguished. Scalar precedence, inside one element, is
the first-error order of `Decl.failures` (`Evidentc.Outcomes`); it is already in the element's
`Outcome`. Input-index precedence, across elements, picks the smallest failing index
(`allOrNothing`, `minFailingIndex`); it is schedule independent. Completion order, across
elements, picks the first to complete (`firstOp`, `Controls.firstByCompletion`); it is not.

## Claims

Proven (theorem names; the axioms of each are listed in `Axioms.lean` and checked: only
`propext`, `Classical.choice` and `Quot.sound`):

- **Per-element observation is schedule independent.** For every `f`, batch and schedule:
  `run_apply` (a cell is its element's outcome when the schedule holds its index, unwritten
  otherwise). For every schedule that covers the batch, the observation is the reference:
  `observe_run`, `observe_runGroups`; a permutation covers: `covers_of_perm`. A cell depends
  on its own element only, and a success is observed whatever the others return:
  `run_independent`, `run_ok`.
- **Scalar correctness lifts.** With `Satisfies req d f` and declared inputs, every written
  cell is admitted by `d` at its input: `run_admits`.
- **Input-index precedence.** All-or-nothing of the reference is the early-exit loop:
  `allOrNothing_reference`; read from any covering schedule: `allOrNothing_run`. The reported
  failure is the outcome stored at its index: `firstFailure_get`.
- **Invalidation scope.** For every scope: an observed success is a success of the reference
  (`underScope_ok_sound`); every failure is observed as itself (`underScope_err_kept`); an
  invalidation names a failed element in scope and replaces only a success
  (`underScope_invalidated_cause`); a success with no failure in its scope is observed
  (`underScope_ok_complete`). Element scope is the reference: `underScope_element`.
- **Dependent stage.** An output that reads a failed input is not observed as a result; it is
  invalidated by an input that is not a success: `stage_no_silent_drop` (from
  `gather_error_of_failed`, `gather_error_cause`). The cause of an invalidated output is one of
  its inputs, and either a failed element, whose identity and payload the previous stage
  keeps, or an index outside the previous stage (a missing input):
  `stage_invalidated_cause`.
  An output whose inputs all succeeded is `h vs`, where `vs` is the list of the values of its
  inputs in the order of `deps j`: `stage_done` (`gather_ok`). An output
  depends only on its inputs: `stage_local` (`gather_congr`). So partial success is valid for
  exactly the outputs whose inputs succeeded, and each equals the output of a batch whose
  other elements all succeeded. The stage read from any covering schedule is the stage of the
  reference: `stage_run`.
- **Laws** (`Laws`, named instances such as `orOp_assoc`, `satAdd_identity`): instances of `Std.Associative`, `Std.Commutative`, `Std.IdempotentOp`
  and `Std.LawfulIdentity` for `orOp` (with `false`), `unionOp` (with `0`), `minOpt` (with
  `none`); associative, commutative, with identity `0` for `satAdd cap`; associative,
  idempotent, with identity `none` for `firstOp`. Refuted: `satAdd_not_idempotent` (for
  `cap ≥ 2`), `firstOp_not_comm`.
- **Schedule independence of aggregation.** Associative and commutative: the fold over a
  permutation is the same (`foldl_perm`); associative with an identity: the fold of group
  summaries is the fold of the concatenation (`foldl_groups`, from `op_summary` and
  `op_foldl`); with the three laws, every grouping of every permutation gives the
  sequential fold (`schedule_independent`). With idempotence as well, reprocessing elements
  does not change the fold (`foldl_append_dup`, instance `Controls.minOpt_duplicate`).
- **Meaning of each aggregate** (`Aggregate`): `anyError_iff`; `satCount_val` (the count of
  failures saturated at `cap`), `satCount_eq_zero_iff` (zero exactly when nothing failed, for
  `1 ≤ cap`); `failureSet_bit` (for a declared identity with a position below the width, its
  bit is set exactly when some element failed with it; `pos_get`, `idBit_getLsbD`);
  `minFailingIndex_eq` (the index of the first failure in input order),
  `minFailingIndex_allOrNothing` (with the per-element store it gives the all-or-nothing
  failure); `minSentinel_decode` (a `Nat` sentinel equal to the batch length, outside the
  index range, decodes to `minFailingIndex`; `decode_foldl` shows decoding is a homomorphism
  from `Nat.min` to `minOpt`).
- **Information.** `not_realizes`, `perElement_realizes`; `satCount_realizes_anyError` (for
  `1 ≤ cap`), `minFailingIndex_realizes_anyError`. Refuted realizations, each by two batches
  with equal aggregate: `satCount_not_realizes_perElement` (`[ok 1, err a 0]` and
  `[err a 0, ok 1]`), `anyError_not_realizes_allOrNothing`,
  `satCount_not_realizes_failureSet`. An aggregate-only observation is a valid realization of
  exactly the contracts that factor through it.
- **Falsification controls** (in `Controls`, each decided by the kernel on a concrete batch of
  the checked reciprocal `recip`, except the two refuted laws `satAdd_not_idempotent` and
  `firstOp_not_comm`, which are in `Laws` and hold for every `cap ≥ 2` and on two optional
  failures):

  | Control | Theorems |
  |---|---|
  | lost errors | `omitted_lost`, `omitted_not_covers`, `noErrors_lost` |
  | reordered precedence | `completion_order_dependent`, `completion_ne_index` |
  | all-error impostor (dispatch scope where element is declared) | `dispatch_loses_success` |
  | all-success impostor | `allOk_loses` |
  | invalid partial result (default for a failed input) | `fill_drops` |
  | order-dependent aggregation | `firstOp_not_comm` (`Laws`), `firstOp_schedule_dependent` |
  | count overflow (wrapping) | `wrap_loses_errors` |
  | sentinel collision (sentinel inside the index range) | `sentinelInRange_collides`, `sentinelInRange_not_realizes` |
  | duplicate processing | `satAdd_not_idempotent` (`Laws`), `satCount_duplicate` |
  | identity without a bit | `narrowUnion_lost` |

Tested (first phase): nothing beyond the proofs; `check.sh` builds them (Lean 4.19.0, as pinned by
`lean-toolchain`) with every Lean process under a bound of 3 GiB of resident memory
(`scripts/lean-mem.py`).

Assumed:

- Sequentially modelled invocations: that a concurrent run of independent invocations, each
  writing only its own cell, has the result of some sequential order of whole invocations.
  This is the same assumption as storage-lowering's; it is not formalised here.
- That evaluating every element, including those after the first failure that `earlyExit`
  skips, is safe to execute. Here `f` is a total Lean function; execution safety of the scalar
  computation is the scalar question of failure-outcomes and is not modelled.
- That the declaration, the scope, `deps` and the declared identity list say what is meant.
  `failureSet_bit` needs the identity to have a position below the width; nothing here checks
  that every identity `f` can return is declared (`Satisfies.allowed` of `Evidentc.Outcomes`
  with `failureSound` would give it, not combined here).
- The Lean kernel.

Unknown, or not addressed:

- Whether a dependent stage that declares dropping failed inputs (with a record of what was
  dropped) is a useful coarser contract; only the strict propagation is modelled, and
  `Realizes` is the criterion such a contract would be checked against.
- Maximum severity (optional in the question) is not formalised.
- Concurrent writes to a shared aggregate (atomics): the aggregation theorems are about folds,
  not about atomic updates.

Refuted: none of the pre-registered hypotheses. The refuted laws above (count idempotence,
completion-order commutativity) were predicted in H6.

Deviation from the pre-registration: none in the hypotheses. The pre-registration says
"permitted schedule holds every index"; the theorems take `Covers` (each index occurs at
least once), which includes permutations (`covers_of_perm`) and repetitions.
The pre-registration names monoid-scan and failure-outcomes as path dependencies. The package
requires neither: the lemmas taken from monoid-scan are proven in `Laws`, and the definitions
of failure-outcomes are imported from the evidentc library (`Evidentc.Outcomes`, the same
definitions as `FailureOutcomes.Semantics` up to the namespace). The notes at the end of
PREREGISTRATION.md record this.

## Second phase: a lowered batch

The second phase was pre-registered in addendum B of [PREREGISTRATION.md](PREREGISTRATION.md)
(hypotheses H7 to H10) before its definitions and proofs. It realizes the per-element
observation and two aggregates of the first phase in one array of `u32` words, with the
indexed programs of evidentc, and lowers them to Rust and WGSL with the checked lowerings of
evidentc.

| Definition | Module | Meaning |
|---|---|---|
| `elem lim (a, b)` | `Layout` | `a + b`, failing with `overflow` (payload the wrapped sum) when it wraps, else with `limit` (payload the excess) when it exceeds `lim` |
| `statusOf`, `valueOf`, `decodeCell`, `readCells` | `Layout` | a cell as a status word (`0`, or `k + 1` for the identity at position `k` of `names = [overflow, limit]`) and a value word, and back |
| `program N lim o` | `Layout` | an indexed program on `4N + 2` words: operands `0 .. 2N`, status words `2N .. 3N`, value words `3N .. 4N`, bit mask `4N`, sentinel `4N + 1`; a loop over the elements, then a loop that reads the status words back in the order `o` (`forward` for `batch`, `reverse` for `batch_reverse`) and folds them |
| `expected N lim s` | `Layout` | the words computed from the reference: operands, status and value words of `reference (elem lim)`, `failureSet names` and `minSentinel N` of it |
| `resultOf N lim s o step m0 c` | `Lowering` | the words that the two loops leave when the aggregation loop visits `c` elements in the order `o`, folds them with `step` and starts the minimum at `m0` (`run_loops`) |
| `Controls.Variant`, `Controls.controlProgram`, `Controls.variants`, `Controls.result` | `LoweringControls` | the controls, from the same parts as `program`: another aggregate, count of the aggregation loop or sentinel (`lost`, `sentinelInRange`, `firstForward`, `firstReverse`), and the words each leaves (`run_control`) |

The controls are defined in `LoweringControls`, not in `Layout`, so that the modules `Layout`
and `Lowering`, proposed for evidentc-core as the unit `batch-failures/lowering` of
[governance/units/batch-failures/lowering.json](../../governance/units/batch-failures/lowering.json), hold no form that only the controls use.
The aggregation loop body `aggBody N o upd` takes the update of the mask word as a parameter,
and `run_loops` is proven for every update that computes a step function (`UpdEval`), every
count `c ≤ N` and every start `m0`; `program` and the controls are its instances.

Execution is sequential: the Rust function takes `&mut [u32; 4N + 2]` and the WGSL function a
`ptr<function, array<u32, 4N + 2>>`, each called once. There is no storage buffer, no
invocation per element, no workgroup and no atomic.

Proven (for every `N` with `4N + 2 < 2^32`, `N = 0` included, and every array of `4N + 2`
words, whatever the words the program writes held before):

- **H7, observation.** `run_batch`: the program leaves `expected`. `readCells_expected`: its
  status and value words decode to the reference. `run_observe`: for every schedule that covers
  the batch, the decoded cells are `observe (run (elem lim) xs σ) N` (from `observe_run`).
- **H8, aggregates.** Of the words that the program leaves: `run_mask_bit`, bit `i` of word
  `4N` is set exactly when some element failed with the identity at position `i` (from
  `failureSet_bit`); `run_sentinel_decode`, word `4N + 1` decodes to `minFailingIndex` (from
  `minSentinel_decode`). `run_batchReverse`:
  the aggregation loop in reverse order leaves the same words (`foldl_perm`, with the laws of
  `or` and of `Nat.min`).
- **H9, targets.** `rust_run`, `wgsl_run`, `lowered_batch`: whenever the checked lowerings
  succeed, the Rust AST and the WGSL AST (for every outcome of an out-of-bounds access) of the
  program, in either order, leave `expected`. `Controls.rust_run_control`,
  `Controls.wgsl_run_control`: those of every control leave `Controls.result`, the words of its
  IR program. `lowerings_ok` and `Controls.lowerings_ok_control`: the lowerings succeed for
  both orders and every control with `N = 8` and `lim = 1000` (decided by the kernel).
- **H10, controls** (`LoweringControls`, on two-element batches with `lim = 10`, decided by the
  kernel together with `run_control`):

  | Control | Theorem | What fails |
  |---|---|---|
  | lost failure (aggregation loop over `N - 1` elements) | `lost_misses` | a batch whose only failure is the last: mask `0` and no decoded index, against mask `2` and index `1` |
  | reordered non-commutative aggregation (first failure visited, reverse order) | `firstVisited_order_dependent` | `overflow` (status `1`) in input order, `limit` (status `2`) in reverse order; the failure at the minimum failing index is `overflow` |
  | sentinel collision (sentinel `N - 1`) | `sentinel_collides` | a batch with no failure and one whose only failure is the last leave the same sentinel word |

Tested (`check.sh`, recorded and verified with `scripts/tested-claims.py` against the claims
of `lake exe generate manifest`, with a teeth check):

- rustc `-Dwarnings` compiles the Rust of the six variants, and naga (naga-cli 30.0.2)
  validates their WGSL. The WGSL is not executed.
- `check_vectors.py`, written from the layout and the scalar computation, not from the Lean
  model, computes the expected words of every batch of `generate vectors` (`N = 8`,
  `lim = 1000`: edge cases, then pseudo-random batches near the bound and of arbitrary words,
  then pseudo-random batches whose elements succeed or overflow, most with the mask word `1`).
  The manifest states the number of batches and how many have each value of the mask word;
  `check.sh` verifies both against the output of `check_vectors.py`. Negative controls: on the
  first batch with the mask word `1`, flipping one of the expected words 16, 24, 32, 33, 40,
  48 or 49, or setting the mask word to `3`, makes `check_vectors.py` fail, and so does a
  file with no batch.
- `driver.rs`, written here, sets the words the program writes to `0xA5A5A5A5`, calls a
  function on each batch and compares its words. Its outcomes (`passed`, `failed`) and verdicts
  (`pass`, `fail`, `incomplete`) use the words of the conformance runner of this repository;
  nothing else is taken from it. `batch` and `batch_reverse` against the expected words, and
  `first_forward` against the identity at the minimum failing index, give `pass` on every
  batch; `batch_lost`, `batch_sentinel` and `first_reverse` give `fail`. Two controls of the
  driver itself: a vectors file with one expected word changed gives `fail`, and one with no
  batch gives `incomplete`.

Assumed: the printers of the Rust and WGSL lowerings of evidentc are not proven; that the
printed files are the ASTs the proofs are about is assumed, and checked only by rustc, naga and
the run of the Rust on the vectors.

Unknown, or not addressed: concurrent execution (an invocation per element, storage buffers,
workgroups, atomics, a GPU); other element types, scalar computations or sizes than those
proven or run; the values the WGSL computes on any implementation.

Not addressed in the unit: `lowerings_ok` is in the module `Lowering` of the unit
`batch-failures/lowering` but is not among the theorems listed for that unit in
governance/units/batch-failures/lowering.json, which this experiment does not change. It decides the lowerings for the
size and bound of the runs here (`N = 8`, `lim = 1000`), not for every `N`.

Refuted: none of H7 to H10. Deviation from addendum B: none in the hypotheses. Addendum B
states the proofs for every `N` with `1 ≤ N`; the theorems do not use `1 ≤ N` and hold for
`N = 0` as well.

## Deferred

These items of the question are not part of this experiment: a declarative notation for
scope, propagation, aggregation and recovery with generated proof obligations (here
everything is an ordinary Lean definition); of the Rust and WGSL/WESL realizations, all but the
sequential one of the second phase: concurrent batches, validity masks, group reductions,
sparse failure records, atomics and the absence of observable use of invalid payloads; workgroup synchronization (masked participation against
early exit before a barrier); recovery and staged re-execution with compaction, capacity
bounds and fallback; host/device transitions; measured costs; and placement of the
components.

## Running

```sh
bash experiments/batch-failures/check.sh
```

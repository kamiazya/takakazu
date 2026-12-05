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
it imports `Evidentc.Outcomes`, the scalar `Outcome`, `Decl`, `Decl.Admits`, `Satisfies` and
`checkAt` of failure-outcomes. No mathlib. `check.sh` enforces the
boundary. The summary of a group and the fold lemmas the grouping theorem needs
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

Tested: nothing beyond the proofs; `check.sh` builds them (Lean 4.19.0, as pinned by
`lean-toolchain`) with every Lean process under 4 GiB of virtual memory.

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

## Deferred

These items of the question are not part of this experiment: a declarative notation for
scope, propagation, aggregation and recovery with generated proof obligations (here
everything is an ordinary Lean definition); Rust sequential/batch and WGSL/WESL realizations
of the same observation contract, with value/status layouts, validity masks, group and global
reductions, sparse failure records, initialization, bounds, atomics and the absence of
observable use of invalid payloads; workgroup synchronization (masked participation against
early exit before a barrier); recovery and staged re-execution with compaction, capacity
bounds and fallback; host/device transitions; measured costs; and placement of the
components.

## Running

```sh
bash experiments/batch-failures/check.sh
```

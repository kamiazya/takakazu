# lifecycle-compose

A generic lifecycle contract stated once in Lean, its independent product and its forwarding
layer, and three existing components as instances:
[stateful-lifecycle](../stateful-lifecycle/README.md),
[derived-reuse](../derived-reuse/README.md) and the composite of
[failure-transitions](../failure-transitions/README.md). The question, the hypotheses H1 to H8,
the predictions, the controls and the stopping rule are fixed in
[PREREGISTRATION.md](PREREGISTRATION.md), written before any definition or proof; this README
reports the results against it and lists every deviation.

The package depends on Lean core, the shared evidentc library and the experiments
stateful-lifecycle, derived-reuse and failure-transitions as Lake path dependencies (with
heat-grid and tile-pattern through them), no mathlib; `check.sh` enforces this. No file outside
this directory changed, except one unit appended to `governance/units.json`.

**Lean only.** No Rust, WGSL or host is written (section 2 of the pre-registration). The question
is whether the proof obligations of existing components can be stated once and discharged from
their existing theorems. The executable semantics of each instance is the existing `apply` of its
experiment, and a theorem per instance states that the generic `apply` equals it
(`heat_apply`, `pattern_apply`, `FT.apply_eq`), so every test of the existing hosts is a test of
the instance; a new differential trace would run the same functions again.

## Section 7: failure-transitions

At the start of the implementation, `gh api repos/kamiazya/takakazu/pulls/444 --jq .merged`
answered `true` (checked on 2026-12-06 at about 10:58 UTC; merged at 2026-12-06T10:57:25Z as
commit `56d6945332ec40c0d48f11865ba93ee57b58be8c`, the commit of `main` this work is based on).
So H7 is in scope: failure-transitions is a Lake path dependency (and in `lake-dependencies` of
`ci.json`), and the baseline of section 8 is `FailureTransitions/Compose.lean` at that commit.

## Modules

| Module | Content |
|---|---|
| `LifecycleCompose/Core.lean` | H1: `Lifecycle`, generic `apply`, `final`, `results`, `Refinement`, `results_refine` |
| `LifecycleCompose/Facets.lean` | the identity, points (`Steps`, `Points`, `CommitOrder`) and reuse facets |
| `LifecycleCompose/Product.lean` | H4: the independent product and the facets of the product |
| `LifecycleCompose/Layer.lean` | H5: the forwarding layer, its generic theorems and `Layer.Order` |
| `LifecycleCompose/Heat.lean` | H2: stateful-lifecycle as an instance, its reference `heatRef` |
| `LifecycleCompose/Pattern.lean` | H3: derived-reuse as an instance, its reference `patRef`, its points |
| `LifecycleCompose/PatternReuse.lean` | H3: the reuse facet of derived-reuse (`Permits`, `patReuse`) |
| `LifecycleCompose/Composite.lean` | H6: the checked forwarding layer `forward` and the composite of the two instances |
| `LifecycleCompose/FTLayer.lean` | H7: failure-transitions as a layer (`FT.layer`, `FT.apply_eq`) |
| `LifecycleCompose/FTCompose.lean` | H7: the 28 theorems of `FailureTransitions/Compose.lean`, re-proven as `FT.re_*` |
| `LifecycleCompose/FTCheck.lean` | H7: `example : type_of% @FT.re_x := @FailureTransitions.x` and the converse, for each |
| `LifecycleCompose/Controls.lean` | the refuted negative controls |
| `negative/` | the rejected negative controls, which must fail to elaborate |
| `count_lines.py` | the code-line rule of section 8 |
| `Main.lean` | the manifest of the claims (`lake exe report manifest`) |

## Outcome per hypothesis

Names are relative to `LifecycleCompose`. Every theorem named here is in `Axioms.lean`, and
`check.sh` checks that it depends on `propext`, `Classical.choice` and `Quot.sound` only.

- **H1 (generic core): proven.** `Lifecycle.apply_error`, `prefix_inv`, `final_append`,
  `results_getElem?`, `Refinement.results_refine` and `no_refinement` (a counterexample history
  excludes every refinement with that observation relation).
- **H2 (stateful-lifecycle is an instance): proven.** `heat P` has `step :=
  StatefulLifecycle.transition P`, `Inv := Comp.Inv P`, `empty_inv` and `step_inv` from
  `empty_inv` and `transition_inv`; `heat_apply` (generic `apply` is `StatefulLifecycle.apply P`);
  `heatId` (identity, from `frame` and `init_frame`); `heatRefines` (refinement of `heatRef P`
  with equal observations, local lemma `rstep_abs`); `heatPoints` (obligation (i) from
  `advance_only_by_commit_or_reset`, obligation (ii) by a certificate with the local lemma
  `pend_step`, as predicted).
- **H3 (derived-reuse is an instance): proven.** `pattern`, `pattern_apply`, `patId`,
  `patRefines` (refinement of `patRef` with the hit flag erased, from `transition_dropCache`),
  `patPoints` (local lemmas `job_step`, `sem_step`, `mem_replaceJob'`) and `patReuse`
  (`hits_permitted` from `query_hit_valid`, `stale_after_update`, `new_entry` and the local
  monitor invariant `MonInv`; non-vacuity on `init`, `query`, `set`).
- **H4 (independent product): proven.** `final_prod` (each side is the `final` of its own
  operations, under any interleaving), `prod_apply_inl`, `prod_apply_inr`, `Refinement.prod`,
  `Identity.prod`, `Points.prod`, `Reuse.prod`, from the components' obligations only.
- **H5 (forwarding layer): proven.** `Layer.base_reachable`, `base_inv`, `base_refine`,
  `base_hits`, `fail_keeps`, `checked_step`, `layer_inv`, and `Layer.Order.steps`: a layer that
  proves `Order` (its commits are possible in the base unless declared partial, it forwards a base
  completion only as a composite completion, its faults leave the ticket dead) gives the
  composite obligation (ii). No assumption on the components beyond their obligations was needed.
- **H6 (a composite of the two instances): proven.** `composite P` (each operation to one side,
  `resetBoth a b` to both), `composite_checked`, `compositeRefines` (against the same layer over
  the product of the two references), `compositeOrder` and `composite_commit_order`. Identity and
  obligation (i) are not claimed for the composite (see Deviations).
- **H7 (failure-transitions as an instance): the instance and the re-proofs are proven; the
  hypothesis is not shown under the stopping rule.** `FT.layer cfg` is the component as a layer
  over `heat cfg.P ⊗ pattern` in mode `unchecked`; `FT.apply_eq`, `final_eq`, `results_eq` state
  that its generic `apply`, `final` and `results` are those of failure-transitions. All 28
  theorems of `Compose.lean` are re-proven as `FT.re_*`, and `FTCheck.lean` checks each statement
  against the original in both directions. The plumbing goes through the generic theorems
  (`re_apply_error` from `Lifecycle.apply_error`, `re_apply_heat`, `re_apply_pat` from
  `Layer.apply_base`, `re_final_heat`, `re_final_pat` from `Layer.final_base`, `re_heat_inv`,
  `re_pat_inv` from `Layer.base_inv`, `re_results_getElem?` from `Lifecycle.results_getElem?`, the
  two `final_append` from `Lifecycle.final_append`). But the code lines are 425 (`FTLayer.lean`
  79, `FTCompose.lean` 346) against a baseline of 353: 120%, not at most 60%, and past the
  400-line line of the stopping rule, so H7 is reported as **not shown**. The lines are consumed
  by the readings of the layer's own table, `re_state_of_queryState` (93 lines) and
  `re_value_of_queryValue` (92), with their helpers (`re_fwdHeat_ok` to `re_phaseObs_pattern`, 66), which
  are the original proofs: the generic operator does not shorten them, as section 4 predicted.
  The plumbing, 61 code lines in `Compose.lean`, is 54 here, plus the 79 of `FTLayer.lean`. By
  section 9 of the pre-registration (H7 shows no saving), this refutes (b). The stopping rule was
  applied when the lines were measured, after the module was complete, not while it was written.
- **H8 (limits tied to hypotheses): a written claim**, in the section Limits below.

**The question of section 1, against section 9.**

- **(a)** not refuted for stateful-lifecycle and derived-reuse: every obligation of section 3 is
  proven for both (H2, H3) and no file of either changed. Their line predictions were not met
  (table below).
- **(b)** refuted under section 9: H7 shows no saving (425 code lines against the baseline 353).
  The generic theorems of H4 and H5 needed no assumption on the components beyond their
  obligations, and H6 is proven; that part of (b) is not refuted.
- **(c)** a written claim (H8, section Limits), not a theorem. One limit surfaced in Lean: with
  the phase labelling chosen here, the declared partial commit of failure-transitions violates
  obligation (ii) (`ftPfx_not_ordered`, a counterexample). That no labelling read from the
  operation and its observation can mark it is an argument (section Limits), not a theorem.

## Predictions (section 4), measured by `count_lines.py`

`check.sh` fails if a count below differs from the one `count_lines.py` gives.

| File | Code lines |
|---|---|
| `LifecycleCompose/Core.lean` | 110 |
| `LifecycleCompose/Facets.lean` | 115 |
| `LifecycleCompose/Product.lean` | 241 |
| `LifecycleCompose/Layer.lean` | 126 |
| `LifecycleCompose/Heat.lean` | 287 |
| `LifecycleCompose/Pattern.lean` | 241 |
| `LifecycleCompose/PatternReuse.lean` | 135 |
| `LifecycleCompose/Composite.lean` | 151 |
| `LifecycleCompose/FTLayer.lean` | 79 |
| `LifecycleCompose/FTCompose.lean` | 346 |
| `LifecycleCompose/FTCheck.lean` | 60 |
| `LifecycleCompose/Controls.lean` | 257 |
| `../failure-transitions/FailureTransitions/Compose.lean` | 353 |
| `../failure-transitions/FailureTransitions/Parts.lean` | 173 |

| What | Predicted | Measured | Met |
|---|---|---|---|
| generic core and refinement (H1): `Core.lean` | ≤ 150 | 110 | yes |
| facets: `Facets.lean` | ≤ 200 | 115 | yes |
| product and forwarding layer (H4, H5): `Product.lean`, `Layer.lean` | ≤ 300 | 367 | no |
| adapter of stateful-lifecycle (H2): `Heat.lean` | ≤ 200 | 287 | no |
| adapter of derived-reuse (H3): `Pattern.lean`, `PatternReuse.lean` | ≤ 300 | 376 | no |
| the composite of H6: `Composite.lean` | ≤ 200 | 151 | yes |
| obligations of H2 and H3 discharged by a direct use of an existing theorem | at least half | 8 of 20 | no |
| H7: `FTLayer.lean`, `FTCompose.lean` against the baseline 353 | ≤ 60% (≤ 211) | 425 (120%) | no |

`Composite.lean` also holds the checked forwarding layer `forward` with `forwardRefines` and
`forwardOrder`, which are generic (they could be counted under H5). `FTCheck.lean` (60) is not
counted under H7: it only checks statements. `Parts.lean` of failure-transitions (173) is not part
of the baseline; it is reported for information, next to the adapters of H2 (287) and H3 (376).
The package without H7 (every file of the table above but `FTLayer.lean`, `FTCompose.lean` and
`FTCheck.lean`) has 1663 code lines; the pre-registration expected about 1300. With those three
files it has 2148. The stopping rule of section 8 ("about 1300 code lines (without H7). If it passes
2000 code lines ...") was read as applying to the package without H7, so the 2000 line is compared
with 1663, and H7 is bounded by its own 400-line rule instead; the whole package passes 2000. This
reading is recorded as a deviation (14). The 1663 include the section `FT` of `Controls.lean`
(132 code lines): the failure-transitions controls (22 lines when first measured, which gave 1553
without H7 and 2038 in all) and the proof `ftOrder_noPfx` that the control `ftCommitOnFailure`
discriminates (110 lines, added after an independent review). Without that section the package
without H7 has 1531. No Lean process needed more than 4 GiB (every build and check runs under
`ulimit -v 4194304`).

**Obligations discharged by a direct use of an existing theorem.** Counted per obligation; the
equality of the generic and the existing `apply` (criterion 2) may be used, any other local lemma
or a proof by cases makes the obligation local.

| Obligation | H2 (stateful-lifecycle) | H3 (derived-reuse) |
|---|---|---|
| `empty_inv` | direct (`empty_inv`) | direct (`empty_inv`) |
| `step_inv` | direct (`transition_inv`) | direct (`transition_inv`) |
| generic `apply` equals the existing one | local (cases) | local (cases) |
| identity `frame` | direct (`frame`) | direct (`frame`) |
| identity `frame_none` | direct (`init_frame`) | local (`init_slots_ne`) |
| refinement `init` | `rfl` | `rfl` |
| refinement `step` | local (`rstep_abs`) | direct (`transition_dropCache`) |
| points (i) | local (`advance_only_by_commit_or_reset` with `step_apply`) | local (`sem_step`) |
| points (ii) | local (`pend_step`) | local (`job_step`, `mem_replaceJob'`) |
| reuse `hits_permitted` | — | local (`MonInv`, `monInv_final`, `fresh_keep`, `pend_keep`) |
| reuse non-vacuity | — | `decide` |

8 of 20 by an existing theorem alone; 3 more need no lemma (`rfl`, `decide`); 9 are local.

## Negative controls (section 6)

Refuted: each theorem in `Controls.lean` evaluates a concrete history in the kernel (`rfl`,
`decide`). Rejected: each file of `negative/` must fail to elaborate, and `check.sh` requires
every error to be on the line marked `-- rejected:`.

| Control | Detected | Evidence |
|---|---|---|
| `inv-break` | refuted and rejected, as pre-registered | `Controls.invBreak_refuted` (`step_inv` with `Comp.Inv P` is false at the commit after `init`, `submit`, `complete`); `negative/InvBreak.lean` at `step_inv := transition_inv` |
| `reset-keeps` | refuted, as pre-registered | `Controls.resetKeeps_refuted`: no refinement of `heatRef` with equal observations; `query 0` after `init`, `submit`, `complete`, `commit`, `reset` |
| `wrong-route` | refuted, as pre-registered | `Controls.wrongRoute_refuted`: no refinement of the composite reference at all (the mutant fails where the reference succeeds, on `init`, `reset 0` of the heat side) |
| `serves-after-invalidate` | refuted by `hits_permitted`, as pre-registered | `Controls.servesAfterInvalidate_refuted` on `init`, `query`, `invalidate`, `query`; `servesAfterInvalidate_results`: on that history the results are related to the reference's, as predicted, shown for this history only |
| `ignores-dependency` | refuted, as pre-registered | `Controls.ignoresDependency_refuted` on `DerivedReuse.dependencySeq`, result 3 |
| `commit-on-failure` | refuted and rejected | `Controls.commitOnFailure_refuted` (obligation (ii) of the composite); `negative/CommitOnFailure.lean` at `forwards_commit` |
| `submission-as-completion` | refuted, as pre-registered | `Controls.submissionAsCompletion_refuted`: `commit` right after `submit` succeeds with no completion before it |
| `failure-changes-state` | not expressible, as pre-registered | `step` returns a failure or a next state; `Lifecycle.apply_error` |
| `commitOnFailure` of failure-transitions | refuted, and the original passes | `Controls.ftCommitOnFailure_refuted`: the mutant violates obligation (ii) (`declaredPartial` false) on the first three operations of `FailureTransitions.commitSeq` and its commit, a history with no submit in mode `pfx`; `Controls.ftOrder_noPfx`: the unmutated layer satisfies obligation (ii) on every history from `empty` with no `submitStep _ _ .pfx _` (`NoPfx`) |

The restriction to histories without a `pfx` submit is needed: on a history with one, the
unmutated layer also fails obligation (ii) with `declaredPartial` false (`ftPfx_not_ordered`, see
Limits), so obligation (ii) over all histories would not separate the mutant from the original.

Lean's error for `negative/InvBreak.lean` names the term (`transition_inv`), not the field
`step_inv`; the field is identified by the marked line, not by the message.

## References (section 3.2), reviewed per instance

The contract cannot check these conditions; they are assumed from reading the definitions.

- `heatRef P` (`Heat.lean`): an instance is `RInst` with the initial cells, the version and the
  phase of the pending step (`RPend`: none, or the ticket of a submitted, completed or faulted
  step); no committed cells and no computed result. `query id v` observes
  `HeatGrid.steps P v` of the initial cells; `commit` increments the version. `R` is `a = abs c`.
- `patRef` (`Pattern.lean`): the state is a `DerivedReuse.Comp`, and `step a op` is
  `projR (transition a.dropCache op)`: the cache is emptied before every step and after it, so
  every query is a miss that recomputes `DerivedReuse.ref` through `transition`. The state keeps the
  cache field of the type, always empty. `RObs` erases the hit flag; `R` is `a = c.dropCache`.

## Limits (H8)

Each limit of section 10 that concerns composition, with the hypothesis that excludes it:

- **Shared mutable state between parts.** The product routes an operation by its constructor to
  one side, whose `step` reads that side's state only (`prod`, `prod_apply_inl`,
  `prod_apply_inr`, `final_prod`). A part whose step reads another part's state (a cache of values
  derived from the heat part) is not a side of a product. The layer's `plan` may read both parts
  and forward an operation to the other part (an invalidation as an operation), but the parts
  change only through forwarded operations (`Layer.final_base`).
- **Resource contention.** `Lifecycle.step` of each part depends on its own state, and
  `final_prod` makes the sides independent: no budget shared by the parts exists in the product.
  A budget of the layer's own state `X` is the layer's fact, proven by the layer, not by the
  generic theorems; failure-transitions' `outOfMemory` is a failure read from the operation.
- **Asynchronous completion and concurrency.** A history is a list of operations applied in order
  (`Lifecycle.final`, a left fold); a completion is an operation of the history, and obligation
  (ii) is about positions in that list (`phasesWith`, `CommitOrder`). There is no model of
  overlapping submissions, threads or a completion signal apart from an operation.
- **Declared partial commit: a limit of the generic contract.** A partial commit is the declared
  behaviour of failure-transitions: the mode is chosen at `submitStep`, and its `commit_prefix`
  proves that a commit in mode `pfx` applies the steps completed before the fault. The
  pre-registered `partial : Phase → Bool` (here `declaredPartial`) sees only the phase, and the
  phase only the operation and its observation; it does not see the history, and `commit` and its
  observation `committed` do not carry the mode. What Lean shows is one counterexample:
  `Controls.ftPfx_not_ordered`, for the phase function `ftPhase` chosen here and `declaredPartial`
  false, on `initHeat`, `submitStep 0 2 .pfx`, `completeStep 0 0 (.fault 1)`, `commit 0 0`
  (manifest `ft_commit_order`). That no phase function of this form can declare the commit is an
  argument from the information available to it, not a Lean theorem. On histories without a
  `pfx` submit, obligation (ii) holds (`Controls.ftOrder_noPfx`).

## Deviations from the pre-registration

1. **Obligation (ii) by a certificate.** The points facet is split into `Steps` (the phases and a
   certificate: predicates `Can` and `Dead` of a ticket with step obligations) and `Points`, which
   extends it with `committed` and obligation (i) (`advance`). (ii) is the theorem
   `Steps.commit_after_completion` (stated as `CommitOrder`), not a field. The layer and the
   product build the certificate of the composite from those of the parts.
2. **`Phase.updated`.** A phase `updated id` was added: `set`, `write` and `invalidate` of
   derived-reuse change the semantic state directly, which obligation (i) must allow.
3. **Tickets are pairs** (instance, ticket number) in both instances, and `Points` has a type of
   instance identifiers and an `owner` of a ticket; `committed` returns an `Option`.
4. **`Reuse.hit` takes the operation**: an observation of derived-reuse does not hold the key.
5. **`Identity.frame_none`**: an operation without a target (`init`) leaves all instances but one
   unchanged.
6. **The pattern reference keeps the type of the component**, with its cache always empty (see
   References).
7. **The composite of H6 has obligation (ii) only.** `resetBoth a b` names two instances, so the
   identity facet (one target) and obligation (i) were not stated for the composite.
8. **`commit-on-failure` in H6** is a layer that answers a heat commit that the base refuses as
   committed (`[.inl (.committed 0)]`), forwarding nothing: in mode `checked` the base refuses the
   commit after a fault, so the only way for the layer to show a commit after the fault is to
   claim it.
9. **The rejected `commit-on-failure` states the obligation alone.** In a structure instance with
   all three obligations of `Layer.Order` given the unmutated proofs, Lean reported only the error
   of the last field (`forwards_fault`), so `negative/CommitOnFailure.lean` states
   `forwards_commit` of the mutant as a theorem with the unmutated proof.
10. **Mutant lifecycles have `Inv := True`** (`Controls.heatLc`, `patLc`): a mutant is not an
    instance with the existing invariant, except `invBreak`, whose `step_inv` is the refuted
    obligation.
11. **Failure classes.** All failures of stateful-lifecycle and derived-reuse are of class
    `unsupported`; the layer of failure-transitions classifies `outOfMemory` as
    `declared resource` and the rest as `unsupported`. No theorem uses the classes.
12. **H3's route** used `query_hit_valid`, `stale_after_update`, `new_entry` and a local monitor
    invariant; `stale_final` and `stale_never_served_after_update` were not needed.
13. **H7 counts** `FTLayer.lean` with `FTCompose.lean`; the stopping rule was applied at the
    measurement, after completion (see H7).
14. **The 2000-line stopping rule** was read as applying to the package without H7 (1663 code
    lines); the whole package has 2148, past 2000, and the work was not stopped on that count (see
    Predictions). Under the other reading the rule was passed when H7 was added.
15. **`reset-keeps` is detected in another form.** Section 6 states "refuted: `R` of the heat
    reference"; `Controls.resetKeeps_refuted` shows that no refinement of `heatRef` with
    `RObs = Eq` exists (the query after the reset observes different cells), which excludes every
    `R`, rather than refuting the particular `R` of `heatRefines`.
16. **H3's refinement route** does not use `apply_dropCache_rest` (nor `results_dropCache`), which
    section 4 lists; `patRefines` uses `transition_dropCache` alone.
17. **`ftCommitOnFailure` is refuted on histories without a `pfx` submit** (`OrderNoPfx`), not on
    the `CommitOrder` of section 3 over all histories, with the original shown to satisfy the
    same restricted obligation (`ftOrder_noPfx`); see Negative controls.

## Not known

- Whether `results_refine` detects `serves-after-invalidate` on some other history: shown
  undetected on one history only (manifest `serves_after_invalidate_escapes_refinement`).
- The identity facet and obligation (i) for the composite of H6 and for the layer of
  failure-transitions (manifest `composite_identity`).
- Whether the contract belongs in `evidentc-core`: not assessed under
  `docs/placement-policy.md` (manifest `placement`).

## Checks

```
bash experiments/lifecycle-compose/check.sh
```

builds evident-std, evidentc and this package (with the four experiments) under 4 GiB, checks the
dependency boundary, `native_decide`, the axioms of the 137 entries of `Axioms.lean`, the rejected
controls, the code lines against the table above, the manifest and the tested claim.

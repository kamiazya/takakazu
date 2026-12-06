# lifecycle-compose: pre-registration of a generic lifecycle contract and its composition

This document was written before any definition, proof or script of the experiment. It fixes the
question, the scope, the shape of the contract, the hypotheses with their expected proof routes,
the quantitative predictions and the rule that measures them, the acceptance criteria, the
negative controls, the rule for the dependency on the unmerged failure-transitions work, and the
stopping rule, so that the results in `README.md` can be read against it. It is not updated as the
experiment changes; a later deviation is recorded in `README.md` with its reason.

## 1. Question

Two experiments state the lifecycle of a stateful component, each with its own definitions:

- `experiments/stateful-lifecycle`: instances of the heat step of `experiments/heat-grid`, with
  `init`, `submit`, `complete`, `commit`, `discard`, `query`, `reset`, `dispose`; typed failures
  that leave the component unchanged; the invariant `StatefulLifecycle.Comp.Inv P` (the committed
  cells are `HeatGrid.steps P version init`), proven preserved by every operation
  (`transition_inv`) and over every sequence (`prefix_inv`), and the observations proven sound
  (`observed_state_sound`).
- `experiments/derived-reuse`: a cache of values derived from the semantic state of instances of
  the tile pattern of `experiments/tile-pattern`, with validity by dependency stamps, profile and
  instance; `DerivedReuse.Comp.Inv`, `transition_inv`, `prefix_inv`, `observed_value_sound`, safe
  eviction (`apply_dropCache_rest`, `results_dropCache`) and no stale entry served
  (`stale_never_served_after_update`).

derived-reuse records that its lifecycle vocabulary is mirrored, not imported, from
stateful-lifecycle. The failure-transitions work (section 7) composes the two components by hand
into one component with declared failure transitions, and proves, case by case, that each part
changes only through its own `apply`, that the parts keep their invariants, and that the parts'
observation theorems carry over. Every further composition would repeat that work.

Can a small generic lifecycle contract be stated once, in Lean, such that:

- **(a)** both existing components are instances of it **without any change** to the files of
  `experiments/stateful-lifecycle` or `experiments/derived-reuse`: adapters in this experiment
  import them as Lake path dependencies and discharge the obligations of the contract from the
  existing theorems, plus local lemmas that are counted;
- **(b)** a generic composition operator with a stated interface (which state is independent and
  which belongs to the composing layer, how operations are routed, how failures propagate) yields
  the invariant preservation, the frame and the refinement of the composite as theorems from the
  components' obligations, so that a hand composition of the kind of failure-transitions becomes
  an instance plus local lemmas; and
- **(c)** the contract and the operator state precisely what they do not cover, each limit tied to
  a hypothesis of a generic theorem that excludes it, rather than claiming more?

## 2. Scope

- **Lean only.** No Rust, WGSL or host is written. Reason: the question is whether the proof
  obligations of existing components can be stated once and discharged from their existing
  theorems. The executable semantics of each instance is the existing `apply` of its experiment,
  and the adapter proves that the generic `apply` of the instance equals it (criterion 2). The
  existing hosts were tested against exactly those functions; a new differential trace would
  run the same functions again and add no evidence about the question. A host for a new composite
  is part of a later slice that has a new composite to test.
- Dependencies: Lean core, the shared evidentc library (for `Evidentc.Outcomes.FailureKind`), and
  the experiments stateful-lifecycle and derived-reuse as Lake path dependencies (with heat-grid
  and tile-pattern through them). failure-transitions only under the rule of section 7. No
  mathlib. Every Lean process under 4 GiB of virtual memory. No `sorry`, `admit`,
  `native_decide`, `bv_decide` or new axioms.
- **No file outside `experiments/lifecycle-compose/` changes**, except the one unit appended to
  `governance/units.json`. In particular no definition or theorem of stateful-lifecycle,
  derived-reuse, heat-grid, tile-pattern or failure-transitions is edited, restated under its old
  name, or weakened. If an obligation can only be discharged by changing one of them, that
  obligation is reported as not met for (a), and the change is not made.
- **Placement.** The generic contract is a candidate for the shared evidentc library, but this
  experiment does not move it there. It stays in the experiment; a placement assessment under
  `docs/placement-policy.md` is a separate step.
- Not a universal state IR, not a runtime, no GPU, no new target, no executable host (section 10).

## 3. The contract (fixed in advance)

Names may change in the implementation; a change of meaning is a deviation.

### 3.1 The core

A lifecycle `L : Lifecycle` holds:

- types `State`, `Op`, `Obs`, `Fail`;
- `empty : State` (the component with no instance);
- `step : State → Op → Except Fail (State × Obs)`, the transition table;
- `cls : Fail → FailClass`, where `FailClass` is `unsupported` (the operation is not allowed in
  this state: wrong instance, stale ticket, busy, not completed and the like) or
  `declared k` with `k : Evidentc.Outcomes.FailureKind` (a declared failure of the computation:
  `mathematical`, `realization` or `resource`);
- `Inv : State → Prop`, with the obligations `empty_inv : Inv empty` and
  `step_inv : Inv s → step s op = .ok (s', o) → Inv s'`.

Defined once, generically: `apply` (a failure returns the state unchanged), `final` (left fold of
`apply`), `results` (the results of a sequence, in order). Proven once, generically: a failure
changes nothing (`apply_error`); `Inv` holds after every prefix of every sequence from `empty`
(`prefix_inv`); `final` over a concatenation is the composition of the `final`s.

### 3.2 Refinement over histories

A **reference** of `L` is a second lifecycle `A` over the same `Op` and `Fail`, together with an
observation relation `R_obs : L.Obs → A.Obs → Prop` and a simulation relation
`R : L.State → A.State → Prop`. The obligations are `R L.empty A.empty` and, for `L.Inv s` and
`R s a`: `L.step s op` and `A.step a op` fail with the same failure, or both succeed with
related observations and related next states. Proven once, generically (`results_refine`): for
every sequence from `empty`, the `k`-th results of `L` and `A` are both the same failure or both
observations related by `R_obs`.

The reference must be stated over the existing reference functions (`HeatGrid.steps`,
`DerivedReuse.ref`, which is `TilePattern.referencePixel` through `DerivedReuse.eval`), and its
state must not hold the representation that the instance chooses: for stateful-lifecycle no
committed cells or computed results (only initial cells, versions and the phase of the pending
step); for derived-reuse no cache (every query recomputes). The generic contract cannot check
this condition; it is reviewed per instance and stated in the README, and the negative controls of
section 6 show that each reference distinguishes the mutants it is meant to distinguish.

### 3.3 Facets used where relevant

- **Identity.** `target : Op → Option Id`; obligation: an operation that names instance `a`
  leaves every other instance unchanged (`frame`), stated through a projection
  `inst : State → Id → Slot`.
- **Points of a step.** `phase : Op → Obs → Option Phase`, where `Phase` is
  `submitted t`, `completed t`, `faulted t`, `committed t`, `discarded t` (`t` a ticket), `reset id`
  or `created id`; and a projection `committed : State → Id → C` of the committed (semantic)
  state. Obligations: (i) `committed` of an instance changes only at a step whose phase is
  `committed t` of a ticket of that instance, `reset id` or `created id`; (ii) over every history,
  a step of phase `committed t` is preceded by a step of phase `completed t` and by no step of
  phase `faulted t` (for derived-reuse, `publish` is the phase `committed`; for stateful-lifecycle,
  `commit`). A declared partial commit after a failure is allowed only where the instance declares
  it by a function `partial : Phase → Bool` that is `false` for both existing components.
  Submitted, completed and committed are three distinct phases: the contract has no rule that
  makes a submission count as a completion.
- **Reuse.** For an instance with derived values: `hit : Obs → Option Key` (the key that a query
  answered from stored data) and a predicate over histories `Permits : List Op → Key → Prop`,
  given by the instance from its reference vocabulary, not from its representation. For
  derived-reuse it is: the key's last fill (a query miss or a successful `publish` of that key) is
  after the last `set`, `write`, `invalidate`, `reset` or `init` that touches one of its six
  dependencies, and after the last `evict` of the key. Obligation (`hits_permitted`): in every
  history from `empty`, a hit for key `κ` at position `k` satisfies `Permits (ops.take k) κ`.
  Non-vacuity: the instance gives a concrete history and key on which `Permits` is false.

### 3.4 Composition

- **Independent product** `L₁ ⊗ L₂`: state `L₁.State × L₂.State`, operations `L₁.Op ⊕ L₂.Op`,
  observations and failures as sums; each operation is routed to its side by its constructor and
  leaves the other side unchanged; `Inv := Inv₁ ∧ Inv₂`; the reference is the product of the
  references. Interleavings of the two sides are arbitrary.
- **Forwarding layer** `Layer L X`: a composing layer with its own state `X` (for example jobs,
  loss flags) over a base lifecycle `L` (typically a product). Its transition
  `plan : X × L.State → COp → Except CFail (X × List L.Op × CObs)` returns the base operations
  that it applies; the composite applies them with `L.final`. This is the forwarding pattern of
  failure-transitions (`Eff.hops`, `Eff.pops`, `Comp.run`). **Failure propagation** is part of the
  interface and is one of:
  - `unchecked`: a forwarded operation that fails is skipped by `L.final` (the semantics of
    failure-transitions). The generic theorems then give the invariant of the base part and the
    soundness of the base observations, not the atomicity of the composite operation;
  - `checked`: the layer proves that, under the invariant, every operation it forwards succeeds.
    Then, in addition, a composite step either fails and changes nothing, or applies all its
    forwarded operations.
  A composite failure (`plan` returns an error) changes nothing in either mode, by the generic
  `apply`.

The generic theorems of the layer: the base part after any composite history is
`L.final L.empty (forwarded ops, flattened)` (the generic form of `heat_reachable`,
`pat_reachable`); hence the base invariant and every history theorem of the base lifecycle
(`results_refine`, `hits_permitted`, the phase obligations) hold for the forwarded history; the
layer's own invariant is preserved given the obligation `plan_inv` (the layer's own, local, proof).

## 4. Hypotheses

Proven in Lean, for every state satisfying the invariant, every operation and, where stated,
every sequence from `empty`.

- **H1 (generic core).** `apply_error`, `prefix_inv`, the concatenation law of `final` and
  `results_refine` are proven once for every lifecycle and reference. Route: induction on the
  sequence; no instance-specific fact. Expected size: at most 150 code lines (section 8).
- **H2 (stateful-lifecycle is an instance).** An adapter, for every heat-grid `P`, builds the
  lifecycle with `step := StatefulLifecycle.transition P`, `empty := Comp.empty`,
  `Inv := Comp.Inv P`, discharges `empty_inv` and `step_inv` by `StatefulLifecycle.empty_inv` and
  `transition_inv`, the identity facet by `frame` and `init_frame`, and obligation (i) of the
  points by `advance_only_by_commit_or_reset`. It proves that the generic `apply` is
  `StatefulLifecycle.apply P` (by `rfl` or a lemma), and a refinement to a reference whose state
  holds, per instance, the initial cells, the version and the phase of the pending step (no
  cells), and whose `query id v` observes `HeatGrid.steps P v init`; route: `R` holds by the
  representation part of `Inst.Inv` (`committed = steps version init`, a completed result is
  `next` of the committed cells), case analysis of `transition` for the steps. Obligation (ii) of
  the points (commit preceded by completion, not by a fault) is predicted to need a local history
  lemma from `commit_submitted`, `commit_faulted` and the uniqueness of tickets.
- **H3 (derived-reuse is an instance).** An adapter builds the lifecycle with
  `step := DerivedReuse.transition`, `Inv := DerivedReuse.Comp.Inv`, discharges `empty_inv`,
  `step_inv` and `frame` from the theorems of the same names, and proves the generic `apply` equal
  to `DerivedReuse.apply`. The reference is the same transition on `Comp.dropCache` with every
  query recomputing, and `R_obs` erases the hit flag (`Obs.erase`); route:
  `transition_dropCache` and `apply_dropCache_rest`. The phase obligations use `new_entry`,
  `publish_submitted`, `publish_faulted` and `cache_ops_keep_semantic`; a local lemma is expected
  for the semantic state under `submit`, `complete` and `discard`. The reuse facet
  `hits_permitted` is derived from `query_hit_valid`, `stale_after_update`, `stale_final` and
  `stale_never_served_after_update`, plus a local lemma that a hit uses the entry of the last fill
  of its key (an insertion replaces the entry of its key, `insert`, `evictKey`). This is the
  hypothesis predicted to be the most expensive.
- **H4 (independent product).** For any two lifecycles with references and facets, `L₁ ⊗ L₂`
  satisfies every obligation of section 3 with the product reference, from the components'
  obligations only. Route: componentwise, with the frame of the other side by construction. An
  operation of one side never changes the other side, under any interleaving.
- **H5 (forwarding layer).** For every layer over a base lifecycle: the base part after a history
  is the `final` of the flattened forwarded operations; the base invariant, `results_refine` and
  `hits_permitted` of the base hold for the forwarded history; a composite failure changes
  nothing; in mode `checked`, a composite step that does not fail applies all its forwarded
  operations; the layer's own invariant holds after every prefix given `plan_inv`. A
  composite phase obligation holds when the layer declares which composite observations may
  forward a `committed` phase of the base (`partial`), and proves that it forwards none after a
  `faulted` phase of the same ticket unless declared.
- **H6 (a composite of the two instances).** A minimal layer over `heat ⊗ pattern`, written in
  this experiment, whose composite operations each forward to exactly one side (with one composite
  operation that forwards to both: a `reset_both id₁ id₂`), satisfies H5 in mode `checked`, with
  the composite reference built from the two references. It exists so that (b) is shown without
  depending on section 7, and it is the subject of the routing and failure controls of section 6.
- **H7 (failure-transitions as an instance; conditional, section 7).** The component of
  failure-transitions is an instance of the forwarding layer over the product of the two
  adapters, in mode `unchecked`, with a lemma that its `apply` equals the generic one. Each
  theorem of `FailureTransitions/Compose.lean` is re-proven in a module of this experiment,
  under a new name, with a type that Lean checks to be the same proposition as the original
  (`example : <type of the new theorem> := FailureTransitions.<original>` and the converse),
  through the generic theorems of H5. The theorems of the other modules of failure-transitions
  (its own invariant, losses, retries, liveness) are not re-expressed; they are the layer's own
  facts, which the generic operator is not predicted to shorten.
- **H8 (limits are tied to hypotheses).** Each limit of section 10 that concerns composition
  (shared mutable state, resource contention, asynchronous completion) is the negation of a
  stated hypothesis of a generic theorem (independence of the product, the absence of a shared
  budget in `step`, completion as an operation of the history), and the README names that
  hypothesis for each. This is a written claim with a pointer per limit, not a theorem.

### Quantitative predictions

Measured by the rule of section 8, at the commit that adds the implementation:

| What | Predicted |
|---|---|
| generic core and refinement (H1) | ≤ 150 code lines |
| facets (identity, points, reuse) | ≤ 200 code lines |
| product and forwarding layer (H4, H5) | ≤ 300 code lines |
| adapter of stateful-lifecycle (H2), including its reference and local lemmas | ≤ 200 code lines |
| adapter of derived-reuse (H3), including its reference, `Permits` and local lemmas | ≤ 300 code lines |
| the composite of H6, with its local lemmas | ≤ 200 code lines |
| obligations of H2 and H3 discharged by a direct use of an existing theorem (no local lemma) | at least half of them, counted per obligation in the README |
| H7: code lines of the re-expression of `FailureTransitions/Compose.lean` | ≤ 60% of the baseline (section 8): at least 40% fewer |

Also predicted, not as a number: the per-query lemmas of failure-transitions
(`state_of_queryState`, `value_of_queryValue`) stay local and are most of the re-expression; the
generic operator removes the plumbing (`*_final_append`, `apply_heat`, `apply_pat`, `final_heat`,
`final_pat`, the `reachable` and `inv` theorems), not the reading of the layer's own table.

## 5. Acceptance criteria

1. H1 to H6 (and H7 under section 7) are Lean theorems, not samples. Every theorem is listed in
   `Axioms.lean`, and only `propext`, `Classical.choice` and `Quot.sound` are reported
   (`scripts/check-axioms.py`).
2. For each instance, a theorem states that the generic `apply` of the instance is the existing
   `apply` of its experiment, for every state and operation; so every existing theorem about the
   existing `apply` (and every test of the existing hosts) is about the instance.
3. `git diff --stat` against the base commit of `main` shows changes only under
   `experiments/lifecycle-compose/` and in `governance/units.json`.
4. Every negative control of section 6 is detected in the way stated there.
5. Each reference satisfies the condition of section 3.2 (stated in the README per instance), and
   the reuse facet of derived-reuse has its non-vacuity witness.
6. The line counts of section 4 are produced by the script of section 8, run by `check.sh`, which
   fails when they differ from the numbers recorded in the README. A prediction that is not met
   is reported as not met, with the measured number; it does not fail the experiment.
7. `bash experiments/lifecycle-compose/check.sh` and
   `python3 -I scripts/lint-experiments.py --strict .` pass; one unit is appended to
   `governance/units.json`.

A criterion that is not met is reported as unmet, not relaxed.

## 6. Negative controls

Each control is a mutant written in Lean in this experiment. It is detected in two ways where the
table says so:

- **refuted**: a theorem `<name>_refuted : ¬ <obligation of the mutant>`, proven by a concrete
  state and operation or a concrete history decided by the kernel (`decide` or `rfl`), as in
  `DerivedReuse.Mutants` and `FailureTransitions.Mutants`. This is the primary evidence: it shows
  that the obligation is false, not only that one proof attempt failed;
- **rejected**: a file under `negative/` that tries to build the instance with the proof of the
  unmutated component, and that `check.sh` requires to fail to elaborate, with an error at the
  named obligation (the field name in Lean's message). This shows that the instance cannot be
  built by reusing the existing proof; alone it would not show that no proof exists.

| Control | What it breaks | Expected detection |
|---|---|---|
| `inv-break` | a variant of the heat transition whose `commit` stores `next` of the result (two steps) | refuted: `step_inv` with `Inv := Comp.Inv P`; rejected: the instance with `step_inv := transition_inv` |
| `reset-keeps` | `reset` sets version 0 and keeps the committed cells | refuted: `R` of the heat reference after a history `init`, `submit`, `complete`, `commit`, `reset`, `query 0` |
| `wrong-route` | in the composite of H6, one composite operation for the heat side is forwarded to the pattern side | refuted: `results_refine` against the composite reference on a concrete history; the product itself cannot misroute (routing is by constructor), so this control targets the layer's `plan` |
| `serves-after-invalidate` | derived-reuse with an `invalidate` that draws no fresh stamp | refuted: `hits_permitted` on the history `init`, `query`, `invalidate`, `query` (a hit that `Permits` forbids). Predicted **not** refuted by `results_refine`: the served value is still right, as derived-reuse observed for its host variant of the same name |
| `ignores-dependency` | `DerivedReuse.Mutants`' variant that leaves the stamp of `mask` out of a lookup | refuted: `results_refine` (a value other than `ref`), reusing the sequence of `ignoresDependency_refuted` |
| `commit-on-failure` | in the composite of H6, a commit forwarded after the faulted completion of the same ticket, without a declared partial commit | refuted: the phase obligation (ii) on a concrete history; rejected: the layer instance with the proof of the unmutated layer |
| `submission-as-completion` | a heat variant whose `submit` already holds the result as `completed` | refuted: the three phases are distinct: a `commit` right after `submit` succeeds in the variant, which violates obligation (ii) |
| `failure-changes-state` | a step that returns a failure together with a changed state | not expressible: `step` returns either a failure or a next state, and the generic `apply` keeps the state on a failure (`apply_error`). Recorded as excluded by construction, not as a detected control |

If section 7 enables H7 and failure-transitions is merged with its `FailureTransitions.Mutants`,
its `commitOnFailure` variant is also expressed as a layer and refuted against the phase
obligation with its own `commitSeq`.

## 7. The dependency on failure-transitions (decided now)

failure-transitions is, at the time of writing, an open pull request (head
`df9ccf1eed049a67e5d93bfe13af2eb4b231fe75`), not on `main`. The rule:

- At the start of the implementation, read whether that pull request is merged
  (`gh api repos/kamiazya/takakazu/pulls/444 --jq .merged`) and record the answer, the date and
  the commit of `main` in the README.
- **Merged:** H7 is in scope. failure-transitions is a Lake path dependency of this experiment
  (and in `lake-dependencies` of `ci.json`); H7 is proven against the merged files; the baseline
  of section 8 is counted on the merged `FailureTransitions/Compose.lean`.
- **Not merged:** H7 is not attempted in this slice. No file of the branch is copied, vendored or
  imported, and nothing in this experiment names its directory. H7, its prediction and the
  `commitOnFailure` control are recorded in the README with the status `unknown`, deferred to a
  follow-up that applies this section unchanged once the pull request is merged. (b) is then
  shown only by H5 and H6, and the README says so. A merge during the implementation does not
  change the decision for this slice.

## 8. Measurement rule and stopping rule

**Code lines.** A line of a `.lean` file is a code line when it has a character other than
whitespace after removing block comments (`/- … -/`, including documentation comments `/-- … -/`
and `/-! … -/`, nested) and line comments (`-- …`). A script in the experiment counts them per
file; `check.sh` runs it. The baseline of H7 is the count of `FailureTransitions/Compose.lean` at
the commit used under section 7. At the head named in section 7 a first count by this rule, made
for this document, gives 353 code lines for `Compose.lean` (and 173 for `Parts.lean`, which is not
part of the baseline: its lemmas read stateful-lifecycle's own table and are predicted to be
imported unchanged, not shortened). The prediction of H7 is therefore about 212 lines at most if
the merged file is unchanged.

**Stopping rule.**

- The whole package is expected to need about 1300 code lines (without H7). If it passes 2000
  code lines, or any Lean process needs more than 4 GiB, the work stops: what is proven is
  reported, and the rest is reported as not proven, not weakened.
- Each of H2 to H7 is abandoned past 400 code lines of its own modules; the hypothesis is then
  reported as not shown, with the obligation that consumed the lines, and that obligation is
  reported as evidence against (a) or (b).
- An obligation that needs a change to an existing experiment stops that obligation at once
  (section 2).
- If `hits_permitted` (H3) cannot be derived within its share, the reuse facet is reported as not
  discharged for derived-reuse, the `serves-after-invalidate` control is then reported as
  undetected by the generic contract, and the other facets proceed.

## 9. What would refute the hypotheses

- (a) is refuted for an instance if some obligation of section 3 is false for it (a
  counterexample is reported), or can only be discharged by changing its experiment.
- (b) is refuted if a generic theorem of H4 or H5 needs an assumption on the components beyond
  their obligations (the assumption is reported, and the theorem stated with it), or if H7 shows
  no saving (the measured count is reported against the baseline).
- A control that is not detected in the stated way is reported as undetected, with the reason;
  it is not removed.
- The prediction that `serves-after-invalidate` escapes `results_refine` is refuted if
  `results_refine` detects it; that is recorded as a wrong prediction, not as a failure.

## 10. Out of scope

Recorded as not covered, each with the hypothesis that excludes it (H8):

- **Shared mutable state between components**: a cache of values derived from another
  component's committed state, or a commit of one part that must invalidate another part's
  entries. The product requires independent state, and the layer may only forward operations; a
  composition whose parts read each other's state is not an instance.
- **Resource contention**: a budget, allocator or queue shared by the parts. `step` of each part
  depends only on its own state; a refused allocation is a declared failure of one operation, not
  a shared resource.
- **Asynchronous completion and concurrency**: completion is an operation of the history, reported
  in order; there is no model of overlapping submissions across parts, of host threads, or of a
  completion signal separate from the operation.
- **No universal state IR, no runtime, no GPU, no executable host.** The contract is a Lean
  structure over existing models; buffer residency, synchronization, device loss and allocation
  on a device stay with the experiments that measure them.
- Numerical error across calls (both instances are exact over integers), persistence across a
  process restart or a device loss, and incremental update laws.

import LifecycleCompose.Composite
import LifecycleCompose.PatternReuse
import LifecycleCompose.FTLayer

/-!
# Negative controls (section 6 of PREREGISTRATION.md)

Each control is a mutant, refuted by a theorem `<name>_refuted` whose proof evaluates a concrete
history in the kernel (`rfl`, `decide`):

- `invBreak`: the heat `commit` stores `next` of the completed result; `step_inv` is false.
- `resetKeeps`: the heat `reset` sets version 0 and keeps the committed cells; no refinement of the
  heat reference with equal observations exists.
- `wrongRoute`: the composite forwards a heat `reset` to the pattern side; no refinement of the
  composite reference exists.
- `servesAfterInvalidate`: the pattern `invalidate` draws no fresh stamp; `hits_permitted` is false.
  On the same history the results of the mutant are still related to those of the reference
  (`servesAfterInvalidate_results`).
- `ignoresDependency`: the variant of `DerivedReuse.Mutants`; no refinement of the pattern
  reference with the erased observations exists.
- `commitOnFailure`: the composite answers a failed heat commit as committed; obligation (ii) is
  false.
- `submissionAsCompletion`: the heat `submit` already holds the result as completed; obligation
  (ii) is false.
- `ftCommitOnFailure`: the `commitOnFailure` variant of `FailureTransitions.Mutants` as a layer;
  obligation (ii) is false on its `commitSeq`. `ftPfx_not_ordered`: the unmutated layer of
  failure-transitions also violates obligation (ii) with `declaredPartial` false, at a commit in
  mode `pfx`: the phase of a step is read from the operation and its observation, which do not
  show the mode, so the declared partial commit cannot be declared.

`failure-changes-state` is not expressible: `step` returns a failure or a next state, and
`Lifecycle.apply_error` keeps the state on a failure.
-/

namespace LifecycleCompose.Controls

open HeatGrid

/-- One hot cell. -/
def cells : StatefulLifecycle.Cells := [0, 0, 0, 4096, 0, 0, 0, 0]

section Heat

open StatefulLifecycle

/-- A heat lifecycle with the table `step` and no invariant. -/
def heatLc (step : Comp → Op → Except Failure (Comp × Obs)) : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step := step
  cls _ := .unsupported
  Inv _ := True
  empty_inv := trivial
  step_inv _ _ := trivial

/-- `inv-break`: `commit` stores `next` of the completed result (two steps). -/
def invBreak (P : Params) (c : Comp) : Op → Except Failure (Comp × Obs)
  | .commit id t => c.withLive id fun i => withTicket i.pending t <|
    match i.pending with
    | .completed _ r => .ok (c.set id (.live ⟨i.init, next P r, i.version + 1, .none⟩), .committed (i.version + 1))
    | .faulted _ => .error .stepFailed
    | _ => .error .notCompleted
  | op => transition P c op

/-- `step_inv` with `Inv := Comp.Inv P` is false for `inv-break`, at the commit after `init`,
`submit`, `complete`. -/
theorem invBreak_refuted :
    ¬ ∀ {c c' : Comp} {op : Op} {o : Obs}, c.Inv defaultParams →
      invBreak defaultParams c op = .ok (c', o) → c'.Inv defaultParams := by
  intro h
  have hs := final_inv (empty_inv defaultParams) [.init cells, .submit 0, .complete 0 0 true]
  exact absurd ((h hs (op := .commit 0 0) rfl).live 0 _ rfl).2.1 (by decide)

/-- `reset-keeps`: `reset` sets version 0 and keeps the committed cells. -/
def resetKeeps (P : Params) (c : Comp) : Op → Except Failure (Comp × Obs)
  | .reset id => c.withLive id fun i =>
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id (.live ⟨i.init, i.committed, 0, .none⟩), .reset)
  | op => transition P c op

def resetSeq : List Op := [.init cells, .submit 0, .complete 0 0 true, .commit 0 0, .reset 0, .query 0 0]

/-- The query after the reset observes the committed cells in the mutant and the initial cells in
the reference. -/
theorem resetKeeps_refuted :
    ¬ ∃ ρ : Refinement (heatLc (resetKeeps defaultParams)) (heatRef defaultParams), ρ.RObs = Eq :=
  no_refinement ⟨resetSeq, 5, by
    show ¬ RelOpt Eq (some (.ok (Obs.state 0 (next defaultParams cells))) : Option (Except Failure Obs))
      (some (.ok (Obs.state 0 cells)))
    simp only [RelOpt, RelRes, Obs.state.injEq, true_and]
    decide⟩

/-- `submission-as-completion`: `submit` already holds the result as completed. -/
def submitCompletes (P : Params) (c : Comp) : Op → Except Failure (Comp × Obs)
  | .submit id => c.withLive id fun i =>
    match i.pending with
    | .none => .ok ({ c.set id (.live { i with pending := .completed c.nextTicket (next P i.committed) }) with
        nextTicket := c.nextTicket + 1 }, .submitted c.nextTicket)
    | _ => .error .busy
  | op => transition P c op

/-- A commit right after the submission succeeds, with no completion before it. -/
theorem submissionAsCompletion_refuted :
    ¬ CommitOrder (heatLc (submitCompletes defaultParams)) heatPhase fun _ => false := by
  intro h
  exact absurd (h [.init cells, .submit 0] (.commit 0 0) _ _ (0, 0) rfl rfl rfl).1 (by decide)

end Heat

/-! ## The composite -/

/-- `wrong-route`: a heat `reset` is forwarded to the pattern side. -/
def wrongRoute : PairOp → List (StatefulLifecycle.Op ⊕ DerivedReuse.Op)
  | .heat (.reset a) => [.inr (.reset a)]
  | cop => route cop

/-- On `init` then `reset 0` of the heat side, the mutant fails (the pattern side has no
instance 0) where the reference succeeds: no refinement exists, whatever the relations. -/
theorem wrongRoute_refuted :
    ¬ Nonempty (Refinement (forward (prod (heat defaultParams) pattern) wrongRoute).toLifecycle
      (compositeRef defaultParams)) := by
  rintro ⟨ρ⟩
  have h := ρ.results_refine [.heat (.init cells), .heat (.reset 0)] 1
  revert h
  show ¬ RelOpt ρ.RObs (some (Except.error (Sum.inr DerivedReuse.Failure.uninitialized)))
    (some (Except.ok [Sum.inl StatefulLifecycle.Obs.reset]))
  simp [RelOpt, RelRes]

/-- `commit-on-failure`: the composite answers a heat commit that fails as committed, without a
declared partial commit. -/
def commitOnFailure (P : HeatGrid.Params) : Layer (prod (heat P) pattern) PairOp
    (StatefulLifecycle.Failure ⊕ DerivedReuse.Failure) :=
  { forward (prod (heat P) pattern) route with
    plan := fun xs cop =>
      match cop, (forward (prod (heat P) pattern) route).plan xs cop with
      | .heat (.commit _ _), .error _ => .ok ((), [], [.inl (.committed 0)])
      | _, r => r
    plan_inv := fun _ _ _ => trivial }

/-- The commit after the faulted completion of the same ticket has the phase `committed`, and a
`faulted` phase of the ticket precedes it. -/
theorem commitOnFailure_refuted :
    ¬ CommitOrder (commitOnFailure defaultParams).toLifecycle
      (fwdPhase ((heatPoints defaultParams).prod patPoints).toSteps route) fun _ => false := by
  intro h
  exact absurd (h [.heat (.init cells), .heat (.submit 0), .heat (.complete 0 0 false)]
    (.heat (.commit 0 0)) _ _ (.inl (0, 0)) rfl rfl rfl).2 (not_not_intro (List.mem_iff_getElem?.mpr ⟨2, rfl⟩))

/-! ## The pattern side -/

section Pattern

open DerivedReuse

/-- A pattern lifecycle with the table `step` and no invariant. -/
def patLc (step : Comp → Op → Except Failure (Comp × Obs)) : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step := step
  cls _ := .unsupported
  Inv _ := True
  empty_inv := trivial
  step_inv _ _ := trivial

/-- `serves-after-invalidate`: `invalidate` draws no fresh stamp. -/
def noStamp (c : Comp) : Op → Except Failure (Comp × Obs)
  | .invalidate id x y => c.withLive id fun i =>
    if i.inRange x y then .ok (c, .invalidated) else .error .outOfRange
  | op => transition c op

def invalidateSeq : List Op := [.init 1 1 variantValues, .query 0 0 0 .exact, .invalidate 0 0 0]

/-- The query after the invalidation is a hit, which `Permits` forbids. -/
theorem servesAfterInvalidate_refuted :
    ¬ ∀ {ops : List Op} {op : Op} {s' : Comp} {o : Obs} {κ : Key},
      (patLc noStamp).step ((patLc noStamp).final (patLc noStamp).empty ops) op = .ok (s', o) →
      patHit op o = some κ → Permits ops κ := by
  intro h
  have := h (ops := invalidateSeq) (op := .query 0 0 0 .exact) rfl rfl
  revert this
  unfold Permits
  decide

/-- On the same history the results of the mutant are related to those of the reference: the
served value is still right. -/
theorem servesAfterInvalidate_results (k : Nat) :
    RelOpt (fun o o' => o.erase = o')
      ((patLc noStamp).results (patLc noStamp).empty (invalidateSeq ++ [.query 0 0 0 .exact]))[k]?
      (patRef.results patRef.empty (invalidateSeq ++ [.query 0 0 0 .exact]))[k]? := by
  rw [show (patLc noStamp).results (patLc noStamp).empty (invalidateSeq ++ [.query 0 0 0 .exact]) =
      [.ok (.created 0), .ok (.value 0x24242424 false), .ok .invalidated, .ok (.value 0x24242424 true)] from rfl,
    show patRef.results patRef.empty (invalidateSeq ++ [.query 0 0 0 .exact]) =
      [.ok (.created 0), .ok (.value 0x24242424 false), .ok .invalidated, .ok (.value 0x24242424 false)] from rfl]
  rcases k with _ | _ | _ | _ | k <;> first | exact rfl | exact trivial

/-- `ignores-dependency`: the variant of `DerivedReuse.Mutants`. On `dependencySeq` it serves the
value computed under the old `mask`, which the reference recomputes. -/
theorem ignoresDependency_refuted :
    ¬ ∃ ρ : Refinement (patLc (transitionV .ignoresDependency)) patRef,
      ρ.RObs = fun o o' => o.erase = o' :=
  no_refinement ⟨dependencySeq, 3, by
    show ¬ RelOpt _ (some (Except.ok (Obs.value 0x24242424 true)))
      (some (Except.ok (Obs.value 0x10101010 false)))
    simp only [RelOpt, RelRes, Obs.erase]; exact fun h => absurd (Obs.value.inj h).1 (by decide)⟩

end Pattern

/-! ## failure-transitions -/

section FT

open FailureTransitions

/-- The phases of the heat jobs of failure-transitions: a ticket is the pair (instance, ticket). -/
def ftPhase : Op → Obs → Option (LifecycleCompose.Phase (Nat × Nat) Nat)
  | .completeStep id t _, .completed _ => some (.completed (id, t))
  | .completeStep id t _, .failed .. => some (.faulted (id, t))
  | .commit id t, .committed _ => some (.committed (id, t))
  | _, _ => none

/-- The layer with the table `transitionV cfg .commitOnFailure`. -/
def ftCommitOnFailure (cfg : Cfg) : Layer (prod (heat cfg.P) pattern) Op Failure :=
  { FT.layer cfg with
    plan := fun xs op => match transitionV cfg .commitOnFailure (FT.join xs) op with
      | .ok (e, o) => .ok (⟨e.jobs, e.lostH, e.lostP, e.nextTicket⟩, FT.fwdOps e, o)
      | .error f => .error f
    plan_inv := fun _ _ _ => trivial }

/-- On `commitSeq` of `FailureTransitions.Mutants`, the commit follows the fault of its job. -/
theorem ftCommitOnFailure_refuted :
    ¬ CommitOrder (ftCommitOnFailure cfgM).toLifecycle ftPhase fun _ => false := by
  intro h
  exact absurd (h (commitSeq.take 3) (.commit 0 0) _ _ (0, 0) rfl rfl rfl).2 (by decide)

/-- The same history in mode `pfx`: the unmutated layer commits the step before the fault. -/
theorem ftPfx_not_ordered : ¬ CommitOrder (FT.layer cfgM).toLifecycle ftPhase fun _ => false := by
  intro h
  exact absurd (h [.initHeat cellsM .ok, .submitStep 0 2 .pfx .ok, .completeStep 0 0 (.fault 1)]
    (.commit 0 0) _ _ (0, 0) rfl rfl rfl).2 (by decide)

end FT

end LifecycleCompose.Controls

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
  obligation (ii) is false on its `commitSeq`, a history without a submit in mode `pfx`, on which
  the unmutated layer satisfies it for every history of that kind (`ftOrder_noPfx`).
  `ftPfx_not_ordered`: on a history with a submit in mode `pfx`, the unmutated layer also fails
  obligation (ii) with `declaredPartial` false, for this `ftPhase`. That commit is the declared
  partial commit of failure-transitions (mode chosen at `submitStep`); `ftPhase` reads the
  operation and its observation, which do not carry the mode, so `declaredPartial` cannot mark
  it. This is a limit of the generic contract (README, Limits), not a defect of failure-transitions.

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

/-! ### Obligation (ii) of the unmutated layer on histories without a `pfx` submit

`ftOrder_noPfx`: for every `cfg`, the unmutated layer satisfies obligation (ii) with
`declaredPartial` false on every history from `empty` in which no operation is
`submitStep _ _ .pfx _` (`NoPfx`; the commit itself is any operation). The proof carries `FtInv`
over the history: every job has a ticket below `nextTicket`, mode `all`, and, if completed, a
`completed` phase of its ticket before; every `faulted` phase so far has a ticket below
`nextTicket`, and a job with that ticket is neither submitted nor completed. With mode `all` a
commit succeeds only on a completed job (`Job.commitSteps`). So `ftCommitOnFailure_refuted`, on
`commitSeq` (mode `all`), separates the mutant from the original. -/

/-- No operation of the history submits a heat job in mode `pfx`. -/
def NoPfx (ops : List Op) : Prop := ∀ id k a, Op.submitStep id k .pfx a ∉ ops

/-- The invariant of `ftOrder_noPfx`, over the jobs, the next ticket and the phases so far. -/
def FtInv (jobs : Nat → Option Job) (nT : Nat) (ps : List (Option (LifecycleCompose.Phase (Nat × Nat) Nat))) :
    Prop :=
  (∀ id j, jobs id = some j → j.ticket < nT ∧ j.mode = .all ∧
    (j.phase = .completed → some (.completed (id, j.ticket)) ∈ ps)) ∧
  ∀ id t, some (.faulted (id, t)) ∈ ps → t < nT ∧
    ∀ j, jobs id = some j → j.ticket = t → j.phase ≠ .submitted ∧ j.phase ≠ .completed

/-- What a successful step does to the jobs: a submit, a completion, or neither (jobs only
removed, the ticket counter kept, no `completed` or `faulted` phase). -/
theorem ft_shape {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs}
    (h : transition cfg c op = .ok (e, o)) :
    (∃ id k m a, op = .submitStep id k m a ∧ c.jobs id = none ∧ e.nextTicket = c.nextTicket + 1 ∧
      e.jobs = upd c.jobs id (some ⟨c.nextTicket, k, m, .submitted⟩) ∧ o = .submitted c.nextTicket) ∨
    (∃ id t inj j ph, op = .completeStep id t inj ∧ c.jobs id = some j ∧ j.ticket = t ∧
      j.phase = .submitted ∧ e.nextTicket = c.nextTicket ∧ e.jobs = upd c.jobs id (some { j with phase := ph }) ∧
      o = phaseObs t ph) ∨
    (e.nextTicket = c.nextTicket ∧ (∀ id j, e.jobs id = some j → c.jobs id = some j) ∧
      ∀ x, ftPhase op o ≠ some (.completed x) ∧ ftPhase op o ≠ some (.faulted x)) := by
  cases op <;> simp only [transition, Comp.heatLive, Comp.heatAny, Comp.patLive, Comp.patAny, fwdHeat,
    fwdPat, endLost] at h <;> (repeat' split at h) <;>
    simp only [reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    first
    | exact Or.inl ⟨_, _, _, _, rfl, ‹_›, rfl, rfl, rfl⟩
    | (refine Or.inr (Or.inl ⟨_, _, _, _, _, rfl, ?_, ?_, ?_, rfl, rfl, rfl⟩) <;>
        first | assumption | simp_all; done)
    | skip
  all_goals simp_all [Comp.eff, ftPhase] <;> intro id j <;> simp only [upd] <;> split <;> simp_all

theorem ftInv_step {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {ps}
    (hI : FtInv c.jobs c.nextTicket ps) (hop : ∀ id k a, op ≠ .submitStep id k .pfx a)
    (h : transition cfg c op = .ok (e, o)) : FtInv e.jobs e.nextTicket (ps ++ [ftPhase op o]) := by
  obtain ⟨hC, hE⟩ := hI
  rcases ft_shape h with ⟨id, k, m, a, rfl, -, hn, he, rfl⟩ | ⟨id, t, inj, j, ph, rfl, hj, ht, hs, hn, he, rfl⟩ |
    ⟨hn, hsub, hph⟩
  · obtain rfl : m = .all := by cases m; rfl; exact absurd rfl (hop id k a)
    rw [hn, he]
    refine ⟨fun id' j' h' => ?_, fun id' t' h' => ?_⟩
    · simp only [upd] at h'; split at h'
      · cases h'; simp
      · obtain ⟨a1, a2, a3⟩ := hC id' j' h'
        exact ⟨by omega, a2, fun hp => List.mem_append_left _ (a3 hp)⟩
    · simp [ftPhase] at h'
      obtain ⟨a1, a2⟩ := hE id' t' h'
      refine ⟨by omega, fun j' hj' htk => ?_⟩
      simp only [upd] at hj'; split at hj'
      · cases hj'; simp at htk; omega
      · exact a2 j' hj' htk
  · rw [hn, he]
    refine ⟨fun id' j' h' => ?_, fun id' t' h' => ?_⟩
    · simp only [upd] at h'; split at h'
      · subst id'; cases h'
        exact ⟨(hC id j hj).1, (hC id j hj).2.1, fun hp => by simp only at hp; simp [hp, ht, phaseObs, ftPhase]⟩
      · obtain ⟨a1, a2, a3⟩ := hC id' j' h'
        exact ⟨a1, a2, fun hp => List.mem_append_left _ (a3 hp)⟩
    · rcases List.mem_append.1 h' with h' | h'
      · obtain ⟨a1, a2⟩ := hE id' t' h'
        refine ⟨a1, fun j' hj' htk => ?_⟩
        simp only [upd] at hj'; split at hj'
        · subst id'; cases hj'; exact absurd hs (a2 j hj htk).1
        · exact a2 j' hj' htk
      · cases ph <;> simp [phaseObs, ftPhase] at h'
        obtain ⟨rfl, rfl⟩ := h'
        refine ⟨ht ▸ (hC _ j hj).1, fun j' hj' _ => ?_⟩
        simp [upd] at hj'; subst hj'; simp
  · rw [hn]
    refine ⟨fun id' j' h' => ?_, fun id' t' h' => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hC id' j' (hsub id' j' h')
      exact ⟨a1, a2, fun hp => List.mem_append_left _ (a3 hp)⟩
    · rcases List.mem_append.1 h' with h' | h'
      · obtain ⟨a1, a2⟩ := hE id' t' h'
        exact ⟨a1, fun j' hj' htk => a2 j' (hsub id' j' hj') htk⟩
      · simp at h'; exact absurd h'.symm (hph (id', t')).2

theorem ftInv_final (cfg : Cfg) : ∀ (ops : List Op) (xs : (FT.layer cfg).toLifecycle.State) ps, NoPfx ops →
    FtInv xs.1.jobs xs.1.nextTicket ps →
    FtInv ((FT.layer cfg).toLifecycle.final xs ops).1.jobs ((FT.layer cfg).toLifecycle.final xs ops).1.nextTicket
      (ps ++ phasesWith (FT.layer cfg).toLifecycle ftPhase xs ops)
  | [], _, _, _, hI => by simpa [Lifecycle.final, phasesWith] using hI
  | op :: ops, xs, ps, hn, hI => by
    -- The cons equation with its arguments given: under Lean v4.36.0, `rw [phasesWith]` finds no
    -- equation that rewrites here (`ftPhase` is typed over `Obs`, not over the layer's `Obs`).
    rw [Lifecycle.final_cons, phasesWith.eq_2 (FT.layer cfg).toLifecycle ftPhase, show ∀ (p : Option (LifecycleCompose.Phase (Nat × Nat) Nat)) r,
      ps ++ p :: r = (ps ++ [p]) ++ r by simp]
    refine ftInv_final cfg ops _ _ (fun id k a h => hn id k a (List.mem_cons_of_mem _ h)) ?_
    have hop : ∀ id k a, op ≠ .submitStep id k .pfx a := fun id k a h => hn id k a (h ▸ List.mem_cons_self ..)
    simp only [Lifecycle.apply, Layer.toLifecycle, FT.layer]
    cases h : transition cfg (FT.join xs) op with
    | ok r => obtain ⟨e, o⟩ := r; simpa using ftInv_step hI hop h
    | error f => simpa [FtInv] using hI

/-- Obligation (ii) with `declaredPartial` false, on the histories without a `pfx` submit. -/
def OrderNoPfx (L : Lifecycle Op Failure) (phase : Op → L.Obs → Option (LifecycleCompose.Phase (Nat × Nat) Nat)) :
    Prop :=
  ∀ ops op s' o t, NoPfx ops → L.step (L.final L.empty ops) op = .ok (s', o) →
    phase op o = some (.committed t) →
    some (.completed t) ∈ phasesWith L phase L.empty ops ∧ some (.faulted t) ∉ phasesWith L phase L.empty ops

theorem ft_commit_ok {cfg : Cfg} {c : Comp} {id t : Nat} {r : Eff × Obs}
    (h : transition cfg c (.commit id t) = .ok r) : ∃ j n, c.jobs id = some j ∧ j.ticket = t ∧ j.commitSteps = some n := by
  simp only [transition, Comp.heatLive] at h
  repeat' split at h
  all_goals try simp only [reduceCtorEq] at h
  exact ⟨_, _, ‹_›, by simp_all, ‹_›⟩

/-- The unmutated layer satisfies obligation (ii) on every history without a `pfx` submit. -/
theorem ftOrder_noPfx (cfg : Cfg) : OrderNoPfx (FT.layer cfg).toLifecycle ftPhase := by
  intro ops op s' o t hn h hc
  obtain ⟨hC, hE⟩ := ftInv_final cfg ops (FT.layer cfg).toLifecycle.empty [] hn
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  simp only [List.nil_append] at hC hE
  generalize (FT.layer cfg).toLifecycle.final _ ops = xs at h hC hE
  rcases op with _ | _ | _ | ⟨id, t'⟩ <;> rcases o <;> (try simp [ftPhase] at hc)
  subst hc
  cases hT : transition cfg (FT.join xs) (.commit id t') with
  | error f => simp [Layer.toLifecycle, FT.layer, hT] at h
  | ok r =>
    obtain ⟨j, n, hj, htk, hn⟩ := ft_commit_ok hT
    obtain hp : j.phase = .completed := by
      have hm := (hC id j hj).2.1
      revert hn; unfold Job.commitSteps; split <;> simp_all
    exact ⟨htk ▸ (hC id j hj).2.2 hp, fun hf => ((hE id t' hf).2 j hj htk).2 hp⟩

/-- On `commitSeq` of `FailureTransitions.Mutants` (no `pfx` submit), the commit follows the fault
of its job: the mutant violates `OrderNoPfx`, which the original satisfies (`ftOrder_noPfx`). -/
theorem ftCommitOnFailure_refuted : ¬ OrderNoPfx (ftCommitOnFailure cfgM).toLifecycle ftPhase := by
  intro h
  exact absurd (h (commitSeq.take 3) (.commit 0 0) _ _ (0, 0)
    (fun _ _ _ hm => by simp [commitSeq] at hm) rfl rfl).2 (by decide)

/-- A history with a `pfx` submit: the unmutated layer commits the step before the fault, and
violates obligation (ii) with `declaredPartial` false. This is its declared partial commit, which
`ftPhase` cannot tell from a full one (README, Limits). -/
theorem ftPfx_not_ordered : ¬ CommitOrder (FT.layer cfgM).toLifecycle ftPhase fun _ => false := by
  intro h
  exact absurd (h [.initHeat cellsM .ok, .submitStep 0 2 .pfx .ok, .completeStep 0 0 (.fault 1)]
    (.commit 0 0) _ _ (0, 0) rfl rfl rfl).2 (by decide)

end FT

end LifecycleCompose.Controls

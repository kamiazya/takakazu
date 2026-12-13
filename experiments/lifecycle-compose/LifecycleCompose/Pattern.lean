import LifecycleCompose.Facets
import DerivedReuse

/-!
# derived-reuse as an instance (H3)

`pattern` is the lifecycle with `step := DerivedReuse.transition`, its invariant `Comp.Inv` and
the obligations discharged by `empty_inv` and `transition_inv`; its generic `apply` is
`DerivedReuse.apply` (`pattern_apply`).

The reference `patRef` is the same table on the component with the cache emptied, with every
query recomputing (`DerivedReuse.ref`, through `eval`) and the hit flag erased: its states always
have an empty cache. `patRefines` relates the two by `a = c.dropCache` and `Obs.erase`, from
`transition_dropCache`.

Facets: the identity (`patId`), the points (`patPoints`, with `set`, `write` and `invalidate` of
phase `updated` and `publish` of phase `committed`) and the reuse (`patReuse`, with `Permits` given
by a monitor over the operations and the reference's results, `PatternReuse.lean`).
-/

namespace LifecycleCompose

open DerivedReuse

/-- derived-reuse as a lifecycle. Its failures are all of class `unsupported` (a fault is an
observation of `complete`). -/
def pattern : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step := transition
  cls _ := .unsupported
  Inv := Comp.Inv
  empty_inv := empty_inv
  step_inv := transition_inv

/-- Criterion 2: the generic `apply` of the instance is `DerivedReuse.apply`. -/
theorem pattern_apply : pattern.apply = DerivedReuse.apply := by
  funext c op
  cases h : transition c op <;> simp [Lifecycle.apply, DerivedReuse.apply, pattern, h]

theorem pattern_final : pattern.final = DerivedReuse.final := by
  funext c ops; simp only [Lifecycle.final, DerivedReuse.final, pattern_apply]; rfl

theorem pattern_step_apply {c c' : Comp} {op : Op} {o : Obs} (h : transition c op = .ok (c', o)) :
    (DerivedReuse.apply c op).1 = c' := by
  simp [DerivedReuse.apply, h]

/-- `init` changes no slot but the one it creates (local lemma: derived-reuse has none). -/
theorem init_slots_ne (c : Comp) (w h : Nat) (vs : List Nat) {b : Nat} (hb : b ≠ c.count) :
    (DerivedReuse.apply c (.init w h vs)).1.slots b = c.slots b := by
  by_cases hv : 0 < w ∧ 0 < h ∧ vs.length = 5 + w * h <;>
    simp [DerivedReuse.apply, transition, hv, hb]

/-- The identity facet: instances by number. -/
def patId : Identity pattern where
  Id := Nat
  Slot := Slot
  target := Op.target
  inst c id := c.slots id
  frame ht hb := by rw [pattern_apply]; exact frame ht hb
  frame_none := by
    intro c op ht
    rw [pattern_apply]
    cases op <;> simp only [Op.target, reduceCtorEq] at ht
    · exact ⟨c.count, fun _ hb => init_slots_ne c _ _ _ hb⟩
    · exact ⟨0, fun _ _ => rfl⟩

/-- The reference: the same table on the component with the cache emptied, each query
recomputing, the hit flag erased. -/
def patRef : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step a op := projR (transition a.dropCache op)
  cls _ := .unsupported
  Inv _ := True
  empty_inv := trivial
  step_inv _ _ := trivial

/-- H3: the component refines the reference, up to the hit flag. -/
def patRefines : Refinement pattern patRef where
  RObs o o' := o.erase = o'
  R c a := a = c.dropCache
  init := rfl
  step := by
    intro c a op hc hr
    subst hr
    show RelRes _ (transition c op) (projR (transition c.dropCache op))
    rw [← transition_dropCache hc]
    rcases transition c op with e | ⟨c', o⟩ <;> simp [RelRes, projR] <;> rfl

/-! ## The points facet -/

/-- The phase of a step; a ticket is the pair (instance, ticket number). `publish` is the phase
`committed`; `set`, `write` and `invalidate` update the semantic state directly (`updated`). -/
def patPhase (op : Op) (o : Obs) : Option (Phase (Nat × Nat) Nat) :=
  match op with
  | .init .. => match o with | .created id => some (.created id) | _ => none
  | .set id .. | .write id .. | .invalidate id .. => some (.updated id)
  | .submit id .. => match o with | .submitted t => some (.submitted (id, t)) | _ => none
  | .complete id t ok => some (if ok then .completed (id, t) else .faulted (id, t))
  | .publish id t => some (.committed (id, t))
  | .discard id t => some (.discarded (id, t))
  | .reset id => some (.reset id)
  | .query .. | .evict .. | .dispose _ => none

/-- The job after `complete` of `j` with `ok`. -/
def doneJob (j : Job) (ok : Bool) : Job :=
  ⟨j.ticket, j.x, j.y, j.prof, j.stamps, j.vals,
    if ok then .completed (eval j.prof j.x j.y j.vals) else .faulted⟩

theorem mem_replaceJob' {jobs : List Job} {t : Nat} {j j' : Job} (h : j' ∈ replaceJob jobs t j) :
    j' = j ∨ (j' ∈ jobs ∧ j'.ticket ≠ t) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  by_cases hat : a.ticket = t <;> simp [hat, ha]

/-- What one successful step does to the pending computations of an instance `id` that is live
after it: a job is one it had, the job submitted by this step with the next ticket, or the
completion of one of its submitted jobs by `complete`. The ticket counter does not go down. -/
theorem job_step {c c' : Comp} {op : Op} {o : Obs} (h : transition c op = .ok (c', o)) :
    c.nextTicket ≤ c'.nextTicket ∧ ∀ id i', c'.slots id = .live i' → ∀ j' ∈ i'.jobs,
      (∃ i, c.slots id = .live i ∧ j' ∈ i.jobs) ∨
      (∃ x y p, op = .submit id x y p ∧ o = .submitted c.nextTicket ∧
        j' = ⟨c.nextTicket, x, y, p, j'.stamps, j'.vals, .submitted⟩) ∨
      (∃ i j ok, c.slots id = .live i ∧ j ∈ i.jobs ∧ j.phase = .submitted ∧
        op = .complete id j.ticket ok ∧ j' = doneJob j ok) := by
  have other : ∀ a id i', op.target = some a → id ≠ a → c'.slots id = .live i' →
      ∀ j' ∈ i'.jobs, ∃ i, c.slots id = .live i ∧ j' ∈ i.jobs :=
    fun a id i' ht hid hs' j' hj => ⟨i', by rw [← transition_slots_ne ht hid h]; exact hs', hj⟩
  cases op with
  | init w hh vs =>
    simp only [transition] at h; split at h <;> cases h
    refine ⟨Nat.le_refl _, fun id i' hs' j' hj => ?_⟩
    by_cases hid : id = c.count
    · subst hid; simp at hs'; subst hs'; cases hj
    · simp [hid] at hs'; exact .inl ⟨i', hs', hj⟩
  | evict =>
    simp only [transition, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ i' hs' _ hj => .inl ⟨i', hs', hj⟩⟩
  | query a x y p =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · split at h <;> cases h <;> exact ⟨Nat.le_refl _, fun _ i' hs' _ hj => .inl ⟨i', hs', hj⟩⟩
    · cases h
  | set a p v | write a x y v | invalidate a x y | reset a =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    repeat' split at h
    all_goals (try cases h)
    all_goals refine ⟨by simp [Comp.stamped], fun id i' hs' j' hj => .inl ?_⟩
    all_goals by_cases hid : id = a
    all_goals first
      | exact other a id i' rfl hid hs' j' hj
      | (subst hid; simp [Comp.stamped] at hs'; subst hs'
         first | exact ⟨i, hs, hj⟩ | cases hj)
  | submit a x y p =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
      refine ⟨Nat.le_succ _, fun id i' hs' j' hj => ?_⟩
      by_cases hid : id = a
      · subst hid; simp at hs'; subst hs'
        rcases List.mem_cons.mp hj with rfl | hj
        · exact .inr (.inl ⟨x, y, p, rfl, rfl, rfl⟩)
        · exact .inl ⟨i, hs, hj⟩
      · exact .inl (other a id i' rfl hid hs' j' hj)
    · cases h
  | complete a t ok =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, hjm, rfl, h⟩ := withJob_ok h
    cases hp : j.phase <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> refine ⟨Nat.le_refl _, fun id i' hs' j' hj => ?_⟩ <;>
      by_cases hid : id = a
    all_goals first
      | exact .inl (other a id i' rfl hid hs' j' hj)
      | (subst hid; simp at hs'; subst hs'
         rcases mem_replaceJob hj with rfl | hj
         · exact .inr (.inr ⟨i, j, _, hs, hjm, hp, rfl, rfl⟩)
         · exact .inl ⟨i, hs, hj⟩)
  | publish a t | discard a t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h <;> (try split at h) <;> (try cases h)
    all_goals refine ⟨Nat.le_refl _, fun id i' hs' j' hj => .inl ?_⟩
    all_goals by_cases hid : id = a
    all_goals first
      | exact other a id i' rfl hid hs' j' hj
      | (subst hid; simp at hs'; subst hs'; exact ⟨i, hs, mem_dropJob hj⟩)
  | dispose a =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h <;> cases h
    refine ⟨Nat.le_refl _, fun id i' hs' j' hj => .inl ?_⟩
    by_cases hid : id = a
    · subst hid; simp at hs'
    · exact other a id i' rfl hid hs' j' hj

/-- The semantic state of a live instance changes only by `set`, `write`, `invalidate` or `reset` of
it (`cache_ops_keep_semantic` for `query` and `publish`; local for the others). -/
theorem sem_step {c c' : Comp} {op : Op} {o : Obs} {id : Nat} {i i' : Inst} (hc : c.Inv)
    (h : transition c op = .ok (c', o)) (hs : c.slots id = .live i) (hs' : c'.slots id = .live i')
    (hne : ({ i' with jobs := [] } : Inst) ≠ { i with jobs := [] }) :
    patPhase op o = some (.updated id) ∨ patPhase op o = some (.reset id) := by
  have same : c'.slots id = c.slots id → False := fun e => hne (by rw [hs', hs] at e; cases e; rfl)
  have tgt : ∀ a, op.target = some a → id ≠ a → False := fun a ht hid =>
    same (transition_slots_ne ht hid h)
  have keep : ∀ (hop : (∃ id x y p, op = .query id x y p) ∨ (∃ id t, op = .publish id t) ∨
      ∃ id x y p, op = .evict id x y p), False := fun hop => hne (by
    have := cache_ops_keep_semantic (c := c) hop id
    rw [pattern_step_apply h, hs, hs'] at this
    simpa only [Slot.semantic, Slot.live.injEq] using this)
  cases op with
  | init w hh vs =>
    exact (same (by rw [← pattern_step_apply h, init_slots_ne c _ _ _ (Nat.ne_of_lt (hc.live_lt hs))])).elim
  | evict a x y p => exact (keep (.inr (.inr ⟨a, x, y, p, rfl⟩))).elim
  | query a x y p => exact (keep (.inl ⟨a, x, y, p, rfl⟩)).elim
  | publish a t => exact (keep (.inr (.inl ⟨a, t, rfl⟩))).elim
  | set a | write a | invalidate a | reset a =>
    by_cases hid : id = a
    · subst hid; first | exact .inl rfl | exact .inr rfl
    · exact (tgt a rfl hid).elim
  | submit a | complete a | discard a | dispose a =>
    by_cases hid : id = a
    · subst hid
      obtain ⟨i₀, hs₀, h⟩ := withLive_ok h
      rw [hs] at hs₀; cases hs₀
      exfalso
      first
        | (obtain ⟨j, _, _, h⟩ := withJob_ok h
           cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h <;> (try split at h) <;> (try cases h)
           all_goals (simp at hs'; subst hs'; exact hne rfl))
        | (split at h <;> cases h <;> simp at hs' <;> (subst hs'; exact hne rfl))
    · exact (tgt a rfl hid).elim

/-- The points facet of the component with the cache: the committed state of an instance is its
semantic state (the instance without its pending computations). -/
def patPoints : Points pattern Nat where
  Tk := Nat × Nat
  phase := patPhase
  declaredPartial _ := false
  Can k c := ∃ i j r, c.slots k.1 = .live i ∧ j ∈ i.jobs ∧ j.ticket = k.2 ∧ j.phase = .completed r
  Dead k c := k.2 < c.nextTicket ∧ ∀ i, c.slots k.1 = .live i → ∀ j ∈ i.jobs, j.ticket = k.2 →
    j.phase = .faulted
  can_empty _ := fun ⟨_, _, _, h, _⟩ => by cases h
  commit_can := by
    intro c c' op o k hc h hp _
    cases op <;> simp only [patPhase] at hp <;> (try split at hp) <;> (try split at hp) <;>
      first
        | (cases o <;> cases hp); done
        | simp only [Option.some.injEq, reduceCtorEq] at hp
    cases hp
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, hj, hjt, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
    exact ⟨i, j, _, hs, hj, hjt, hp⟩
  can_step := by
    intro c c' op o k hc h ⟨i', j', r, hs', hj', hjt, hjp⟩
    rcases (job_step h).2 _ _ hs' j' hj' with ⟨i, hs, hj⟩ | ⟨_, _, _, _, _, he⟩ | ⟨i, j, ok, hs, hj, _, rfl, rfl⟩
    · exact .inl ⟨i, j', r, hs, hj, hjt, hjp⟩
    · rw [he] at hjp; cases hjp
    · cases ok
      · cases hjp
      · exact .inr (by show some (Phase.completed (k.1, j.ticket)) = _; rw [show j.ticket = k.2 from hjt])
  fault_dead := by
    intro c c' op o k hc h hp
    cases op <;> simp only [patPhase] at hp <;> (try split at hp) <;> (try split at hp) <;>
      first
        | (cases o <;> cases hp); done
        | simp only [Option.some.injEq, reduceCtorEq, Phase.faulted.injEq] at hp
    rename_i id t ok hok
    simp only [Bool.not_eq_true] at hok; subst hok; subst hp
    obtain ⟨i, hs, h'⟩ := withLive_ok h
    obtain ⟨j, hj, rfl, h'⟩ := withJob_ok h'
    have hlt := ((hc.live id i hs).2 j hj).1
    cases hp : j.phase <;> rw [hp] at h' <;> try cases h'
    refine ⟨hlt, fun i' hs' j' hj' hjt => ?_⟩
    cases (DerivedReuse.Comp.set_slots_self c id _).symm.trans hs'
    rcases mem_replaceJob' hj' with rfl | ⟨-, hne⟩
    · rfl
    · exact absurd hjt hne
  dead_step := by
    intro c c' op o k hc h ⟨hlt, hd⟩
    obtain ⟨hmono, hst⟩ := job_step h
    refine ⟨Nat.lt_of_lt_of_le hlt hmono, fun i' hs' j' hj' hjt => ?_⟩
    rcases hst _ _ hs' j' hj' with ⟨i, hs, hj⟩ | ⟨_, _, _, _, _, he⟩ | ⟨i, j, ok, hs, hj, hjp, _, rfl⟩
    · exact hd i hs j' hj hjt
    · rw [he] at hjt; simp at hjt; omega
    · rw [hd i hs j hj hjt] at hjp; cases hjp
  dead_can := fun _ ⟨_, hd⟩ ⟨i, j, r, hs, hj, hjt, hjp⟩ => by rw [hd i hs j hj hjt] at hjp; cases hjp
  C := Inst
  owner := Prod.fst
  committed c id := match c.slots id with | .live i => some { i with jobs := [] } | _ => none
  advance := by
    intro c c' op o a x x' hc h hx hx' hne
    split at hx <;> cases hx; split at hx' <;> cases hx'
    rename_i i hs _ i' hs'
    exact (sem_step hc h hs hs' (Ne.symm hne)).elim (fun e => .inr (.inr (.inr e))) (fun e => .inr (.inl e))

end LifecycleCompose

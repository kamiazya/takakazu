import FailureTransitions.Compose

/-!
# What the forwarded operations do to each part

Facts about the operations of stateful-lifecycle and derived-reuse that this layer applies, read
off their `transition` (not restated): `init`, `reset`, `dispose` and the commit cycles of the heat
part (`final_cycles`: `n` cycles commit `HeatGrid.steps P n` of the committed cells), and the
`complete` and `evict` of the pattern part, which change no semantic state.
-/

namespace FailureTransitions

open HeatGrid

/-! ## The heat part -/

theorem sl_final_one (P : Params) (c : StatefulLifecycle.Comp) (op : StatefulLifecycle.Op) :
    StatefulLifecycle.final P c [op] = (StatefulLifecycle.apply P c op).1 := rfl

theorem sl_apply_ok {P : Params} {c c' : StatefulLifecycle.Comp} {op : StatefulLifecycle.Op}
    {o : StatefulLifecycle.Obs} (h : StatefulLifecycle.transition P c op = .ok (c', o)) :
    StatefulLifecycle.final P c [op] = c' := by
  simp [StatefulLifecycle.final, StatefulLifecycle.apply, h]

theorem sl_comp_eq {a b : StatefulLifecycle.Comp} (hs : ∀ j, a.slots j = b.slots j)
    (hc : a.count = b.count) (ht : a.nextTicket = b.nextTicket) : a = b := by
  cases a; cases b; simp only at hs hc ht; subst hc ht; congr; funext j; exact hs j

theorem sl_set_set (c : StatefulLifecycle.Comp) (id : Nat) (a b : StatefulLifecycle.Slot) :
    (c.set id a).set id b = c.set id b :=
  sl_comp_eq (fun j => by by_cases h : j = id <;> simp [StatefulLifecycle.Comp.set, h]) rfl rfl

/-- `init` of stateful-lifecycle, when it succeeds, creates the slot `count`. -/
theorem sl_init_ok {P : Params} {c c' : StatefulLifecycle.Comp} {u : Cells} {o : StatefulLifecycle.Obs}
    (h : StatefulLifecycle.transition P c (.init u) = .ok (c', o)) :
    u.length = P.n ∧ c' = { c.set c.count (.live ⟨u, u, 0, .none⟩) with count := c.count + 1 } ∧
      o = .created c.count := by
  simp only [StatefulLifecycle.transition] at h
  split at h
  · cases h; exact ⟨by assumption, rfl, rfl⟩
  · cases h

/-- `reset` of stateful-lifecycle of a live instance with no pending step. -/
theorem sl_reset_ok {P : Params} {c : StatefulLifecycle.Comp} {id : Nat} {i : StatefulLifecycle.Inst}
    (hs : c.slots id = .live i) (hp : i.pending = .none) :
    StatefulLifecycle.transition P c (.reset id) =
      .ok (c.set id (.live ⟨i.init, i.init, 0, .none⟩), .reset) := by
  simp [StatefulLifecycle.transition, StatefulLifecycle.Comp.withLive, hs, hp]

/-- `dispose` of stateful-lifecycle of a live instance with no pending step. -/
theorem sl_dispose_ok {P : Params} {c : StatefulLifecycle.Comp} {id : Nat} {i : StatefulLifecycle.Inst}
    (hs : c.slots id = .live i) (hp : i.pending = .none) :
    StatefulLifecycle.transition P c (.dispose id) = .ok (c.set id .disposed, .disposed) := by
  simp [StatefulLifecycle.transition, StatefulLifecycle.Comp.withLive, hs, hp]

/-- One cycle commits one step. -/
theorem final_cycle (P : Params) (c : StatefulLifecycle.Comp) (id : Nat) (i : StatefulLifecycle.Inst)
    (hs : c.slots id = .live i) (hp : i.pending = .none) :
    StatefulLifecycle.final P c (cycle id c.nextTicket) =
      { c.set id (.live ⟨i.init, next P i.committed, i.version + 1, .none⟩) with
        nextTicket := c.nextTicket + 1 } := by
  apply sl_comp_eq
  · intro j
    by_cases h : j = id
    · subst h
      simp [cycle, StatefulLifecycle.final, StatefulLifecycle.apply, StatefulLifecycle.transition,
        StatefulLifecycle.Comp.withLive, hs, hp, StatefulLifecycle.withTicket,
        StatefulLifecycle.ticketFailure, StatefulLifecycle.Comp.set]
    · simp [cycle, StatefulLifecycle.final, StatefulLifecycle.apply, StatefulLifecycle.transition,
        StatefulLifecycle.Comp.withLive, hs, hp, StatefulLifecycle.withTicket,
        StatefulLifecycle.ticketFailure, StatefulLifecycle.Comp.set, h]
  · simp [cycle, StatefulLifecycle.final, StatefulLifecycle.apply, StatefulLifecycle.transition,
      StatefulLifecycle.Comp.withLive, hs, hp, StatefulLifecycle.withTicket,
      StatefulLifecycle.ticketFailure, StatefulLifecycle.Comp.set]
  · simp [cycle, StatefulLifecycle.final, StatefulLifecycle.apply, StatefulLifecycle.transition,
      StatefulLifecycle.Comp.withLive, hs, hp, StatefulLifecycle.withTicket,
      StatefulLifecycle.ticketFailure, StatefulLifecycle.Comp.set]

theorem steps_next (P : Params) (n : Nat) (u : Cells) : steps P n (next P u) = steps P (n + 1) u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps] at ih ⊢; rw [ih]

/-- `n` cycles commit `n` steps: the committed cells become `steps P n` of them and the version
grows by `n`; nothing else changes but the next ticket. -/
theorem final_cycles (P : Params) (id n : Nat) :
    ∀ (c : StatefulLifecycle.Comp) (i : StatefulLifecycle.Inst), c.slots id = .live i →
      i.pending = .none →
      StatefulLifecycle.final P c (cycles id c.nextTicket n) =
        { c.set id (.live ⟨i.init, steps P n i.committed, i.version + n, .none⟩) with
          nextTicket := c.nextTicket + n } := by
  induction n with
  | zero =>
    intro c i hs hp
    apply sl_comp_eq
    · intro j; by_cases h : j = id
      · subst h; cases i; simp_all [StatefulLifecycle.Comp.set, steps, cycles, StatefulLifecycle.final]
      · simp [StatefulLifecycle.Comp.set, h, cycles, StatefulLifecycle.final]
    · rfl
    · rfl
  | succ n ih =>
    intro c i hs hp
    rw [cycles, sl_final_append, final_cycle P c id i hs hp]
    have h1 := ih { c.set id (.live ⟨i.init, next P i.committed, i.version + 1, .none⟩) with
      nextTicket := c.nextTicket + 1 } ⟨i.init, next P i.committed, i.version + 1, .none⟩
      (by simp) rfl
    simp only at h1
    rw [h1]
    apply sl_comp_eq
    · intro j; by_cases h : j = id
      · subst h; simp [StatefulLifecycle.Comp.set, steps_next]; omega
      · simp [StatefulLifecycle.Comp.set, h]
    · rfl
    · simp; omega

/-- Operations of stateful-lifecycle that all name `a` leave every other slot unchanged. -/
theorem sl_final_frame (P : Params) {a b : Nat} (hb : b ≠ a) :
    ∀ (ops : List StatefulLifecycle.Op) (c : StatefulLifecycle.Comp),
      (∀ op ∈ ops, op.target = some a) → (StatefulLifecycle.final P c ops).slots b = c.slots b
  | [], _, _ => rfl
  | op :: ops, c, h => by
    show (StatefulLifecycle.final P (StatefulLifecycle.apply P c op).1 ops).slots b = c.slots b
    rw [sl_final_frame P hb ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho))]
    exact StatefulLifecycle.frame (h op (by simp)) hb

theorem cycles_target (id t n : Nat) : ∀ op ∈ cycles id t n, op.target = some id := by
  induction n generalizing t with
  | zero => simp [cycles]
  | succ n ih =>
    intro op hop
    simp only [cycles, cycle, List.cons_append, List.nil_append, List.mem_cons] at hop
    rcases hop with rfl | rfl | rfl | hop
    · rfl
    · rfl
    · rfl
    · exact ih (t + 1) op hop

/-! ## The pattern part -/

theorem dr_apply_ok {c c' : DerivedReuse.Comp} {op : DerivedReuse.Op} {o : DerivedReuse.Obs}
    (h : DerivedReuse.transition c op = .ok (c', o)) : DerivedReuse.final c [op] = c' := by
  simp [DerivedReuse.final, DerivedReuse.apply, h]

/-- `c'` differs from `c` only in the pending computations of its instances. -/
def DrKeeps (c c' : DerivedReuse.Comp) : Prop :=
  c'.cache = c.cache ∧ c'.count = c.count ∧ c'.nextStamp = c.nextStamp ∧
    ∀ b, (c'.slots b = .fresh ↔ c.slots b = .fresh) ∧ (c'.slots b = .disposed ↔ c.slots b = .disposed) ∧
      ∀ i, c.slots b = .live i → ∃ i', c'.slots b = .live i' ∧ i' = { i with jobs := i'.jobs }

theorem DrKeeps.refl (c : DerivedReuse.Comp) : DrKeeps c c :=
  ⟨rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl, fun i hi => ⟨i, hi, rfl⟩⟩⟩

theorem DrKeeps.trans {a b c : DerivedReuse.Comp} (h1 : DrKeeps a b) (h2 : DrKeeps b c) : DrKeeps a c := by
  obtain ⟨h1, h2', h3, h4⟩ := h1
  obtain ⟨g1, g2, g3, g4⟩ := h2
  refine ⟨g1.trans h1, g2.trans h2', g3.trans h3, fun x => ⟨(g4 x).1.trans (h4 x).1,
    (g4 x).2.1.trans (h4 x).2.1, fun i hi => ?_⟩⟩
  obtain ⟨i', hi', he'⟩ := (h4 x).2.2 i hi
  obtain ⟨i'', hi'', he''⟩ := (g4 x).2.2 i' hi'
  refine ⟨i'', hi'', ?_⟩
  rw [he'', he']

/-- `complete` of derived-reuse changes only the computations of the instance it names: a live
instance stays live with its size, values and stamps, and the cache and the counters stay. -/
theorem dr_complete (c : DerivedReuse.Comp) (id t : Nat) (ok : Bool) :
    DrKeeps c (DerivedReuse.apply c (.complete id t ok)).1 := by
  have same : (DerivedReuse.apply c (.complete id t ok)).1 = c ∨ ∃ i jobs, c.slots id = .live i ∧
      (DerivedReuse.apply c (.complete id t ok)).1 = c.set id (.live { i with jobs := jobs }) := by
    unfold DerivedReuse.apply
    split
    · rename_i c₁ o h
      right
      obtain ⟨i, hs, h⟩ := DerivedReuse.withLive_ok h
      obtain ⟨j, _, _, h⟩ := DerivedReuse.withJob_ok h
      split at h
      · split at h
        · cases h; exact ⟨i, _, hs, rfl⟩
        · cases h; exact ⟨i, _, hs, rfl⟩
      · cases h
    · exact .inl rfl
  rcases same with h | ⟨i, jobs, hs, h⟩
  · rw [h]; exact DrKeeps.refl c
  · rw [h]
    refine ⟨rfl, rfl, rfl, fun b => ?_⟩
    by_cases hb : b = id
    · subst hb; simp [hs]
    · simp [hb]; intro i hi; exact ⟨i, hi, rfl⟩

/-- Ending computations with `complete` keeps the cache and the semantic state of every instance. -/
theorem dr_completes (ops : List DerivedReuse.Op) (hops : ∀ op ∈ ops, ∃ id t ok, op = .complete id t ok) :
    ∀ c : DerivedReuse.Comp, DrKeeps c (DerivedReuse.final c ops) := by
  induction ops with
  | nil => intro c; exact DrKeeps.refl c
  | cons op ops ih =>
    intro c
    obtain ⟨id, t, ok, rfl⟩ := hops op (by simp)
    exact (dr_complete c id t ok).trans (ih (fun o ho => hops o (List.mem_cons_of_mem _ ho)) _)

theorem drain_completes (id : Nat) (i : DerivedReuse.Inst) :
    ∀ op ∈ drain id i, ∃ id t ok, op = .complete id t ok := by
  intro op hop
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hop
  exact ⟨id, j.ticket, false, rfl⟩

theorem drain_target (id : Nat) (i : DerivedReuse.Inst) :
    ∀ op ∈ drain id i, op.target = some id := by
  intro op hop
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hop
  rfl

/-- Operations of derived-reuse that all name `a` leave every other slot unchanged. -/
theorem dr_final_frame {a b : Nat} (hb : b ≠ a) :
    ∀ (ops : List DerivedReuse.Op) (c : DerivedReuse.Comp),
      (∀ op ∈ ops, op.target = some a) → (DerivedReuse.final c ops).slots b = c.slots b
  | [], _, _ => rfl
  | op :: ops, c, h => by
    show (DerivedReuse.final (DerivedReuse.apply c op).1 ops).slots b = c.slots b
    rw [dr_final_frame hb ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho))]
    exact DerivedReuse.frame (h op (by simp)) hb

end FailureTransitions

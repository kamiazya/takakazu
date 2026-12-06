import StatefulLifecycle.Theorems

/-!
# The properties of the contract

The hypotheses H2 to H6 of PREREGISTRATION.md, from the invariant of `StatefulLifecycle.Theorems`:
failures are explicit and change nothing (H3), an operation on one instance changes no other
(H5), a query observes only the committed state, which is the reference applied to the initial
cells (H2), only a commit of a completed step or a reset changes the committed state (H4), and a
reset restores the initial cells (H6).
-/

namespace StatefulLifecycle

open HeatGrid

/-! ## H3: failures are explicit and change nothing -/

/-- A failure leaves the component as it was. -/
theorem apply_error {P : Params} {c c' : Comp} {op : Op} {e : Failure}
    (h : apply P c op = (c', .error e)) : c' = c := by
  unfold apply at h
  split at h <;> cases h
  rfl

theorem apply_of_error {P : Params} {c : Comp} {op : Op} {e : Failure}
    (h : transition P c op = .error e) : apply P c op = (c, .error e) := by
  simp [apply, h]

/-- An operation on an instance that was never created fails with `uninitialized`. -/
theorem fresh_fails {P : Params} {c : Comp} {op : Op} {id : Nat} (ht : op.target = some id)
    (hs : c.slots id = .fresh) : transition P c op = .error .uninitialized := by
  cases op <;> simp only [Op.target, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp [transition, Comp.withLive, hs]

/-- An operation on an instance that was disposed of fails with `disposed`. -/
theorem disposed_fails {P : Params} {c : Comp} {op : Op} {id : Nat} (ht : op.target = some id)
    (hs : c.slots id = .disposed) : transition P c op = .error .disposed := by
  cases op <;> simp only [Op.target, Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp [transition, Comp.withLive, hs]

/-- An initial state of another length than `P.n` fails with `badInit`. -/
theorem init_bad {P : Params} {c : Comp} {u : Cells} (hu : u.length ≠ P.n) :
    transition P c (.init u) = .error .badInit := by
  simp [transition, hu]

/-- A second `submit` while a step is pending fails with `busy`. -/
theorem submit_busy {P : Params} {c : Comp} {id : Nat} {i : Inst} (hs : c.slots id = .live i)
    (hp : i.pending ≠ .none) : transition P c (.submit id) = .error .busy := by
  cases hq : i.pending <;> simp_all [transition, Comp.withLive]

/-- `reset`, `dispose` and `discard` of a submitted step that has not completed fail with
`busy`. -/
theorem submitted_busy {P : Params} {c : Comp} {id t : Nat} {i : Inst} (hs : c.slots id = .live i)
    (hp : i.pending = .submitted t) :
    transition P c (.reset id) = .error .busy ∧ transition P c (.dispose id) = .error .busy ∧
      transition P c (.discard id t) = .error .busy := by
  simp [transition, Comp.withLive, hs, hp, withTicket, ticketFailure]

/-- `commit` of a step that has not completed fails with `notCompleted`. -/
theorem commit_submitted {P : Params} {c : Comp} {id t : Nat} {i : Inst} (hs : c.slots id = .live i)
    (hp : i.pending = .submitted t) : transition P c (.commit id t) = .error .notCompleted := by
  simp [transition, Comp.withLive, hs, hp, withTicket, ticketFailure]

/-- `commit` of a step that completed with a fault fails with `stepFailed`. -/
theorem commit_faulted {P : Params} {c : Comp} {id t : Nat} {i : Inst} (hs : c.slots id = .live i)
    (hp : i.pending = .faulted t) : transition P c (.commit id t) = .error .stepFailed := by
  simp [transition, Comp.withLive, hs, hp, withTicket, ticketFailure]

/-- A second `complete` of a step fails with `alreadyCompleted`. -/
theorem complete_twice {P : Params} {c : Comp} {id t : Nat} {i : Inst} (ok : Bool)
    (hs : c.slots id = .live i) (hp : (∃ r, i.pending = .completed t r) ∨ i.pending = .faulted t) :
    transition P c (.complete id t ok) = .error .alreadyCompleted := by
  rcases hp with ⟨r, hp⟩ | hp <;> simp [transition, Comp.withLive, hs, hp, withTicket, ticketFailure]

/-- A ticket that is not the pending step's fails `complete`, `commit` and `discard` with the
failure `ticketFailure` gives (`idle` when no step is pending, `staleTicket` otherwise). -/
theorem ticket_fails {P : Params} {c : Comp} {id t : Nat} {i : Inst} {e : Failure} (ok : Bool)
    (hs : c.slots id = .live i) (he : ticketFailure i.pending t = some e) :
    transition P c (.complete id t ok) = .error e ∧ transition P c (.commit id t) = .error e ∧
      transition P c (.discard id t) = .error e := by
  simp [transition, Comp.withLive, hs, withTicket, he]

/-- The ticket of a step pending at instance `a` fails `complete`, `commit` and `discard` at every
other live instance `b`, with `idle` or `staleTicket`. -/
theorem foreign_ticket_fails {P : Params} {c : Comp} {a b t : Nat} {ia ib : Inst} (ok : Bool)
    (hc : c.Inv P) (hab : a ≠ b) (ha : c.slots a = .live ia) (hb : c.slots b = .live ib)
    (ht : ia.pending.ticket = some t) :
    ∃ e, (e = .idle ∨ e = .staleTicket) ∧ transition P c (.complete b t ok) = .error e ∧
      transition P c (.commit b t) = .error e ∧ transition P c (.discard b t) = .error e := by
  have hne := hc.distinct a b ia ib hab ha hb t ht
  cases hp : ib.pending with
  | none => exact ⟨.idle, .inl rfl, ticket_fails ok hb (by simp [hp, ticketFailure])⟩
  | submitted t' | completed t' _ | faulted t' =>
    have : t ≠ t' := fun h => hne (by simp [hp, Pending.ticket, h])
    exact ⟨.staleTicket, .inr rfl, ticket_fails ok hb (by simp [hp, ticketFailure, this])⟩

/-- A `query` of a version above the committed one fails with `notCommitted`; one below it, with
`staleVersion`. -/
theorem query_uncommitted {P : Params} {c : Comp} {id v : Nat} {i : Inst} (hs : c.slots id = .live i) :
    (i.version < v → transition P c (.query id v) = .error .notCommitted) ∧
      (v < i.version → transition P c (.query id v) = .error .staleVersion) := by
  constructor <;> intro h <;> simp only [transition, Comp.withLive, hs]
  · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (by omega), if_pos h]

/-! ## H5: instance identity -/

/-- A successful operation that names instance `a` leaves every other slot unchanged. -/
theorem transition_slots_ne {P : Params} {c c' : Comp} {op : Op} {o : Obs} {a b : Nat}
    (ht : op.target = some a) (hb : b ≠ a) (h : transition P c op = .ok (c', o)) :
    c'.slots b = c.slots b := by
  cases op with
  | init u => simp [Op.target] at ht
  | submit id =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h; simp [hb]
  | complete id t ok =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [hb]
  | commit id t =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h; simp [hb]
  | discard id t =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp [hb]
  | query id v =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; rfl
    · split at h <;> cases h
  | reset id =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp [hb]
  | dispose id =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp [hb]

/-- An operation that names instance `a` leaves every other instance unchanged. -/
theorem frame {P : Params} {c : Comp} {op : Op} {a b : Nat} (ht : op.target = some a) (hb : b ≠ a) :
    (apply P c op).1.slots b = c.slots b := by
  unfold apply
  split
  · exact transition_slots_ne ht hb (by assumption)
  · rfl

/-- `init` changes no slot but the one of the instance it creates. -/
theorem init_frame {P : Params} {c : Comp} {u : Cells} {b : Nat} (hb : b ≠ c.count) :
    (apply P c (.init u)).1.slots b = c.slots b := by
  unfold apply
  by_cases hu : u.length = P.n
  · simp [transition, hu, hb]
  · simp [transition, hu]

/-- An instance once disposed of stays disposed of under every operation. -/
theorem disposed_stays {P : Params} {c : Comp} {id : Nat} (hc : c.Inv P) (hs : c.slots id = .disposed)
    (op : Op) : (apply P c op).1.slots id = .disposed := by
  cases ht : op.target with
  | none =>
    cases op <;> simp only [Op.target, reduceCtorEq] at ht
    rw [init_frame (Nat.ne_of_lt (hc.disposed_lt hs)), hs]
  | some a =>
    by_cases h : id = a
    · subst h; rw [apply_of_error (disposed_fails ht hs)]; exact hs
    · rw [frame ht h, hs]

/-! ## H2: observations -/

/-- A `query` changes nothing. -/
theorem query_unchanged (P : Params) (c : Comp) (id v : Nat) : (apply P c (.query id v)).1 = c := by
  unfold apply
  split
  · rename_i h
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; rfl
    · split at h <;> cases h
  · rfl

/-- Only a `query` observes a state. -/
theorem state_of_query {P : Params} {c c' : Comp} {op : Op} {v : Nat} {u : Cells}
    (h : transition P c op = .ok (c', .state v u)) : ∃ id, op = .query id v := by
  cases op with
  | init u => simp only [transition] at h; split at h <;> cases h
  | query id v' =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; exact ⟨id, rfl⟩
    · split at h <;> cases h
  | submit id =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
  | complete id t ok =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> try cases h
    cases ok <;> simp at h
  | commit id t =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
  | discard id t =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
  | reset id =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
  | dispose id =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h

/-- A state observed by a `query` is the reference applied `v` times to the instance's initial
cells: the committed state, never a submitted or completed one. -/
theorem query_sound {P : Params} {c c' : Comp} {id v v' : Nat} {u : Cells} (hc : c.Inv P)
    (h : transition P c (.query id v) = .ok (c', .state v' u)) :
    c' = c ∧ v' = v ∧ ∃ i, c.slots id = .live i ∧ i.version = v ∧ u = steps P v i.init := by
  obtain ⟨i, hs, h⟩ := withLive_ok h
  split at h
  · rename_i hv
    cases h
    exact ⟨rfl, rfl, i, hs, hv.symm, by rw [(hc.live id i hs).2.1, hv]⟩
  · split at h <;> cases h

theorem final_cons (P : Params) (c : Comp) (op : Op) (ops : List Op) :
    final P c (op :: ops) = final P (apply P c op).1 ops := rfl

/-- Result `k` of a sequence is the result of operation `k` on the component after the first `k`
operations. -/
theorem results_getElem? (P : Params) (c : Comp) (ops : List Op) (k : Nat) :
    (results P c ops)[k]? = ops[k]?.map fun op => (apply P (final P c (ops.take k)) op).2 := by
  induction ops generalizing c k with
  | nil => simp [results]
  | cons op ops ih =>
    cases k with
    | zero => simp [results, final]
    | succ k => simp [results, ih, final_cons]

/-- Every state observed in any sequence of operations from the empty component is the reference
`HeatGrid.steps P v` applied to the initial cells of the queried instance. -/
theorem observed_state_sound (P : Params) (ops : List Op) (k v : Nat) (u : Cells)
    (h : (results P Comp.empty ops)[k]? = some (.ok (.state v u))) :
    ∃ id i, ops[k]? = some (.query id v) ∧ (final P Comp.empty (ops.take k)).slots id = .live i ∧
      u = steps P v i.init := by
  rw [results_getElem?] at h
  cases hk : ops[k]? with
  | none => simp [hk] at h
  | some op =>
    rw [hk] at h
    cases ht : transition P (final P Comp.empty (ops.take k)) op with
    | error e => simp [apply, ht] at h
    | ok r =>
      obtain ⟨c', o⟩ := r
      simp [apply, ht] at h
      subst h
      obtain ⟨id, rfl⟩ := state_of_query ht
      obtain ⟨_, _, i, hs, _, hu⟩ := query_sound (prefix_inv P ops k) ht
      exact ⟨id, i, rfl, hs, hu⟩

/-! ## H4: only a committed, completed step advances the state -/

/-- An operation changes the committed cells or the version of a live instance only if it commits
that instance's completed step (the cells become its result, the version grows by one), or
resets that instance (the initial cells, version 0). -/
theorem advance_only_by_commit_or_reset {P : Params} {c : Comp} {op : Op} {id : Nat} {i i' : Inst}
    (hc : c.Inv P) (hs : c.slots id = .live i) (hs' : (apply P c op).1.slots id = .live i')
    (hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version) :
    (∃ t r, op = .commit id t ∧ i.pending = .completed t r ∧ i'.committed = r ∧
        i'.version = i.version + 1) ∨
      (op = .reset id ∧ i'.committed = i.init ∧ i'.version = 0) := by
  have same : i' = i → False := fun h => by subst h; simp at hch
  cases ht : op.target with
  | none =>
    cases op <;> simp only [Op.target, reduceCtorEq] at ht
    rw [init_frame (Nat.ne_of_lt (hc.live_lt hs)), hs] at hs'
    exact (same (Slot.live.inj hs').symm).elim
  | some a =>
    by_cases hid : id = a
    · subst hid
      cases htr : transition P c op with
      | error e =>
        rw [apply_of_error htr, hs] at hs'
        exact (same (Slot.live.inj hs').symm).elim
      | ok r =>
        obtain ⟨c', o⟩ := r
        have h2 : c'.slots id = .live i' := by simpa [apply, htr] using hs'
        cases op with
        | init u => simp [Op.target] at ht
        | submit id' =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          cases hp : i.pending <;> rw [hp] at h <;> cases h
          simp at h2; subst h2; simp at hch
        | complete id' t ok =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          obtain ⟨_, h⟩ := withTicket_ok h
          cases hp : i.pending <;> rw [hp] at h <;> try cases h
          cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
            obtain ⟨rfl, rfl⟩ := h <;> simp at h2 <;> subst h2 <;> simp at hch
        | commit id' t =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          obtain ⟨htk, h⟩ := withTicket_ok h
          cases hp : i.pending <;> rw [hp] at h <;> cases h
          simp at h2; subst h2
          rename_i t' r
          rw [hp] at htk; simp only [Pending.ticket, Option.some.injEq] at htk; subst htk
          exact .inl ⟨_, _, rfl, rfl, rfl, rfl⟩
        | discard id' t =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          obtain ⟨_, h⟩ := withTicket_ok h
          cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp at h2 <;> subst h2 <;> simp at hch
        | query id' v =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr
          split at h
          · cases h; rw [hs] at h2; exact (same (Slot.live.inj h2).symm).elim
          · split at h <;> cases h
        | reset id' =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp at h2 <;> subst h2 <;>
            exact .inr ⟨rfl, rfl, rfl⟩
        | dispose id' =>
          simp only [Op.target, Option.some.injEq] at ht; subst ht
          obtain ⟨i0, hs0, h⟩ := withLive_ok htr; rw [hs] at hs0; cases hs0
          cases hp : i.pending <;> rw [hp] at h <;> cases h <;> simp at h2
    · rw [frame ht hid, hs] at hs'
      exact (same (Slot.live.inj hs').symm).elim

/-- While the pending step of an instance is submitted or faulted, no operation advances its
version; while it is submitted, no operation changes its committed cells or its version. -/
theorem incomplete_no_advance {P : Params} {c : Comp} {op : Op} {id t : Nat} {i i' : Inst}
    (hc : c.Inv P) (hs : c.slots id = .live i) (hs' : (apply P c op).1.slots id = .live i')
    (hp : i.pending = .submitted t ∨ i.pending = .faulted t) :
    i'.version ≤ i.version ∧
      (i.pending = .submitted t → i'.committed = i.committed ∧ i'.version = i.version) := by
  have key : i'.committed ≠ i.committed ∨ i'.version ≠ i.version →
      op = .reset id ∧ i'.committed = i.init ∧ i'.version = 0 := fun hch =>
    match advance_only_by_commit_or_reset hc hs hs' hch with
    | .inl ⟨_, _, _, hc', _⟩ => by rcases hp with hp | hp <;> rw [hp] at hc' <;> cases hc'
    | .inr h => h
  refine ⟨?_, fun hsub => ?_⟩
  · by_cases hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version
    · have := (key hch).2.2; omega
    · simp at hch; omega
  · by_cases hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version
    · obtain ⟨rfl, _⟩ := key hch
      rw [apply_of_error (submitted_busy hs hsub).1, hs] at hs'
      cases hs'
      simp at hch
    · simp at hch; exact hch

/-! ## H6: reset -/

/-- After a `reset`, the committed cells are the initial cells, at version 0 with no pending step,
and a `query` of version 0 returns them. -/
theorem reset_restores {P : Params} {c c' : Comp} {id : Nat} {i : Inst} {o : Obs}
    (hs : c.slots id = .live i) (h : transition P c (.reset id) = .ok (c', o)) :
    c'.slots id = .live ⟨i.init, i.init, 0, .none⟩ ∧
      transition P c' (.query id 0) = .ok (c', .state 0 i.init) := by
  obtain ⟨i0, hs0, h⟩ := withLive_ok h
  rw [hs] at hs0; cases hs0
  cases hp : i.pending <;> rw [hp] at h <;> cases h <;>
    exact ⟨by simp, by simp [transition, Comp.withLive]⟩

end StatefulLifecycle

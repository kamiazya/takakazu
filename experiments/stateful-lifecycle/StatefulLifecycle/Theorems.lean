import StatefulLifecycle.Model

/-!
# The invariant of the lifecycle and its preservation

`Comp.Inv P c` is the invariant of a component:

* the representation relation of every live instance (`Inst.Inv`): its initial cells have
  `P.n` cells, and its committed cells are `HeatGrid.steps P version init`, the reference step
  applied to the initial cells once per committed step since creation or the last reset;
* a completed step's result is `HeatGrid.next P` of the committed cells (`Pending.Inv`), and every
  pending ticket is below the next ticket;
* the slots that are `fresh` are exactly those numbered `count` or more;
* the pending tickets of two instances differ.

`apply_inv` proves that every operation, valid or not, preserves it, and `prefix_inv` that it
holds after every prefix of every sequence of operations from `Comp.empty` (the hypothesis H1 of
PREREGISTRATION.md). The properties of the contract that follow from it (H2 to H6) are in
`StatefulLifecycle.Contract`.
-/

namespace StatefulLifecycle

open HeatGrid

/-- The ticket of the pending step, if any. -/
def Pending.ticket : Pending → Option Nat
  | .none => Option.none
  | .submitted t | .completed t _ | .faulted t => some t

/-- A pending step of an instance with committed cells `u`, under the next ticket `nt`. -/
def Pending.Inv (P : Params) (u : Cells) (nt : Nat) : Pending → Prop
  | .none => True
  | .submitted t => t < nt
  | .completed t r => t < nt ∧ r = next P u
  | .faulted t => t < nt

/-- The representation relation of a live instance, and its pending step. -/
def Inst.Inv (P : Params) (nt : Nat) (i : Inst) : Prop :=
  i.init.length = P.n ∧ i.committed = steps P i.version i.init ∧ i.pending.Inv P i.committed nt

/-- The invariant of a component. -/
structure Comp.Inv (P : Params) (c : Comp) : Prop where
  fresh : ∀ id, c.slots id = .fresh ↔ c.count ≤ id
  live : ∀ id i, c.slots id = .live i → i.Inv P c.nextTicket
  distinct : ∀ a b ia ib, a ≠ b → c.slots a = .live ia → c.slots b = .live ib →
    ∀ t, ia.pending.ticket = some t → ib.pending.ticket ≠ some t

/-! ## Lemmas -/

theorem Pending.ticket_lt {P : Params} {u : Cells} {nt : Nat} {p : Pending} (h : p.Inv P u nt)
    {t : Nat} (ht : p.ticket = some t) : t < nt := by
  cases p <;> simp only [Pending.ticket, Pending.Inv, Option.some.injEq, reduceCtorEq] at h ht
  all_goals first | (subst ht; exact h) | (subst ht; exact h.1)

theorem Pending.Inv.mono {P : Params} {u : Cells} {nt nt' : Nat} {p : Pending} (h : p.Inv P u nt)
    (hle : nt ≤ nt') : p.Inv P u nt' := by
  cases p <;> simp only [Pending.Inv] at h ⊢
  all_goals first | trivial | omega | exact ⟨by omega, h.2⟩

theorem Inst.Inv.mono {P : Params} {nt nt' : Nat} {i : Inst} (h : i.Inv P nt) (hle : nt ≤ nt') :
    i.Inv P nt' :=
  ⟨h.1, h.2.1, h.2.2.mono hle⟩

@[simp] theorem Comp.set_slots_self (c : Comp) (id : Nat) (s : Slot) : (c.set id s).slots id = s := by
  simp [Comp.set]

@[simp] theorem Comp.set_slots_ne (c : Comp) {id j : Nat} (s : Slot) (h : j ≠ id) :
    (c.set id s).slots j = c.slots j := by
  simp [Comp.set, h]

@[simp] theorem Comp.set_count (c : Comp) (id : Nat) (s : Slot) : (c.set id s).count = c.count := rfl

@[simp] theorem Comp.set_nextTicket (c : Comp) (id : Nat) (s : Slot) :
    (c.set id s).nextTicket = c.nextTicket := rfl

theorem Comp.Inv.live_lt {P : Params} {c : Comp} (hc : c.Inv P) {id : Nat} {i : Inst}
    (hs : c.slots id = .live i) : id < c.count := by
  have := hc.fresh id
  rw [hs] at this
  simp at this
  omega

theorem Comp.Inv.disposed_lt {P : Params} {c : Comp} (hc : c.Inv P) {id : Nat}
    (hs : c.slots id = .disposed) : id < c.count := by
  have := hc.fresh id
  rw [hs] at this
  simp at this
  omega

/-- Replacing a live instance by one that satisfies the representation relation, with a ticket
that is the old one or new, keeps the invariant. -/
theorem inv_set_live {P : Params} {c : Comp} {id : Nat} {i i' : Inst} {nt' : Nat} (hc : c.Inv P)
    (hs : c.slots id = .live i) (hi : i'.Inv P nt') (hnt : c.nextTicket ≤ nt')
    (ht : ∀ t, i'.pending.ticket = some t → i.pending.ticket = some t ∨ c.nextTicket ≤ t) :
    ({ c.set id (.live i') with nextTicket := nt' } : Comp).Inv P := by
  have hlt := hc.live_lt hs
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun a b ia ib hab ha hb t hta htb => ?_⟩
  · by_cases h : j = id
    · subst h; simp; omega
    · simp [h, hc.fresh j]
  · by_cases h : j = id
    · subst h; simp at hj; subst hj; exact hi
    · simp [h] at hj; exact (hc.live j ij hj).mono hnt
  · by_cases ha' : a = id
    · subst ha'
      have hb' : b ≠ a := Ne.symm hab
      simp at ha; subst ha
      simp [hb'] at hb
      have hblt := Pending.ticket_lt (hc.live b ib hb).2.2 htb
      rcases ht t hta with h | h
      · exact hc.distinct a b i ib hab hs hb t h htb
      · omega
    · simp [ha'] at ha
      by_cases hb' : b = id
      · subst hb'
        simp at hb; subst hb
        have halt := Pending.ticket_lt (hc.live a ia ha).2.2 hta
        rcases ht t htb with h | h
        · exact hc.distinct a b ia i hab ha hs t hta h
        · omega
      · simp [hb'] at hb
        exact hc.distinct a b ia ib hab ha hb t hta htb

theorem inv_set_live' {P : Params} {c : Comp} {id : Nat} {i i' : Inst} (hc : c.Inv P)
    (hs : c.slots id = .live i) (hi : i'.Inv P c.nextTicket)
    (ht : ∀ t, i'.pending.ticket = some t → i.pending.ticket = some t) :
    (c.set id (.live i')).Inv P :=
  inv_set_live (nt' := c.nextTicket) hc hs hi (Nat.le_refl _) fun t h => .inl (ht t h)

theorem inv_set_disposed {P : Params} {c : Comp} {id : Nat} {i : Inst} (hc : c.Inv P)
    (hs : c.slots id = .live i) : (c.set id .disposed).Inv P := by
  have hlt := hc.live_lt hs
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun a b ia ib hab ha hb t hta htb => ?_⟩
  · by_cases h : j = id
    · subst h; simp; omega
    · simp [h, hc.fresh j]
  · by_cases h : j = id
    · subst h; simp at hj
    · simp [h] at hj; exact hc.live j ij hj
  · by_cases ha' : a = id
    · subst ha'; simp at ha
    · by_cases hb' : b = id
      · subst hb'; simp at hb
      · simp [ha'] at ha; simp [hb'] at hb
        exact hc.distinct a b ia ib hab ha hb t hta htb

theorem inv_init {P : Params} {c : Comp} {u : Cells} (hc : c.Inv P) (hu : u.length = P.n) :
    ({ c.set c.count (.live ⟨u, u, 0, .none⟩) with count := c.count + 1 } : Comp).Inv P := by
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun a b ia ib hab ha hb t hta htb => ?_⟩
  · by_cases h : j = c.count
    · subst h; simp
    · simp [h, hc.fresh j]; omega
  · by_cases h : j = c.count
    · subst h; simp at hj; subst hj; exact ⟨hu, rfl, trivial⟩
    · simp [h] at hj; exact hc.live j ij hj
  · by_cases ha' : a = c.count
    · subst ha'; simp at ha; subst ha; simp [Pending.ticket] at hta
    · by_cases hb' : b = c.count
      · subst hb'; simp at hb; subst hb; simp [Pending.ticket] at htb
      · simp [ha'] at ha; simp [hb'] at hb
        exact hc.distinct a b ia ib hab ha hb t hta htb

/-! ## H1: inductive preservation -/

theorem empty_inv (P : Params) : Comp.empty.Inv P :=
  ⟨fun _ => by simp [Comp.empty], fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem withLive_ok {c : Comp} {id : Nat} {f : Inst → Except Failure (Comp × Obs)} {r : Comp × Obs}
    (h : c.withLive id f = .ok r) : ∃ i, c.slots id = .live i ∧ f i = .ok r := by
  unfold Comp.withLive at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, by assumption, h⟩

theorem ticketFailure_none {p : Pending} {t : Nat} (h : ticketFailure p t = none) :
    p.ticket = some t := by
  cases p <;> simp only [ticketFailure, reduceCtorEq] at h <;>
    (split at h <;> simp_all [Pending.ticket])

theorem withTicket_ok {p : Pending} {t : Nat} {k : Except Failure (Comp × Obs)} {r : Comp × Obs}
    (h : withTicket p t k = .ok r) : p.ticket = some t ∧ k = .ok r := by
  unfold withTicket at h
  split at h
  · cases h
  · exact ⟨ticketFailure_none (by assumption), h⟩

/-- Every successful transition preserves the invariant. -/
theorem transition_inv {P : Params} {c c' : Comp} {op : Op} {o : Obs} (hc : c.Inv P)
    (h : transition P c op = .ok (c', o)) : c'.Inv P := by
  cases op with
  | init u =>
    simp only [transition] at h
    split at h
    · cases h; exact inv_init hc (by assumption)
    · cases h
  | submit id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    have hi := hc.live id i hs
    cases hp : i.pending <;> rw [hp] at h <;> try cases h
    refine inv_set_live hc hs ⟨hi.1, hi.2.1, ?_⟩ (Nat.le_succ _) ?_
    · simp [Pending.Inv]
    · intro t ht; simp [Pending.ticket] at ht; omega
  | complete id t ok =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨htk, h⟩ := withTicket_ok h
    have hi := hc.live id i hs
    have hlt : t < c.nextTicket := Pending.ticket_lt hi.2.2 htk
    cases hp : i.pending <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact inv_set_live' hc hs ⟨hi.1, hi.2.1, hlt⟩ fun t' h' => by
        simp [Pending.ticket] at h'; subst h'; exact htk
    · exact inv_set_live' hc hs ⟨hi.1, hi.2.1, hlt, rfl⟩ fun t' h' => by
        simp [Pending.ticket] at h'; subst h'; exact htk
  | commit id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    have hi := hc.live id i hs
    cases hp : i.pending with
    | completed t' r =>
      rw [hp] at h; cases h
      have hr := hi.2.2; rw [hp] at hr; simp only [Pending.Inv] at hr
      refine inv_set_live' hc hs ⟨hi.1, ?_, trivial⟩ fun t h => by simp [Pending.ticket] at h
      show r = steps P (i.version + 1) i.init
      rw [hr.2, hi.2.1]; rfl
    | none => rw [hp] at h; cases h
    | submitted => rw [hp] at h; cases h
    | faulted => rw [hp] at h; cases h
  | discard id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    have hi := hc.live id i hs
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;>
      exact inv_set_live' hc hs ⟨hi.1, hi.2.1, trivial⟩ fun t h => by simp [Pending.ticket] at h
  | query id v =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h; exact hc
    · split at h <;> cases h
  | reset id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    have hi := hc.live id i hs
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;>
      exact inv_set_live' hc hs ⟨hi.1, rfl, trivial⟩ fun t h => by simp [Pending.ticket] at h
  | dispose id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h <;> exact inv_set_disposed hc hs

/-- Every operation, valid or not, preserves the invariant. -/
theorem apply_inv {P : Params} {c : Comp} (hc : c.Inv P) (op : Op) : (apply P c op).1.Inv P := by
  unfold apply
  split
  · exact transition_inv hc (by assumption)
  · exact hc

/-- The invariant holds after every sequence of operations from a component that satisfies it. -/
theorem final_inv {P : Params} {c : Comp} (hc : c.Inv P) (ops : List Op) : (final P c ops).Inv P := by
  induction ops generalizing c with
  | nil => exact hc
  | cons op ops ih => exact ih (apply_inv hc op)

/-- The invariant holds after every prefix of every sequence of operations from the empty
component. -/
theorem prefix_inv (P : Params) (ops : List Op) (k : Nat) : (final P Comp.empty (ops.take k)).Inv P :=
  final_inv (empty_inv P) _

end StatefulLifecycle

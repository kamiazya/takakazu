import DerivedReuse.Model

/-!
# The invariant of the component and its cache, and its preservation

`Comp.Inv c` is the invariant of a component:

* the slots that are `fresh` are exactly those numbered `count` or more;
* every stamp of a live instance is below the stamp counter, and every pending computation
  (`Job.Inv`) has a ticket below the ticket counter and stamps below the stamp counter; if its
  stamps are the current stamps of its dependencies, its values are their current values; and a
  completed computation's result is `eval` of its values;
* every cache entry (`Entry.Inv`) has stamps below the stamp counter, and if its instance is live
  and its stamps are the current stamps of its dependencies, its value is the reference `ref`.

The last clause is what makes a hit right; that stamps are drawn from one counter and are never
reused is what makes an entry whose stamps are not current stay so (`Evolves`, `evolve_cur`).

`apply_inv` proves that every operation, valid or not, preserves the invariant, and `prefix_inv`
that it holds after every prefix of every sequence of operations from `Comp.empty` (H1 of
PREREGISTRATION.md).
-/

namespace DerivedReuse

/-- A pending computation of the instance `i`, under the counters `nt` and `ns`. -/
def Job.Inv (i : Inst) (nt ns : Nat) (j : Job) : Prop :=
  j.ticket < nt ∧ (∀ s ∈ j.stamps, s < ns) ∧ (j.stamps = i.cur j.x j.y → j.vals = i.vals j.x j.y) ∧
    ∀ r, j.phase = .completed r → r = eval j.prof j.x j.y j.vals

/-- A live instance under the counters `nt` and `ns`. -/
def Inst.Inv (nt ns : Nat) (i : Inst) : Prop :=
  (∀ d, i.stamp d < ns) ∧ ∀ j ∈ i.jobs, j.Inv i nt ns

/-- A cache entry, under the slots `slots` and the stamp counter `ns`. -/
def Entry.Inv (slots : Nat → Slot) (ns : Nat) (e : Entry) : Prop :=
  (∀ s ∈ e.stamps, s < ns) ∧
    ∀ i, slots e.id = .live i → e.stamps = i.cur e.x e.y → e.value = ref i e.x e.y e.prof

/-- The invariant of a component. -/
structure Comp.Inv (c : Comp) : Prop where
  fresh : ∀ id, c.slots id = .fresh ↔ c.count ≤ id
  live : ∀ id i, c.slots id = .live i → i.Inv c.nextTicket c.nextStamp
  cache : ∀ e ∈ c.cache, e.Inv c.slots c.nextStamp

/-- `i'` is `i` after an operation that draws the stamp `s`: the same image width, and every
dependency either keeps its stamp and its value or has the stamp `s`. -/
def Evolves (s : Nat) (i i' : Inst) : Prop :=
  i'.w = i.w ∧ ∀ k, (i'.stamp k = i.stamp k ∧ i'.val k = i.val k) ∨ i'.stamp k = s

/-! ## Lemmas -/

theorem depsOf_ne_nil (w x y : Nat) : depsOf w x y ≠ [] := by simp [depsOf]

/-- If stamps `S`, all below `s`, are the current stamps of `(x, y)` in `i'`, which evolved from
`i` by the stamp `s`, then they were already the current stamps in `i`, with the same values. -/
theorem evolve_cur {s : Nat} {i i' : Inst} (hev : Evolves s i i') {S : List Nat}
    (hS : ∀ a ∈ S, a < s) {x y : Nat} (h : S = i'.cur x y) :
    i'.cur x y = i.cur x y ∧ i'.vals x y = i.vals x y := by
  have key : ∀ k ∈ depsOf i.w x y, i'.stamp k = i.stamp k ∧ i'.val k = i.val k := by
    intro k hk
    have hm : i'.stamp k ∈ S := by
      rw [h]; unfold Inst.cur; rw [hev.1]; exact List.mem_map_of_mem hk
    have hlt := hS _ hm
    rcases hev.2 k with h' | h'
    · exact h'
    · omega
  unfold Inst.cur Inst.vals
  rw [hev.1]
  exact ⟨List.map_congr_left fun k hk => (key k hk).1, List.map_congr_left fun k hk => (key k hk).2⟩

theorem Evolves.refl (s : Nat) (i : Inst) (jobs : List Job) : Evolves s i { i with jobs := jobs } :=
  ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩

theorem Evolves.write (i : Inst) (d v s : Nat) : Evolves s i (i.write d v s) := by
  refine ⟨rfl, fun k => ?_⟩
  by_cases h : k = d
  · exact .inr (by simp [Inst.write, upd, h])
  · exact .inl (by simp [Inst.write, upd, h])

theorem Evolves.stamp (i : Inst) (d s : Nat) : Evolves s i { i with stamp := upd i.stamp d s } := by
  refine ⟨rfl, fun k => ?_⟩
  by_cases h : k = d
  · exact .inr (by simp [upd, h])
  · exact .inl (by simp [upd, h])

theorem Evolves.reset (i : Inst) (s : Nat) :
    Evolves s i { i with val := i.init, stamp := fun _ => s, jobs := [] } :=
  ⟨rfl, fun _ => .inr rfl⟩

theorem Job.Inv.evolve {i i' : Inst} {nt nt' ns ns' : Nat} {j : Job} (h : j.Inv i nt ns)
    (hev : Evolves ns i i') (hnt : nt ≤ nt') (hns : ns ≤ ns') : j.Inv i' nt' ns' := by
  refine ⟨by have := h.1; omega, fun s hs => by have := h.2.1 s hs; omega, fun hc => ?_, h.2.2.2⟩
  obtain ⟨h1, h2⟩ := evolve_cur hev h.2.1 hc
  rw [h2]; exact h.2.2.1 (hc.trans h1)

theorem Inst.Inv.mono {i : Inst} {nt nt' ns ns' : Nat} (h : i.Inv nt ns) (hnt : nt ≤ nt')
    (hns : ns ≤ ns') : i.Inv nt' ns' :=
  ⟨fun d => by have := h.1 d; omega, fun j hj => (h.2 j hj).evolve ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩ hnt hns⟩

@[simp] theorem Comp.set_slots_self (c : Comp) (id : Nat) (s : Slot) : (c.set id s).slots id = s := by
  simp [Comp.set]

@[simp] theorem Comp.set_slots_ne (c : Comp) {id j : Nat} (s : Slot) (h : j ≠ id) :
    (c.set id s).slots j = c.slots j := by
  simp [Comp.set, h]

@[simp] theorem Comp.set_count (c : Comp) (id : Nat) (s : Slot) : (c.set id s).count = c.count := rfl

@[simp] theorem Comp.set_nextTicket (c : Comp) (id : Nat) (s : Slot) :
    (c.set id s).nextTicket = c.nextTicket := rfl

@[simp] theorem Comp.set_nextStamp (c : Comp) (id : Nat) (s : Slot) :
    (c.set id s).nextStamp = c.nextStamp := rfl

@[simp] theorem Comp.set_cache (c : Comp) (id : Nat) (s : Slot) : (c.set id s).cache = c.cache := rfl

theorem Comp.Inv.live_lt {c : Comp} (hc : c.Inv) {id : Nat} {i : Inst}
    (hs : c.slots id = .live i) : id < c.count := by
  have := hc.fresh id
  rw [hs] at this
  simp at this
  omega

/-- An entry stays right when the live instance of a slot evolves by the stamp counter `ns` and
the counter does not go down. -/
theorem Entry.Inv.evolve {slots slots' : Nat → Slot} {ns ns' : Nat} {e : Entry}
    (he : e.Inv slots ns) (hns : ns ≤ ns')
    (hsl : ∀ i', slots' e.id = .live i' →
      (∃ i, slots e.id = .live i ∧ Evolves ns i i') ∨ ∀ d, i'.stamp d = ns) :
    e.Inv slots' ns' := by
  refine ⟨fun s hs => by have := he.1 s hs; omega, fun i' hs' hst => ?_⟩
  rcases hsl i' hs' with ⟨i, hs, hev⟩ | hall
  · obtain ⟨h1, h2⟩ := evolve_cur hev he.1 hst
    rw [ref, h2]; exact he.2 i hs (hst.trans h1)
  · exfalso
    have hm : i'.stamp 0 ∈ e.stamps := by
      rw [hst]; unfold Inst.cur; exact List.mem_map_of_mem (by simp [depsOf])
    have := he.1 _ hm
    rw [hall 0] at this
    omega

theorem mem_evictKey {cache : List Entry} {id x y : Nat} {p : Prof} {e : Entry}
    (h : e ∈ evictKey cache id x y p) : e ∈ cache := (List.mem_filter.mp h).1

theorem mem_insert {cache : List Entry} {e e' : Entry} (h : e' ∈ insert cache e) :
    e' = e ∨ e' ∈ cache := by
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · exact .inr (mem_evictKey h)

/-- Replacing a live instance by one that evolved from it by the stamp counter, under counters
that do not go down, with a cache whose entries are old or right, keeps the invariant. -/
theorem inv_set_live {c : Comp} {id : Nat} {i i' : Inst} {nt' ns' : Nat} {ca : List Entry}
    (hc : c.Inv) (hs : c.slots id = .live i) (hev : Evolves c.nextStamp i i')
    (hi : i'.Inv nt' ns') (hnt : c.nextTicket ≤ nt') (hns : c.nextStamp ≤ ns')
    (hca : ∀ e ∈ ca, e ∈ c.cache ∨ e.Inv (c.set id (.live i')).slots ns') :
    ({ c.set id (.live i') with nextTicket := nt', nextStamp := ns', cache := ca } : Comp).Inv := by
  have hlt := hc.live_lt hs
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun e he => ?_⟩
  · by_cases h : j = id
    · subst h; simp; omega
    · simp [h, hc.fresh j]
  · by_cases h : j = id
    · subst h; simp at hj; subst hj; exact hi
    · simp [h] at hj; exact (hc.live j ij hj).mono hnt hns
  · rcases hca e he with he | he
    · refine (hc.cache e he).evolve hns fun i'' hs'' => ?_
      by_cases h : e.id = id
      · rw [h] at hs'' ⊢; simp at hs''; subst hs''; exact .inl ⟨i, hs, hev⟩
      · simp [h] at hs''; exact .inl ⟨i'', hs'', ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩
    · exact he

theorem inv_set_disposed {c : Comp} {id : Nat} {i : Inst} (hc : c.Inv)
    (hs : c.slots id = .live i) : (c.set id .disposed).Inv := by
  have hlt := hc.live_lt hs
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun e he => ?_⟩
  · by_cases h : j = id
    · subst h; simp; omega
    · simp [h, hc.fresh j]
  · by_cases h : j = id
    · subst h; simp at hj
    · simp [h] at hj; exact hc.live j ij hj
  · refine (hc.cache e he).evolve (Nat.le_refl _) fun i'' hs'' => ?_
    by_cases h : e.id = id
    · rw [h] at hs''; simp at hs''
    · simp [h] at hs''; exact .inl ⟨i'', hs'', ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

theorem inv_init {c : Comp} (hc : c.Inv) (w h : Nat) (vs : List Nat) :
    ({ c.set c.count (.live ⟨w, h, fun d => vs.getD d 0, fun d => vs.getD d 0,
        fun _ => c.nextStamp, []⟩) with count := c.count + 1, nextStamp := c.nextStamp + 1 } :
      Comp).Inv := by
  refine ⟨fun j => ?_, fun j ij hj => ?_, fun e he => ?_⟩
  · by_cases h : j = c.count
    · subst h; simp
    · simp [h, hc.fresh j]; omega
  · by_cases h : j = c.count
    · subst h; simp at hj; subst hj
      exact ⟨fun _ => Nat.lt_succ_self _, fun _ h => by cases h⟩
    · simp [h] at hj; exact (hc.live j ij hj).mono (Nat.le_refl _) (Nat.le_succ _)
  · refine (hc.cache e he).evolve (Nat.le_succ _) fun i'' hs'' => ?_
    by_cases h : e.id = c.count
    · rw [h] at hs''; simp at hs''; subst hs''; exact .inr fun _ => rfl
    · simp [h] at hs''; exact .inl ⟨i'', hs'', ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

/-! ## H1: inductive preservation -/

theorem empty_inv : Comp.empty.Inv :=
  ⟨fun _ => by simp [Comp.empty], fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem withLive_ok {c : Comp} {id : Nat} {f : Inst → Except Failure (Comp × Obs)} {r : Comp × Obs}
    (h : c.withLive id f = .ok r) : ∃ i, c.slots id = .live i ∧ f i = .ok r := by
  unfold Comp.withLive at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, by assumption, h⟩

theorem withJob_ok {i : Inst} {t : Nat} {k : Job → Except Failure (Comp × Obs)} {r : Comp × Obs}
    (h : withJob i t k = .ok r) : ∃ j, j ∈ i.jobs ∧ j.ticket = t ∧ k j = .ok r := by
  unfold withJob at h
  split at h
  · cases h
  · rename_i j hj
    have := List.find?_some hj
    simp only [decide_eq_true_eq] at this
    exact ⟨j, List.mem_of_find?_eq_some hj, this, h⟩

/-- The values of the dependencies of `(x, y)` that `lookup` found are the current ones. -/
theorem lookup_some {cache : List Entry} {id x y : Nat} {p : Prof} {st : List Nat} {e : Entry}
    (h : lookup cache id x y p st = some e) :
    e ∈ cache ∧ e.id = id ∧ e.x = x ∧ e.y = y ∧ e.prof = p ∧ e.stamps = st := by
  have hp := List.find?_some h
  simp only [Entry.hasKey, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, hp.2⟩

theorem mem_replaceJob {jobs : List Job} {t : Nat} {j j' : Job} (h : j' ∈ replaceJob jobs t j) :
    j' = j ∨ j' ∈ jobs := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  by_cases hat : a.ticket = t
  · simp [hat]
  · simp [hat, ha]

theorem mem_dropJob {jobs : List Job} {t : Nat} {j : Job} (h : j ∈ dropJob jobs t) : j ∈ jobs :=
  (List.mem_filter.mp h).1

/-- Every successful transition preserves the invariant. -/
theorem transition_inv {c c' : Comp} {op : Op} {o : Obs} (hc : c.Inv)
    (h : transition c op = .ok (c', o)) : c'.Inv := by
  cases op with
  | init w hh vs =>
    simp only [transition] at h
    split at h
    · cases h; exact inv_init hc w hh vs
    · cases h
  | set id p v =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    cases h
    have hi := hc.live id i hs
    have hev := Evolves.write i p.dep v c.nextStamp
    exact inv_set_live (nt' := c.nextTicket) hc hs hev
      ⟨fun d => by simp only [Inst.write, upd]; split <;> (try have := hi.1 d) <;> omega,
        fun j hj => (hi.2 j hj).evolve hev (Nat.le_refl _) (Nat.le_succ _)⟩
      (Nat.le_refl _) (Nat.le_succ _) fun e he => .inl he
  | write id x y v =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
      have hi := hc.live id i hs
      have hev := Evolves.write i (pixelDep i.w x y) v c.nextStamp
      exact inv_set_live (nt' := c.nextTicket) hc hs hev
        ⟨fun d => by simp only [Inst.write, upd]; split <;> (try have := hi.1 d) <;> omega,
          fun j hj => (hi.2 j hj).evolve hev (Nat.le_refl _) (Nat.le_succ _)⟩
        (Nat.le_refl _) (Nat.le_succ _) fun e he => .inl he
    · cases h
  | invalidate id x y =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
      have hi := hc.live id i hs
      have hev := Evolves.stamp i (pixelDep i.w x y) c.nextStamp
      exact inv_set_live (nt' := c.nextTicket) hc hs hev
        ⟨fun d => by simp only [upd]; split <;> (try have := hi.1 d) <;> omega,
          fun j hj => (hi.2 j hj).evolve hev (Nat.le_refl _) (Nat.le_succ _)⟩
        (Nat.le_refl _) (Nat.le_succ _) fun e he => .inl he
    · cases h
  | query id x y p =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · split at h
      · cases h; exact hc
      · cases h
        have hi := hc.live id i hs
        refine ⟨hc.fresh, hc.live, fun e he => ?_⟩
        rcases mem_insert he with rfl | he
        · refine ⟨fun s hs' => ?_, fun i' hs' _ => ?_⟩
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs'; exact hi.1 k
          · simp only at hs' ⊢; rw [hs] at hs'; cases hs'; rfl
        · exact hc.cache e he
    · cases h
  | submit id x y p =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
      have hi := hc.live id i hs
      refine inv_set_live (nt' := c.nextTicket + 1) (ns' := c.nextStamp) hc hs (Evolves.refl _ i _)
        ⟨hi.1, fun j hj => ?_⟩ (Nat.le_succ _) (Nat.le_refl _) fun e he => .inl he
      rcases List.mem_cons.mp hj with rfl | hj
      · refine ⟨Nat.lt_succ_self _, fun s hs' => ?_, fun _ => rfl, fun r hr => by cases hr⟩
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs'; exact hi.1 k
      · exact (hi.2 j hj).evolve (Evolves.refl _ i _) (Nat.le_succ _) (Nat.le_refl _)
    · cases h
  | complete id t ok =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, hj, _, h⟩ := withJob_ok h
    have hi := hc.live id i hs
    have hji := hi.2 j hj
    cases hp : j.phase <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · refine inv_set_live (nt' := c.nextTicket) (ns' := c.nextStamp) hc hs (Evolves.refl _ i _)
        ⟨hi.1, fun j' hj' => ?_⟩ (Nat.le_refl _) (Nat.le_refl _) fun e he => .inl he
      rcases mem_replaceJob hj' with rfl | hj'
      · exact ⟨hji.1, hji.2.1, hji.2.2.1, fun r hr => by cases hr⟩
      · exact hi.2 j' hj'
    · refine inv_set_live (nt' := c.nextTicket) (ns' := c.nextStamp) hc hs (Evolves.refl _ i _)
        ⟨hi.1, fun j' hj' => ?_⟩ (Nat.le_refl _) (Nat.le_refl _) fun e he => .inl he
      rcases mem_replaceJob hj' with rfl | hj'
      · exact ⟨hji.1, hji.2.1, hji.2.2.1, fun r hr => by cases hr; rfl⟩
      · exact hi.2 j' hj'
  | publish id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, hj, _, h⟩ := withJob_ok h
    have hi := hc.live id i hs
    have hji := hi.2 j hj
    cases hp : j.phase with
    | completed r =>
      simp only [hp] at h
      split at h
      · rename_i hcur
        cases h
        refine inv_set_live (nt' := c.nextTicket) (ns' := c.nextStamp) hc hs (Evolves.refl _ i _)
          ⟨hi.1, fun j' hj' => hi.2 j' (mem_dropJob hj')⟩ (Nat.le_refl _) (Nat.le_refl _)
          fun e he => ?_
        rcases mem_insert he with rfl | he
        · refine .inr ⟨hji.2.1, fun i' hs' _ => ?_⟩
          simp at hs'; subst hs'
          show r = eval j.prof j.x j.y (i.vals j.x j.y)
          rw [hji.2.2.2 r hp, hji.2.2.1 hcur]
        · exact .inl he
      · cases h
    | submitted => rw [hp] at h; cases h
    | faulted => rw [hp] at h; cases h
  | discard id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    have hi := hc.live id i hs
    cases hp : j.phase <;> rw [hp] at h <;>
      simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      exact inv_set_live (nt' := c.nextTicket) (ns' := c.nextStamp) hc hs (Evolves.refl _ i _)
        ⟨hi.1, fun j' hj' => hi.2 j' (mem_dropJob hj')⟩ (Nat.le_refl _) (Nat.le_refl _)
        fun e he => .inl he
  | evict id x y p =>
    simp only [transition, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hc.fresh, hc.live, fun e he => hc.cache e (mem_evictKey he)⟩
  | reset id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
    · cases h
      exact inv_set_live (nt' := c.nextTicket) hc hs (Evolves.reset i c.nextStamp)
        ⟨fun _ => Nat.lt_succ_self _, fun _ h => by cases h⟩ (Nat.le_refl _) (Nat.le_succ _)
        fun e he => .inl he
  | dispose id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
    · cases h; exact inv_set_disposed hc hs

/-- Every operation, valid or not, preserves the invariant. -/
theorem apply_inv {c : Comp} (hc : c.Inv) (op : Op) : (apply c op).1.Inv := by
  unfold apply
  split
  · exact transition_inv hc (by assumption)
  · exact hc

/-- The invariant holds after every sequence of operations from a component that satisfies it. -/
theorem final_inv {c : Comp} (hc : c.Inv) (ops : List Op) : (final c ops).Inv := by
  induction ops generalizing c with
  | nil => exact hc
  | cons op ops ih => exact ih (apply_inv hc op)

/-- The invariant holds after every prefix of every sequence of operations from the empty
component. -/
theorem prefix_inv (ops : List Op) (k : Nat) : (final Comp.empty (ops.take k)).Inv :=
  final_inv empty_inv _

end DerivedReuse

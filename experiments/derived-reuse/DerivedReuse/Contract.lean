import DerivedReuse.Theorems

/-!
# The properties of the cache

The hypotheses H2 to H6 of PREREGISTRATION.md, from the invariant of `DerivedReuse.Theorems`:

* H2, observational transparency: every value that a query answers, from the cache or not, is the
  reference `ref` of the current semantic state (`query_value`, `observed_value_sound`);
* H3, eviction is safe and separate: what an operation does to everything but the cache, and what
  it observes up to the hit flag, does not depend on the cache (`transition_dropCache`); hence two
  components that differ only in their caches give the same results up to hit flags on every
  sequence (`results_dropCache`), and evicting any entries at any point changes no observed value
  and no failure (`evict_any_safe`, `evict_all_safe`); `evict` changes only the cache, and
  `query`, `publish` and `evict` change no semantic state (`evict_only_cache`,
  `cache_ops_keep_semantic`);
* H4, no stale entry is served: a hit is an entry of the same instance, `(x, y)` and profile,
  with the current stamps (`query_hit_valid`); an update makes the entries of what it changed
  stale (`stale_after_update`), and an entry once stale stays stale under every later sequence of
  operations (`stale_step`, `stale_final`), so it is never served again (`stale_not_served`);
* H5, only completed successful computations publish (`new_entry`, `publish_submitted`,
  `publish_faulted`, `publish_stale`);
* H6, explicit failures and identity (`apply_error`, `transition_slots_ne`, `frame`).
-/

namespace DerivedReuse

/-! ## H6: failures are explicit and change nothing; instance identity -/

/-- A failure leaves the component as it was. -/
theorem apply_error {c c' : Comp} {op : Op} {e : Failure}
    (h : apply c op = (c', .error e)) : c' = c := by
  unfold apply at h
  split at h <;> cases h
  rfl

/-- A successful operation that names instance `a` leaves every other slot unchanged. -/
theorem transition_slots_ne {c c' : Comp} {op : Op} {o : Obs} {a b : Nat}
    (ht : op.target = some a) (hb : b ≠ a) (h : transition c op = .ok (c', o)) :
    c'.slots b = c.slots b := by
  cases op with
  | init _ _ _ => simp [Op.target] at ht
  | evict _ _ _ _ => simp [Op.target] at ht
  | set id p v =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    cases h; simp [Comp.stamped, hb]
  | write id x y v | invalidate id x y =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; simp [Comp.stamped, hb]
    · cases h
  | query id x y p =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · split at h <;> cases h <;> rfl
    · cases h
  | submit id x y p =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; simp [hb]
    · cases h
  | complete id t ok =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [hb]
  | publish id t =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
    split at h
    · cases h; simp [hb]
    · cases h
  | discard id t =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp [hb]
  | reset id | dispose id =>
    simp only [Op.target, Option.some.injEq] at ht; subst ht
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h
    · cases h; simp [Comp.stamped, hb]

/-- An operation that names instance `a` leaves every other instance unchanged. -/
theorem frame {c : Comp} {op : Op} {a b : Nat} (ht : op.target = some a) (hb : b ≠ a) :
    (apply c op).1.slots b = c.slots b := by
  unfold apply
  split
  · exact transition_slots_ne ht hb (by assumption)
  · rfl

/-! ## H2: observational transparency -/

/-- The value a query answers, hit or miss, is the reference of the current state. -/
theorem query_value {c c' : Comp} {id x y : Nat} {p : Prof} {o : Obs} (hc : c.Inv)
    (h : transition c (.query id x y p) = .ok (c', o)) :
    ∃ i v hit, c.slots id = .live i ∧ i.inRange x y ∧ o = .value v hit ∧ v = ref i x y p := by
  obtain ⟨i, hs, h⟩ := withLive_ok h
  split at h
  · rename_i hr
    split at h
    · rename_i e he
      cases h
      obtain ⟨hm, hid, hx, hy, hp, hst⟩ := lookup_some he
      have hi := (hc.cache e hm).2 i (by rw [hid]; exact hs) (by rw [hst, hx, hy])
      refine ⟨i, e.value, true, hs, hr, rfl, ?_⟩
      rw [hi, hx, hy, hp]
    · cases h; exact ⟨i, _, false, hs, hr, rfl, rfl⟩
  · cases h

/-- Only a query observes a value. -/
theorem value_of_query {c c' : Comp} {op : Op} {v : Nat} {hit : Bool}
    (h : transition c op = .ok (c', .value v hit)) : ∃ id x y p, op = .query id x y p := by
  cases op with
  | query id x y p => exact ⟨id, x, y, p, rfl⟩
  | init _ _ _ =>
    simp only [transition] at h; split at h <;> simp at h
  | evict _ _ _ _ => simp [transition] at h
  | set _ _ _ => obtain ⟨_, _, h⟩ := withLive_ok h; simp at h
  | write _ _ _ _ | invalidate _ _ _ | submit _ _ _ _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h; split at h <;> simp at h
  | reset _ | dispose _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h; split at h <;> simp at h
  | complete id t ok =>
    obtain ⟨_, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
    cases ok <;> simp at h
  | publish _ _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
    split at h <;> simp at h
  | discard _ _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp [hp] at h

theorem final_cons (c : Comp) (op : Op) (ops : List Op) :
    final c (op :: ops) = final (apply c op).1 ops := rfl

/-- Result `k` of a sequence is the result of operation `k` on the component after the first `k`
operations. -/
theorem results_getElem? (c : Comp) (ops : List Op) (k : Nat) :
    (results c ops)[k]? = ops[k]?.map fun op => (apply (final c (ops.take k)) op).2 := by
  induction ops generalizing c k with
  | nil => simp [results]
  | cons op ops ih =>
    cases k with
    | zero => simp [results, final]
    | succ k => simp [results, ih, final_cons]

/-- Every value observed in any sequence of operations from the empty component, from the cache
or not, answers a query of a live instance and is the reference of its state at that point. -/
theorem observed_value_sound (ops : List Op) (k v : Nat) (hit : Bool)
    (h : (results Comp.empty ops)[k]? = some (.ok (.value v hit))) :
    ∃ id x y p i, ops[k]? = some (.query id x y p) ∧
      (final Comp.empty (ops.take k)).slots id = .live i ∧ v = ref i x y p := by
  rw [results_getElem?] at h
  cases hk : ops[k]? with
  | none => simp [hk] at h
  | some op =>
    rw [hk] at h
    cases ht : transition (final Comp.empty (ops.take k)) op with
    | error e => simp [apply, ht] at h
    | ok r =>
      obtain ⟨c', o⟩ := r
      simp [apply, ht] at h
      subst h
      obtain ⟨id, x, y, p, rfl⟩ := value_of_query ht
      obtain ⟨i, v', hit', hs, _, ho, hv⟩ := query_value (prefix_inv ops k) ht
      cases ho
      exact ⟨id, x, y, p, i, rfl, hs, hv⟩

/-! ## H3: eviction is safe and separate from semantic state -/

/-- A result with the cache emptied and the hit flag cleared. -/
def projR : Except Failure (Comp × Obs) → Except Failure (Comp × Obs)
  | .ok (c, o) => .ok (c.dropCache, o.erase)
  | .error e => .error e

/-- A result with the hit flag cleared. -/
def eraseR : Except Failure Obs → Except Failure Obs
  | .ok o => .ok o.erase
  | .error e => .error e

/-- Whatever an operation does to everything but the cache, and what it observes up to the hit
flag, is what it does with an empty cache: the cache does not influence the rest. -/
theorem transition_dropCache {c : Comp} (hc : c.Inv) (op : Op) :
    projR (transition c op) = projR (transition c.dropCache op) := by
  cases op with
  | query id x y p =>
    cases ht : transition c (.query id x y p) with
    | error e =>
      simp only [transition, Comp.withLive] at ht ⊢
      simp only [Comp.dropCache]
      split at ht
      · simp [projR] at ht ⊢; exact ht.symm
      · simp [projR] at ht ⊢; exact ht.symm
      · split at ht
        · split at ht <;> cases ht
        · cases ht; simp [*, projR]
    | ok r =>
      obtain ⟨c', o⟩ := r
      obtain ⟨i, v, hit, hs, hr, rfl, hv⟩ := query_value hc ht
      obtain ⟨i₁, hs₁, h₁⟩ := withLive_ok ht
      rw [hs] at hs₁; cases hs₁
      rw [if_pos hr] at h₁
      have hlast : transition c.dropCache (.query id x y p) =
          .ok ({ c.dropCache with cache := [⟨id, x, y, p, i.cur x y, ref i x y p⟩] },
            .value (ref i x y p) false) := by
        simp [transition, Comp.withLive, Comp.dropCache, hs, hr, lookup, insert, evictKey]
      rw [hlast]
      split at h₁
      · cases h₁; simp [projR, Obs.erase, Comp.dropCache, hv]
      · cases h₁; simp [projR, Obs.erase, Comp.dropCache]
  | init w h vs =>
    simp only [transition, Comp.dropCache]
    split <;> simp [projR, Comp.dropCache, Comp.set]
  | evict _ _ _ _ => simp [transition, projR, Comp.dropCache]
  | set id p v =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split <;> simp [projR, Comp.dropCache, Comp.stamped, Comp.set]
  | write id x y v | invalidate id x y | submit id x y v =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · split <;> simp [projR, Comp.dropCache, Comp.stamped, Comp.set]
  | reset id | dispose id =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · split <;> simp [projR, Comp.dropCache, Comp.stamped, Comp.set]
  | complete id t ok | publish id t | discard id t =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · simp only [withJob]
      split
      · rfl
      · split <;> (try split) <;> (try split) <;> simp [projR, Comp.dropCache, Comp.set]

/-- A result without its observation, with the cache emptied. -/
def projC : Except Failure (Comp × Obs) → Except Failure Comp
  | .ok (c, _) => .ok c.dropCache
  | .error e => .error e

/-- Without any invariant: whether an operation fails, and what it does to everything but the
cache, are what it does with an empty cache. The cache can only change the value a query
observes, and the invariant is what makes that value right (`transition_dropCache`). -/
theorem transition_dropCache_rest (c : Comp) (op : Op) :
    projC (transition c op) = projC (transition c.dropCache op) := by
  cases op with
  | query id x y p =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · split
      · split <;> simp [projC, lookup, insert, evictKey, Comp.dropCache]
      · rfl
  | init w h vs =>
    simp only [transition, Comp.dropCache]
    split <;> simp [projC, Comp.dropCache, Comp.set]
  | evict _ _ _ _ => simp [transition, projC, Comp.dropCache]
  | set id p v =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split <;> simp [projC, Comp.dropCache, Comp.stamped, Comp.set]
  | write id x y v | invalidate id x y | submit id x y v =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · split <;> simp [projC, Comp.dropCache, Comp.stamped, Comp.set]
  | reset id | dispose id =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · split <;> simp [projC, Comp.dropCache, Comp.stamped, Comp.set]
  | complete id t ok | publish id t | discard id t =>
    simp only [transition, Comp.withLive, Comp.dropCache]
    split
    · rfl
    · rfl
    · simp only [withJob]
      split
      · rfl
      · split <;> (try split) <;> (try split) <;> simp [projC, Comp.dropCache, Comp.set]

/-- Without any invariant, the rest of the component after an operation (everything but the
cache) does not depend on the cache. -/
theorem apply_dropCache_rest (c : Comp) (op : Op) :
    (apply c op).1.dropCache = (apply c.dropCache op).1.dropCache := by
  have e := transition_dropCache_rest c op
  unfold apply
  cases hc' : transition c op with
  | error e₁ =>
    cases hd' : transition c.dropCache op with
    | error e₂ => rfl
    | ok r => rw [hc', hd'] at e; simp [projC] at e
  | ok r₁ =>
    cases hd' : transition c.dropCache op with
    | error e₂ => rw [hc', hd'] at e; simp [projC] at e
    | ok r₂ =>
      obtain ⟨c₁, o₁⟩ := r₁
      obtain ⟨d₁, o₂⟩ := r₂
      rw [hc', hd'] at e
      simpa [projC] using e

/-- Two components that satisfy the invariant and differ only in their caches give, on one
operation, the same rest and the same result up to the hit flag. -/
theorem apply_dropCache {c d : Comp} (hc : c.Inv) (hd : d.Inv) (h : c.dropCache = d.dropCache)
    (op : Op) :
    (apply c op).1.dropCache = (apply d op).1.dropCache ∧
      eraseR (apply c op).2 = eraseR (apply d op).2 := by
  have e := (transition_dropCache hc op).trans (h ▸ (transition_dropCache hd op).symm)
  unfold apply
  cases hc' : transition c op with
  | error e₁ =>
    cases hd' : transition d op with
    | error e₂ => rw [hc', hd'] at e; simp [projR] at e; subst e; exact ⟨h, rfl⟩
    | ok r => rw [hc', hd'] at e; simp [projR] at e
  | ok r₁ =>
    cases hd' : transition d op with
    | error e₂ => rw [hc', hd'] at e; simp [projR] at e
    | ok r₂ =>
      obtain ⟨c₁, o₁⟩ := r₁
      obtain ⟨d₁, o₂⟩ := r₂
      rw [hc', hd'] at e
      simp only [projR, Except.ok.injEq, Prod.mk.injEq] at e
      exact ⟨e.1, by simp [eraseR, e.2]⟩

/-- Two components that satisfy the invariant and differ only in their caches give, on every
sequence of operations, the same results up to hit flags, and end with the same rest. -/
theorem results_dropCache {c d : Comp} (hc : c.Inv) (hd : d.Inv) (h : c.dropCache = d.dropCache)
    (ops : List Op) :
    (results c ops).map eraseR = (results d ops).map eraseR ∧
      (final c ops).dropCache = (final d ops).dropCache := by
  induction ops generalizing c d with
  | nil => exact ⟨rfl, h⟩
  | cons op ops ih =>
    obtain ⟨h1, h2⟩ := apply_dropCache hc hd h op
    obtain ⟨ih1, ih2⟩ := ih (apply_inv hc op) (apply_inv hd op) h1
    exact ⟨by simp only [results, List.map_cons, h2, ih1], ih2⟩

/-- Evicting any entries (those for which `keep` is false) at any point changes no observed value
and no failure of any later sequence of operations, and leaves the rest of the component as it
would have been. -/
theorem evict_any_safe {c : Comp} (hc : c.Inv) (keep : Entry → Bool) (ops : List Op) :
    (results c ops).map eraseR = (results { c with cache := c.cache.filter keep } ops).map eraseR ∧
      (final c ops).dropCache = (final { c with cache := c.cache.filter keep } ops).dropCache :=
  results_dropCache (d := { c with cache := c.cache.filter keep }) hc
    ⟨hc.fresh, hc.live, fun e he => hc.cache e (List.mem_filter.mp he).1⟩ rfl ops

/-- Evicting every entry is safe: the results are those of the component without a cache, up to
hit flags. -/
theorem evict_all_safe {c : Comp} (hc : c.Inv) (ops : List Op) :
    (results c ops).map eraseR = (results c.dropCache ops).map eraseR :=
  (results_dropCache (d := c.dropCache) hc ⟨hc.fresh, hc.live, fun _ h => by cases h⟩ rfl ops).1

/-- `evict` changes only the cache, and never fails. -/
theorem evict_only_cache (c : Comp) (id x y : Nat) (p : Prof) :
    apply c (.evict id x y p) = ({ c with cache := evictKey c.cache id x y p }, .ok .evicted) := rfl

/-- The semantic state of a slot: a live instance without its pending computations. -/
def Slot.semantic : Slot → Slot
  | .live i => .live { i with jobs := [] }
  | s => s

/-- `query`, `publish` and `evict` change no semantic state of any instance. -/
theorem cache_ops_keep_semantic {c : Comp} {op : Op}
    (hop : (∃ id x y p, op = .query id x y p) ∨ (∃ id t, op = .publish id t) ∨
      ∃ id x y p, op = .evict id x y p) (b : Nat) :
    ((apply c op).1.slots b).semantic = (c.slots b).semantic := by
  unfold apply
  split
  · rename_i c' o h
    rcases hop with ⟨id, x, y, p, rfl⟩ | ⟨id, t, rfl⟩ | ⟨id, x, y, p, rfl⟩
    · obtain ⟨i, _, h⟩ := withLive_ok h
      split at h
      · split at h <;> cases h <;> rfl
      · cases h
    · obtain ⟨i, hs, h⟩ := withLive_ok h
      obtain ⟨j, _, _, h⟩ := withJob_ok h
      cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
      split at h
      · cases h
        by_cases hb : b = id
        · subst hb; simp [hs, Slot.semantic]
        · simp [hb]
      · cases h
    · cases h; rfl
  · rfl

/-! ## H4: no stale entry is served -/

/-- A hit is an entry of the cache with the same instance, `(x, y)` and profile, and the current
stamps of all six dependencies. -/
theorem query_hit_valid {c c' : Comp} {id x y : Nat} {p : Prof} {v : Nat}
    (h : transition c (.query id x y p) = .ok (c', .value v true)) :
    ∃ i e, c.slots id = .live i ∧ e ∈ c.cache ∧ e.id = id ∧ e.x = x ∧ e.y = y ∧ e.prof = p ∧
      e.stamps = i.cur x y ∧ e.value = v := by
  obtain ⟨i, hs, h⟩ := withLive_ok h
  split at h
  · split at h
    · rename_i e he
      cases h
      obtain ⟨hm, hid, hx, hy, hp, hst⟩ := lookup_some he
      exact ⟨i, e, hs, hm, hid, hx, hy, hp, hst, rfl⟩
    · cases h
  · cases h

/-- An entry is stale when its instance is not live or its stamps are not the current stamps of
its dependencies. -/
def Stale (c : Comp) (e : Entry) : Prop := ∀ i, c.slots e.id = .live i → e.stamps ≠ i.cur e.x e.y

/-- A stale entry is never served: a hit for its key uses an entry with other stamps. -/
theorem stale_not_served {c c' : Comp} {e : Entry} {v : Nat} (hs : Stale c e)
    (h : transition c (.query e.id e.x e.y e.prof) = .ok (c', .value v true)) :
    ∃ e', e' ∈ c.cache ∧ e'.stamps ≠ e.stamps ∧ e'.value = v := by
  obtain ⟨i, e', hsl, hm, _, _, _, _, hst, hv⟩ := query_hit_valid h
  exact ⟨e', hm, fun heq => hs i hsl (heq ▸ hst), hv⟩

theorem evolve_set {c : Comp} {id : Nat} {i i' : Inst} {s : Nat} (hs : c.slots id = .live i)
    (hev : Evolves s i i') (b : Nat) (i'' : Inst) (hb : (c.set id (.live i')).slots b = .live i'') :
    ∃ i₀, c.slots b = .live i₀ ∧ Evolves s i₀ i'' := by
  by_cases h : b = id
  · subst h; simp at hb; subst hb; exact ⟨i, hs, hev⟩
  · simp [h] at hb; exact ⟨i'', hb, ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

/-- Every successful operation draws stamps only from the counter, which does not go down: a
live instance after it either evolved from the one before by the stamp `c.nextStamp`, or is new
with every stamp `c.nextStamp`. -/
theorem slots_evolve {c c' : Comp} {op : Op} {o : Obs} (h : transition c op = .ok (c', o)) :
    c.nextStamp ≤ c'.nextStamp ∧ ∀ b i', c'.slots b = .live i' →
      (∃ i, c.slots b = .live i ∧ Evolves c.nextStamp i i') ∨ ∀ d, i'.stamp d = c.nextStamp := by
  have same : ∀ b i', c.slots b = .live i' →
      (∃ i, c.slots b = .live i ∧ Evolves c.nextStamp i i') ∨ ∀ d, i'.stamp d = c.nextStamp :=
    fun b i' hb => .inl ⟨i', hb, ⟨rfl, fun _ => .inl ⟨rfl, rfl⟩⟩⟩
  cases op with
  | init w hh vs =>
    simp only [transition] at h
    split at h
    · cases h
      refine ⟨Nat.le_succ _, fun b i' hb => ?_⟩
      by_cases hbc : b = c.count
      · subst hbc; simp at hb; subst hb; exact .inr fun _ => rfl
      · simp [hbc] at hb; exact same b i' hb
    · cases h
  | evict _ _ _ _ => simp only [transition, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Nat.le_refl _, same⟩
  | set id p v =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    cases h
    exact ⟨Nat.le_succ _, fun b i' hb => .inl (evolve_set hs (Evolves.write ..) b i' hb)⟩
  | write id x y v =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h; exact ⟨Nat.le_succ _, fun b i' hb => .inl (evolve_set hs (Evolves.write ..) b i' hb)⟩
    · cases h
  | invalidate id x y =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h; exact ⟨Nat.le_succ _, fun b i' hb => .inl (evolve_set hs (Evolves.stamp ..) b i' hb)⟩
    · cases h
  | query id x y p =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · split at h <;> cases h <;> exact ⟨Nat.le_refl _, same⟩
    · cases h
  | submit id x y p =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h; exact ⟨Nat.le_refl _, fun b i' hb => .inl (evolve_set hs (Evolves.refl ..) b i' hb)⟩
    · cases h
  | complete id t ok =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨Nat.le_refl _, fun b i' hb => .inl (evolve_set hs (Evolves.refl ..) b i' hb)⟩
  | publish id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, fun b i' hb => .inl (evolve_set hs (Evolves.refl ..) b i' hb)⟩
    · cases h
  | discard id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;>
      exact ⟨Nat.le_refl _, fun b i' hb => .inl (evolve_set hs (Evolves.refl ..) b i' hb)⟩
  | reset id =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · cases h
    · cases h; exact ⟨Nat.le_succ _, fun b i' hb => .inl (evolve_set hs (Evolves.reset ..) b i' hb)⟩
  | dispose id =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h
    · cases h
      refine ⟨Nat.le_refl _, fun b i' hb => ?_⟩
      by_cases hbi : b = id
      · subst hbi; simp at hb
      · simp [hbi] at hb; exact same b i' hb

/-- An entry that is stale stays stale under every operation, valid or not, as long as its stamps
were drawn before (they are below the stamp counter). -/
theorem stale_step {c : Comp} {e : Entry} (hb : ∀ s ∈ e.stamps, s < c.nextStamp) (hs : Stale c e)
    (op : Op) : Stale (apply c op).1 e ∧ c.nextStamp ≤ (apply c op).1.nextStamp := by
  unfold apply
  split
  · rename_i c' o h
    obtain ⟨hns, hev⟩ := slots_evolve h
    refine ⟨fun i' hs' hst => ?_, hns⟩
    rcases hev e.id i' hs' with ⟨i, hsi, hevi⟩ | hall
    · exact hs i hsi ((hst.trans (evolve_cur hevi hb hst).1))
    · have hm : i'.stamp 0 ∈ e.stamps := by
        rw [hst]; unfold Inst.cur; exact List.mem_map_of_mem (by simp [depsOf])
      have := hb _ hm
      rw [hall 0] at this
      omega
  · exact ⟨hs, Nat.le_refl _⟩

/-- An entry once stale stays stale under every later sequence of operations. -/
theorem stale_final {c : Comp} {e : Entry} (hb : ∀ s ∈ e.stamps, s < c.nextStamp) (hs : Stale c e)
    (ops : List Op) : Stale (final c ops) e := by
  induction ops generalizing c with
  | nil => exact hs
  | cons op ops ih =>
    obtain ⟨h1, h2⟩ := stale_step hb hs op
    exact ih (fun s hm => Nat.lt_of_lt_of_le (hb s hm) h2) h1

theorem mem_cur_of_mem {i : Inst} {x y d : Nat} (hd : d ∈ depsOf i.w x y) : i.stamp d ∈ i.cur x y :=
  List.mem_map_of_mem hd

/-- After a `set`, a `write` or an `invalidate` of a dependency of an entry, or a `reset` of its
instance, the entry is stale. -/
theorem stale_after_update {c c' : Comp} {op : Op} {o : Obs} {e : Entry} (hc : c.Inv)
    (he : e ∈ c.cache)
    (hop : (∃ p v, op = .set e.id p v) ∨ (∃ v, op = .write e.id e.x e.y v) ∨
      op = .invalidate e.id e.x e.y ∨ op = .reset e.id)
    (h : transition c op = .ok (c', o)) : Stale c' e := by
  have hb := (hc.cache e he).1
  -- The live instance after the update has the stamp `c.nextStamp` at a dependency of `e`.
  have key : ∀ i', c'.slots e.id = .live i' → ∃ d ∈ depsOf i'.w e.x e.y, i'.stamp d = c.nextStamp := by
    intro i' hs'
    rcases hop with ⟨p, v, rfl⟩ | ⟨v, rfl⟩ | rfl | rfl
    · obtain ⟨i, _, h⟩ := withLive_ok h
      cases h; simp [Comp.stamped] at hs'; subst hs'
      refine ⟨p.dep, ?_, by simp [Inst.write, upd]⟩
      cases p <;> simp [depsOf, Param.dep]
    · obtain ⟨i, _, h⟩ := withLive_ok h
      split at h
      · cases h; simp [Comp.stamped] at hs'; subst hs'
        exact ⟨pixelDep i.w e.x e.y, by simp [depsOf, Inst.write], by simp [Inst.write, upd]⟩
      · cases h
    · obtain ⟨i, _, h⟩ := withLive_ok h
      split at h
      · cases h; simp [Comp.stamped] at hs'; subst hs'
        exact ⟨pixelDep i.w e.x e.y, by simp [depsOf], by simp [upd]⟩
      · cases h
    · obtain ⟨i, _, h⟩ := withLive_ok h
      split at h
      · cases h
      · cases h; simp [Comp.stamped] at hs'; subst hs'; exact ⟨0, by simp [depsOf], rfl⟩
  intro i' hs' hst
  obtain ⟨d, hd, hsd⟩ := key i' hs'
  have := hb _ (hst ▸ mem_cur_of_mem hd)
  omega

/-! ## H5: only completed, successful computations publish -/

/-- `publish` of a computation that has not completed fails with `not_completed`. -/
theorem publish_submitted {c : Comp} {id t : Nat} {i : Inst} {j : Job} (hs : c.slots id = .live i)
    (hj : i.jobs.find? (fun j => decide (j.ticket = t)) = some j) (hp : j.phase = .submitted) :
    transition c (.publish id t) = .error .notCompleted := by
  simp [transition, Comp.withLive, hs, withJob, hj, hp]

/-- `publish` of a computation that faulted fails with `step_failed`. -/
theorem publish_faulted {c : Comp} {id t : Nat} {i : Inst} {j : Job} (hs : c.slots id = .live i)
    (hj : i.jobs.find? (fun j => decide (j.ticket = t)) = some j) (hp : j.phase = .faulted) :
    transition c (.publish id t) = .error .stepFailed := by
  simp [transition, Comp.withLive, hs, withJob, hj, hp]

/-- `publish` of a completed computation one of whose dependencies changed since its submission
fails with `stale_version`. -/
theorem publish_stale {c : Comp} {id t r : Nat} {i : Inst} {j : Job} (hs : c.slots id = .live i)
    (hj : i.jobs.find? (fun j => decide (j.ticket = t)) = some j) (hp : j.phase = .completed r)
    (hst : j.stamps ≠ i.cur j.x j.y) :
    transition c (.publish id t) = .error .staleVersion := by
  simp [transition, Comp.withLive, hs, withJob, hj, hp, hst]

/-- An operation adds an entry to the cache only if it publishes a completed computation of the
instance whose stamps are current (the entry holds its result, which is the reference), or if it
is a query that missed (the entry holds the reference of the current state). -/
theorem new_entry {c c' : Comp} {op : Op} {o : Obs} {e : Entry} (hc : c.Inv)
    (h : transition c op = .ok (c', o)) (he : e ∈ c'.cache) (hn : e ∉ c.cache) :
    (∃ id t i j r, op = .publish id t ∧ o = .published t ∧ c.slots id = .live i ∧ j ∈ i.jobs ∧
      j.ticket = t ∧ j.phase = .completed r ∧ j.stamps = i.cur j.x j.y ∧
      e = ⟨id, j.x, j.y, j.prof, j.stamps, r⟩ ∧ r = ref i j.x j.y j.prof) ∨
    (∃ id x y p i, op = .query id x y p ∧ o = .value (ref i x y p) false ∧ c.slots id = .live i ∧
      e = ⟨id, x, y, p, i.cur x y, ref i x y p⟩) := by
  cases op with
  | publish id t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨j, hj, hjt, h⟩ := withJob_ok h
    cases hp : j.phase with
    | completed r =>
      simp only [hp] at h
      split at h
      · rename_i hcur
        cases h
        rcases mem_insert he with rfl | he'
        · have hji := (hc.live id i hs).2 j hj
          refine .inl ⟨id, t, i, j, r, rfl, rfl, hs, hj, hjt, hp, hcur, rfl, ?_⟩
          rw [hji.2.2.2 r hp, hji.2.2.1 hcur]; rfl
        · exact absurd he' hn
      · cases h
    | submitted => simp [hp] at h
    | faulted => simp [hp] at h
  | query id x y p =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    split at h
    · split at h
      · cases h; exact absurd he hn
      · cases h
        rcases mem_insert he with rfl | he'
        · exact .inr ⟨id, x, y, p, i, rfl, rfl, hs, rfl⟩
        · exact absurd he' hn
    · cases h
  | evict _ _ _ _ =>
    simp only [transition, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd (mem_evictKey he) hn
  | init _ _ _ =>
    simp only [transition] at h; split at h
    · cases h; exact absurd he hn
    · cases h
  | set _ _ _ => obtain ⟨_, _, h⟩ := withLive_ok h; cases h; exact absurd he hn
  | write _ _ _ _ | invalidate _ _ _ | submit _ _ _ _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h; split at h
    · cases h; exact absurd he hn
    · cases h
  | reset _ | dispose _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h; split at h
    · cases h
    · cases h; exact absurd he hn
  | complete id t ok =>
    obtain ⟨_, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> rw [hp] at h <;> try cases h
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> exact absurd he hn
  | discard _ _ =>
    obtain ⟨_, _, h⟩ := withLive_ok h
    obtain ⟨j, _, _, h⟩ := withJob_ok h
    cases hp : j.phase <;> simp only [hp, reduceCtorEq, Except.ok.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> exact absurd he hn

/-! ## H4 as one statement -/

/-- After a successful `set`, `write` or `invalidate` of a dependency of an entry stored in the
cache, or a `reset` of its instance, no later sequence of operations serves that entry: a hit for
its key, at any later point, uses an entry with other stamps. -/
theorem stale_never_served_after_update {c c' c'' : Comp} {op : Op} {o : Obs} {e : Entry}
    {v : Nat} (hc : c.Inv) (he : e ∈ c.cache)
    (hop : (∃ p v, op = .set e.id p v) ∨ (∃ v, op = .write e.id e.x e.y v) ∨
      op = .invalidate e.id e.x e.y ∨ op = .reset e.id)
    (h : transition c op = .ok (c', o)) (ops : List Op)
    (hq : transition (final c' ops) (.query e.id e.x e.y e.prof) = .ok (c'', .value v true)) :
    ∃ e', e' ∈ (final c' ops).cache ∧ e'.stamps ≠ e.stamps ∧ e'.value = v := by
  have hs := stale_after_update hc he hop h
  have hb : ∀ s ∈ e.stamps, s < c'.nextStamp := fun s hm =>
    Nat.lt_of_lt_of_le ((hc.cache e he).1 s hm) (slots_evolve h).1
  exact stale_not_served (stale_final hb hs ops) hq

end DerivedReuse

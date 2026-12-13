import LifecycleCompose.Pattern

/-!
# The reuse facet of derived-reuse (H3)

`Permits ops κ` is given by a monitor (`Mon`) that reads the operations and the results of the
reference `patRef` (never the cache): a key is `fresh` after its last fill (a successful query of
it, which recomputes in the reference, or a successful `publish` of a computation of it), and stops
being fresh at a successful `set`, `write`, `invalidate`, `reset` or `init` that touches one of its
six dependencies, or an `evict` of the key. `pend` remembers the key of each submitted
computation, from the operation and the ticket the reference observed.

`hits_permitted`: every hit of the component is permitted, from `query_hit_valid`,
`stale_after_update`, `new_entry` and the invariant `MonInv` (local): every entry whose stamps are
current has a fresh key, and the monitor knows the key of every pending computation.
`patReuse_vacuity`: on `init`, `query`, `set`, the key of the query is not permitted.
-/

namespace LifecycleCompose

open DerivedReuse

/-- A key of a derived value: instance, column, row, profile. -/
abbrev Key := Nat × Nat × Nat × Prof

/-- The monitor. -/
structure Mon where
  fresh : Key → Bool
  pend : Nat × Nat → Option (Nat × Nat × Prof)

def Mon.fill (m : Mon) (κ : Key) : Mon := { m with fresh := fun k => decide (k = κ) || m.fresh k }

def Mon.drop (m : Mon) (P : Key → Prop) [DecidablePred P] : Mon :=
  { m with fresh := fun k => !decide (P k) && m.fresh k }

/-- The monitor after an operation and its result in the reference. -/
def Mon.step (m : Mon) (op : Op) : Except Failure Obs → Mon
  | .error _ => m
  | .ok o =>
    match op with
    | .query id x y p => m.fill (id, x, y, p)
    | .submit id x y p =>
      match o with
      | .submitted t => { m with pend := fun q => if q = (id, t) then some (x, y, p) else m.pend q }
      | _ => m
    | .publish id t =>
      match m.pend (id, t) with
      | some (x, y, p) => m.fill (id, x, y, p)
      | none => m
    | .init .. =>
      match o with
      | .created id => m.drop fun k => k.1 = id
      | _ => m
    | .set id .. | .reset id => m.drop fun k => k.1 = id
    | .write id x y _ | .invalidate id x y => m.drop fun k => k.1 = id ∧ k.2.1 = x ∧ k.2.2.1 = y
    | .evict id x y p => m.drop fun k => k = (id, x, y, p)
    | .complete .. | .discard .. | .dispose _ => m

/-- The reference and the monitor after one operation. -/
def track (s : Comp × Mon) (op : Op) : Comp × Mon :=
  ((patRef.apply s.1 op).1, s.2.step op (patRef.apply s.1 op).2)

/-- The history permits a hit for `κ`: the monitor finds `κ` fresh. -/
def Permits (ops : List Op) (κ : Key) : Prop :=
  (ops.foldl track (patRef.empty, ⟨fun _ => false, fun _ => none⟩)).2.fresh κ = true

/-- The key a query answered from the cache. -/
def patHit (op : Op) : Obs → Option Key
  | .value _ true => match op with | .query id x y p => some (id, x, y, p) | _ => none
  | _ => none

/-- A key stays fresh under a step that does not touch it. -/
theorem fresh_keep {m : Mon} {op : Op} {o : Obs} {k : Key} (hk : m.fresh k = true)
    (hu : ¬ ((∃ p v, op = .set k.1 p v) ∨ (∃ v, op = .write k.1 k.2.1 k.2.2.1 v) ∨
      op = .invalidate k.1 k.2.1 k.2.2.1 ∨ op = .reset k.1))
    (hi : ∀ w hh vs, op = .init w hh vs → o ≠ .created k.1) (he : op ≠ .evict k.1 k.2.1 k.2.2.1 k.2.2.2) :
    (m.step op (.ok o)).fresh k = true := by
  obtain ⟨a, x, y, p⟩ := k
  have drop : ∀ (P : Key → Prop) [DecidablePred P], ¬ P (a, x, y, p) → (m.drop P).fresh (a, x, y, p) = true :=
    fun P _ hP => by simp [Mon.drop, hP, hk]
  cases op <;> simp only [Mon.step]
  case init w hh vs =>
    split
    · exact drop _ fun h => hi w hh vs rfl (by simp only at h; rw [h])
    · exact hk
  case submit => split <;> simp [hk]
  case publish => split <;> simp [Mon.fill, hk]
  case query => simp [Mon.fill, hk]
  case set a' p' v => exact drop _ fun h => hu (.inl ⟨p', v, by simp only at h; rw [h]⟩)
  case reset a' => exact drop _ fun h => hu (.inr (.inr (.inr (by simp only at h; rw [h]))))
  case write a' x' y' v => exact drop _ fun ⟨h1, h2, h3⟩ => hu (.inr (.inl ⟨v, by simp only at h1 h2 h3; rw [h1, h2, h3]⟩))
  case invalidate a' x' y' => exact drop _ fun ⟨h1, h2, h3⟩ => hu (.inr (.inr (.inl (by simp only at h1 h2 h3; rw [h1, h2, h3]))))
  case evict a' x' y' p' => exact drop _ fun h => he (by rw [h])
  all_goals exact hk

theorem pend_keep {m : Mon} {op : Op} {o : Obs} {q : Nat × Nat}
    (h : ∀ a x y p t, op = .submit a x y p → o = .submitted t → q ≠ (a, t)) :
    (m.step op (.ok o)).pend q = m.pend q := by
  cases op <;> simp only [Mon.step] <;> (try split) <;> try rfl
  simp only [h _ _ _ _ _ rfl rfl, ↓reduceIte]

/-- The invariant of the component `c`, the reference state `a` and the monitor `m` (local). -/
structure MonInv (c a : Comp) (m : Mon) : Prop where
  ref : a = c.dropCache
  valid : ∀ e ∈ c.cache, ∀ i, c.slots e.id = .live i → e.stamps = i.cur e.x e.y →
    m.fresh (e.id, e.x, e.y, e.prof) = true
  pend : ∀ id i, c.slots id = .live i → ∀ j ∈ i.jobs, m.pend (id, j.ticket) = some (j.x, j.y, j.prof)

theorem monInv_step {c a : Comp} {m : Mon} (hc : c.Inv) (hj : MonInv c a m) (op : Op) :
    MonInv (DerivedReuse.apply c op).1 (patRef.apply a op).1 (m.step op (patRef.apply a op).2) := by
  obtain ⟨rfl, hv, hp⟩ := hj
  have hr : patRef.step c.dropCache op = projR (transition c op) := (transition_dropCache hc op).symm
  cases h : transition c op with
  | error e =>
    have : patRef.apply c.dropCache op = (c.dropCache, .error e) := by
      simp [Lifecycle.apply, hr, h, projR] <;> rfl
    rw [this]; simp only [DerivedReuse.apply, h]; exact ⟨rfl, hv, hp⟩
  | ok r =>
    obtain ⟨c', o⟩ := r
    have : patRef.apply c.dropCache op = (c'.dropCache, .ok o.erase) := by
      simp [Lifecycle.apply, hr, h, projR] <;> rfl
    rw [this, pattern_step_apply h]
    refine ⟨rfl, fun e he i' hs' hst => ?_, fun id i' hs' j' hj' => ?_⟩
    · by_cases hn : e ∈ c.cache
      · have hb := (hc.cache e hn).1
        obtain ⟨i, hs, hcur⟩ : ∃ i, c.slots e.id = .live i ∧ e.stamps = i.cur e.x e.y := by
          rcases (slots_evolve h).2 e.id i' hs' with ⟨i, hs, hev⟩ | hall
          · exact ⟨i, hs, hst.trans (evolve_cur hev hb hst).1⟩
          · have hm : i'.stamp 0 ∈ e.stamps := by rw [hst]; exact List.mem_map_of_mem (by simp [depsOf])
            have := hb _ hm; rw [hall 0] at this; omega
        refine fresh_keep (hv e hn i hs hcur) (fun hop => stale_after_update hc hn hop h i' hs' hst)
          (fun w hh vs hop ho => ?_) (fun hop => ?_) <;> subst hop
        · simp only [transition] at h; split at h <;> cases h
          simp only [Obs.erase, Obs.created.injEq] at ho
          exact absurd (hc.live_lt hs) (by omega)
        · simp only [transition, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp [evictKey, Entry.hasKey] at he
      · rcases new_entry hc h he hn with ⟨id, t, i, j, r, rfl, rfl, hs, hj, hjt, -, -, rfl, -⟩ |
          ⟨id, x, y, p, i, rfl, rfl, hs, rfl⟩
        · simp [Mon.step, Obs.erase, ← hjt, hp id i hs j hj, Mon.fill]
        · simp [Mon.step, Mon.fill]
    · rcases (job_step h).2 id i' hs' j' hj' with ⟨i, hs, hj⟩ | ⟨x, y, p, rfl, rfl, he⟩ |
        ⟨i, j, ok, hs, hj, -, rfl, rfl⟩
      · -- `refine` unifies up to unfolding `patRef` and the pair's `snd`, where `rw` does not.
        first
          | refine (pend_keep (o := o.erase) ?_).trans (hp id i hs j' hj)
          | rw [pend_keep, hp id i hs j' hj]
        rintro a x y p t rfl ho
        have hlt := ((hc.live id i hs).2 j' hj).1
        obtain ⟨_, _, h⟩ := withLive_ok h
        split at h <;> cases h
        simp only [Obs.erase, Obs.submitted.injEq] at ho
        intro e; simp only [Prod.mk.injEq] at e; omega
      · rw [he]; simp [Mon.step, Obs.erase]
      · exact hp id i hs j hj

theorem monInv_final {c a : Comp} {m : Mon} (hc : c.Inv) (hj : MonInv c a m) (ops : List Op) :
    MonInv (DerivedReuse.final c ops) (ops.foldl track (a, m)).1 (ops.foldl track (a, m)).2 := by
  induction ops generalizing c a m with
  | nil => exact hj
  | cons op ops ih => exact ih (apply_inv hc op) (monInv_step hc hj op)

/-- A hit is a query answered from the cache, and its key is the query's. -/
theorem patHit_eq_some {op : Op} {o : Obs} {id x y : Nat} {p : Prof}
    (h : patHit op o = some (id, x, y, p)) : ∃ v, o = .value v true ∧ op = .query id x y p := by
  unfold patHit at h
  cases o <;> try simp at h
  rename_i v hit
  cases hit
  · simp at h
  · cases op <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨v, rfl, rfl⟩

/-- The reuse facet of derived-reuse. -/
def patReuse : Reuse pattern where
  Key := Key
  hit := patHit
  Permits := Permits
  hits_permitted := by
    intro ops op c' o κ h hk
    rw [pattern_final] at h
    obtain ⟨id, x, y, p⟩ := κ
    obtain ⟨v, rfl, rfl⟩ := patHit_eq_some hk
    obtain ⟨i, e, hs, he, rfl, rfl, rfl, rfl, hst, -⟩ := query_hit_valid h
    have hj := monInv_final (a := patRef.empty) (m := ⟨fun _ => false, fun _ => none⟩) empty_inv
      ⟨rfl, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ ops
    exact hj.valid e he i hs hst
  vacuity := ⟨[.init 1 1 variantValues, .query 0 0 0 .exact, .set 0 .mask 0], (0, 0, 0, .exact),
    by unfold Permits; decide⟩

end LifecycleCompose

import FailureTransitions.HeatContract

/-!
# The pattern part: no publication from a failure (H5), stale cache (H7), resource failure (H8),
device loss (H9), reset and recovery (H10), identity (H12)

Every change of the pattern part goes through `DerivedReuse.apply`; the theorems of this module
apply those of derived-reuse to the operations that the layer forwards.
-/

namespace FailureTransitions

/-! ## Lemmas on the forwarded operations -/

theorem dr_reset_cache {c c' : DerivedReuse.Comp} {id : Nat} {o : DerivedReuse.Obs}
    (h : DerivedReuse.transition c (.reset id) = .ok (c', o)) : c'.cache = c.cache := by
  obtain ⟨i, _, h⟩ := DerivedReuse.withLive_ok h
  split at h
  · cases h
  · cases h; rfl

theorem dr_dispose_cache {c c' : DerivedReuse.Comp} {id : Nat} {o : DerivedReuse.Obs}
    (h : DerivedReuse.transition c (.dispose id) = .ok (c', o)) : c'.cache = c.cache := by
  obtain ⟨i, _, h⟩ := DerivedReuse.withLive_ok h
  split at h
  · cases h
  · cases h; rfl

/-- The reinitialization or disposal of a lost pattern instance leaves the cache. -/
theorem endLost_cache {c : Comp} {id : Nat} {i : DerivedReuse.Inst} {last : DerivedReuse.Op}
    {lp : Nat → Bool} {o o' : Obs} {e : Eff} (h : endLost c id i last lp o = .ok (e, o'))
    (hl : last = .reset id ∨ last = .dispose id) :
    (DerivedReuse.final c.pat e.pops).cache = c.pat.cache := by
  obtain ⟨_, rfl, ⟨p', o''⟩, ht⟩ := endLost_ok h
  have hk := dr_completes _ (drain_completes id i) c.pat
  simp only [Comp.eff, dr_final_append, dr_apply_ok ht]
  rcases hl with rfl | rfl
  · rw [dr_reset_cache ht, hk.1]
  · rw [dr_dispose_cache ht, hk.1]

/-- A cache entry that `publish id t` adds: the value of a computation of instance `id` with
ticket `t` that completed in derived-reuse, with the current stamps. -/
def PubNew (c : Comp) (id t : Nat) (x : DerivedReuse.Entry) : Prop :=
  ∃ i j r, c.pat.slots id = .live i ∧ j ∈ i.jobs ∧ j.ticket = t ∧ j.phase = .completed r ∧
    j.stamps = i.cur j.x j.y ∧ x = ⟨id, j.x, j.y, j.prof, j.stamps, r⟩

/-- `DerivedReuse.new_entry` for one forwarded operation. -/
theorem fwd_new {c : Comp} {bop : DerivedReuse.Op} {p' : DerivedReuse.Comp} {o' : DerivedReuse.Obs}
    {x : DerivedReuse.Entry} (hc : c.pat.Inv) (ht : DerivedReuse.transition c.pat bop = .ok (p', o'))
    (hx : x ∈ (DerivedReuse.final c.pat [bop]).cache) (hn : x ∉ c.pat.cache) :
    (∃ id t, bop = .publish id t ∧ PubNew c id t x) ∨
    (∃ id xx yy p i, bop = .query id xx yy p ∧ o' = .value (DerivedReuse.ref i xx yy p) false ∧
      c.pat.slots id = .live i ∧ x = ⟨id, xx, yy, p, i.cur xx yy, DerivedReuse.ref i xx yy p⟩) := by
  rw [dr_apply_ok ht] at hx
  rcases DerivedReuse.new_entry hc ht hx hn with
    ⟨id, t, i, j, r, rfl, _, hs, hj, hjt, hjp, hst, rfl, _⟩ | ⟨id, xx, yy, p, i, rfl, ho, hs, rfl⟩
  · exact .inl ⟨id, t, rfl, i, j, r, hs, hj, hjt, hjp, hst, rfl⟩
  · exact .inr ⟨id, xx, yy, p, i, rfl, ho, hs, rfl⟩

/-- A forwarded `query` with an allocation refused: the operations `query`, then `evict` of its
key, keep no new entry. -/
theorem query_evict_cache {c p' : DerivedReuse.Comp} {id xx yy : Nat} {p : DerivedReuse.Prof}
    {v : Nat} (hc : c.Inv) (ht : DerivedReuse.transition c (.query id xx yy p) = .ok (p', .value v false))
    {x : DerivedReuse.Entry} (hx : x ∈ (DerivedReuse.final c [.query id xx yy p, .evict id xx yy p]).cache) :
    x ∈ c.cache := by
  rw [show [DerivedReuse.Op.query id xx yy p, .evict id xx yy p] = [.query id xx yy p] ++ [.evict id xx yy p]
    from rfl, dr_final_append, dr_apply_ok ht] at hx
  simp only [DerivedReuse.final, List.foldl, DerivedReuse.evict_only_cache] at hx
  have hk := (List.mem_filter.mp hx).2
  refine Classical.byContradiction fun hn => ?_
  rcases DerivedReuse.new_entry hc ht (DerivedReuse.mem_evictKey hx) hn with
    ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _, _, rfl⟩
  · cases h
  · cases h; simp [DerivedReuse.Entry.hasKey] at hk

/-- The new cache entries of a `queryValue`: only after a miss with the allocation `ok`. -/
theorem query_new {cfg : Cfg} {c : Comp} {id xx yy : Nat} {p : DerivedReuse.Prof} {pol : Policy}
    {a : Alloc} {e : Eff} {o : Obs} {x : DerivedReuse.Entry} (hc : Inv cfg c)
    (h : transition cfg c (.queryValue id xx yy p pol a) = .ok (e, o))
    (hx : x ∈ (DerivedReuse.final c.pat e.pops).cache) (hn : x ∉ c.pat.cache) :
    a = .ok ∧ ∃ i, c.pat.slots id = .live i ∧
      x = ⟨id, xx, yy, p, i.cur xx yy, DerivedReuse.ref i xx yy p⟩ := by
  unfold transition at h
  obtain ⟨_, _, _, h⟩ := patLive_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i p' o' ht
      split at h
      · cases h
        exact (hn (query_evict_cache hc.pat ht hx)).elim
      · rename_i hno
        cases h
        rcases fwd_new hc.pat ht hx hn with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, i, hb, ho, hs, rfl⟩
        · cases hb
        · cases hb
          cases a
          · exact ⟨rfl, i, hs, rfl⟩
          · exact (hno _ ho rfl).elim

/-! ## H5: no publication from a failure -/

/-- H5: an operation adds an entry to the cache only by a `publish` of a computation that
completed in derived-reuse with the current stamps, or by a `queryValue` miss with the
allocation `ok`. -/
theorem new_entry {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {x : DerivedReuse.Entry}
    (hc : Inv cfg c) (h : transition cfg c op = .ok (e, o)) (hx : x ∈ (c.run cfg.P e).pat.cache)
    (hn : x ∉ c.pat.cache) :
    (∃ id t, op = .publish id t ∧ PubNew c id t x) ∨
    (∃ id xx yy p pol i, op = .queryValue id xx yy p pol .ok ∧ c.pat.slots id = .live i ∧
      x = ⟨id, xx, yy, p, i.cur xx yy, DerivedReuse.ref i xx yy p⟩) := by
  simp only [Comp.run] at hx
  cases op
  case queryValue id xx yy p pol a =>
    obtain ⟨rfl, i, hs, rfl⟩ := query_new hc h hx hn
    exact .inr ⟨id, xx, yy, p, pol, i, rfl, hs, rfl⟩
  all_goals unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h
       exact (hn (by simpa [Comp.eff, DerivedReuse.final] using hx)).elim)
    | (cases h; exact (hn (by simpa [Comp.eff, DerivedReuse.final] using hx)).elim)
    | (obtain ⟨p', o', ht, rfl, rfl⟩ := fwdPat_ok h; simp only [Comp.eff] at hx
       rcases fwd_new hc.pat ht hx hn with ⟨_, _, hb, hp⟩ | ⟨_, _, _, _, _, hb, _⟩ <;> cases hb
       all_goals exact .inl ⟨_, _, rfl, hp⟩)
    | (exact (hn (by rw [← endLost_cache h (by simp)]; exact hx)).elim)
    | (cases h; simp only [Comp.eff] at hx
       rcases fwd_new hc.pat (by assumption) hx hn with ⟨_, _, hb, _⟩ | ⟨_, _, _, _, _, hb, _⟩ <;> cases hb; done)

theorem find_replaceJob {t : Nat} {j' : DerivedReuse.Job} (hj' : j'.ticket = t) :
    ∀ (jobs : List DerivedReuse.Job), (∃ a ∈ jobs, a.ticket = t) →
      (DerivedReuse.replaceJob jobs t j').find? (fun j => decide (j.ticket = t)) = some j'
  | [], ⟨_, ha, _⟩ => by cases ha
  | a :: as, ⟨b, hb, hbt⟩ => by
    by_cases hat : a.ticket = t
    · simp [DerivedReuse.replaceJob, hat, hj']
    · have hb' : b ∈ as := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hat hbt).elim
        · exact hb
      have ih := find_replaceJob hj' as ⟨b, hb', hbt⟩
      simp only [DerivedReuse.replaceJob] at ih
      simp [DerivedReuse.replaceJob, hat, ih]

/-- H5: a pattern computation that the layer completed with `retry r`, `r > R`, or with
`fault j`, is faulted in derived-reuse: its `publish` fails with `step_failed`
(`DerivedReuse.publish_faulted`). -/
theorem publish_after_failure {cfg : Cfg} {c : Comp} {id t : Nat} {inj : Inj} {e : Eff} {o : Obs}
    (h : transition cfg c (.completeValue id t inj) = .ok (e, o)) (hg : inj.good cfg.R = false) :
    o = .failed t 0 (failCause inj) ∧
      transition cfg (c.run cfg.P e) (.publish id t) = .error (.pattern .stepFailed) := by
  unfold transition at h
  obtain ⟨i, hs, hl, h⟩ := patLive_ok h
  split at h
  · cases h
  · rename_i r ht
    cases h
    rw [hg] at ht ⊢
    refine ⟨rfl, ?_⟩
    obtain ⟨i', hs', h1⟩ := DerivedReuse.withLive_ok ht
    rw [hs] at hs'; cases hs'
    obtain ⟨j, hj, hjt, h2⟩ := DerivedReuse.withJob_ok h1
    split at h2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h2
      cases h2
      have hf := find_replaceJob (j' := ⟨j.ticket, j.x, j.y, j.prof, j.stamps, j.vals, .faulted⟩) hjt
        i.jobs ⟨j, hj, hjt⟩
      have hp := DerivedReuse.publish_faulted (id := id) (t := t) (c := c.pat.set id (.live { i with
        jobs := DerivedReuse.replaceJob i.jobs t ⟨j.ticket, j.x, j.y, j.prof, j.stamps, j.vals, .faulted⟩ }))
        (i := { i with
        jobs := DerivedReuse.replaceJob i.jobs t ⟨j.ticket, j.x, j.y, j.prof, j.stamps, j.vals, .faulted⟩ })
        (by simp [DerivedReuse.Comp.set]) hf rfl
      simp [transition, Comp.patLive, Comp.run, Comp.eff, DerivedReuse.final, DerivedReuse.apply, ht,
        DerivedReuse.Comp.set, hl, fwdPat]
      simp only [DerivedReuse.Comp.set] at hp
      rw [hp]
    · cases h2

/-! ## H7: stale cache -/

/-- H7: under the policy `fail`, a `queryValue` that finds an entry of its key whose stamps are not
the current ones fails with `stale_cache` (and so changes nothing). -/
theorem stale_fails {cfg : Cfg} {c : Comp} {id x y : Nat} {p : DerivedReuse.Prof} {a : Alloc}
    {i : DerivedReuse.Inst} (hs : c.pat.slots id = .live i) (hl : c.lostP id = false)
    (hst : staleEntry c.pat.cache id x y p (i.cur x y) = true) :
    transition cfg c (.queryValue id x y p .fail a) = .error .staleCache := by
  simp [transition, Comp.patLive, hs, hl, hst]

/-- H7, H8: under both policies and both allocations, a `queryValue` that succeeds answers
`DerivedReuse.ref` of the current state of the instance (`DerivedReuse.query_value`). -/
theorem query_ref {cfg : Cfg} {c : Comp} {id x y : Nat} {p : DerivedReuse.Prof} {pol : Policy}
    {a : Alloc} {e : Eff} {o : Obs} (hc : Inv cfg c)
    (h : transition cfg c (.queryValue id x y p pol a) = .ok (e, o)) :
    ∃ i v hit, c.pat.slots id = .live i ∧ o = .pattern (.value v hit) ∧ v = DerivedReuse.ref i x y p := by
  unfold transition at h
  obtain ⟨_, _, _, h⟩ := patLive_ok h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i p' o' ht
      obtain ⟨i, v, hit, hs, _, rfl, hv⟩ := DerivedReuse.query_value hc.pat ht
      split at h <;> (cases h; exact ⟨i, v, hit, hs, rfl, hv⟩)

/-- H7: under both policies, a hit of a `queryValue` never serves a stale entry: it serves an
entry with other stamps (`DerivedReuse.stale_not_served`). -/
theorem stale_not_served {cfg : Cfg} {c : Comp} {ent : DerivedReuse.Entry} {pol : Policy} {a : Alloc}
    {e : Eff} {v : Nat} (hs : DerivedReuse.Stale c.pat ent)
    (h : transition cfg c (.queryValue ent.id ent.x ent.y ent.prof pol a) = .ok (e, .pattern (.value v true))) :
    ∃ e', e' ∈ c.pat.cache ∧ e'.stamps ≠ ent.stamps ∧ e'.value = v := by
  obtain ⟨_, _, _, _, _, _, _, hop, hq⟩ := value_of_queryValue h
  cases hop
  exact DerivedReuse.stale_not_served hs hq

/-! ## H8: resource failure -/

/-- The operations whose allocation is refused. -/
def Op.refused : Op → Bool
  | .initHeat _ .resource | .submitStep _ _ _ .resource | .reinitHeat _ .resource
  | .initPattern _ _ _ .resource | .submitValue _ _ _ _ .resource | .reinitPattern _ .resource => true
  | _ => false

/-- H8: an operation whose allocation is refused fails (with `out_of_memory`, or an earlier
failure) and leaves the component unchanged: no instance, no job, no ticket, still lost. -/
theorem refused_unchanged {cfg : Cfg} {c : Comp} {op : Op} (hr : op.refused = true) :
    (apply cfg c op).1 = c ∧ ∃ f, (apply cfg c op).2 = .error f := by
  have : ∃ f, transition cfg c op = .error f := by
    cases op <;> simp only [Op.refused] at hr <;> (try split at hr) <;> (try cases hr)
    all_goals unfold transition
    all_goals simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny]
    all_goals repeat' split
    all_goals first | exact ⟨_, rfl⟩ | (exfalso; simp_all)
  obtain ⟨f, hf⟩ := this
  exact ⟨by simp [apply, hf], f, by simp [apply, hf]⟩

/-- H8: a `queryValue` with the allocation `resource` gives the same result as with `ok`, and the
same component but the cache; the cache keeps no new entry. -/
theorem query_resource {cfg : Cfg} {c : Comp} {id x y : Nat} {p : DerivedReuse.Prof} {pol : Policy}
    (hc : Inv cfg c) :
    let r := apply cfg c (.queryValue id x y p pol .resource)
    let k := apply cfg c (.queryValue id x y p pol .ok)
    r.2 = k.2 ∧ r.1.pat.dropCache = k.1.pat.dropCache ∧ r.1.heat = k.1.heat ∧ r.1.jobs = k.1.jobs ∧
      r.1.lostH = k.1.lostH ∧ r.1.lostP = k.1.lostP ∧ (∀ x ∈ r.1.pat.cache, x ∈ c.pat.cache) := by
  intro r k
  unfold r k
  cases hs : c.pat.slots id with
  | fresh => simp [apply, transition, Comp.patLive, hs]
  | disposed => simp [apply, transition, Comp.patLive, hs]
  | live i =>
    cases hl : c.lostP id
    · by_cases hst : pol = .fail ∧ staleEntry c.pat.cache id x y p (i.cur x y) = true
      · simp [apply, transition, Comp.patLive, hs, hl, hst]
      · cases ht : DerivedReuse.transition c.pat (.query id x y p) with
        | error f => simp [apply, transition, Comp.patLive, hs, hl, hst, ht]
        | ok q =>
          obtain ⟨p', o'⟩ := q
          have hp : DerivedReuse.final c.pat [.query id x y p] = p' := dr_apply_ok ht
          have hsame : ∀ z ∈ p'.cache, z ∈ c.pat.cache ∨ o' = .value (DerivedReuse.ref i x y p) false := by
            intro z hz
            refine (Classical.em (z ∈ c.pat.cache)).elim .inl fun hn => .inr ?_
            rcases DerivedReuse.new_entry hc.pat ht hz hn with
              ⟨_, _, _, _, _, hb, _⟩ | ⟨_, _, _, _, i', hb, ho, hs', _⟩
            · cases hb
            · cases hb; rw [hs] at hs'; cases hs'; exact ho
          have hk : apply cfg c (.queryValue id x y p pol .ok) =
              (c.run cfg.P (c.eff [] [.query id x y p]), .ok (.pattern o')) := by
            simp [apply, transition, Comp.patLive, hs, hl, hst, ht]
          have hkc : (c.run cfg.P (c.eff [] [.query id x y p])).pat = p' := hp
          rcases o' with _ | _ | _ | ⟨v, _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _
          all_goals first
            | (have hr : apply cfg c (.queryValue id x y p pol .resource) =
                  (c.run cfg.P (c.eff [] [.query id x y p, .evict id x y p]),
                    .ok (.pattern (.value v false))) := by
                 simp [apply, transition, Comp.patLive, hs, hl, hst, ht]
               rw [hr, hk, hkc]
               refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, fun z hz => query_evict_cache hc.pat ht hz⟩
               have he : DerivedReuse.final c.pat [.query id x y p, .evict id x y p] =
                   { p' with cache := DerivedReuse.evictKey p'.cache id x y p } := by
                 rw [show [DerivedReuse.Op.query id x y p, .evict id x y p] =
                   [.query id x y p] ++ [.evict id x y p] from rfl, dr_final_append, dr_apply_ok ht]
                 rfl
               show (DerivedReuse.final c.pat [.query id x y p, .evict id x y p]).dropCache = p'.dropCache
               rw [he]
               rfl)
            | (have hr : apply cfg c (.queryValue id x y p pol .resource) =
                  apply cfg c (.queryValue id x y p pol .ok) := by
                 simp [apply, transition, Comp.patLive, hs, hl, hst, ht]
               rw [hr, hk]
               exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun z hz => (hsame z (hkc ▸ hz)).resolve_right (by simp)⟩)
    · simp [apply, transition, Comp.patLive, hs, hl]

end FailureTransitions

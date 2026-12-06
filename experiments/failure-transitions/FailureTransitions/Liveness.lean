import FailureTransitions.Loss

/-!
# The full invariant of H1: jobs and lost instances refer to live instances

`Inv` (`FailureTransitions.Invariant`) carries what the other theorems use. `FullInv` adds the
remaining clauses of H1 of PREREGISTRATION.md: every heat job has at most `K` steps, and heat jobs
and the lost sets of both parts name live instances only. `prefix_fullInv`: it holds after every
prefix of every sequence from the empty component.
-/

namespace FailureTransitions

structure FullInv (cfg : Cfg) (c : Comp) : Prop where
  core : Inv cfg c
  jobKmax : ∀ id j, c.jobs id = some j → j.k ≤ cfg.K
  jobsLive : ∀ id j, c.jobs id = some j → liveH c.heat.slots id = true
  lostHLive : ∀ id, c.lostH id = true → liveH c.heat.slots id = true
  lostPLive : ∀ id, c.lostP id = true → liveP c.pat.slots id = true

/-! ## The fields of an effect -/

theorem eff_jobs {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs}
    (h : transition cfg c op = .ok (e, o)) :
    ∀ id j, e.jobs id = some j → (∃ j0, c.jobs id = some j0 ∧ j.k = j0.k) ∨
      (1 ≤ j.k ∧ j.k ≤ cfg.K ∧ liveH c.heat.slots id = true) := by
  cases op <;> unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h)
    | (cases h)
  all_goals intro id' j' hj'
  all_goals simp only [Comp.eff, upd] at hj'
  all_goals first
    | exact .inl ⟨j', hj', rfl⟩
    | (simp at hj'; done)
    | (split at hj'
       · rename_i he; subst he; cases hj'
         all_goals first
           | exact .inl ⟨_, by assumption, by rfl⟩
           | exact .inr ⟨by simp only; omega, by simp only; omega, by simp [liveH, *]⟩
       · exact .inl ⟨j', hj', rfl⟩)

/-- The tactic shape of the lemmas below: every leaf of `transition`. -/
theorem eff_lostH {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs}
    (h : transition cfg c op = .ok (e, o)) :
    ∀ id, e.lostH id = true → c.lostH id = true ∨ liveH c.heat.slots id = true := by
  cases op <;> unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h)
    | (cases h)
  all_goals intro id' h'
  all_goals simp only [Comp.eff, upd] at h'
  all_goals first
    | exact .inl h'
    | (simpa [Bool.or_eq_true] using h')
    | (split at h' <;> simp_all)

theorem eff_lostP {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs}
    (h : transition cfg c op = .ok (e, o)) :
    ∀ id, e.lostP id = true → c.lostP id = true ∨ liveP c.pat.slots id = true := by
  cases op <;> unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h)
    | (cases h)
  all_goals intro id' h'
  all_goals simp only [Comp.eff, upd] at h'
  all_goals first
    | exact .inl h'
    | (simpa [Bool.or_eq_true] using h')
    | (split at h' <;> simp_all)

theorem disposeHeat_eff {cfg : Cfg} {c : Comp} {id : Nat} {e : Eff} {o : Obs}
    (h : transition cfg c (.disposeHeat id) = .ok (e, o)) : e.jobs id = none ∧ e.lostH id = false := by
  unfold transition at h
  obtain ⟨_, _, h⟩ := heatAny_ok h
  split at h
  · cases h
  · obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h
    simp [upd]

theorem disposePat_eff {cfg : Cfg} {c : Comp} {id : Nat} {e : Eff} {o : Obs}
    (h : transition cfg c (.disposePattern id) = .ok (e, o)) : e.lostP id = false := by
  unfold transition at h
  obtain ⟨_, _, h⟩ := patAny_ok h
  split at h
  · obtain ⟨_, rfl, _⟩ := endLost_ok h
    simp [upd]
  · rename_i hl
    obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h
    simpa [Comp.eff] using hl

/-! ## Live slots stay live -/

theorem heat_live_keep {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {id : Nat}
    (hc : Inv cfg c) (h : transition cfg c op = .ok (e, o)) (hl : liveH c.heat.slots id = true)
    (hd : op ≠ .disposeHeat id) : liveH (StatefulLifecycle.final cfg.P c.heat e.hops).slots id = true := by
  obtain ⟨i, hs⟩ : ∃ i, c.heat.slots id = .live i := by
    unfold liveH at hl; split at hl <;> simp_all
  have hne : id ≠ c.heat.count := Nat.ne_of_lt (hc.heat.live_lt hs)
  rcases heat_step hc h with hf | ⟨u, _, hf⟩ | ⟨id', _, _, _, _, _, _, _, _, _, _, _, _, hf⟩ |
    ⟨id', _, _, _, _, hf⟩ | ⟨id', _, rfl, _, hf⟩
  · rw [hf]; exact hl
  · rw [hf]; simp [StatefulLifecycle.Comp.set, liveH, hne, hs]
  · rw [hf]; by_cases hid : id = id' <;> simp [StatefulLifecycle.Comp.set, liveH, hid, hs]
  · rw [hf]; by_cases hid : id = id' <;> simp [StatefulLifecycle.Comp.set, liveH, hid, hs]
  · rw [hf]
    have : id ≠ id' := fun he => hd (by rw [he])
    simp [StatefulLifecycle.Comp.set, liveH, this, hs]

theorem liveP_upd (f : Nat → DerivedReuse.Slot) (a b : Nat) (s : DerivedReuse.Slot) :
    liveP (fun j => if j = a then s else f j) b = if b = a then liveP (fun _ => s) b else liveP f b := by
  unfold liveP; by_cases h : b = a <;> simp [h]

@[simp] theorem liveP_const_live (x : DerivedReuse.Inst) (b : Nat) :
    liveP (fun _ => .live x) b = true := rfl

@[simp] theorem liveP_const_disposed (b : Nat) : liveP (fun _ => .disposed) b = false := rfl

theorem dr_live_keep {c c' : DerivedReuse.Comp} {bop : DerivedReuse.Op} {o : DerivedReuse.Obs}
    {b : Nat} (hc : c.Inv) (h : DerivedReuse.transition c bop = .ok (c', o))
    (hl : liveP c.slots b = true) (hd : bop ≠ .dispose b) : liveP c'.slots b = true := by
  obtain ⟨i, hs⟩ : ∃ i, c.slots b = .live i := by
    unfold liveP at hl; split at hl <;> simp_all
  have hne : b ≠ c.count := fun he => by
    have := (hc.fresh b).2 (by omega); rw [hs] at this; cases this
  cases bop <;> simp only [DerivedReuse.transition, DerivedReuse.Comp.withLive, DerivedReuse.withJob] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h
       simp only [DerivedReuse.Comp.set, DerivedReuse.Comp.stamped, liveP_upd]
       split <;> simp_all)
    | (cases h; simp_all [liveP])

theorem dr_final_live_keep {b : Nat} :
    ∀ (ops : List DerivedReuse.Op) (c : DerivedReuse.Comp), c.Inv → liveP c.slots b = true →
      (∀ op ∈ ops, op ≠ .dispose b) → liveP (DerivedReuse.final c ops).slots b = true
  | [], _, _, hl, _ => hl
  | op :: ops, c, hc, hl, hd => by
    show liveP (DerivedReuse.final (DerivedReuse.apply c op).1 ops).slots b = true
    refine dr_final_live_keep ops _ (DerivedReuse.apply_inv hc op) ?_ (fun o ho => hd o (List.mem_cons_of_mem _ ho))
    unfold DerivedReuse.apply
    split
    · exact dr_live_keep hc (by assumption) hl (hd op (by simp))
    · exact hl

theorem pops_no_dispose {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {b : Nat}
    (h : transition cfg c op = .ok (e, o)) (hb : op ≠ .disposePattern b) :
    ∀ bop ∈ e.pops, bop ≠ .dispose b := by
  cases op <;> unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h)
    | (cases h)
  all_goals intro bop hm
  all_goals simp [Comp.eff, drain] at hm
  all_goals first
    | (simp_all; done)
    | (rcases hm with ⟨_, _, rfl⟩ | rfl <;> simp_all)
    | (rcases hm with rfl | rfl <;> simp_all)

theorem pat_live_keep {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {id : Nat}
    (hc : Inv cfg c) (h : transition cfg c op = .ok (e, o)) (hl : liveP c.pat.slots id = true)
    (hd : op ≠ .disposePattern id) : liveP (DerivedReuse.final c.pat e.pops).slots id = true :=
  dr_final_live_keep _ _ hc.pat hl (pops_no_dispose h hd)

/-! ## Preservation -/

theorem transition_fullInv {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} (hc : FullInv cfg c)
    (h : transition cfg c op = .ok (e, o)) : FullInv cfg (c.run cfg.P e) := by
  refine ⟨transition_inv hc.core h, fun id j hj => ?_, fun id j hj => ?_, fun id hl => ?_, fun id hl => ?_⟩
  · rcases eff_jobs h id j hj with ⟨j0, hj0, hk⟩ | ⟨_, hk, _⟩
    · rw [hk]; exact hc.jobKmax id j0 hj0
    · exact hk
  · have hd : op ≠ .disposeHeat id := by
      rintro rfl; have := (disposeHeat_eff h).1; simp_all [Comp.run]
    rcases eff_jobs h id j hj with ⟨j0, hj0, _⟩ | ⟨_, _, hl⟩
    · exact heat_live_keep hc.core h (hc.jobsLive id j0 hj0) hd
    · exact heat_live_keep hc.core h hl hd
  · have hd : op ≠ .disposeHeat id := by
      rintro rfl; have := (disposeHeat_eff h).2; simp_all [Comp.run]
    rcases eff_lostH h id hl with hl' | hl'
    · exact heat_live_keep hc.core h (hc.lostHLive id hl') hd
    · exact heat_live_keep hc.core h hl' hd
  · have hd : op ≠ .disposePattern id := by
      rintro rfl; have := disposePat_eff h; simp_all [Comp.run]
    rcases eff_lostP h id hl with hl' | hl'
    · exact pat_live_keep hc.core h (hc.lostPLive id hl') hd
    · exact pat_live_keep hc.core h hl' hd

theorem empty_fullInv (cfg : Cfg) : FullInv cfg Comp.empty :=
  ⟨empty_inv cfg, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h)⟩

theorem apply_fullInv {cfg : Cfg} {c : Comp} (hc : FullInv cfg c) (op : Op) :
    FullInv cfg (apply cfg c op).1 := by
  unfold apply
  split
  · exact transition_fullInv hc (by assumption)
  · exact hc

theorem final_fullInv {cfg : Cfg} {c : Comp} (hc : FullInv cfg c) (ops : List Op) :
    FullInv cfg (final cfg c ops) := by
  induction ops generalizing c with
  | nil => exact hc
  | cons op ops ih => exact ih (apply_fullInv hc op)

/-- H1: the full invariant holds after every prefix of every sequence from the empty component. -/
theorem prefix_fullInv (cfg : Cfg) (ops : List Op) (k : Nat) :
    FullInv cfg (final cfg Comp.empty (ops.take k)) :=
  final_fullInv (empty_fullInv cfg) _

end FailureTransitions

namespace FailureTransitions

/-! ## H5: a computation completes in derived-reuse only from a good injection -/

/-- The layer applies `complete id t true` of derived-reuse only for `completeValue id t inj`
with `inj` good (`ok`, or `retry r` with `r ≤ R`). -/
theorem complete_true_only {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {id t : Nat}
    (h : transition cfg c op = .ok (e, o)) (hm : DerivedReuse.Op.complete id t true ∈ e.pops) :
    ∃ inj, op = .completeValue id t inj ∧ inj.good cfg.R = true := by
  cases op <;> unfold transition at h <;>
    simp only [Comp.patLive, Comp.patAny, Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h)
    | (cases h)
  all_goals simp [Comp.eff, drain] at hm
  all_goals first
    | (obtain ⟨rfl, rfl, hg⟩ := hm; exact ⟨_, rfl, hg⟩)
    | (rcases hm with ⟨_, _, _, _, h⟩ | h <;> simp_all)
    | simp_all

/-- In derived-reuse, a computation is completed after an operation only if it was completed
before, or the operation is `complete b t true` of its instance. -/
theorem dr_completed_only {c c' : DerivedReuse.Comp} {bop : DerivedReuse.Op} {o : DerivedReuse.Obs}
    {b : Nat} {i' : DerivedReuse.Inst} {j : DerivedReuse.Job} {r : Nat}
    (h : DerivedReuse.transition c bop = .ok (c', o)) (hs' : c'.slots b = .live i') (hj : j ∈ i'.jobs)
    (hp : j.phase = .completed r) :
    (∃ i, c.slots b = .live i ∧ j ∈ i.jobs) ∨ ∃ t, bop = .complete b t true := by
  cases bop <;> simp only [DerivedReuse.transition, DerivedReuse.Comp.withLive, DerivedReuse.withJob] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl ⟨i', hs', hj⟩)
    | (cases h
       simp only [DerivedReuse.Comp.set, DerivedReuse.Comp.stamped] at hs'
       split at hs'
       · subst_vars
         cases hs'
         all_goals first
           | (simp at hj; done)
           | exact .inl ⟨_, by assumption, by simpa [DerivedReuse.Inst.write] using hj⟩
           | (rcases List.mem_cons.mp hj with rfl | hj
              · simp at hp
              · exact .inl ⟨_, by assumption, hj⟩)
           | exact .inl ⟨_, by assumption, DerivedReuse.mem_dropJob hj⟩
           | (rcases DerivedReuse.mem_replaceJob hj with rfl | hj
              · first | exact .inr ⟨_, rfl⟩ | simp at hp
              · exact .inl ⟨_, by assumption, hj⟩)
           | exact .inl ⟨_, by assumption, hj⟩
       · exact .inl ⟨i', hs', hj⟩)

theorem dr_final_completed_only {b r : Nat} {j : DerivedReuse.Job} :
    ∀ (ops : List DerivedReuse.Op) (c : DerivedReuse.Comp) (i' : DerivedReuse.Inst),
      (DerivedReuse.final c ops).slots b = .live i' → j ∈ i'.jobs → j.phase = .completed r →
      (∃ i, c.slots b = .live i ∧ j ∈ i.jobs) ∨ ∃ t, DerivedReuse.Op.complete b t true ∈ ops
  | [], _, i', hs, hj, _ => .inl ⟨i', hs, hj⟩
  | op :: ops, c, i', hs, hj, hp => by
    rcases dr_final_completed_only ops (DerivedReuse.apply c op).1 i' hs hj hp with
      ⟨i1, hs1, hj1⟩ | ⟨t, ht⟩
    · unfold DerivedReuse.apply at hs1
      split at hs1
      · rcases dr_completed_only (by assumption) hs1 hj1 hp with h1 | ⟨t, rfl⟩
        · exact .inl h1
        · exact .inr ⟨t, by simp⟩
      · exact .inl ⟨i1, hs1, hj1⟩
    · exact .inr ⟨t, List.mem_cons_of_mem _ ht⟩

/-- H5: after an operation, a pattern computation is completed in derived-reuse only if it was
completed before, or the operation is `completeValue` of its instance with a good injection (`ok`,
or `retry r` with `r ≤ R`). With `new_entry`, a `publish` adds an entry only for such a
computation. -/
theorem completed_only_good {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {b r : Nat}
    {i' : DerivedReuse.Inst} {j : DerivedReuse.Job} (h : transition cfg c op = .ok (e, o))
    (hs : (c.run cfg.P e).pat.slots b = .live i') (hj : j ∈ i'.jobs) (hp : j.phase = .completed r) :
    (∃ i, c.pat.slots b = .live i ∧ j ∈ i.jobs) ∨
      ∃ t inj, op = .completeValue b t inj ∧ inj.good cfg.R = true := by
  rcases dr_final_completed_only e.pops c.pat i' hs hj hp with h1 | ⟨t, ht⟩
  · exact .inl h1
  · obtain ⟨inj, rfl, hg⟩ := complete_true_only h ht
    exact .inr ⟨t, inj, rfl, hg⟩

end FailureTransitions

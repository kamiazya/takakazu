import FailureTransitions.PatContract

/-!
# Identity on the pattern part (H12), reset and recovery of a pattern instance (H10), device loss
over sequences (H9)
-/

namespace FailureTransitions

/-! ## H12: instance identity on the pattern part -/

theorem patTarget_op {op : Op} {a : Nat} (ht : op.patTarget = some a) : op.isHeat = false ∧ op ≠ .lose := by
  cases op <;> simp_all [Op.patTarget, Op.isHeat]

theorem dr_query_evict_frame {c : DerivedReuse.Comp} {a b x y : Nat} {p : DerivedReuse.Prof} (hb : b ≠ a) :
    (DerivedReuse.final c [.query a x y p, .evict a x y p]).slots b = c.slots b := by
  rw [show [DerivedReuse.Op.query a x y p, .evict a x y p] = [.query a x y p] ++ [.evict a x y p] from rfl,
    dr_final_append]
  show (DerivedReuse.apply (DerivedReuse.final c [.query a x y p]) (.evict a x y p)).1.slots b = c.slots b
  rw [DerivedReuse.evict_only_cache]
  exact dr_final_frame hb _ _ (by simp [DerivedReuse.Op.target])

/-- An operation that names pattern instance `a` applies to the pattern part only operations
that leave every other slot, and sets the loss flag of `a` at most. -/
theorem pops_frame {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} {a b : Nat}
    (h : transition cfg c op = .ok (e, o)) (ht : op.patTarget = some a) (hb : b ≠ a) :
    (DerivedReuse.final c.pat e.pops).slots b = c.pat.slots b ∧ e.lostP b = c.lostP b := by
  cases op <;> simp only [Op.patTarget, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
    unfold transition at h <;> simp only [Comp.patLive, Comp.patAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h
       exact ⟨dr_final_frame hb _ _ (by simp [Comp.eff, DerivedReuse.Op.target]), rfl⟩)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h
       refine ⟨dr_final_frame hb _ _ ?_, by simp [upd, hb]⟩
       intro op hop
       rcases List.mem_append.mp hop with hop | hop
       · exact drain_target _ _ op hop
       · simp at hop; subst hop; rfl)
    | (cases h; exact ⟨dr_query_evict_frame hb, rfl⟩)
    | (cases h; exact ⟨dr_final_frame hb _ _ (by simp [Comp.eff, DerivedReuse.Op.target]), rfl⟩)

/-- H12: an operation that names pattern instance `a` leaves every other pattern slot and its loss
flag, and the whole heat part, its jobs and its loss flags, unchanged. (The cache is shared; an
operation changes only entries of its own key, as in derived-reuse.) -/
theorem pat_frame {cfg : Cfg} {c : Comp} {op : Op} {a b : Nat} (ht : op.patTarget = some a) (hb : b ≠ a) :
    let c' := (apply cfg c op).1
    c'.pat.slots b = c.pat.slots b ∧ c'.lostP b = c.lostP b ∧ c'.heat = c.heat ∧ c'.jobs = c.jobs ∧
      c'.lostH = c.lostH := by
  intro c'
  unfold c' apply
  split
  · rename_i e o h
    obtain ⟨hp, hl⟩ := patTarget_op ht
    obtain ⟨hh, _, _, hk⟩ := pat_op_eff hp h
    obtain ⟨hj, hlh⟩ := hk hl
    obtain ⟨h1, h2⟩ := pops_frame h ht hb
    exact ⟨h1, h2, by simp [Comp.run, hh, StatefulLifecycle.final], hj, hlh⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## H10: reset and recovery of a pattern instance -/

/-- A `queryValue` that succeeds on a live pattern instance answers `ref` of it. -/
theorem answers_ref {cfg : Cfg} {c : Comp} {id x y : Nat} {p : DerivedReuse.Prof} {pol : Policy}
    {a : Alloc} {e : Eff} {v : Nat} {hit : Bool} {i : DerivedReuse.Inst} (hc : Inv cfg c)
    (hs : c.pat.slots id = .live i)
    (h : transition cfg c (.queryValue id x y p pol a) = .ok (e, .pattern (.value v hit))) :
    v = DerivedReuse.ref i x y p := by
  obtain ⟨i', v', hit', hs', ho, hv⟩ := query_ref hc h
  rw [hs] at hs'; cases hs'; cases ho; exact hv

/-- The instance after `reset` of derived-reuse: its initial values, no computation. -/
theorem dr_reset_slot {c c' : DerivedReuse.Comp} {id : Nat} {i : DerivedReuse.Inst} {o : DerivedReuse.Obs}
    (hs : c.slots id = .live i) (h : DerivedReuse.transition c (.reset id) = .ok (c', o)) :
    ∃ i', c'.slots id = .live i' ∧ i'.jobs = [] ∧ i'.val = i.init ∧ i'.init = i.init ∧ i'.w = i.w ∧
      i'.h = i.h := by
  obtain ⟨i₁, hs₁, h⟩ := DerivedReuse.withLive_ok h
  rw [hs] at hs₁; cases hs₁
  split at h
  · cases h
  · cases h
    exact ⟨{ i with val := i.init, stamp := fun _ => c.nextStamp, jobs := [] },
      by simp [DerivedReuse.Comp.stamped, DerivedReuse.Comp.set], rfl, rfl, rfl, rfl, rfl⟩

/-- H10: after a successful `resetPattern`, the instance has no computation, holds its initial
values, and every `queryValue` of it answers `ref` of that state. -/
theorem reset_restores_pat {cfg : Cfg} {c : Comp} {id : Nat} {e : Eff} {o : Obs} (hc : Inv cfg c)
    (h : transition cfg c (.resetPattern id) = .ok (e, o)) :
    ∃ i i', c.pat.slots id = .live i ∧ (c.run cfg.P e).pat.slots id = .live i' ∧ i'.jobs = [] ∧
      i'.val = i.init ∧ i'.init = i.init ∧ i'.w = i.w ∧ i'.h = i.h ∧ (c.run cfg.P e).lostP id = false ∧
      ∀ x y p pol a e' v hit, transition cfg (c.run cfg.P e) (.queryValue id x y p pol a) =
        .ok (e', .pattern (.value v hit)) → v = DerivedReuse.ref i' x y p := by
  have hinv : Inv cfg (c.run cfg.P e) := by
    have := apply_inv hc (.resetPattern id); rwa [apply_of_ok h] at this
  unfold transition at h
  obtain ⟨i, hs, hl, h⟩ := patLive_ok h
  obtain ⟨p', o', ht, rfl, rfl⟩ := fwdPat_ok h
  obtain ⟨i', hs', hj, hv, hi, hw, hh⟩ := dr_reset_slot hs ht
  have hs'' : (c.run cfg.P (c.eff [] [.reset id])).pat.slots id = .live i' := by
    simp only [Comp.run, Comp.eff, dr_apply_ok ht, hs']
  exact ⟨i, i', hs, hs'', hj, hv, hi, hw, hh, hl, fun _ _ _ _ _ _ _ _ hq => answers_ref hinv hs'' hq⟩

/-- The reinitialization of a lost pattern instance: the operations it applies to derived-reuse. -/
theorem reinit_pat_ok {cfg : Cfg} {c : Comp} {id : Nat} {a : Alloc} {e : Eff} {o : Obs}
    (h : transition cfg c (.reinitPattern id a) = .ok (e, o)) :
    ∃ i r, c.pat.slots id = .live i ∧ c.lostP id = true ∧ a = .ok ∧ o = .reinitialized ∧
      e = { c.eff [] (drain id i ++ [.reset id]) with lostP := upd c.lostP id false } ∧
      DerivedReuse.transition (DerivedReuse.final c.pat (drain id i)) (.reset id) = .ok r := by
  unfold transition at h
  obtain ⟨i, hs, h⟩ := patAny_ok h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · obtain ⟨rfl, rfl, r, ht⟩ := endLost_ok h
      exact ⟨i, r, hs, by simpa using hl, rfl, rfl, rfl, ht⟩

/-- H10: after a successful `reinitPattern`, the instance is not lost, has no computation, holds
its initial values, and every `queryValue` of it answers `ref` of that state. -/
theorem reinit_restores_pat {cfg : Cfg} {c : Comp} {id : Nat} {a : Alloc} {e : Eff} {o : Obs}
    (hc : Inv cfg c) (h : transition cfg c (.reinitPattern id a) = .ok (e, o)) :
    c.lostP id = true ∧ a = .ok ∧ o = .reinitialized ∧
    ∃ i i', c.pat.slots id = .live i ∧ (c.run cfg.P e).pat.slots id = .live i' ∧ i'.jobs = [] ∧
      i'.val = i.init ∧ i'.init = i.init ∧ i'.w = i.w ∧ i'.h = i.h ∧ (c.run cfg.P e).lostP id = false ∧
      ∀ x y p pol a e' v hit, transition cfg (c.run cfg.P e) (.queryValue id x y p pol a) =
        .ok (e', .pattern (.value v hit)) → v = DerivedReuse.ref i' x y p := by
  have hinv : Inv cfg (c.run cfg.P e) := by
    have := apply_inv hc (.reinitPattern id a); rwa [apply_of_ok h] at this
  obtain ⟨i, ⟨r, ro⟩, hs, hl, rfl, rfl, rfl, ht⟩ := reinit_pat_ok h
  have hk := (dr_completes _ (drain_completes id i) c.pat).2.2.2 id
  obtain ⟨i₁, hs₁, he₁⟩ := hk.2.2 i hs
  obtain ⟨i', hs', hj, hv, hi, hw, hh⟩ := dr_reset_slot hs₁ ht
  have hfin : (c.run cfg.P { c.eff [] (drain id i ++ [.reset id]) with lostP := upd c.lostP id false }).pat = r := by
    simp only [Comp.run, Comp.eff, dr_final_append, dr_apply_ok ht]
  have hs'' : (c.run cfg.P { c.eff [] (drain id i ++ [.reset id]) with
      lostP := upd c.lostP id false }).pat.slots id = .live i' := by rw [hfin, hs']
  have h1 : i₁.init = i.init := by rw [he₁]
  have h2 : i₁.w = i.w := by rw [he₁]
  have h3 : i₁.h = i.h := by rw [he₁]
  exact ⟨hl, rfl, rfl, i, i', hs, hs'', hj, hv.trans h1, hi.trans h1, hw.trans h2, hh.trans h3,
    by simp [Comp.run, upd], fun _ _ _ _ _ _ _ _ hq => answers_ref hinv hs'' hq⟩

/-! ## H9: device loss over sequences -/

/-- An operation of the heat part applies nothing to the pattern part and keeps its loss flags. -/
theorem heat_op_eff {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} (hp : op.isHeat = true)
    (h : transition cfg c op = .ok (e, o)) : e.pops = [] ∧ e.lostP = c.lostP := by
  cases op <;> simp only [Op.isHeat, Bool.false_eq_true] at hp
  all_goals unfold transition at h
  all_goals simp only [Comp.heatLive, Comp.heatAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h; exact ⟨rfl, rfl⟩)
    | (cases h; exact ⟨rfl, rfl⟩)

/-- H9: every operation that names a lost pattern instance, other than `reinitPattern` and
`disposePattern`, fails with `device_lost` (and so changes nothing). -/
theorem lost_pat_fails {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {i : DerivedReuse.Inst}
    (hs : c.pat.slots id = .live i) (hl : c.lostP id = true) (ht : op.patTarget = some id)
    (hr : ∀ a, op ≠ .reinitPattern id a) (hd : op ≠ .disposePattern id) :
    transition cfg c op = .error .deviceLost := by
  cases op <;> simp only [Op.patTarget, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
    first
    | (exact (hr _ rfl).elim)
    | (exact (hd rfl).elim)
    | simp [transition, Comp.patLive, hs, hl]

/-- After `lose`, every pattern instance that was live is lost, and the pattern part is unchanged
(its submitted computations are ended as faults when the instance is reinitialized or disposed
of). -/
theorem lose_pat {cfg : Cfg} {c : Comp} {id : Nat} {i : DerivedReuse.Inst}
    (hs : c.pat.slots id = .live i) :
    (apply cfg c .lose).1.lostP id = true ∧ (apply cfg c .lose).1.pat = c.pat := by
  simp [apply, transition, Comp.run, Comp.eff, liveP, hs, DerivedReuse.final]

/-- A lost heat instance stays lost, with its slot, under every operation but its `reinitHeat` and
`disposeHeat`. -/
theorem lost_heat_step {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {i : StatefulLifecycle.Inst}
    (hc : Inv cfg c) (hs : c.heat.slots id = .live i) (hl : c.lostH id = true)
    (hr : ∀ a, op ≠ .reinitHeat id a) (hd : op ≠ .disposeHeat id) :
    (apply cfg c op).1.heat.slots id = .live i ∧ (apply cfg c op).1.lostH id = true := by
  cases hT : op.heatTarget with
  | some a =>
    by_cases ha : id = a
    · subst ha
      simp [apply, lost_heat_fails hs hl hT hr hd, hs, hl]
    · obtain ⟨h1, _, h3, _⟩ := heat_frame hc hT ha
      exact ⟨h1.trans hs, h3.trans hl⟩
  | none =>
    unfold apply
    split
    · rename_i e o h
      cases hp : op.isHeat
      · by_cases hlose : op = .lose
        · subst hlose; cases h; simp [Comp.run, Comp.eff, StatefulLifecycle.final, hl, hs]
        · obtain ⟨hh, _, _, hk⟩ := pat_op_eff hp h
          obtain ⟨_, hlh⟩ := hk hlose
          simp [Comp.run, hh, StatefulLifecycle.final, hs, hlh, hl]
      · cases op <;> simp only [Op.isHeat, Op.heatTarget, reduceCtorEq, Bool.false_eq_true] at hp hT
        rename_i u a
        simp only [transition] at h
        split at h
        · cases h
        · obtain ⟨h', o', ht', rfl, rfl⟩ := fwdHeat_ok h
          obtain ⟨_, rfl, _⟩ := sl_init_ok ht'
          have hne : id ≠ c.heat.count := fun he => by
            have := (hc.heat.fresh id).2 (by omega)
            rw [hs] at this; cases this
          simp [Comp.run, Comp.eff, sl_apply_ok ht', StatefulLifecycle.Comp.set, hne, upd, hs, hl]
    · exact ⟨hs, hl⟩

/-- A lost pattern instance stays lost, with its slot, under every operation but its
`reinitPattern` and `disposePattern`. -/
theorem lost_pat_step {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {i : DerivedReuse.Inst}
    (hc : Inv cfg c) (hs : c.pat.slots id = .live i) (hl : c.lostP id = true)
    (hr : ∀ a, op ≠ .reinitPattern id a) (hd : op ≠ .disposePattern id) :
    (apply cfg c op).1.pat.slots id = .live i ∧ (apply cfg c op).1.lostP id = true := by
  cases hT : op.patTarget with
  | some a =>
    by_cases ha : id = a
    · subst ha
      simp [apply, lost_pat_fails hs hl hT hr hd, hs, hl]
    · obtain ⟨h1, h2, _⟩ := pat_frame (cfg := cfg) (c := c) hT ha
      exact ⟨h1.trans hs, h2.trans hl⟩
  | none =>
    unfold apply
    split
    · rename_i e o h
      cases hp : op.isHeat
      · cases op <;> simp only [Op.isHeat, Op.patTarget, reduceCtorEq, Bool.true_eq_false] at hp hT
        · -- initPattern
          rename_i w hh vs a
          simp only [transition] at h
          split at h
          · cases h
          · split at h
            · rename_i p' o' ht
              cases h
              have hne : id ≠ c.pat.count := fun he => by
                have := (hc.pat.fresh id).2 (by omega)
                rw [hs] at this; cases this
              have hi : p'.slots id = .live i := by
                simp only [DerivedReuse.transition] at ht
                split at ht
                · cases ht; simp [DerivedReuse.Comp.set, hne, hs]
                · cases ht
              simp [Comp.run, Comp.eff, dr_apply_ok ht, hi, upd, hne, hl]
            · cases h
        · -- evict
          unfold transition at h
          obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h
          refine ⟨?_, hl⟩
          show (DerivedReuse.apply c.pat _).1.slots id = _
          rw [DerivedReuse.evict_only_cache]; exact hs
        · -- lose
          cases h; simp [Comp.run, Comp.eff, DerivedReuse.final, hl, hs]
      · obtain ⟨hpp, hlp⟩ := heat_op_eff hp h
        simp [Comp.run, hpp, DerivedReuse.final, hs, hlp, hl]
    · exact ⟨hs, hl⟩

/-- An operation that fails leaves the component unchanged (`apply_error`), whatever the
failure: a refused allocation (`refused_unchanged`), `not_lost`, or any other. -/
theorem apply_fst_of_error {cfg : Cfg} {c : Comp} {op : Op} {f : Failure}
    (h : (apply cfg c op).2 = .error f) : (apply cfg c op).1 = c := by
  unfold apply at h ⊢
  split <;> simp_all

/-- H9 (heat part): after an instance is lost, for every later sequence in which every
`reinitHeat` and `disposeHeat` of it fails (for example with an allocation refused,
`refused_unchanged`), it stays lost with its slot, and every other operation of the sequence that
names it fails with `device_lost`. -/
theorem lost_heat_seq {cfg : Cfg} {id : Nat} {i : StatefulLifecycle.Inst} :
    ∀ (ops : List Op) (c : Comp), Inv cfg c → c.heat.slots id = .live i → c.lostH id = true →
      (∀ (k : Nat) (op : Op), ops[k]? = some op → ((∃ a, op = .reinitHeat id a) ∨ op = .disposeHeat id) →
        ∃ f, (results cfg c ops)[k]? = some (.error f)) →
      (final cfg c ops).heat.slots id = .live i ∧ (final cfg c ops).lostH id = true ∧
      ∀ (k : Nat) (op : Op), ops[k]? = some op → op.heatTarget = some id → (∀ a, op ≠ .reinitHeat id a) →
        op ≠ .disposeHeat id → (results cfg c ops)[k]? = some (.error .deviceLost)
  | [], _, _, hs, hl, _ => ⟨hs, hl, fun _ _ hk => by simp at hk⟩
  | op :: ops, c, hc, hs, hl, hn => by
    have hstep : (apply cfg c op).1.heat.slots id = .live i ∧ (apply cfg c op).1.lostH id = true := by
      by_cases hro : (∃ a, op = .reinitHeat id a) ∨ op = .disposeHeat id
      · obtain ⟨f, hf⟩ := hn 0 op rfl hro
        simp only [results, List.getElem?_cons_zero, Option.some.injEq] at hf
        rw [apply_fst_of_error hf]; exact ⟨hs, hl⟩
      · exact lost_heat_step hc hs hl (fun a he => hro (.inl ⟨a, he⟩)) (fun he => hro (.inr he))
    obtain ⟨h1, h2, h3⟩ := lost_heat_seq ops _ (apply_inv hc op) hstep.1 hstep.2
      (fun k o hk ho => by simpa [results] using hn (k + 1) o (by simpa using hk) ho)
    refine ⟨h1, h2, fun k op' hk ht hr hd => ?_⟩
    cases k with
    | zero =>
      simp at hk; subst hk
      simp [results, apply, lost_heat_fails hs hl ht hr hd]
    | succ k => simpa [results] using h3 k op' (by simpa using hk) ht hr hd

/-- H9 (pattern part): after an instance is lost, for every later sequence in which every
`reinitPattern` and `disposePattern` of it fails, it stays lost with its slot, and every other
operation of the sequence that names it fails with `device_lost`; in particular none of its
computations is published. -/
theorem lost_pat_seq {cfg : Cfg} {id : Nat} {i : DerivedReuse.Inst} :
    ∀ (ops : List Op) (c : Comp), Inv cfg c → c.pat.slots id = .live i → c.lostP id = true →
      (∀ (k : Nat) (op : Op), ops[k]? = some op →
        ((∃ a, op = .reinitPattern id a) ∨ op = .disposePattern id) →
        ∃ f, (results cfg c ops)[k]? = some (.error f)) →
      (final cfg c ops).pat.slots id = .live i ∧ (final cfg c ops).lostP id = true ∧
      ∀ (k : Nat) (op : Op), ops[k]? = some op → op.patTarget = some id →
        (∀ a, op ≠ .reinitPattern id a) → op ≠ .disposePattern id →
        (results cfg c ops)[k]? = some (.error .deviceLost)
  | [], _, _, hs, hl, _ => ⟨hs, hl, fun _ _ hk => by simp at hk⟩
  | op :: ops, c, hc, hs, hl, hn => by
    have hstep : (apply cfg c op).1.pat.slots id = .live i ∧ (apply cfg c op).1.lostP id = true := by
      by_cases hro : (∃ a, op = .reinitPattern id a) ∨ op = .disposePattern id
      · obtain ⟨f, hf⟩ := hn 0 op rfl hro
        simp only [results, List.getElem?_cons_zero, Option.some.injEq] at hf
        rw [apply_fst_of_error hf]; exact ⟨hs, hl⟩
      · exact lost_pat_step hc hs hl (fun a he => hro (.inl ⟨a, he⟩)) (fun he => hro (.inr he))
    obtain ⟨h1, h2, h3⟩ := lost_pat_seq ops _ (apply_inv hc op) hstep.1 hstep.2
      (fun k o hk ho => by simpa [results] using hn (k + 1) o (by simpa using hk) ho)
    refine ⟨h1, h2, fun k op' hk ht hr hd => ?_⟩
    cases k with
    | zero =>
      simp at hk; subst hk
      simp [results, apply, lost_pat_fails hs hl ht hr hd]
    | succ k => simpa [results] using h3 k op' (by simpa using hk) ht hr hd

/-- H9: after a successful `reinitPattern`, no cache entry of the instance stored before it is
served by any later `queryValue` hit, after any later sequence: a hit serves an entry with other
stamps (`DerivedReuse.stale_never_served_after_update`, through the fresh stamp of the `reset` of
derived-reuse). -/
theorem reinit_not_served {cfg : Cfg} {c : Comp} {id : Nat} {a : Alloc} {e : Eff} {o : Obs}
    {ent : DerivedReuse.Entry} (hc : Inv cfg c) (h : transition cfg c (.reinitPattern id a) = .ok (e, o))
    (he : ent ∈ c.pat.cache) (hid : ent.id = id) (ops : List Op) {pol : Policy} {a' : Alloc} {e' : Eff}
    {v : Nat}
    (hq : transition cfg (final cfg (c.run cfg.P e) ops) (.queryValue ent.id ent.x ent.y ent.prof pol a') =
      .ok (e', .pattern (.value v true))) :
    ∃ e'', e'' ∈ (final cfg (c.run cfg.P e) ops).pat.cache ∧ e''.stamps ≠ ent.stamps ∧ e''.value = v := by
  obtain ⟨i, ⟨r, ro⟩, _, _, rfl, rfl, rfl, ht⟩ := reinit_pat_ok h
  have hk := dr_completes _ (drain_completes id i) c.pat
  have hfin : (c.run cfg.P { c.eff [] (drain id i ++ [.reset id]) with lostP := upd c.lostP id false }).pat = r := by
    simp only [Comp.run, Comp.eff, dr_final_append, dr_apply_ok ht]
  obtain ⟨_, _, _, _, _, _, _, hop, hq'⟩ := value_of_queryValue hq
  cases hop
  rw [final_pat, hfin] at hq' ⊢
  subst hid
  exact DerivedReuse.stale_never_served_after_update (DerivedReuse.final_inv hc.pat _)
    (by rw [hk.1]; exact he) (.inr (.inr (.inr rfl))) ht _ hq'

end FailureTransitions

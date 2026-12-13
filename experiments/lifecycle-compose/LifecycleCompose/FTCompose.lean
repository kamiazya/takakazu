import LifecycleCompose.FTLayer

/-!
# The theorems of `FailureTransitions/Compose.lean`, re-proven through the layer (H7)

Each theorem `FailureTransitions.<name>` of `Compose.lean` is re-proven here as `re_<name>`, with
the same statement (`LifecycleCompose.FTCheck` checks both directions). The plumbing goes through
the generic theorems of the layer: `re_apply_error` from `Lifecycle.apply_error`, `re_apply_heat`
and `re_apply_pat` from `Layer.apply_base`, `re_final_heat` and `re_final_pat` from
`Layer.final_base`, `re_heat_inv` and `re_pat_inv` from `Layer.base_inv`, `re_results_getElem?`
from `Lifecycle.results_getElem?`, the two `final_append` from `Lifecycle.final_append`, each with
`FT.apply_eq` and `final_prod`. The readings of the layer's own table (`re_fwdHeat_ok` to
`re_value_of_queryValue`) and the two soundness theorems are the proofs of `Compose.lean`, unchanged
but for the names.
-/

namespace LifecycleCompose.FT

open FailureTransitions HeatGrid

theorem re_sl_final_append (P : Params) (c : StatefulLifecycle.Comp) (a b : List StatefulLifecycle.Op) :
    StatefulLifecycle.final P c (a ++ b) =
      StatefulLifecycle.final P (StatefulLifecycle.final P c a) b := by
  rw [← heat_final]; exact Lifecycle.final_append _ _ _

theorem re_dr_final_append (c : DerivedReuse.Comp) (a b : List DerivedReuse.Op) :
    DerivedReuse.final c (a ++ b) = DerivedReuse.final (DerivedReuse.final c a) b := by
  rw [← pattern_final]; exact Lifecycle.final_append _ _ _

/-- A failure leaves the component as it was. -/
theorem re_apply_error {cfg : Cfg} {c c' : Comp} {op : Op} {f : Failure}
    (h : apply cfg c op = (c', .error f)) : c' = c :=
  congrArg join (Lifecycle.apply_error (L := (layer cfg).toLifecycle) (s := parts c) (s' := parts c')
    (e := f) (by rw [apply_eq, h]))

theorem re_apply_of_error {cfg : Cfg} {c : Comp} {op : Op} {f : Failure}
    (h : transition cfg c op = .error f) : apply cfg c op = (c, .error f) := by
  simp [apply, h]

theorem re_apply_of_ok {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs}
    (h : transition cfg c op = .ok (e, o)) : apply cfg c op = (c.run cfg.P e, .ok o) := by
  simp [apply, h]

/-- The heat part after an operation is the heat part before, with the operations `fwdH`. -/
theorem re_apply_heat (cfg : Cfg) (c : Comp) (op : Op) :
    (apply cfg c op).1.heat = StatefulLifecycle.final cfg.P c.heat (fwdH cfg c op) := by
  have := (layer cfg).apply_base (parts c) op
  rw [apply_eq, final_prod, lefts_fwd, heat_final] at this; exact congrArg Prod.fst this

/-- The pattern part after an operation is the pattern part before, with the operations `fwdP`. -/
theorem re_apply_pat (cfg : Cfg) (c : Comp) (op : Op) :
    (apply cfg c op).1.pat = DerivedReuse.final c.pat (fwdP cfg c op) := by
  have := (layer cfg).apply_base (parts c) op
  rw [apply_eq, final_prod, rights_fwd, pattern_final] at this; exact congrArg Prod.snd this

theorem re_final_cons (cfg : Cfg) (c : Comp) (op : Op) (ops : List Op) :
    final cfg c (op :: ops) = final cfg (apply cfg c op).1 ops := rfl

/-- The heat part after a sequence is the heat part before with the operations `hopsOf`. -/
theorem re_final_heat (cfg : Cfg) (c : Comp) (ops : List Op) :
    (final cfg c ops).heat = StatefulLifecycle.final cfg.P c.heat (hopsOf cfg c ops) := by
  have := (layer cfg).final_base (parts c) ops
  rw [final_eq, final_prod, lefts_fwdOf, heat_final] at this; exact congrArg Prod.fst this

/-- The pattern part after a sequence is the pattern part before with the operations `popsOf`. -/
theorem re_final_pat (cfg : Cfg) (c : Comp) (ops : List Op) :
    (final cfg c ops).pat = DerivedReuse.final c.pat (popsOf cfg c ops) := by
  have := (layer cfg).final_base (parts c) ops
  rw [final_eq, final_prod, rights_fwdOf, pattern_final] at this; exact congrArg Prod.snd this

/-- From the empty component, the heat part is a component of stateful-lifecycle reached by a
sequence of its operations. -/
theorem re_heat_reachable (cfg : Cfg) (ops : List Op) :
    (final cfg Comp.empty ops).heat =
      StatefulLifecycle.final cfg.P StatefulLifecycle.Comp.empty (hopsOf cfg Comp.empty ops) :=
  re_final_heat cfg Comp.empty ops

/-- From the empty component, the pattern part is a component of derived-reuse reached by a
sequence of its operations. -/
theorem re_pat_reachable (cfg : Cfg) (ops : List Op) :
    (final cfg Comp.empty ops).pat = DerivedReuse.final DerivedReuse.Comp.empty (popsOf cfg Comp.empty ops) :=
  re_final_pat cfg Comp.empty ops

/-- The invariant of stateful-lifecycle holds for the heat part after every sequence. -/
theorem re_heat_inv (cfg : Cfg) (ops : List Op) : (final cfg Comp.empty ops).heat.Inv cfg.P := by
  have := (layer cfg).base_inv ops
  rw [show (layer cfg).toLifecycle.empty = parts Comp.empty from rfl, final_eq] at this
  exact this.1

/-- The invariant of derived-reuse holds for the pattern part after every sequence. -/
theorem re_pat_inv (cfg : Cfg) (ops : List Op) : (final cfg Comp.empty ops).pat.Inv := by
  have := (layer cfg).base_inv ops
  rw [show (layer cfg).toLifecycle.empty = parts Comp.empty from rfl, final_eq] at this
  exact this.2

/-! ## Observations of the two parts -/

theorem re_fwdHeat_ok {P : Params} {c : Comp} {op : StatefulLifecycle.Op} {e e' : Eff} {o : Obs}
    (h : fwdHeat P c op e = .ok (e', o)) :
    ∃ h' o', StatefulLifecycle.transition P c.heat op = .ok (h', o') ∧ e' = e ∧ o = .heat o' := by
  unfold fwdHeat at h
  split at h
  · rename_i h' o' ht; cases h; exact ⟨h', o', ht, rfl, rfl⟩
  · cases h

theorem re_fwdPat_ok {c : Comp} {op : DerivedReuse.Op} {e : Eff} {o : Obs}
    (h : fwdPat c op = .ok (e, o)) :
    ∃ p' o', DerivedReuse.transition c.pat op = .ok (p', o') ∧ e = c.eff [] [op] ∧ o = .pattern o' := by
  unfold fwdPat at h
  split at h
  · rename_i p' o' ht; cases h; exact ⟨p', o', ht, rfl, rfl⟩
  · cases h

theorem re_heatLive_ok {c : Comp} {id : Nat} {k : StatefulLifecycle.Inst → Except Failure (Eff × Obs)}
    {r : Eff × Obs} (h : c.heatLive id k = .ok r) :
    ∃ i, c.heat.slots id = .live i ∧ c.lostH id = false ∧ k i = .ok r := by
  unfold Comp.heatLive at h
  split at h
  · cases h
  · cases h
  · rename_i i hs
    split at h
    · cases h
    · rename_i hl
      exact ⟨i, hs, by simpa using hl, h⟩

theorem re_heatAny_ok {c : Comp} {id : Nat} {k : StatefulLifecycle.Inst → Except Failure (Eff × Obs)}
    {r : Eff × Obs} (h : c.heatAny id k = .ok r) : ∃ i, c.heat.slots id = .live i ∧ k i = .ok r := by
  unfold Comp.heatAny at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, by assumption, h⟩

theorem re_patLive_ok {c : Comp} {id : Nat} {k : DerivedReuse.Inst → Except Failure (Eff × Obs)}
    {r : Eff × Obs} (h : c.patLive id k = .ok r) :
    ∃ i, c.pat.slots id = .live i ∧ c.lostP id = false ∧ k i = .ok r := by
  unfold Comp.patLive at h
  split at h
  · cases h
  · cases h
  · rename_i i hs
    split at h
    · cases h
    · rename_i hl
      exact ⟨i, hs, by simpa using hl, h⟩

theorem re_patAny_ok {c : Comp} {id : Nat} {k : DerivedReuse.Inst → Except Failure (Eff × Obs)}
    {r : Eff × Obs} (h : c.patAny id k = .ok r) : ∃ i, c.pat.slots id = .live i ∧ k i = .ok r := by
  unfold Comp.patAny at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, by assumption, h⟩

theorem re_endLost_ok {c : Comp} {id : Nat} {i : DerivedReuse.Inst} {last : DerivedReuse.Op}
    {lp : Nat → Bool} {o o' : Obs} {e : Eff} (h : endLost c id i last lp o = .ok (e, o')) :
    o' = o ∧ e = { c.eff [] (drain id i ++ [last]) with lostP := lp } ∧
      ∃ r, DerivedReuse.transition (DerivedReuse.final c.pat (drain id i)) last = .ok r := by
  unfold endLost at h
  split at h
  · cases h; exact ⟨rfl, rfl, _, by assumption⟩
  · cases h

@[simp] theorem re_phaseObs_heat (t : Nat) (ph : FailureTransitions.Phase) (o : StatefulLifecycle.Obs) :
    phaseObs t ph = .heat o ↔ False := by
  cases ph <;> simp [phaseObs]

@[simp] theorem re_phaseObs_pattern (t : Nat) (ph : FailureTransitions.Phase) (o : DerivedReuse.Obs) :
    phaseObs t ph = .pattern o ↔ False := by
  cases ph <;> simp [phaseObs]

/-- Only `queryState` observes a heat state, and it is the result of the query of
stateful-lifecycle on the heat part. -/
theorem re_state_of_queryState {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {v : Nat} {u : Cells}
    (h : transition cfg c op = .ok (e, .heat (.state v u))) :
    ∃ id h', op = .queryState id v ∧
      StatefulLifecycle.transition cfg.P c.heat (.query id v) = .ok (h', .state v u) := by
  have noState : ∀ (op' : StatefulLifecycle.Op) (e' : Eff),
      (∀ id, op' ≠ .query id v) → fwdHeat cfg.P c op' e' = .ok (e, .heat (.state v u)) → False := by
    intro op' e' hq hf
    obtain ⟨h', o', ht, _, ho⟩ := re_fwdHeat_ok hf
    cases ho
    obtain ⟨id, rfl⟩ := StatefulLifecycle.state_of_query ht
    exact hq id rfl
  cases op with
  | initHeat u a =>
    simp only [transition] at h
    split at h
    · cases h
    · exact (noState _ _ (fun _ => by simp) h).elim
  | queryState id v' =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    obtain ⟨h', o', ht, _, ho⟩ := re_fwdHeat_ok h
    cases ho
    obtain ⟨_, hq⟩ := StatefulLifecycle.state_of_query ht
    cases hq
    exact ⟨id, h', rfl, ht⟩
  | resetHeat id =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    split at h
    · cases h
    · exact (noState _ _ (fun _ => by simp) h).elim
  | disposeHeat id =>
    obtain ⟨i, _, h⟩ := re_heatAny_ok h
    split at h
    · cases h
    · exact (noState _ _ (fun _ => by simp) h).elim
  | submitStep id k m a =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | completeStep id t inj =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | commit id t =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | discardStep id t =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | reinitHeat id a =>
    obtain ⟨i, _, h⟩ := re_heatAny_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | initPattern w hh vs a =>
    simp only [transition] at h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | set id p v' | write id x y v' | invalidate id x y | publish id t | discardValue id t
  | resetPattern id =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    obtain ⟨_, _, _, _, ho⟩ := re_fwdPat_ok h
    cases ho
  | evict id x y p =>
    simp only [transition] at h
    obtain ⟨_, _, _, _, ho⟩ := re_fwdPat_ok h
    cases ho
  | submitValue id x y p a =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    split at h
    · split at h <;> cases h
    · obtain ⟨_, _, _, _, ho⟩ := re_fwdPat_ok h; cases ho
  | queryValue id x y p pol a =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | completeValue id t inj =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | reinitPattern id a =>
    obtain ⟨i, _, h⟩ := re_patAny_ok h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨ho, _⟩ := re_endLost_ok h; cases ho
  | disposePattern id =>
    obtain ⟨i, _, h⟩ := re_patAny_ok h
    split at h
    · obtain ⟨ho, _⟩ := re_endLost_ok h; cases ho
    · obtain ⟨_, _, _, _, ho⟩ := re_fwdPat_ok h; cases ho
  | lose => simp [transition] at h

/-- Result `k` of a sequence is the result of operation `k` on the component after the first `k`
operations. -/
theorem re_results_getElem? (cfg : Cfg) (c : Comp) (ops : List Op) (k : Nat) :
    (results cfg c ops)[k]? = ops[k]?.map fun op => (apply cfg (final cfg c (ops.take k)) op).2 := by
  have := (layer cfg).toLifecycle.results_getElem? (parts c) ops k
  rw [results_eq, final_eq] at this
  -- `exact`, not `simpa`: the observation type is `(layer cfg).toLifecycle.Obs` in `this` and
  -- `Obs` in the goal, equal by unfolding only.
  simp only [apply_eq] at this; exact this

/-- Every heat state observed in any sequence from the empty component answers a
`queryState` of a live heat instance and is `HeatGrid.steps P v` of its initial cells
(`StatefulLifecycle.query_sound` on the heat part, whose invariant `re_heat_inv` gives). -/
theorem re_observed_state_sound (cfg : Cfg) (ops : List Op) (k v : Nat) (u : Cells)
    (h : (results cfg Comp.empty ops)[k]? = some (.ok (.heat (.state v u)))) :
    ∃ id i, ops[k]? = some (.queryState id v) ∧
      (final cfg Comp.empty (ops.take k)).heat.slots id = .live i ∧ u = steps cfg.P v i.init := by
  rw [re_results_getElem?] at h
  cases hk : ops[k]? with
  | none => simp [hk] at h
  | some op =>
    rw [hk] at h
    cases ht : transition cfg (final cfg Comp.empty (ops.take k)) op with
    | error f => simp [apply, ht] at h
    | ok r =>
      obtain ⟨e, o⟩ := r
      simp [apply, ht] at h
      subst h
      obtain ⟨id, h', rfl, hq⟩ := re_state_of_queryState ht
      obtain ⟨_, _, i, hs, _, hu⟩ := StatefulLifecycle.query_sound (re_heat_inv cfg (ops.take k)) hq
      exact ⟨id, i, rfl, hs, hu⟩

/-- Only `queryValue` observes a pattern value, and it is the result of the query of derived-reuse
on the pattern part. -/
theorem re_value_of_queryValue {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {v : Nat} {hit : Bool}
    (h : transition cfg c op = .ok (e, .pattern (.value v hit))) :
    ∃ id x y p pol a p', op = .queryValue id x y p pol a ∧
      DerivedReuse.transition c.pat (.query id x y p) = .ok (p', .value v hit) := by
  have noValue : ∀ (op' : DerivedReuse.Op),
      (∀ id x y p, op' ≠ .query id x y p) → fwdPat c op' = .ok (e, .pattern (.value v hit)) → False := by
    intro op' hq hf
    obtain ⟨p', o', ht, _, ho⟩ := re_fwdPat_ok hf
    cases ho
    obtain ⟨id, x, y, p, rfl⟩ := DerivedReuse.value_of_query ht
    exact hq id x y p rfl
  have noHeat : ∀ (op' : StatefulLifecycle.Op) (e' : Eff),
      fwdHeat cfg.P c op' e' = .ok (e, .pattern (.value v hit)) → False := by
    intro op' e' hf
    obtain ⟨_, _, _, _, ho⟩ := re_fwdHeat_ok hf
    cases ho
  cases op with
  | queryValue id x y p pol a =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p' o' ht
        refine ⟨id, x, y, p, pol, a, p', rfl, ?_⟩
        split at h <;> (cases h; exact ht)
  | initHeat u a =>
    simp only [transition] at h
    split at h
    · cases h
    · exact (noHeat _ _ h).elim
  | queryState id v' =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    exact (noHeat _ _ h).elim
  | resetHeat id =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    split at h
    · cases h
    · exact (noHeat _ _ h).elim
  | disposeHeat id =>
    obtain ⟨i, _, h⟩ := re_heatAny_ok h
    split at h
    · cases h
    · exact (noHeat _ _ h).elim
  | submitStep id k m a | completeStep id t inj | commit id t | discardStep id t =>
    obtain ⟨i, _, _, h⟩ := re_heatLive_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | reinitHeat id a =>
    obtain ⟨i, _, h⟩ := re_heatAny_ok h
    repeat' (split at h)
    all_goals (first | (cases h; done) | simp_all)
  | initPattern w hh vs a =>
    simp only [transition] at h
    split at h
    · cases h
    · split at h
      · rename_i p' o' ht
        cases h
        obtain ⟨_, _, _, _, hq⟩ := DerivedReuse.value_of_query ht
        cases hq
      · cases h
  | set id p v' => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | write id x y v' => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | invalidate id x y => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | publish id t => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | discardValue id t => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | resetPattern id => obtain ⟨i, _, _, h⟩ := re_patLive_ok h; exact (noValue _ (by simp) h).elim
  | evict id x y p => simp only [transition] at h; exact (noValue _ (by simp) h).elim
  | submitValue id x y p a =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    split at h
    · split at h <;> cases h
    · exact (noValue _ (by simp) h).elim
  | completeValue id t inj =>
    obtain ⟨i, _, _, h⟩ := re_patLive_ok h
    split at h
    · cases h
    · split at h <;> simp at h
  | reinitPattern id a =>
    obtain ⟨i, _, h⟩ := re_patAny_ok h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨ho, _⟩ := re_endLost_ok h; cases ho
  | disposePattern id =>
    obtain ⟨i, _, h⟩ := re_patAny_ok h
    split at h
    · obtain ⟨ho, _⟩ := re_endLost_ok h; cases ho
    · exact (noValue _ (by simp) h).elim
  | lose => simp [transition] at h

/-- Every pattern value observed in any sequence from the empty component answers a
`queryValue` of a live pattern instance and is `DerivedReuse.ref` of its state at that point,
whether it was a hit or a miss (`DerivedReuse.query_value` on the pattern part, whose invariant
`re_pat_inv` gives). -/
theorem re_observed_value_sound (cfg : Cfg) (ops : List Op) (k v : Nat) (hit : Bool)
    (h : (results cfg Comp.empty ops)[k]? = some (.ok (.pattern (.value v hit)))) :
    ∃ id x y p pol a i, ops[k]? = some (.queryValue id x y p pol a) ∧
      (final cfg Comp.empty (ops.take k)).pat.slots id = .live i ∧ v = DerivedReuse.ref i x y p := by
  rw [re_results_getElem?] at h
  cases hk : ops[k]? with
  | none => simp [hk] at h
  | some op =>
    rw [hk] at h
    cases ht : transition cfg (final cfg Comp.empty (ops.take k)) op with
    | error f => simp [apply, ht] at h
    | ok r =>
      obtain ⟨e, o⟩ := r
      simp [apply, ht] at h
      subst h
      obtain ⟨id, x, y, p, pol, a, p', rfl, hq⟩ := re_value_of_queryValue ht
      obtain ⟨i, v', hit', hs, _, ho, hv⟩ := DerivedReuse.query_value (re_pat_inv cfg (ops.take k)) hq
      cases ho
      exact ⟨id, x, y, p, pol, a, i, rfl, hs, hv⟩

end LifecycleCompose.FT

import FailureTransitions.Parts

/-!
# The invariant and its preservation (H1)

`Inv cfg c` is the invariant of a component:

* the invariants of the two parts: `StatefulLifecycle.Comp.Inv` of the heat part and
  `DerivedReuse.Comp.Inv` of the pattern part (they hold for every reachable component by
  `heat_inv` and `pat_inv` of `FailureTransitions.Compose`, and are preserved here by the
  `final_inv` of the two experiments);
* the heat part has no pending step of its own: the pending work of a heat instance is the job of
  this layer (`idle`);
* every heat job has at least one step and a ticket below the ticket counter;
* a job that may be committed (`Job.commitSteps ≠ none`) was completed or failed after at least one
  step, so its first step had no declared failure: the committed cells are in the range of the
  declaration (`range`);
* a heat instance of version at least 1 has initial cells in that range (`initRange`, used by H11).

`transition_inv` proves that every successful operation preserves it, `apply_inv` every operation,
and `prefix_inv` that it holds after every prefix of every sequence from the empty component.
-/

namespace FailureTransitions

open HeatGrid

structure Inv (cfg : Cfg) (c : Comp) : Prop where
  heat : c.heat.Inv cfg.P
  pat : c.pat.Inv
  idle : ∀ id i, c.heat.slots id = .live i → i.pending = .none
  jobK : ∀ id j, c.jobs id = some j → 1 ≤ j.k
  ticket : ∀ id j, c.jobs id = some j → j.ticket < c.nextTicket
  range : ∀ id j i, c.jobs id = some j → c.heat.slots id = .live i → j.commitSteps ≠ none →
    InRange cfg.P i.committed
  initRange : ∀ id i, c.heat.slots id = .live i → 1 ≤ i.version → InRange cfg.P i.init

/-! ## The declared failure and the range -/

theorem firstHigh_none {b : Nat} {u : Cells} (h : firstHigh b u = none) : ∀ x ∈ u, x.toNat < b := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [firstHigh] at h
    split at h
    · cases h
    · rename_i hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact ih (by simpa using h) y hy

theorem declFail_none {P : Params} {u : Cells} (h : declFail P u = none) : InRange P u := by
  cases hf : firstHigh (bound P) u with
  | none => exact firstHigh_none hf
  | some i => simp [declFail, stepDecl, Evidentc.Outcomes.firstCase, hf] at h

/-- The first step of a scan: a declared position other than 0, or none over at least one step,
means that the first step has no declared failure. -/
theorem declPos_first {P : Params} {u : Cells} {k : Nat} (hk : 1 ≤ k)
    (h : declPos P u k = none ∨ ∃ d c, declPos P u k = some (d, c) ∧ 1 ≤ d) : declFail P u = none := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold declPos at h
  simp only [declScan, steps] at h
  cases hd : declFail P u with
  | none => rfl
  | some c =>
    rw [hd] at h
    simp at h

/-- A job phase that may be committed comes from committed cells in the range. -/
theorem heatPhase_range (cfg : Cfg) (u : Cells) (j : Job) (inj : Inj) (hk : 1 ≤ j.k)
    (h : ({ j with phase := heatPhase cfg u j.k inj } : Job).commitSteps ≠ none) :
    InRange cfg.P u := by
  apply declFail_none
  apply declPos_first hk
  have key : heatPhase cfg u j.k inj = .completed ∨
      ∃ n c, heatPhase cfg u j.k inj = .failed n c ∧ 1 ≤ n := by
    unfold Job.commitSteps at h
    simp only at h
    split at h
    · rename_i hp; exact .inl hp
    · rename_i n c hp hm
      split at h
      · exact .inr ⟨n, c, hp, by assumption⟩
      · exact (h rfl).elim
    · exact (h rfl).elim
  cases inj with
  | fault jj =>
    simp only [heatPhase] at key
    split at key
    · rename_i d c hd
      split at key
      · rcases key with h | ⟨n, c', h, hn⟩
        · cases h
        · cases h; exact .inr ⟨_, _, hd, hn⟩
      · rcases key with h | ⟨n, c', h, hn⟩
        · cases h
        · cases h; exact .inr ⟨d, c, hd, by omega⟩
    · exact .inl (by assumption)
  | ok =>
    simp only [heatPhase, Inj.good, ↓reduceIte] at key
    split at key
    · rename_i d c hd
      rcases key with h | ⟨n, c', h, hn⟩
      · cases h
      · cases h; exact .inr ⟨_, _, hd, hn⟩
    · exact .inl (by assumption)
  | retry r =>
    simp only [heatPhase] at key
    split at key
    · split at key
      · rename_i d c hd
        rcases key with h | ⟨n, c', h, hn⟩
        · cases h
        · cases h; exact .inr ⟨_, _, hd, hn⟩
      · exact .inl (by assumption)
    · rcases key with h | ⟨n, c', h, hn⟩
      · cases h
      · cases h; omega

/-! ## Preservation -/

/-- The obligations of the layer for the component after an effect: the parts' invariants come
from their own `final_inv`. -/
theorem inv_run {cfg : Cfg} {c : Comp} (hc : Inv cfg c) (e : Eff)
    (hidle : ∀ id i, (StatefulLifecycle.final cfg.P c.heat e.hops).slots id = .live i →
      i.pending = .none)
    (hjobs : ∀ id j, e.jobs id = some j → 1 ≤ j.k ∧ j.ticket < e.nextTicket ∧
      ∀ i, (StatefulLifecycle.final cfg.P c.heat e.hops).slots id = .live i → j.commitSteps ≠ none →
        InRange cfg.P i.committed)
    (hinit : ∀ id i, (StatefulLifecycle.final cfg.P c.heat e.hops).slots id = .live i → 1 ≤ i.version →
      InRange cfg.P i.init) :
    Inv cfg (c.run cfg.P e) :=
  ⟨StatefulLifecycle.final_inv hc.heat _, DerivedReuse.final_inv hc.pat _, hidle,
    fun id j hj => (hjobs id j hj).1, fun id j hj => (hjobs id j hj).2.1,
    fun id j i hj hs => (hjobs id j hj).2.2 i hs, hinit⟩

/-- An effect that leaves the heat part, and keeps or drops heat jobs. -/
theorem inv_run_same {cfg : Cfg} {c : Comp} (hc : Inv cfg c) (e : Eff) (hh : e.hops = [])
    (hj : ∀ id j, e.jobs id = some j → c.jobs id = some j) (ht : c.nextTicket ≤ e.nextTicket) :
    Inv cfg (c.run cfg.P e) := by
  apply inv_run hc e
  · rw [hh]; exact hc.idle
  · rw [hh]
    intro id j hj'
    have hj := hj id j hj'
    exact ⟨hc.jobK id j hj, by have := hc.ticket id j hj; omega, fun i hs => hc.range id j i hj hs⟩
  · rw [hh]; exact hc.initRange

theorem upd_none {α : Type} {f : Nat → Option α} {a b : Nat} {v : α} (h : upd f a none b = some v) :
    b ≠ a ∧ f b = some v := by
  unfold upd at h
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

/-- An operation of the pattern part (or `lose`): the heat part, and the ticket counter, stay;
the heat jobs stay or are dropped. -/
def Op.isHeat : Op → Bool
  | .initHeat .. | .submitStep .. | .completeStep .. | .commit .. | .discardStep ..
  | .queryState .. | .resetHeat _ | .reinitHeat .. | .disposeHeat _ => true
  | _ => false

theorem pat_op_eff {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} (hp : op.isHeat = false)
    (h : transition cfg c op = .ok (e, o)) :
    e.hops = [] ∧ (∀ id j, e.jobs id = some j → c.jobs id = some j) ∧ e.nextTicket = c.nextTicket ∧
      (op ≠ .lose → e.jobs = c.jobs ∧ e.lostH = c.lostH) := by
  cases op <;> simp only [Op.isHeat, Bool.true_eq_false] at hp
  all_goals unfold transition at h
  all_goals simp only [Comp.patLive, Comp.patAny] at h
  all_goals repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, _, _, rfl, _⟩ := fwdPat_ok h; exact ⟨rfl, fun _ _ h => h, rfl, fun _ => ⟨rfl, rfl⟩⟩)
    | (obtain ⟨_, rfl, _⟩ := endLost_ok h; exact ⟨rfl, fun _ _ h => h, rfl, fun _ => ⟨rfl, rfl⟩⟩)
    | (cases h; exact ⟨rfl, fun _ _ h => h, rfl, fun _ => ⟨rfl, rfl⟩⟩)
    | (cases h; exact ⟨rfl, fun _ _ h => by simp at h, rfl, fun h => (h rfl).elim⟩)

/-- Every successful transition preserves the invariant. -/
theorem transition_inv {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} (hc : Inv cfg c)
    (h : transition cfg c op = .ok (e, o)) : Inv cfg (c.run cfg.P e) := by
  cases hop : op.isHeat with
  | false =>
    obtain ⟨hh, hj, ht, _⟩ := pat_op_eff hop h
    exact inv_run_same hc e hh hj (by omega)
  | true =>
  cases op <;> simp only [Op.isHeat, Bool.false_eq_true] at hop
  case initHeat u a =>
    simp only [transition] at h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      obtain ⟨_, rfl, _⟩ := sl_init_ok ht
      have hf := sl_apply_ok ht
      have hcnt : ∀ id i, c.heat.slots id = .live i → id ≠ c.heat.count :=
        fun id i hs => Nat.ne_of_lt (hc.heat.live_lt hs)
      apply inv_run hc
      all_goals dsimp only [Comp.eff]
      · simp only [hf]
        intro id i hs
        by_cases hid : id = c.heat.count
        · subst hid; simp at hs; subst hs; rfl
        · simp [hid] at hs; exact hc.idle id i hs
      · simp only [hf]
        intro id j hj
        obtain ⟨hid, hj⟩ := upd_none hj
        refine ⟨hc.jobK id j hj, hc.ticket id j hj, fun i hs => ?_⟩
        simp [hid] at hs
        exact hc.range id j i hj hs
      · simp only [hf]
        intro id i hs hv
        by_cases hid : id = c.heat.count
        · subst hid; simp at hs; subst hs; simp at hv
        · simp [hid] at hs; exact hc.initRange id i hs hv
  case submitStep id k m a =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · rename_i hk
      split at h
      · cases h
      · rename_i hnone
        split at h
        · cases h
        · cases h
          apply inv_run hc
          · exact hc.idle
          · intro id' j hj
            simp only [upd] at hj
            split at hj
            · cases hj
              exact ⟨by simp only; omega, by simp, fun _ _ h => by simp [Job.commitSteps] at h⟩
            · exact ⟨hc.jobK id' j hj, by have := hc.ticket id' j hj; simp; omega,
                fun i hs => hc.range id' j i hj hs⟩
          · exact hc.initRange
  case completeStep id t inj =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · rename_i j hj
      split at h
      · cases h
      · split at h
        · cases h
          apply inv_run hc
          · exact hc.idle
          · intro id' j' hj'
            simp only [upd] at hj'
            split at hj'
            · rename_i hid; subst hid
              cases hj'
              refine ⟨hc.jobK _ j hj, hc.ticket _ j hj, fun i' hs' hcs => ?_⟩
              dsimp only [Comp.eff, StatefulLifecycle.final, List.foldl_nil] at hs'
              rw [hs] at hs'; cases hs'
              exact heatPhase_range cfg i.committed j inj (hc.jobK _ j hj) hcs
            · exact ⟨hc.jobK id' j' hj', hc.ticket id' j' hj', fun i hs => hc.range id' j' i hj' hs⟩
          · exact hc.initRange
        · cases h
  case commit id t =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · rename_i j hj
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i n hn
            cases h
            have hf := final_cycles cfg.P id n c.heat i hs (hc.idle id i hs)
            apply inv_run hc
            all_goals dsimp only [Comp.eff]
            · simp only [hf]
              intro id' i' hs'
              by_cases hid : id' = id
              · subst hid; simp at hs'; subst hs'; rfl
              · simp [hid] at hs'; exact hc.idle id' i' hs'
            · simp only [hf]
              intro id' j' hj'
              obtain ⟨hid, hj'⟩ := upd_none hj'
              refine ⟨hc.jobK id' j' hj', by have := hc.ticket id' j' hj'; simpa using this,
                fun i' hs' => ?_⟩
              simp [hid] at hs'
              exact hc.range id' j' i' hj' hs'
            · simp only [hf]
              intro id' i' hs' hv
              by_cases hid : id' = id
              · subst hid
                simp at hs'; subst hs'
                simp only
                by_cases hv0 : 1 ≤ i.version
                · exact hc.initRange id' i hs hv0
                · have hr := hc.range id' j i hj hs (by rw [hn]; simp)
                  have hci := (hc.heat.live id' i hs).2.1
                  have : i.version = 0 := by omega
                  rw [hci, this] at hr
                  exact hr
              · simp [hid] at hs'; exact hc.initRange id' i' hs' hv
          · cases h
  case discardStep id t =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact inv_run_same hc _ rfl (fun id' j' hj' => (upd_none hj').2) (Nat.le_refl _)
  case queryState id v =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
    have hq : StatefulLifecycle.final cfg.P c.heat [.query id v] = c.heat :=
      StatefulLifecycle.query_unchanged cfg.P c.heat id v
    apply inv_run hc
    · simp only [Comp.eff, hq]; exact hc.idle
    · simp only [Comp.eff, hq]
      exact fun id j hj => ⟨hc.jobK id j hj, hc.ticket id j hj, fun i hs => hc.range id j i hj hs⟩
    · simp only [Comp.eff, hq]; exact hc.initRange
  case resetHeat id =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      have hf := sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))
      apply inv_run hc
      all_goals dsimp only [Comp.eff]
      · simp only [hf]
        intro id' i' hs'
        by_cases hid : id' = id
        · subst hid; simp at hs'; subst hs'; rfl
        · simp [hid] at hs'; exact hc.idle id' i' hs'
      · simp only [hf]
        intro id' j' hj'
        obtain ⟨hid, hj'⟩ := upd_none hj'
        refine ⟨hc.jobK id' j' hj', hc.ticket id' j' hj', fun i' hs' => ?_⟩
        simp [hid] at hs'
        exact hc.range id' j' i' hj' hs'
      · simp only [hf]
        intro id' i' hs' hv
        by_cases hid : id' = id
        · subst hid; simp at hs'; subst hs'; simp at hv
        · simp [hid] at hs'; exact hc.initRange id' i' hs' hv
  case reinitHeat id a =>
    obtain ⟨i, hs, h⟩ := heatAny_ok h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          have hf := sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))
          apply inv_run hc
          all_goals dsimp only [Comp.eff]
          · simp only [hf]
            intro id' i' hs'
            by_cases hid : id' = id
            · subst hid; simp at hs'; subst hs'; rfl
            · simp [hid] at hs'; exact hc.idle id' i' hs'
          · simp only [hf]
            intro id' j' hj'
            obtain ⟨hid, hj'⟩ := upd_none hj'
            refine ⟨hc.jobK id' j' hj', hc.ticket id' j' hj', fun i' hs' => ?_⟩
            simp [hid] at hs'
            exact hc.range id' j' i' hj' hs'
          · simp only [hf]
            intro id' i' hs' hv
            by_cases hid : id' = id
            · subst hid; simp at hs'; subst hs'; simp at hv
            · simp [hid] at hs'; exact hc.initRange id' i' hs' hv
        · cases h
  case disposeHeat id =>
    obtain ⟨i, hs, h⟩ := heatAny_ok h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      have hf := sl_apply_ok (sl_dispose_ok (P := cfg.P) hs (hc.idle id i hs))
      apply inv_run hc
      all_goals dsimp only [Comp.eff]
      · simp only [hf]
        intro id' i' hs'
        by_cases hid : id' = id
        · subst hid; simp at hs'
        · simp [hid] at hs'; exact hc.idle id' i' hs'
      · simp only [hf]
        intro id' j' hj'
        obtain ⟨hid, hj'⟩ := upd_none hj'
        refine ⟨hc.jobK id' j' hj', hc.ticket id' j' hj', fun i' hs' => ?_⟩
        simp [hid] at hs'
        exact hc.range id' j' i' hj' hs'
      · simp only [hf]
        intro id' i' hs' hv
        by_cases hid : id' = id
        · subst hid; simp at hs'
        · simp [hid] at hs'; exact hc.initRange id' i' hs' hv

theorem empty_inv (cfg : Cfg) : Inv cfg Comp.empty where
  heat := StatefulLifecycle.empty_inv cfg.P
  pat := DerivedReuse.empty_inv
  idle _ _ h := (by cases h)
  jobK _ _ h := (by cases h)
  ticket _ _ h := (by cases h)
  range _ _ _ h := (by cases h)
  initRange _ _ h := (by cases h)

theorem apply_inv {cfg : Cfg} {c : Comp} (hc : Inv cfg c) (op : Op) : Inv cfg (apply cfg c op).1 := by
  unfold apply
  split
  · exact transition_inv hc (by assumption)
  · exact hc

theorem final_inv {cfg : Cfg} {c : Comp} (hc : Inv cfg c) (ops : List Op) : Inv cfg (final cfg c ops) := by
  induction ops generalizing c with
  | nil => exact hc
  | cons op ops ih => exact ih (apply_inv hc op)

/-- H1: the invariant holds after every prefix of every sequence of operations from the empty
component. -/
theorem prefix_inv (cfg : Cfg) (ops : List Op) (k : Nat) : Inv cfg (final cfg Comp.empty (ops.take k)) :=
  final_inv (empty_inv cfg) _

end FailureTransitions

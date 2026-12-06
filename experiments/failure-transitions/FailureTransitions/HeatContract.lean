import FailureTransitions.Invariant

/-!
# The heat part: no advance outside the declared transition (H3, H4), loss (H9), reset and
recovery (H10), the declared failure (H11), identity (H12)

`heat_step` lists every way a successful operation changes the heat part. The theorems of this
module follow from it, from `Inv`, and from the theorems of stateful-lifecycle.
-/

namespace FailureTransitions

open HeatGrid

/-- Every way a successful operation changes the heat part: not at all; `initHeat` creates the
slot `count`; a `commit` applies `n` steps of a job that may be committed; a `resetHeat`, or a
`reinitHeat` of a lost instance, restores the initial cells at version 0; a `disposeHeat` disposes
of the instance. -/
theorem heat_step {cfg : Cfg} {c : Comp} {op : Op} {e : Eff} {o : Obs} (hc : Inv cfg c)
    (h : transition cfg c op = .ok (e, o)) :
    StatefulLifecycle.final cfg.P c.heat e.hops = c.heat ∨
    (∃ u, op = .initHeat u .ok ∧ StatefulLifecycle.final cfg.P c.heat e.hops =
      { c.heat.set c.heat.count (.live ⟨u, u, 0, .none⟩) with count := c.heat.count + 1 }) ∨
    (∃ id t j n i, op = .commit id t ∧ c.heat.slots id = .live i ∧ c.lostH id = false ∧
      c.jobs id = some j ∧ j.ticket = t ∧ j.commitSteps = some n ∧ e.jobs id = none ∧
      o = .committed (i.version + n) ∧
      StatefulLifecycle.final cfg.P c.heat e.hops =
        { c.heat.set id (.live ⟨i.init, steps cfg.P n i.committed, i.version + n, .none⟩) with
          nextTicket := c.heat.nextTicket + n }) ∨
    (∃ id i, (op = .resetHeat id ∨ ∃ a, op = .reinitHeat id a ∧ c.lostH id = true) ∧
      c.heat.slots id = .live i ∧ e.jobs id = none ∧
      StatefulLifecycle.final cfg.P c.heat e.hops = c.heat.set id (.live ⟨i.init, i.init, 0, .none⟩)) ∨
    (∃ id i, op = .disposeHeat id ∧ c.heat.slots id = .live i ∧
      StatefulLifecycle.final cfg.P c.heat e.hops = c.heat.set id .disposed) := by
  cases hop : op.isHeat with
  | false =>
    obtain ⟨hh, _⟩ := pat_op_eff hop h
    exact .inl (by rw [hh]; rfl)
  | true =>
  cases op <;> simp only [Op.isHeat, Bool.false_eq_true] at hop
  case initHeat u a =>
    simp only [transition] at h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      obtain ⟨_, rfl, _⟩ := sl_init_ok ht
      exact .inr (.inl ⟨u, rfl, sl_apply_ok ht⟩)
  case submitStep id k m a =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    repeat' (split at h)
    all_goals first | (cases h; done) | (cases h; exact .inl rfl)
  case completeStep id t inj =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    repeat' (split at h)
    all_goals first | (cases h; done) | (cases h; exact .inl rfl)
  case discardStep id t =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    repeat' (split at h)
    all_goals first | (cases h; done) | (cases h; exact .inl rfl)
  case queryState id v =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
    exact .inl (StatefulLifecycle.query_unchanged cfg.P c.heat id v)
  case commit id t =>
    obtain ⟨i, hs, hl, h⟩ := heatLive_ok h
    split at h
    · cases h
    · rename_i j hj
      split at h
      · cases h
      · rename_i ht
        split at h
        · cases h
        · split at h
          · rename_i n hn
            cases h
            exact .inr (.inr (.inl ⟨id, t, j, n, i, rfl, hs, hl, hj, by simpa using ht, hn,
              by simp [upd], rfl, final_cycles cfg.P id n c.heat i hs (hc.idle id i hs)⟩))
          · cases h
  case resetHeat id =>
    obtain ⟨i, hs, _, h⟩ := heatLive_ok h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      exact .inr (.inr (.inr (.inl ⟨id, i, .inl rfl, hs, by simp [upd],
        sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))⟩)))
  case reinitHeat id a =>
    obtain ⟨i, hs, h⟩ := heatAny_ok h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · split at h
        · cases h
          exact .inr (.inr (.inr (.inl ⟨id, i, .inr ⟨.ok, rfl, by simpa using hl⟩, hs, by simp [upd],
            sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))⟩)))
        · cases h
  case disposeHeat id =>
    obtain ⟨i, hs, h⟩ := heatAny_ok h
    split at h
    · cases h
    · obtain ⟨h', o', ht, rfl, _⟩ := fwdHeat_ok h
      exact .inr (.inr (.inr (.inr ⟨id, i, rfl, hs,
        sl_apply_ok (sl_dispose_ok (P := cfg.P) hs (hc.idle id i hs))⟩)))

/-! ## H3: no advance outside the declared transition -/

/-- H3: an operation changes the committed cells or the version of a heat instance only if it
commits a job of that instance that may be committed (`Job.commitSteps = some n`: completed, `n`
its steps, or failed in mode `pfx` after `n ≥ 1` steps), which applies exactly `n` steps; or
resets it; or reinitializes it after a loss (the initial cells, version 0). -/
theorem advance_only {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {i i' : StatefulLifecycle.Inst}
    (hc : Inv cfg c) (hs : c.heat.slots id = .live i)
    (hs' : (apply cfg c op).1.heat.slots id = .live i')
    (hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version) :
    (∃ t j n, op = .commit id t ∧ c.jobs id = some j ∧ j.ticket = t ∧ j.commitSteps = some n ∧
      i'.committed = steps cfg.P n i.committed ∧ i'.version = i.version + n) ∨
    (op = .resetHeat id ∧ i'.committed = i.init ∧ i'.version = 0) ∨
    (∃ a, op = .reinitHeat id a ∧ c.lostH id = true ∧ i'.committed = i.init ∧ i'.version = 0) := by
  have same : i' = i → False := fun h => by subst h; simp at hch
  unfold apply at hs'
  split at hs'
  · rename_i e o h
    simp only [Comp.run] at hs'
    rcases heat_step hc h with hf | ⟨u, rfl, hf⟩ | ⟨id', t, j, n, i0, rfl, hs0, _, hj, ht, hn, _, _, hf⟩ |
      ⟨id', i0, hop, hs0, _, hf⟩ | ⟨id', i0, rfl, hs0, hf⟩
    · rw [hf, hs] at hs'; exact (same (StatefulLifecycle.Slot.live.inj hs').symm).elim
    · rw [hf] at hs'
      have : id ≠ c.heat.count := Nat.ne_of_lt (hc.heat.live_lt hs)
      simp [this, hs] at hs'
      exact (same hs'.symm).elim
    · rw [hf] at hs'
      by_cases hid : id = id'
      · subst hid
        rw [hs] at hs0; cases hs0
        simp at hs'; subst hs'
        exact .inl ⟨t, j, n, rfl, hj, ht, hn, rfl, rfl⟩
      · simp [hid, hs] at hs'; exact (same hs'.symm).elim
    · rw [hf] at hs'
      by_cases hid : id = id'
      · subst hid
        rw [hs] at hs0; cases hs0
        simp at hs'; subst hs'
        rcases hop with rfl | ⟨a, rfl, hl⟩
        · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
        · exact .inr (.inr ⟨a, rfl, hl, rfl, rfl⟩)
      · simp [hid, hs] at hs'; exact (same hs'.symm).elim
    · rw [hf] at hs'
      by_cases hid : id = id'
      · subst hid; simp at hs'
      · simp [hid, hs] at hs'; exact (same hs'.symm).elim
  · rw [hs] at hs'; exact (same (StatefulLifecycle.Slot.live.inj hs').symm).elim

/-- H3: while the job of a heat instance may not be committed (submitted, failed in mode `all`,
or failed before its first step), no operation advances its version: the version stays or goes to
0 (a reset or a reinitialization). -/
theorem incomplete_no_advance {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {j : Job}
    {i i' : StatefulLifecycle.Inst} (hc : Inv cfg c) (hs : c.heat.slots id = .live i)
    (hj : c.jobs id = some j) (hn : j.commitSteps = none)
    (hs' : (apply cfg c op).1.heat.slots id = .live i') : i'.version ≤ i.version := by
  by_cases hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version
  · rcases advance_only hc hs hs' hch with ⟨t, j', n, _, hj', _, hn', _⟩ | ⟨_, _, hv⟩ | ⟨_, _, _, _, hv⟩
    · rw [hj] at hj'; cases hj'; rw [hn] at hn'; cases hn'
    · omega
    · omega
  · simp at hch; omega

/-! ## H4: the declared prefix -/

/-- A job may be committed exactly when it completed (all its `k` steps) or failed in mode `pfx`
after `n ≥ 1` steps (those `n`). -/
theorem commitSteps_spec (j : Job) (n : Nat) :
    j.commitSteps = some n ↔
      (j.phase = .completed ∧ n = j.k) ∨ (∃ cause, j.phase = .failed n cause ∧ j.mode = .pfx ∧ 1 ≤ n) := by
  unfold Job.commitSteps
  split
  · rename_i hp; simp [hp, eq_comm]
  · rename_i m cause hp hm
    split
    · rename_i h1; simp [hp, hm, h1]; omega
    · rename_i h1; simp [hp, hm]; omega
  · rename_i h1 h2
    constructor
    · intro h; cases h
    · rintro (⟨hp, _⟩ | ⟨cause, hp, hm, _⟩)
      · exact (h1 hp).elim
      · exact (h2 n cause hp hm).elim

/-- H4: a commit of a job that may be committed (`commitSteps = some n`) commits `n` steps:
the committed cells become `steps P n` of those before and the version grows by `n`, with no job
left. -/
theorem commit_prefix {cfg : Cfg} {c : Comp} {id t n : Nat} {j : Job} {i : StatefulLifecycle.Inst}
    (hc : Inv cfg c) (hs : c.heat.slots id = .live i) (hl : c.lostH id = false)
    (hj : c.jobs id = some j) (ht : j.ticket = t) (hn : j.commitSteps = some n) :
    (apply cfg c (.commit id t)).2 = .ok (.committed (i.version + n)) ∧
      (apply cfg c (.commit id t)).1.heat.slots id =
        .live ⟨i.init, steps cfg.P n i.committed, i.version + n, .none⟩ ∧
      (apply cfg c (.commit id t)).1.jobs id = none := by
  have hph : j.phase ≠ .submitted := fun h => by
    rcases (commitSteps_spec j n).mp hn with ⟨hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp] at h <;> cases h
  have htr : transition cfg c (.commit id t) =
      .ok ({ c.eff (cycles id c.heat.nextTicket n) [] with jobs := upd c.jobs id none },
        .committed (i.version + n)) := by
    simp only [transition, Comp.heatLive, hs, hl, hj, ht]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
    split
    · rename_i k hk; rw [hn] at hk; cases hk; rfl
    · rename_i hk; rw [hn] at hk; cases hk
  rw [apply_of_ok htr]
  refine ⟨rfl, ?_, by simp [Comp.run, upd]⟩
  simp only [Comp.run, Comp.eff]
  rw [final_cycles cfg.P id n c.heat i hs (hc.idle id i hs)]
  simp

/-- H4: a commit of a job that failed in mode `all`, or before its first step, fails with
`step_failed`. -/
theorem commit_failed {cfg : Cfg} {c : Comp} {id t m : Nat} {cause : Cause} {j : Job}
    {i : StatefulLifecycle.Inst} (hs : c.heat.slots id = .live i) (hl : c.lostH id = false)
    (hj : c.jobs id = some j) (ht : j.ticket = t) (hp : j.phase = .failed m cause)
    (hm : j.mode = .all ∨ m = 0) :
    transition cfg c (.commit id t) = .error (.heat .stepFailed) := by
  have hn : j.commitSteps = none := by
    unfold Job.commitSteps
    rw [hp]
    rcases hm with hm | hm
    · rw [hm]
    · cases j.mode
      · rfl
      · simp [hm]
  simp only [transition, Comp.heatLive, hs, hl, hj, ht, hp, hn]
  simp

/-- The declared position of a job is the first step whose input has a declared failure. -/
theorem declScan_spec (P : Params) (u : Cells) :
    ∀ (n i₀ : Nat), (∀ d c, declScan P u i₀ n = some (d, c) →
        i₀ ≤ d ∧ d < i₀ + n ∧ declFail P (steps P d u) = some c ∧
          ∀ i, i₀ ≤ i → i < d → declFail P (steps P i u) = none) ∧
      (declScan P u i₀ n = none → ∀ i, i₀ ≤ i → i < i₀ + n → declFail P (steps P i u) = none)
  | 0, i₀ => ⟨fun _ _ h => by simp [declScan] at h, fun _ i h1 h2 => by omega⟩
  | n + 1, i₀ => by
    have ih := declScan_spec P u n (i₀ + 1)
    simp only [declScan]
    cases hd : declFail P (steps P i₀ u) with
    | some c =>
      refine ⟨fun d c' h => ?_, fun h => by simp at h⟩
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, by omega, hd, fun i h1 h2 => by omega⟩
    | none =>
      refine ⟨fun d c' h => ?_, fun h i h1 h2 => ?_⟩
      · obtain ⟨a, b, hc', hb⟩ := ih.1 d c' h
        refine ⟨by omega, by omega, hc', fun i h1 h2 => ?_⟩
        by_cases hi : i = i₀
        · subst hi; exact hd
        · exact hb i (by omega) h2
      · by_cases hi : i = i₀
        · subst hi; exact hd
        · exact ih.2 h i (by omega) (by omega)

/-- H4: the position reported for a fault at step `j` is the earliest failing step: the declared
position `d` if `d ≤ min j (k - 1)` (the declared failure first at the same step), else the
fault. -/
theorem fault_position (cfg : Cfg) (u : Cells) (k jj : Nat) :
    heatPhase cfg u k (.fault jj) =
      match declPos cfg.P u k with
      | some (d, c) => if d ≤ min jj (k - 1) then .failed d c else .failed (min jj (k - 1)) .deviceFault
      | none => .failed (min jj (k - 1)) .deviceFault := rfl

/-! ## H11: the declared failure -/

theorem firstHigh_some {b : Nat} {u : Cells} {x : BitVec 32} (hx : x ∈ u) (hb : b ≤ x.toNat) :
    (firstHigh b u).isSome := by
  induction u with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [firstHigh]
    split
    · rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · simpa using ih hx

theorem firstHigh_none_of {b : Nat} {u : Cells} (h : ∀ x ∈ u, x.toNat < b) : firstHigh b u = none := by
  induction u with
  | nil => rfl
  | cons y ys ih =>
    simp only [firstHigh]
    have := h y (by simp)
    rw [if_neg (by omega), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- H11: the step with its declared failure satisfies the declaration of failure-outcomes, for
`n ≥ 1` cells and `1 ≤ s < 32`. -/
theorem step_satisfies (P : Params) (hn : 1 ≤ P.n) (hs1 : 1 ≤ P.s) (hs : P.s < 32) :
    Evidentc.Outcomes.Satisfies (stepReq P) (stepDecl P) (stepOutcome P) := by
  have hb : bound P < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 32 - P.s ≤ 31)) (by decide)
  have hbpos : 0 < bound P := Nat.two_pow_pos _
  have wit : (firstHigh (bound P) (List.replicate P.n (BitVec.ofNat 32 (bound P)))).isSome := by
    apply firstHigh_some (x := BitVec.ofNat 32 (bound P))
    · exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    · simp [Nat.mod_eq_of_lt hb]
  have zero : firstHigh (bound P) (List.replicate P.n (0 : BitVec 32)) = none :=
    firstHigh_none_of (fun x hx => by rw [(List.mem_replicate.mp hx).2]; simpa using hbpos)
  have expd : ∀ u, (stepDecl P).expected u =
      (firstHigh (bound P) u).map (fun i => ("range", i)) := by
    intro u
    cases hf : firstHigh (bound P) u <;>
      simp [Evidentc.Outcomes.Decl.expected, stepDecl, Evidentc.Outcomes.firstCase, hf]
  refine ⟨fun x hx => hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; simp [Evidentc.Outcomes.Decl.signature, stepDecl, stepReq]
  · simp [Evidentc.Outcomes.Decl.DistinctNames, stepDecl]
  · intro i hi
    simp [stepDecl] at hi; subst hi
    exact ⟨List.replicate P.n (BitVec.ofNat 32 (bound P)), by simp [stepDecl],
      by simp [Evidentc.Outcomes.firstIdx, stepDecl, wit]⟩
  · intro _
    refine ⟨List.replicate P.n 0, next P (List.replicate P.n 0), by simp [stepDecl], ?_⟩
    show (stepDecl P).expected _ = none ∧ (stepDecl P).success _ _ = true
    rw [expd, zero]
    simp [stepDecl]
  · intro u _
    cases hf : firstHigh (bound P) u with
    | none =>
      refine ⟨.ok (next P u), ?_⟩
      show (stepDecl P).expected u = none ∧ (stepDecl P).success u (next P u) = true
      rw [expd, hf]
      simp [stepDecl]
    | some i =>
      refine ⟨.err "range" i, ?_⟩
      show (stepDecl P).expected u = some ("range", i)
      rw [expd, hf]
      rfl
  · intro u _ n e h
    unfold stepOutcome at h
    cases hf : firstHigh (bound P) u <;> simp [hf] at h
    obtain ⟨rfl, rfl⟩ := h; simp [expd, hf]
  · intro u _ n e h
    rw [expd] at h
    cases hf : firstHigh (bound P) u <;> simp [hf] at h
    obtain ⟨rfl, rfl⟩ := h; simp [stepOutcome, hf]
  · intro u _ v h
    unfold stepOutcome at h
    cases hf : firstHigh (bound P) u <;> simp [hf] at h
    subst h
    rw [expd, hf]
    simp [stepDecl]
  · intro u _ h
    rw [expd] at h
    cases hf : firstHigh (bound P) u <;> simp [hf] at h
    exact ⟨next P u, by simp [stepOutcome, hf]⟩

/-- H11: a heat instance of version at least 1 has initial cells below `2^(32 - s)`: a step was
committed only from cells without the declared failure. Under the side condition of heat-grid
(`P.stable`, `s < 32`), its committed cells are `steps P v` of them, all below the bound, and every
step is the exact step over `Nat` (`HeatGrid.maxPrinciple_steps`). -/
theorem committed_exact {cfg : Cfg} {c : Comp} {id : Nat} {i : StatefulLifecycle.Inst}
    (hc : Inv cfg c) (hs : c.heat.slots id = .live i) (hv : 1 ≤ i.version)
    (hst : cfg.P.stable) (hs32 : cfg.P.s < 32) :
    InRange cfg.P i.init ∧ i.committed = steps cfg.P i.version i.init ∧
      ∀ k, (∀ y ∈ steps cfg.P k i.init, y.toNat < bound cfg.P) ∧
        ∀ x, x < cfg.P.n → (cellNext cfg.P (steps cfg.P k i.init) x).toNat =
          idealCell cfg.P ((steps cfg.P k i.init).map (·.toNat)) x := by
  have hr := hc.initRange id i hs hv
  have hl := (hc.heat.live id i hs).1
  have hb : 0 < bound cfg.P := Nat.two_pow_pos _
  have hm := maxPrinciple_steps cfg.P hs32 hst (m := 0) (M := bound cfg.P - 1)
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    i.init hl (fun x hx => ⟨Nat.zero_le _, by have := hr x hx; omega⟩)
  refine ⟨hr, (hc.heat.live id i hs).2.1, fun k => ⟨fun y hy => ?_, (hm k).2.2⟩⟩
  have := ((hm k).2.1 y hy).2
  omega

/-! ## H9: device loss, on the heat part -/

/-- H9: every operation that names a lost heat instance, other than `reinitHeat` and
`disposeHeat`, fails with `device_lost` (and so changes nothing). -/
theorem lost_heat_fails {cfg : Cfg} {c : Comp} {op : Op} {id : Nat} {i : StatefulLifecycle.Inst}
    (hs : c.heat.slots id = .live i) (hl : c.lostH id = true) (ht : op.heatTarget = some id)
    (hr : ∀ a, op ≠ .reinitHeat id a) (hd : op ≠ .disposeHeat id) :
    transition cfg c op = .error .deviceLost := by
  cases op <;> simp only [Op.heatTarget, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
    first
    | (exact (hr _ rfl).elim)
    | (exact (hd rfl).elim)
    | simp [transition, Comp.heatLive, hs, hl]

/-- After `lose`, every heat instance that was live is lost and has no job. -/
theorem lose_heat {cfg : Cfg} {c : Comp} {id : Nat} {i : StatefulLifecycle.Inst}
    (hs : c.heat.slots id = .live i) :
    (apply cfg c .lose).1.lostH id = true ∧ (apply cfg c .lose).1.jobs id = none ∧
      (apply cfg c .lose).1.heat = c.heat := by
  simp [apply, transition, Comp.run, Comp.eff, liveH, hs, StatefulLifecycle.final]

/-! ## H10: reset and recovery of a heat instance -/

/-- A restored heat instance answers `queryState id 0` with its initial cells. -/
theorem restored_query {cfg : Cfg} {c : Comp} {id : Nat} {u : Cells}
    (hs : c.heat.slots id = .live ⟨u, u, 0, .none⟩) (hl : c.lostH id = false) :
    (apply cfg c (.queryState id 0)).2 = .ok (.heat (.state 0 u)) := by
  simp [apply, transition, Comp.heatLive, hs, hl, fwdHeat, StatefulLifecycle.transition,
    StatefulLifecycle.Comp.withLive]

/-- H10: after a successful `resetHeat`, the instance has no job, holds its initial cells at
version 0, and `queryState id 0` returns them. -/
theorem reset_restores {cfg : Cfg} {c : Comp} {id : Nat} {i : StatefulLifecycle.Inst} {e : Eff}
    {o : Obs} (hc : Inv cfg c) (hs : c.heat.slots id = .live i)
    (h : transition cfg c (.resetHeat id) = .ok (e, o)) :
    (c.run cfg.P e).heat.slots id = .live ⟨i.init, i.init, 0, .none⟩ ∧ (c.run cfg.P e).jobs id = none ∧
      (apply cfg (c.run cfg.P e) (.queryState id 0)).2 = .ok (.heat (.state 0 i.init)) := by
  obtain ⟨i1, hs1, hl, h⟩ := heatLive_ok h
  rw [hs] at hs1; cases hs1
  split at h
  · cases h
  · obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h
    have hf := sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))
    have hslot : (c.run cfg.P { c.eff [.reset id] [] with jobs := upd c.jobs id none }).heat.slots id =
        .live ⟨i.init, i.init, 0, .none⟩ := by
      simp [Comp.run, Comp.eff, hf]
    exact ⟨hslot, by simp [Comp.run, upd], restored_query hslot (by simpa [Comp.run, Comp.eff] using hl)⟩

/-- H10: after a successful `reinitHeat` (of a lost instance), the instance is not lost, has no
job, holds its initial cells at version 0, and `queryState id 0` returns them. -/
theorem reinit_restores {cfg : Cfg} {c : Comp} {id : Nat} {i : StatefulLifecycle.Inst} {a : Alloc}
    {e : Eff} {o : Obs} (hc : Inv cfg c) (hs : c.heat.slots id = .live i)
    (h : transition cfg c (.reinitHeat id a) = .ok (e, o)) :
    c.lostH id = true ∧ a = .ok ∧ o = .reinitialized ∧
    (c.run cfg.P e).lostH id = false ∧
    (c.run cfg.P e).heat.slots id = .live ⟨i.init, i.init, 0, .none⟩ ∧ (c.run cfg.P e).jobs id = none ∧
      (apply cfg (c.run cfg.P e) (.queryState id 0)).2 = .ok (.heat (.state 0 i.init)) := by
  obtain ⟨i1, hs1, h⟩ := heatAny_ok h
  rw [hs] at hs1; cases hs1
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · split at h
      · cases h
        have hf := sl_apply_ok (sl_reset_ok (P := cfg.P) hs (hc.idle id i hs))
        have hslot : (c.run cfg.P { c.eff [.reset id] [] with
            jobs := upd c.jobs id none, lostH := upd c.lostH id false }).heat.slots id =
            .live ⟨i.init, i.init, 0, .none⟩ := by
          simp [Comp.run, Comp.eff, hf]
        have hl' : (c.run cfg.P { c.eff [.reset id] [] with
            jobs := upd c.jobs id none, lostH := upd c.lostH id false }).lostH id = false := by
          simp [Comp.run, upd]
        exact ⟨by simpa using hl, rfl, rfl, hl', hslot, by simp [Comp.run, upd], restored_query hslot hl'⟩
      · cases h

/-! ## H12: instance identity on the heat part -/

/-- H12: an operation that names heat instance `a` leaves every other heat slot, its job and its
loss flag, and the whole pattern part, unchanged. -/
theorem heat_frame {cfg : Cfg} {c : Comp} {op : Op} {a b : Nat} (hc : Inv cfg c)
    (ht : op.heatTarget = some a) (hb : b ≠ a) :
    let c' := (apply cfg c op).1
    c'.heat.slots b = c.heat.slots b ∧ c'.jobs b = c.jobs b ∧ c'.lostH b = c.lostH b ∧ c'.pat = c.pat := by
  intro c'
  unfold c' apply
  split
  · rename_i e o h
    simp only [Comp.run]
    have hslot : (StatefulLifecycle.final cfg.P c.heat e.hops).slots b = c.heat.slots b := by
      rcases heat_step hc h with hf | ⟨u, rfl, _⟩ | ⟨id, t, _, _, _, rfl, _, _, _, _, _, _, _, hf⟩ |
        ⟨id, _, hop, _, _, hf⟩ | ⟨id, _, rfl, _, hf⟩
      · rw [hf]
      · simp [Op.heatTarget] at ht
      · simp [Op.heatTarget] at ht; subst ht; rw [hf]; simp [hb]
      · rcases hop with rfl | ⟨_, rfl, _⟩ <;> simp [Op.heatTarget] at ht <;> subst ht <;> rw [hf] <;>
          simp [hb]
      · simp [Op.heatTarget] at ht; subst ht; rw [hf]; simp [hb]
    refine ⟨hslot, ?_⟩
    cases op <;> simp only [Op.heatTarget, reduceCtorEq, Option.some.injEq] at ht <;> subst ht <;>
      unfold transition at h <;> simp only [Comp.heatLive, Comp.heatAny] at h
    all_goals repeat' (split at h)
    all_goals first
      | (cases h; done)
      | (obtain ⟨_, _, _, rfl, _⟩ := fwdHeat_ok h; simp [Comp.eff, upd, hb, DerivedReuse.final])
      | (cases h; simp [Comp.eff, upd, hb, DerivedReuse.final])
  · exact ⟨rfl, rfl, rfl, rfl⟩

end FailureTransitions

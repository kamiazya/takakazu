import LifecycleCompose.Facets
import StatefulLifecycle

/-!
# stateful-lifecycle as an instance (H2)

`heat P` is the lifecycle with `step := StatefulLifecycle.transition P`, its invariant
`Comp.Inv P` and the obligations discharged by `empty_inv` and `transition_inv`; its generic
`apply` and `final` are those of the experiment (`heat_apply`, `heat_final`, by `rfl`).

The reference `heatRef P` holds per instance only the initial cells, the version and the phase
of the pending step (`RInst`): no committed cells and no computed result. Its `query id v`
observes `HeatGrid.steps P v` of the initial cells. `heatRefines` relates the two by the
abstraction `abs` (which forgets the cells), from the representation part of `Inst.Inv`.

Facets: the identity (`heatId`, by `frame` and `init_frame`) and the points (`heatPoints`:
obligation (i) by `advance_only_by_commit_or_reset`; obligation (ii) by a certificate whose
local lemma is `pend_step`, what one step does to the pending step of an instance).
-/

namespace LifecycleCompose

open StatefulLifecycle HeatGrid

/-- stateful-lifecycle as a lifecycle. Its failures are all of class `unsupported`: none is a
failure of the computation (a fault is an observation of `complete`). -/
def heat (P : Params) : Lifecycle Op Failure where
  State := Comp
  Obs := Obs
  empty := Comp.empty
  step := transition P
  cls _ := .unsupported
  Inv := Comp.Inv P
  empty_inv := empty_inv P
  step_inv := transition_inv

/-- Criterion 2: the generic `apply` of the instance is `StatefulLifecycle.apply P`. -/
theorem heat_apply (P : Params) : (heat P).apply = StatefulLifecycle.apply P := by
  funext c op
  cases h : transition P c op <;> simp [Lifecycle.apply, StatefulLifecycle.apply, heat, h]

theorem heat_final (P : Params) : (heat P).final = StatefulLifecycle.final P := by
  funext c ops; simp only [Lifecycle.final, StatefulLifecycle.final, heat_apply]; rfl

/-- The identity facet: instances by number. -/
def heatId (P : Params) : Identity (heat P) where
  Id := Nat
  Slot := Slot
  target := Op.target
  inst c id := c.slots id
  frame ht hb := by rw [heat_apply]; exact frame ht hb
  frame_none := by
    intro c op ht
    cases op <;> simp only [Op.target, reduceCtorEq] at ht
    exact ⟨c.count, fun _ hb => by rw [heat_apply]; exact init_frame hb⟩

/-! ## The reference -/

/-- The phase of a pending step, without its result. -/
inductive RPend where
  | none
  | submitted (t : Nat)
  | completed (t : Nat)
  | faulted (t : Nat)

/-- An instance of the reference: initial cells, version, phase of the pending step. -/
structure RInst where
  init : Cells
  version : Nat
  pending : RPend

inductive RSlot where
  | fresh
  | live (i : RInst)
  | disposed

structure RComp where
  slots : Nat → RSlot
  count : Nat
  nextTicket : Nat

def RComp.set (c : RComp) (id : Nat) (s : RSlot) : RComp :=
  { c with slots := fun j => if j = id then s else c.slots j }

def RComp.withLive (c : RComp) (id : Nat) (f : RInst → Except Failure (RComp × Obs)) :
    Except Failure (RComp × Obs) :=
  match c.slots id with
  | .fresh => .error .uninitialized
  | .disposed => .error .disposed
  | .live i => f i

/-- The failure of an operation with ticket `t` on the pending step `p`, if any. -/
def rticket : RPend → Nat → Option Failure
  | .none, _ => some .idle
  | .submitted t', t | .completed t', t | .faulted t', t => if t = t' then none else some .staleTicket

/-- The reference table: no cells are kept; a query recomputes `steps P v` of the initial cells. -/
def rstep (P : Params) (c : RComp) : Op → Except Failure (RComp × Obs)
  | .init u =>
    if u.length = P.n then
      .ok ({ c.set c.count (.live ⟨u, 0, .none⟩) with count := c.count + 1 }, .created c.count)
    else .error .badInit
  | .submit id => c.withLive id fun i =>
    match i.pending with
    | .none => .ok ({ c.set id (.live { i with pending := .submitted c.nextTicket }) with
        nextTicket := c.nextTicket + 1 }, .submitted c.nextTicket)
    | _ => .error .busy
  | .complete id t ok => c.withLive id fun i =>
    match rticket i.pending t, i.pending with
    | some e, _ => .error e
    | none, .submitted _ => if ok then .ok (c.set id (.live { i with pending := .completed t }), .completed t)
        else .ok (c.set id (.live { i with pending := .faulted t }), .faulted t)
    | none, _ => .error .alreadyCompleted
  | .commit id t => c.withLive id fun i =>
    match rticket i.pending t, i.pending with
    | some e, _ => .error e
    | none, .completed _ => .ok (c.set id (.live ⟨i.init, i.version + 1, .none⟩), .committed (i.version + 1))
    | none, .faulted _ => .error .stepFailed
    | none, _ => .error .notCompleted
  | .discard id t => c.withLive id fun i =>
    match rticket i.pending t, i.pending with
    | some e, _ => .error e
    | none, .submitted _ => .error .busy
    | none, _ => .ok (c.set id (.live { i with pending := .none }), .discarded t)
  | .query id v => c.withLive id fun i =>
    if v = i.version then .ok (c, .state v (steps P v i.init))
    else if v < i.version then .error .staleVersion
    else .error .notCommitted
  | .reset id => c.withLive id fun i =>
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id (.live ⟨i.init, 0, .none⟩), .reset)
  | .dispose id => c.withLive id fun i =>
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id .disposed, .disposed)

/-- The reference as a lifecycle (no invariant is needed). -/
def heatRef (P : Params) : Lifecycle Op Failure where
  State := RComp
  Obs := Obs
  empty := ⟨fun _ => .fresh, 0, 0⟩
  step := rstep P
  cls _ := .unsupported
  Inv _ := True
  empty_inv := trivial
  step_inv _ _ := trivial

def absP : Pending → RPend
  | .none => .none
  | .submitted t => .submitted t
  | .completed t _ => .completed t
  | .faulted t => .faulted t

def absS : Slot → RSlot
  | .fresh => .fresh
  | .live i => .live ⟨i.init, i.version, absP i.pending⟩
  | .disposed => .disposed

/-- The abstraction: the cells and the computed results are forgotten. -/
def abs (c : Comp) : RComp := ⟨fun id => absS (c.slots id), c.count, c.nextTicket⟩

/-- Closes `ok (abs-of-the-reference-update) = ok (abs of the update)`. -/
macro "abs_close" : tactic => `(tactic| first
  | rfl
  | (simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, abs, Comp.set, RComp.set, RComp.mk.injEq,
      and_true, true_and]
     funext j; split <;> rename_i hj <;> (try simp only [hj, ite_true, ite_false]) <;> rfl)
  | simp_all [Except.map]
  | (simp_all only [Except.map, Except.ok.injEq, Prod.mk.injEq, abs, Comp.set, RComp.set, RComp.mk.injEq,
      and_true, true_and]
     funext j; split <;> rename_i hj <;> (try simp only [hj, ite_true, ite_false]) <;> rfl))

/-- Under the invariant, the reference step of the abstraction is the abstraction of the step. -/
theorem rstep_abs {P : Params} {c : Comp} (hc : c.Inv P) (op : Op) :
    rstep P (abs c) op = (transition P c op).map fun p => (abs p.1, p.2) := by
  cases op with
  | init u => simp only [rstep, transition]; split <;> abs_close
  | query id v =>
    simp only [rstep, transition, RComp.withLive, Comp.withLive]
    rcases hs : c.slots id with _ | i | _ <;> simp only [abs, hs, absS] <;> try rfl
    rw [(hc.live id i hs).2.1]
    split
    · subst v; rfl
    · split <;> rfl
  | submit id | complete id _ _ | commit id _ | discard id _ | reset id | dispose id =>
    simp only [rstep, transition, RComp.withLive, Comp.withLive, withTicket]
    rcases hs : c.slots id with _ | i | _ <;> simp only [abs, hs, absS] <;> try rfl
    rcases hp : i.pending <;> simp only [absP, rticket, ticketFailure] <;> (repeat' split) <;> abs_close

/-- H2: the heat component refines its reference; observations are equal. -/
def heatRefines (P : Params) : Refinement (heat P) (heatRef P) where
  RObs := Eq
  R c a := a = abs c
  init := rfl
  step := by
    intro c a op hc hr
    subst hr
    show RelRes _ (transition P c op) (rstep P (abs c) op)
    rw [rstep_abs hc]
    rcases transition P c op with e | ⟨c', o⟩ <;> simp [RelRes, Except.map] <;> exact ⟨rfl, rfl⟩

/-! ## The points facet -/

/-- The phase of a step; a ticket is the pair (instance, ticket number). -/
def heatPhase (op : Op) (o : Obs) : Option (Phase (Nat × Nat) Nat) :=
  match op with
  | .init _ => match o with | .created id => some (.created id) | _ => none
  | .submit id => match o with | .submitted t => some (.submitted (id, t)) | _ => none
  | .complete id t ok => some (if ok then .completed (id, t) else .faulted (id, t))
  | .commit id t => some (.committed (id, t))
  | .discard id t => some (.discarded (id, t))
  | .reset id => some (.reset id)
  | .query .. | .dispose _ => none

/-- What one successful step does to the pending step of an instance `id` that is live after it:
the slot is unchanged, or the pending step is none, a submission with the next ticket, or the
completion (`ok`) or fault of the submitted step by `complete id t ok`. The ticket counter does not
go down. -/
theorem pend_step {P : Params} {c c' : Comp} {op : Op} {o : Obs}
    (h : transition P c op = .ok (c', o)) :
    c.nextTicket ≤ c'.nextTicket ∧ ∀ id i', c'.slots id = .live i' → c.slots id = .live i' ∨
      i'.pending = .none ∨ i'.pending = .submitted c.nextTicket ∨
      ∃ i t ok, c.slots id = .live i ∧ i.pending = .submitted t ∧ op = .complete id t ok ∧
        (ok = true → ∃ r, i'.pending = .completed t r) ∧ (ok = false → i'.pending = .faulted t) := by
  have other : ∀ a id i', op.target = some a → id ≠ a → c'.slots id = .live i' → c.slots id = .live i' :=
    fun a id i' ht hid hs' => by rw [← transition_slots_ne ht hid h]; exact hs'
  cases op with
  | init u =>
    simp only [transition] at h; split at h <;> cases h
    refine ⟨Nat.le_refl _, fun id i' hs' => ?_⟩
    by_cases hid : id = c.count
    · subst hid; simp at hs'; subst hs'; exact .inr (.inl rfl)
    · simp [hid] at hs'; exact .inl hs'
  | query a v =>
    obtain ⟨i, _, h⟩ := withLive_ok h
    split at h
    · cases h; exact ⟨Nat.le_refl _, fun _ _ hs' => .inl hs'⟩
    · split at h <;> cases h
  | submit a =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
    refine ⟨Nat.le_succ _, fun id i' hs' => ?_⟩
    by_cases hid : id = a
    · subst hid; simp at hs'; subst hs'; exact .inr (.inr (.inl rfl))
    · exact .inl (other a id i' rfl hid hs')
  | complete a t ok =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨htk, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> try cases h
    rename_i t'
    simp only [hp, Pending.ticket, Option.some.injEq] at htk; subst htk
    cases ok <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> refine ⟨by simp, fun id i' hs' => ?_⟩ <;>
      by_cases hid : id = a
    all_goals first
      | exact .inl (other a id i' rfl hid hs')
      | (subst hid; simp at hs'; subst hs'
         exact .inr (.inr (.inr ⟨i, t', _, hs, hp, rfl, by simp, by simp⟩)))
  | commit a t | discard a t =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨_, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
    all_goals refine ⟨Nat.le_refl _, fun id i' hs' => ?_⟩
    all_goals by_cases hid : id = a
    all_goals first
      | exact .inl (other a id i' rfl hid hs')
      | (subst hid; simp at hs'; subst hs'; exact .inr (.inl rfl))
  | reset a | dispose a =>
    obtain ⟨i, hs, h⟩ := withLive_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
    all_goals refine ⟨Nat.le_refl _, fun id i' hs' => ?_⟩
    all_goals by_cases hid : id = a
    all_goals first
      | exact .inl (other a id i' rfl hid hs')
      | (subst hid; simp at hs'; try (subst hs'; exact .inr (.inl rfl)))

theorem step_apply {P : Params} {c c' : Comp} {op : Op} {o : Obs} (h : transition P c op = .ok (c', o)) :
    (StatefulLifecycle.apply P c op).1 = c' := by
  simp [StatefulLifecycle.apply, h]

/-- The points facet of the heat component. -/
def heatPoints (P : Params) : Points (heat P) Nat where
  Tk := Nat × Nat
  phase := heatPhase
  declaredPartial _ := false
  Can k c := ∃ i r, c.slots k.1 = .live i ∧ i.pending = .completed k.2 r
  Dead k c := k.2 < c.nextTicket ∧ ∀ i, c.slots k.1 = .live i →
    (∀ r, i.pending ≠ .completed k.2 r) ∧ i.pending ≠ .submitted k.2
  can_empty _ := fun ⟨_, _, h, _⟩ => by cases h
  commit_can := by
    intro c c' op o k hc h hp _
    cases op <;> simp only [heatPhase] at hp <;> (try split at hp) <;> (try split at hp) <;>
      first
        | (cases o <;> cases hp); done
        | simp only [Option.some.injEq, reduceCtorEq] at hp
    cases hp
    rename_i id t
    obtain ⟨i, hs, h⟩ := withLive_ok h
    obtain ⟨htk, h⟩ := withTicket_ok h
    cases hp : i.pending <;> rw [hp] at h <;> cases h
    simp only [hp, Pending.ticket, Option.some.injEq] at htk; subst htk
    exact ⟨i, _, hs, hp⟩
  can_step := by
    intro c c' op o k hc h ⟨i', r, hs', hp'⟩
    rcases (pend_step h).2 _ _ hs' with hs | hp | hp | ⟨i, t, ok, hs, hp, rfl, h1, h2⟩
    · exact .inl ⟨i', r, hs, hp'⟩
    · rw [hp'] at hp; cases hp
    · rw [hp'] at hp; cases hp
    · cases ok
      · rw [h2 rfl] at hp'; cases hp'
      · obtain ⟨r', hr⟩ := h1 rfl; rw [hp'] at hr; cases hr; exact .inr rfl
  fault_dead := by
    intro c c' op o k hc h hp
    cases op <;> simp only [heatPhase] at hp <;> (try split at hp) <;> (try split at hp) <;>
      first
        | (cases o <;> cases hp); done
        | simp only [Option.some.injEq, reduceCtorEq, Phase.faulted.injEq] at hp
    rename_i id t ok hok
    simp only [Bool.not_eq_true] at hok; subst hok; subst hp
    obtain ⟨i, hs, h'⟩ := withLive_ok h
    obtain ⟨htk, h'⟩ := withTicket_ok h'
    have hlt := Pending.ticket_lt (hc.live id i hs).2.2 htk
    cases hp : i.pending <;> rw [hp] at h' <;> try cases h'
    refine ⟨hlt, fun i' hs' => ?_⟩
    cases (StatefulLifecycle.Comp.set_slots_self c id _).symm.trans hs'; simp
  dead_step := by
    intro c c' op o k hc h ⟨hlt, hd⟩
    obtain ⟨hmono, hst⟩ := pend_step h
    refine ⟨Nat.lt_of_lt_of_le hlt hmono, fun i' hs' => ?_⟩
    rcases hst _ _ hs' with hs | hp | hp | ⟨i, t, ok, hs, hp, rfl, h1, h2⟩
    · exact hd i' hs
    · rw [hp]; exact ⟨fun _ e => (by cases e), fun e => (by cases e)⟩
    · rw [hp]; exact ⟨fun _ e => (by cases e), fun e => (by have := Pending.submitted.inj e; omega)⟩
    · by_cases htk : t = k.2
      · subst htk; exact absurd hp (hd i hs).2
      · cases ok
        · rw [h2 rfl]; exact ⟨fun _ e => (by cases e), fun e => (by cases e)⟩
        · obtain ⟨r, hr⟩ := h1 rfl
          rw [hr]; exact ⟨fun _ e => htk (Pending.completed.inj e).1, fun e => (by cases e)⟩
  dead_can := fun _ ⟨_, hd⟩ ⟨i, r, hs, hp⟩ => (hd i hs).1 r hp
  C := Cells × Nat
  owner := Prod.fst
  committed c id := match c.slots id with | .live i => some (i.committed, i.version) | _ => none
  advance := by
    intro c c' op o a x x' hc h hx hx' hne
    split at hx <;> cases hx; split at hx' <;> cases hx'
    rename_i i hs _ i' hs'
    have hch : i'.committed ≠ i.committed ∨ i'.version ≠ i.version := by
      by_cases h1 : i'.committed = i.committed
      · exact .inr fun h2 => hne (by rw [h1, h2])
      · exact .inl h1
    rcases advance_only_by_commit_or_reset hc hs (by rw [step_apply h]; exact hs') hch with
      ⟨t, r, rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl ⟨(a, t), rfl, rfl⟩
    · exact .inr (.inl rfl)

end LifecycleCompose

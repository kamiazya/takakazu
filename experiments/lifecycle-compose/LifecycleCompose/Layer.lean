import LifecycleCompose.Facets

/-!
# The forwarding layer (H5)

A layer (`Layer L COp CFail`) over a base lifecycle `L` has its own state `X` and a table `plan`
that, for a composite operation, fails with a composite failure or returns its next own state, the
base operations it forwards and a composite observation. The composite (`Layer.toLifecycle`)
applies the forwarded operations with `L.final`; its invariant is the base invariant and the
layer's own `LInv`, preserved by the layer's obligation `plan_inv`. Failure propagation is
`unchecked` by default (a forwarded operation that fails is skipped by `L.final`); the layer is in
mode `checked` when it proves `Checked`: every operation it forwards succeeds.

Generic theorems: the base part after a composite history is `L.final L.empty` of the forwarded
operations (`base_reachable`), so the base invariant (`base_inv`), every refinement of the base
(`base_refine`) and the reuse facet of the base (`base_hits`) hold for the forwarded history; a
composite failure changes nothing (`fail_keeps`); in mode `checked` a composite step that does
not fail applies all its forwarded operations (`checked_step`); the layer's invariant holds after
every prefix (`layer_inv`). `Layer.Order` states which composite steps have which phase over the
base steps, and gives the composite the obligation (ii) of the points facet (`Order.steps`).
-/

namespace LifecycleCompose

variable {Op Fail COp CFail : Type}

/-- A forwarding layer over the base lifecycle `L`. -/
structure Layer (L : Lifecycle Op Fail) (COp CFail : Type) where
  X : Type
  CObs : Type
  x0 : X
  plan : X × L.State → COp → Except CFail (X × List Op × CObs)
  ccls : CFail → FailClass
  LInv : X × L.State → Prop
  inv0 : LInv (x0, L.empty)
  plan_inv : ∀ {x s cop x' ops o}, L.Inv s → LInv (x, s) → plan (x, s) cop = .ok (x', ops, o) →
    LInv (x', L.final s ops)

namespace Layer

variable {L : Lifecycle Op Fail} (Y : Layer L COp CFail)

/-- The composite lifecycle of a layer. -/
def toLifecycle : Lifecycle COp CFail where
  State := Y.X × L.State
  Obs := Y.CObs
  empty := (Y.x0, L.empty)
  step xs cop := match Y.plan xs cop with
    | .ok (x', ops, o) => .ok ((x', L.final xs.2 ops), o)
    | .error e => .error e
  cls := Y.ccls
  Inv xs := L.Inv xs.2 ∧ Y.LInv xs
  empty_inv := ⟨L.empty_inv, Y.inv0⟩
  step_inv := by
    intro xs xs' cop o hs h
    split at h <;> cases h
    exact ⟨Lifecycle.final_inv hs.1 _, Y.plan_inv hs.1 hs.2 (by assumption)⟩

theorem step_ok {xs xs' : Y.X × L.State} {cop : COp} {o : Y.CObs}
    (h : Y.toLifecycle.step xs cop = .ok (xs', o)) :
    ∃ ops, Y.plan xs cop = .ok (xs'.1, ops, o) ∧ xs'.2 = L.final xs.2 ops := by
  cases hp : Y.plan xs cop with
  | error e => simp [toLifecycle, hp] at h
  | ok r =>
    obtain ⟨x', ops, o'⟩ := r
    simp only [toLifecycle, hp, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ops, rfl, rfl⟩

/-- The base operations that a composite operation forwards (none on a failure). -/
def fwd (xs : Y.X × L.State) (cop : COp) : List Op :=
  match Y.plan xs cop with
  | .ok (_, ops, _) => ops
  | .error _ => []

/-- The base operations that a composite sequence forwards, flattened. -/
def fwdOf : Y.X × L.State → List COp → List Op
  | _, [] => []
  | xs, cop :: cops => Y.fwd xs cop ++ fwdOf (Y.toLifecycle.apply xs cop).1 cops

theorem apply_base (xs : Y.X × L.State) (cop : COp) :
    (Y.toLifecycle.apply xs cop).1.2 = L.final xs.2 (Y.fwd xs cop) := by
  unfold Lifecycle.apply fwd
  cases h : Y.plan xs cop with
  | ok r => obtain ⟨x', ops, o⟩ := r; simp [toLifecycle, h]
  | error e => simp [toLifecycle, h]; rfl

theorem final_base (xs : Y.X × L.State) (cops : List COp) :
    (Y.toLifecycle.final xs cops).2 = L.final xs.2 (Y.fwdOf xs cops) := by
  induction cops generalizing xs with
  | nil => rfl
  | cons cop cops ih =>
    rw [Lifecycle.final_cons (L := Y.toLifecycle) xs, ih (Y.toLifecycle.apply xs cop).1, apply_base,
      fwdOf, Lifecycle.final_append]

/-- The base part after a composite history is the base after the forwarded operations. -/
theorem base_reachable (cops : List COp) :
    (Y.toLifecycle.final Y.toLifecycle.empty cops).2 = L.final L.empty (Y.fwdOf Y.toLifecycle.empty cops) :=
  Y.final_base _ cops

theorem base_inv (cops : List COp) : L.Inv (Y.toLifecycle.final Y.toLifecycle.empty cops).2 := by
  rw [base_reachable]; exact Lifecycle.final_inv L.empty_inv _

/-- Every refinement of the base relates the base part after a composite history to the reference
after the forwarded operations. -/
theorem base_refine {A : Lifecycle Op Fail} (ρ : Refinement L A) (cops : List COp) :
    ρ.R (Y.toLifecycle.final Y.toLifecycle.empty cops).2 (A.final A.empty (Y.fwdOf Y.toLifecycle.empty cops)) := by
  rw [base_reachable]; exact ρ.final_rel L.empty_inv ρ.init _

/-- The reuse facet of the base holds for the forwarded history: a hit at position `k` of it is
permitted by the forwarded operations before it. -/
theorem base_hits (U : Reuse L) (cops : List COp) {k : Nat} {op : Op} {o : L.Obs} {κ : U.Key}
    (hop : (Y.fwdOf Y.toLifecycle.empty cops)[k]? = some op)
    (h : (L.results L.empty (Y.fwdOf Y.toLifecycle.empty cops))[k]? = some (.ok o))
    (hk : U.hit op o = some κ) : U.Permits ((Y.fwdOf Y.toLifecycle.empty cops).take k) κ :=
  U.hit_at hop h hk

/-- A composite failure changes nothing. -/
theorem fail_keeps {xs xs' : Y.X × L.State} {cop : COp} {e : CFail}
    (h : Y.toLifecycle.apply xs cop = (xs', .error e)) : xs' = xs :=
  Lifecycle.apply_error h

/-- The layer's invariant (and the base's) holds after every prefix of every composite sequence. -/
theorem layer_inv (cops : List COp) (k : Nat) :
    Y.LInv (Y.toLifecycle.final Y.toLifecycle.empty (cops.take k)) :=
  (Lifecycle.prefix_inv (L := Y.toLifecycle) cops k).2

/-- Every operation of the sequence succeeds, each from the state the previous ones left. -/
def AllOk (L : Lifecycle Op Fail) : L.State → List Op → Prop
  | _, [] => True
  | s, op :: ops => ∃ s' o, L.step s op = .ok (s', o) ∧ AllOk L s' ops

/-- Mode `checked`: under the invariants, every operation the layer forwards succeeds. -/
def Checked : Prop :=
  ∀ {x s cop x' ops o}, L.Inv s → Y.LInv (x, s) → Y.plan (x, s) cop = .ok (x', ops, o) → AllOk L s ops

/-- In mode `checked`, a composite step either fails (and changes nothing, `fail_keeps`) or applies
all its forwarded operations. -/
theorem checked_step (hc : Y.Checked) {xs xs' : Y.X × L.State} {cop : COp} {o : Y.CObs}
    (hs : Y.toLifecycle.Inv xs) (h : Y.toLifecycle.step xs cop = .ok (xs', o)) :
    ∃ ops, Y.plan xs cop = .ok (xs'.1, ops, o) ∧ AllOk L xs.2 ops ∧ xs'.2 = L.final xs.2 ops := by
  obtain ⟨ops, hp, h2⟩ := Y.step_ok h
  exact ⟨ops, hp, hc hs.1 hs.2 hp, h2⟩

/-- The phases of the composite steps over a base with the points facet `S`: which composite
steps commit, complete or fault a ticket of the base, and the layer's proof that a commit is
possible only where the base can commit it (unless declared partial), that a completion of the
base is forwarded only by a composite completion, and that a composite fault leaves the ticket
dead in the base. -/
structure Order {Id : Type} (S : Steps L Id) where
  phase : COp → Y.CObs → Option (Phase S.Tk Id)
  declaredPartial : Phase S.Tk Id → Bool
  forwards_commit : ∀ {x s cop x' ops o t}, L.Inv s → Y.LInv (x, s) →
    Y.plan (x, s) cop = .ok (x', ops, o) → phase cop o = some (.committed t) →
    declaredPartial (.committed t) = false → S.Can t s
  forwards_completion : ∀ {x s cop x' ops o t}, L.Inv s → Y.LInv (x, s) →
    Y.plan (x, s) cop = .ok (x', ops, o) → some (.completed t) ∈ S.phases s ops →
    phase cop o = some (.completed t)
  forwards_fault : ∀ {x s cop x' ops o t}, L.Inv s → Y.LInv (x, s) →
    Y.plan (x, s) cop = .ok (x', ops, o) → phase cop o = some (.faulted t) → S.Dead t (L.final s ops)

/-- The steps of the composite, from those of the base and the layer's `Order`: the composite
satisfies obligation (ii) (`Steps.commit_after_completion`). -/
def Order.steps {Id : Type} {S : Steps L Id} (Ω : Y.Order S) : Steps Y.toLifecycle Id where
  Tk := S.Tk
  phase := Ω.phase
  declaredPartial := Ω.declaredPartial
  Can t xs := S.Can t xs.2
  Dead t xs := S.Dead t xs.2
  can_empty := S.can_empty
  commit_can := by
    intro xs xs' cop o t hs h hp hd
    obtain ⟨ops, h, -⟩ := Y.step_ok h
    exact Ω.forwards_commit hs.1 hs.2 h hp hd
  can_step := by
    intro xs xs' cop o t hs h hc
    obtain ⟨ops, hp, h2⟩ := Y.step_ok h
    rw [show S.Can t xs'.2 = S.Can t (L.final xs.2 ops) by rw [h2]] at hc
    exact ((S.history hs.1 ops t).1 hc).imp id (Ω.forwards_completion hs.1 hs.2 hp)
  fault_dead := by
    intro xs xs' cop o t hs h hp
    obtain ⟨ops, h, h2⟩ := Y.step_ok h
    show S.Dead t xs'.2
    rw [h2]; exact Ω.forwards_fault hs.1 hs.2 h hp
  dead_step := by
    intro xs xs' cop o t hs h hd
    obtain ⟨ops, -, h2⟩ := Y.step_ok h
    show S.Dead t xs'.2
    rw [h2]; exact (S.history hs.1 _ t).2.2 hd
  dead_can := fun hs hd => S.dead_can hs.1 hd

end Layer

end LifecycleCompose

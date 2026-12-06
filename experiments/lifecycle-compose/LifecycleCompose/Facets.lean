import LifecycleCompose.Core

/-!
# Facets: identity, points of a step, reuse

* `Identity`: the instance an operation names (`target`) and a projection `inst` of a state on an
  instance; an operation that names an instance leaves every other instance unchanged (`frame`),
  and one that names none changes at most one (`frame_none`, the instance it creates).
* `Steps` and `Points`: the phase of a step (`phase`: submitted, completed, faulted, committed, discarded,
  reset, created, updated) and the committed state of an instance (`committed`). (i) `advance`:
  the committed state of an instance changes only at a step whose phase is `committed t` of a
  ticket of that instance, `reset`, `created` or `updated` of that instance. (ii) A step of phase
  `committed t` that is not a declared partial commit is preceded by a step of phase
  `completed t` and by no step of phase `faulted t` (`commit_after_completion`), from a state
  certificate (`Can`: a commit of `t` may succeed; `Dead`: it never will) whose obligations are
  about one step.
* `Reuse`: the key a query answered from stored data (`hit`, read from the operation and its observation) and a predicate over histories
  (`Permits`); every hit is permitted by the history before it (`hits_permitted`, and at a
  position, `hit_at`), and `Permits` is false somewhere (`vacuity`).
-/

namespace LifecycleCompose

variable {Op Fail : Type}

/-- The identity facet. -/
structure Identity (L : Lifecycle Op Fail) where
  Id : Type
  Slot : Type
  target : Op → Option Id
  inst : L.State → Id → Slot
  frame : ∀ {s op a b}, target op = some a → b ≠ a → inst (L.apply s op).1 b = inst s b
  frame_none : ∀ {s op}, target op = none → ∃ a, ∀ b, b ≠ a → inst (L.apply s op).1 b = inst s b

/-- The point of a step. -/
inductive Phase (T I : Type) where
  | submitted (t : T)
  | completed (t : T)
  | faulted (t : T)
  | committed (t : T)
  | discarded (t : T)
  | reset (id : I)
  | created (id : I)
  | updated (id : I)
  deriving DecidableEq, Repr

def Phase.map {T I T' I' : Type} (f : T → T') (g : I → I') : Phase T I → Phase T' I'
  | .submitted t => .submitted (f t)
  | .completed t => .completed (f t)
  | .faulted t => .faulted (f t)
  | .committed t => .committed (f t)
  | .discarded t => .discarded (f t)
  | .reset i => .reset (g i)
  | .created i => .created (g i)
  | .updated i => .updated (g i)

/-- The phases of the steps of a sequence, by a phase function (none at a failure). -/
def phasesWith {T Id : Type} (L : Lifecycle Op Fail) (phase : Op → L.Obs → Option (Phase T Id)) :
    L.State → List Op → List (Option (Phase T Id))
  | _, [] => []
  | s, op :: ops =>
    (match L.step s op with | .ok (_, o) => phase op o | .error _ => none) ::
      phasesWith L phase (L.apply s op).1 ops

/-- Obligation (ii) as a property of a history: in every history from `empty`, a step of phase
`committed t` that is not a declared partial commit is preceded by a step of phase `completed t`
and by none of phase `faulted t`. -/
def CommitOrder {T Id : Type} (L : Lifecycle Op Fail) (phase : Op → L.Obs → Option (Phase T Id))
    (declaredPartial : Phase T Id → Bool) : Prop :=
  ∀ ops op s' o t, L.step (L.final L.empty ops) op = .ok (s', o) → phase op o = some (.committed t) →
    declaredPartial (.committed t) = false →
    some (.completed t) ∈ phasesWith L phase L.empty ops ∧ some (.faulted t) ∉ phasesWith L phase L.empty ops

/-- The phases of the steps and the certificate of obligation (ii): `Can t s`, a commit of `t`
may succeed in `s`; `Dead t s`, it never will again. -/
structure Steps (L : Lifecycle Op Fail) (Id : Type) where
  Tk : Type
  phase : Op → L.Obs → Option (Phase Tk Id)
  declaredPartial : Phase Tk Id → Bool
  Can : Tk → L.State → Prop
  Dead : Tk → L.State → Prop
  can_empty : ∀ t, ¬ Can t L.empty
  commit_can : ∀ {s s' op o t}, L.Inv s → L.step s op = .ok (s', o) →
    phase op o = some (.committed t) → declaredPartial (.committed t) = false → Can t s
  can_step : ∀ {s s' op o t}, L.Inv s → L.step s op = .ok (s', o) → Can t s' →
    Can t s ∨ phase op o = some (.completed t)
  fault_dead : ∀ {s s' op o t}, L.Inv s → L.step s op = .ok (s', o) →
    phase op o = some (.faulted t) → Dead t s'
  dead_step : ∀ {s s' op o t}, L.Inv s → L.step s op = .ok (s', o) → Dead t s → Dead t s'
  dead_can : ∀ {s t}, L.Inv s → Dead t s → ¬ Can t s

/-- The points facet: the steps, and (i) the committed state of an instance changes only at a
step whose phase is `committed t` of a ticket of that instance, `reset`, `created` or `updated` of
that instance. -/
structure Points (L : Lifecycle Op Fail) (Id : Type) extends Steps L Id where
  C : Type
  owner : Tk → Id
  committed : L.State → Id → Option C
  advance : ∀ {s s' op o a x x'}, L.Inv s → L.step s op = .ok (s', o) → committed s a = some x →
    committed s' a = some x' → x ≠ x' →
    (∃ t, phase op o = some (.committed t) ∧ owner t = a) ∨ phase op o = some (.reset a) ∨
      phase op o = some (.created a) ∨ phase op o = some (.updated a)

namespace Steps

variable {L : Lifecycle Op Fail} {Id : Type} (P : Steps L Id)

/-- The phases of the steps of a sequence. -/
abbrev phases := phasesWith L P.phase

theorem history {s : L.State} (hs : L.Inv s) (ops : List Op) (t : P.Tk) :
    (P.Can t (L.final s ops) → P.Can t s ∨ some (.completed t) ∈ P.phases s ops) ∧
      (some (.faulted t) ∈ P.phases s ops → P.Dead t (L.final s ops)) ∧
      (P.Dead t s → P.Dead t (L.final s ops)) := by
  induction ops generalizing s with
  | nil => simp [phasesWith, Lifecycle.final]
  | cons op ops ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (Lifecycle.apply_inv hs op)
    simp only [phasesWith, List.mem_cons, Lifecycle.final_cons]
    cases hst : L.step s op with
    | error e =>
      rw [Lifecycle.apply_of_error hst] at ih1 ih2 ih3 ⊢
      simp only [reduceCtorEq, false_or]
      exact ⟨ih1, ih2, ih3⟩
    | ok r =>
      obtain ⟨s₁, o₁⟩ := r
      rw [Lifecycle.apply_of_ok hst] at ih1 ih2 ih3 ⊢
      refine ⟨fun hc => ?_, fun hf => ?_, fun hd => ih3 (P.dead_step hs hst hd)⟩
      · rcases ih1 hc with hc | hc
        · exact (P.can_step hs hst hc).imp id fun e => .inl e.symm
        · exact .inr (.inr hc)
      · rcases hf with hf | hf
        · exact ih3 (P.fault_dead hs hst hf.symm)
        · exact ih2 hf

/-- Obligation (ii): in every history from `empty`, a step of phase `committed t` that is not a
declared partial commit is preceded by a step of phase `completed t` and by none of phase
`faulted t`. -/
theorem commit_after_completion : CommitOrder L P.phase P.declaredPartial := by
  intro ops op s' o t h hp hd
  have hinv := Lifecycle.final_inv L.empty_inv ops
  have hc := P.commit_can hinv h hp hd
  obtain ⟨h1, h2, _⟩ := P.history L.empty_inv ops t
  refine ⟨(h1 hc).resolve_left (P.can_empty t), fun hf => P.dead_can hinv (h2 hf) hc⟩

end Steps

/-- The reuse facet. -/
structure Reuse (L : Lifecycle Op Fail) where
  Key : Type
  hit : Op → L.Obs → Option Key
  Permits : List Op → Key → Prop
  hits_permitted : ∀ {ops op s' o κ}, L.step (L.final L.empty ops) op = .ok (s', o) →
    hit op o = some κ → Permits ops κ
  vacuity : ∃ ops κ, ¬ Permits ops κ

/-- In every history from `empty`, a hit for `κ` at position `k` satisfies `Permits (ops.take k) κ`. -/
theorem Reuse.hit_at {L : Lifecycle Op Fail} (U : Reuse L) {ops : List Op} {k : Nat} {op : Op}
    {o : L.Obs} {κ : U.Key} (hop : ops[k]? = some op) (h : (L.results L.empty ops)[k]? = some (.ok o))
    (hk : U.hit op o = some κ) :
    U.Permits (ops.take k) κ := by
  rw [Lifecycle.results_getElem?, hop] at h
  simp only [Option.map_some', Option.some.injEq] at h
  unfold Lifecycle.apply at h
  split at h
  · rename_i hs; cases h; exact U.hits_permitted hs hk
  · cases h

end LifecycleCompose

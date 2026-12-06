import Evidentc.Outcomes

/-!
# The generic lifecycle contract and refinement over histories (H1)

A lifecycle (`Lifecycle Op Fail`) is a transition table `step` over its own states and
observations, with an initial state `empty`, a classification of its failures (`cls`) and an
invariant `Inv` with its two obligations (`empty_inv`, `step_inv`). Defined once: `apply` (a
failure returns the state unchanged), `final` and `results`. Proven once: a failure changes
nothing (`apply_error`), the invariant after every prefix of every sequence (`prefix_inv`), the
law of `final` over a concatenation (`final_append`).

A refinement (`Refinement L A`) relates `L` to a reference `A` over the same operations and
failures by a simulation `R` and an observation relation `RObs`; `results_refine` proves, for
every sequence from `empty`, that the `k`-th results are the same failure or related observations.
-/

namespace LifecycleCompose

/-- The class of a failure: the operation is not allowed in this state, or a declared failure of
the computation of the given kind. -/
inductive FailClass where
  | unsupported
  | declared (k : Evidentc.Outcomes.FailureKind)
  deriving DecidableEq, Repr

/-- A lifecycle: the transition table, the classes of its failures, and the invariant with its
obligations. -/
structure Lifecycle (Op Fail : Type) where
  State : Type
  Obs : Type
  empty : State
  step : State → Op → Except Fail (State × Obs)
  cls : Fail → FailClass
  Inv : State → Prop
  empty_inv : Inv empty
  step_inv : ∀ {s s' : State} {op : Op} {o : Obs}, Inv s → step s op = .ok (s', o) → Inv s'

namespace Lifecycle

variable {Op Fail : Type} (L : Lifecycle Op Fail)

/-- One operation: the next state and the result; a failure keeps the state. -/
def apply (s : L.State) (op : Op) : L.State × Except Fail L.Obs :=
  match L.step s op with
  | .ok (s', o) => (s', .ok o)
  | .error e => (s, .error e)

/-- The state after a sequence of operations. -/
def final (s : L.State) (ops : List Op) : L.State := ops.foldl (fun s op => (L.apply s op).1) s

/-- The results of a sequence of operations, in order. -/
def results : L.State → List Op → List (Except Fail L.Obs)
  | _, [] => []
  | s, op :: ops => (L.apply s op).2 :: results (L.apply s op).1 ops

variable {L}

/-- A failure leaves the state as it was. -/
theorem apply_error {s s' : L.State} {op : Op} {e : Fail} (h : L.apply s op = (s', .error e)) :
    s' = s := by
  unfold apply at h
  split at h <;> cases h
  rfl

theorem apply_of_ok {s s' : L.State} {op : Op} {o : L.Obs} (h : L.step s op = .ok (s', o)) :
    L.apply s op = (s', .ok o) := by
  simp [apply, h]

theorem apply_of_error {s : L.State} {op : Op} {e : Fail} (h : L.step s op = .error e) :
    L.apply s op = (s, .error e) := by
  simp [apply, h]

theorem apply_inv {s : L.State} (hs : L.Inv s) (op : Op) : L.Inv (L.apply s op).1 := by
  unfold apply
  split
  · exact L.step_inv hs (by assumption)
  · exact hs

theorem final_inv {s : L.State} (hs : L.Inv s) (ops : List Op) : L.Inv (L.final s ops) := by
  induction ops generalizing s with
  | nil => exact hs
  | cons op ops ih => exact ih (apply_inv hs op)

/-- The invariant holds after every prefix of every sequence from `empty`. -/
theorem prefix_inv (ops : List Op) (k : Nat) : L.Inv (L.final L.empty (ops.take k)) :=
  final_inv L.empty_inv _

theorem final_cons (s : L.State) (op : Op) (ops : List Op) :
    L.final s (op :: ops) = L.final (L.apply s op).1 ops := rfl

/-- `final` over a concatenation is the composition of the `final`s. -/
theorem final_append (s : L.State) (a b : List Op) : L.final s (a ++ b) = L.final (L.final s a) b := by
  simp [final, List.foldl_append]

/-- Result `k` is the result of operation `k` after the first `k` operations. -/
theorem results_getElem? (s : L.State) (ops : List Op) (k : Nat) :
    (L.results s ops)[k]? = ops[k]?.map fun op => (L.apply (L.final s (ops.take k)) op).2 := by
  induction ops generalizing s k with
  | nil => simp [results]
  | cons op ops ih =>
    cases k with
    | zero => simp [results, final]
    | succ k => simp [results, ih, final_cons]

end Lifecycle

/-- Two results are the same failure, or observations related by `r`. -/
def RelRes {Fail α β : Type} (r : α → β → Prop) : Except Fail α → Except Fail β → Prop
  | .error e, .error e' => e = e'
  | .ok a, .ok b => r a b
  | _, _ => False

/-- Two optional results: both absent, or both present and related by `RelRes r`. -/
def RelOpt {Fail α β : Type} (r : α → β → Prop) : Option (Except Fail α) → Option (Except Fail β) → Prop
  | none, none => True
  | some x, some y => RelRes r x y
  | _, _ => False

/-- A refinement of `L` by the reference `A`: a simulation `R` and an observation relation `RObs`,
with the obligations that the initial states are related and that, from related states where `L`
satisfies its invariant, both steps fail with the same failure or both succeed with related
observations and related next states. -/
structure Refinement {Op Fail : Type} (L A : Lifecycle Op Fail) where
  RObs : L.Obs → A.Obs → Prop
  R : L.State → A.State → Prop
  init : R L.empty A.empty
  step : ∀ {s a op}, L.Inv s → R s a →
    RelRes (fun p q => R p.1 q.1 ∧ RObs p.2 q.2) (L.step s op) (A.step a op)

namespace Refinement

variable {Op Fail : Type} {L A : Lifecycle Op Fail} (ρ : Refinement L A)

theorem apply_rel {s : L.State} {a : A.State} (hs : L.Inv s) (hr : ρ.R s a) (op : Op) :
    ρ.R (L.apply s op).1 (A.apply a op).1 ∧ RelRes ρ.RObs (L.apply s op).2 (A.apply a op).2 := by
  have h := ρ.step (op := op) hs hr
  unfold Lifecycle.apply
  revert h
  rcases L.step s op with e | ⟨s', o⟩ <;> rcases A.step a op with e' | ⟨a', o'⟩ <;>
    simp only [RelRes, false_implies]
  · exact fun h => ⟨hr, h⟩
  · exact fun h => h

theorem final_rel {s : L.State} {a : A.State} (hs : L.Inv s) (hr : ρ.R s a) (ops : List Op) :
    ρ.R (L.final s ops) (A.final a ops) := by
  induction ops generalizing s a with
  | nil => exact hr
  | cons op ops ih => exact ih (Lifecycle.apply_inv hs op) (ρ.apply_rel hs hr op).1

theorem results_rel {s : L.State} {a : A.State} (hs : L.Inv s) (hr : ρ.R s a) (ops : List Op)
    (k : Nat) : RelOpt ρ.RObs (L.results s ops)[k]? (A.results a ops)[k]? := by
  induction ops generalizing s a k with
  | nil => simp [Lifecycle.results, RelOpt]
  | cons op ops ih =>
    cases k with
    | zero => exact (ρ.apply_rel hs hr op).2
    | succ k => exact ih (Lifecycle.apply_inv hs op) (ρ.apply_rel hs hr op).1 k

/-- For every sequence from `empty`, the `k`-th results of `L` and of the reference are the same
failure or observations related by `RObs`. -/
theorem results_refine (ops : List Op) (k : Nat) :
    RelOpt ρ.RObs (L.results L.empty ops)[k]? (A.results A.empty ops)[k]? :=
  ρ.results_rel L.empty_inv ρ.init ops k

end Refinement

/-- A sequence and a position at which the results are not related by `r` excludes every
refinement whose observation relation is `r`. -/
theorem no_refinement {Op Fail : Type} {L A : Lifecycle Op Fail} {r : L.Obs → A.Obs → Prop}
    (h : ∃ (ops : List Op) (k : Nat), ¬ RelOpt r (L.results L.empty ops)[k]? (A.results A.empty ops)[k]?) :
    ¬ ∃ ρ : Refinement L A, ρ.RObs = r := by
  rintro ⟨ρ, rfl⟩
  obtain ⟨ops, k, h⟩ := h
  exact h (ρ.results_refine ops k)

end LifecycleCompose

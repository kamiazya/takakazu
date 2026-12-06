import LifecycleCompose.Layer
import LifecycleCompose.Product
import LifecycleCompose.Heat
import LifecycleCompose.Pattern

/-!
# A composite of the two instances (H6)

`forward B route`: the layer with no state of its own that forwards the base operations
`route cop` of a composite operation in order, each checked (`runChecked`): the first failure is
the composite failure, otherwise the observations of the forwarded operations are the composite
observation. It is in mode `checked` (`forward_checked`), and a refinement of the base gives one
of the composite over the same routing (`forwardRefines`). `forwardOrder`: the phase of a
composite operation that forwards exactly one base operation is that operation's phase; one that
forwards several has none, and must forward no completion.

`composite P`: the layer over `heat P ⊗ pattern` whose operations each forward to one side, and
`resetBoth a b`, which forwards a reset to each side; its reference `compositeRef P` is the same
layer over the product of the two references.
-/

namespace LifecycleCompose

variable {Op Fail COp : Type}

/-- The operations in order, each from the state the previous left: their observations, or the
first failure. -/
def runChecked (B : Lifecycle Op Fail) : B.State → List Op → Except Fail (List B.Obs)
  | _, [] => .ok []
  | s, op :: ops =>
    match B.step s op with
    | .ok (s', o) =>
      match runChecked B s' ops with
      | .ok os => .ok (o :: os)
      | .error e => .error e
    | .error e => .error e

/-- The checked forwarding layer of a routing. -/
def forward (B : Lifecycle Op Fail) (route : COp → List Op) : Layer B COp Fail where
  X := Unit
  CObs := List B.Obs
  x0 := ()
  plan xs cop :=
    match runChecked B xs.2 (route cop) with
    | .ok os => .ok ((), route cop, os)
    | .error e => .error e
  ccls := B.cls
  LInv _ := True
  inv0 := trivial
  plan_inv _ _ _ := trivial

variable {B : Lifecycle Op Fail}

theorem forward_plan {route : COp → List Op} {xs : Unit × B.State} {cop : COp} {x' : Unit}
    {ops : List Op} {os : List B.Obs} (h : (forward B route).plan xs cop = .ok (x', ops, os)) :
    ops = route cop ∧ runChecked B xs.2 (route cop) = .ok os := by
  simp only [forward] at h
  split at h <;> cases h
  exact ⟨rfl, by assumption⟩

theorem runChecked_allOk {s : B.State} {ops : List Op} {os : List B.Obs}
    (h : runChecked B s ops = .ok os) : Layer.AllOk B s ops := by
  induction ops generalizing s os with
  | nil => trivial
  | cons op ops ih =>
    simp only [runChecked] at h
    split at h
    · split at h <;> cases h
      exact ⟨_, _, by assumption, ih (by assumption)⟩
    · cases h

/-- The forwarding layer is in mode `checked`. -/
theorem forward_checked (route : COp → List Op) : (forward B route).Checked :=
  fun _ _ h => by obtain ⟨rfl, hr⟩ := forward_plan h; exact runChecked_allOk hr

/-- Two lists related elementwise by `r`. -/
def ListRel {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ ListRel r as bs
  | _, _ => False

theorem runChecked_rel {A : Lifecycle Op Fail} (ρ : Refinement B A) {s : B.State} {a : A.State}
    (hs : B.Inv s) (hr : ρ.R s a) (ops : List Op) :
    RelRes (fun os qs => ListRel ρ.RObs os qs ∧ ρ.R (B.final s ops) (A.final a ops))
      (runChecked B s ops) (runChecked A a ops) := by
  induction ops generalizing s a with
  | nil => exact ⟨trivial, hr⟩
  | cons op ops ih =>
    have h := ρ.step (op := op) hs hr
    simp only [runChecked, Lifecycle.final_cons]
    revert h
    rcases hB : B.step s op with e | ⟨s', o⟩ <;> rcases hA : A.step a op with e' | ⟨a', o'⟩ <;>
      simp only [RelRes, false_implies, imp_self]
    intro ⟨hr', ho⟩
    rw [Lifecycle.apply_of_ok hB, Lifecycle.apply_of_ok hA]
    have := ih (B.step_inv hs hB) hr'
    revert this
    rcases runChecked B s' ops with _ | _ <;> rcases runChecked A a' ops with _ | _ <;>
      simp only [RelRes, false_implies, imp_self]
    exact fun ⟨h1, h2⟩ => ⟨⟨ho, h1⟩, h2⟩

/-- A refinement of the base gives a refinement of the forwarding layers over the same routing. -/
def forwardRefines {A : Lifecycle Op Fail} (ρ : Refinement B A) (route : COp → List Op) :
    Refinement (forward B route).toLifecycle (forward A route).toLifecycle where
  RObs := ListRel ρ.RObs
  R xs ys := ρ.R xs.2 ys.2
  init := ρ.init
  step := by
    intro xs ys cop hs hr
    have h := runChecked_rel ρ hs.1 hr (route cop)
    simp only [Layer.toLifecycle, forward]
    revert h
    rcases runChecked B xs.2 (route cop) with _ | _ <;> rcases runChecked A ys.2 (route cop) with _ | _ <;>
      simp only [RelRes, false_implies, imp_self]
    exact fun ⟨h1, h2⟩ => ⟨h2, h1⟩

/-- The phase of a composite step that forwards exactly one base operation. -/
def fwdPhase {Id : Type} (S : Steps B Id) (route : COp → List Op) (cop : COp) :
    List B.Obs → Option (Phase S.Tk Id) :=
  fun os => match route cop with
    | [b] => match os with | [o] => S.phase b o | _ => none
    | _ => none

theorem runChecked_one {s : B.State} {b : Op} {os : List B.Obs} (h : runChecked B s [b] = .ok os) :
    ∃ s' o, B.step s b = .ok (s', o) ∧ os = [o] := by
  simp only [runChecked] at h
  split at h <;> cases h
  exact ⟨_, _, by assumption, rfl⟩

/-- The phases of the forwarding layer, given that a route of several operations forwards no
completion. -/
def forwardOrder {Id : Type} (S : Steps B Id) (route : COp → List Op)
    (hmulti : ∀ cop s t, (route cop).length ≠ 1 → some (.completed t) ∉ S.phases s (route cop)) :
    (forward B route).Order S where
  phase := fwdPhase S route
  declaredPartial := S.declaredPartial
  forwards_commit := by
    intro x s cop x' ops os t hs _ hp hph hd
    obtain ⟨-, hr⟩ := forward_plan hp
    unfold fwdPhase at hph; revert hr hph
    rcases route cop with _ | ⟨b, _ | ⟨b2, rest⟩⟩ <;> intro hph hr <;> try cases hph
    obtain ⟨s', o, hst, rfl⟩ := runChecked_one hr
    exact S.commit_can hs hst hph hd
  forwards_completion := by
    intro x s cop x' ops os t hs _ hp hin
    obtain ⟨rfl, hr⟩ := forward_plan hp
    have hm := hmulti cop s t
    unfold fwdPhase; revert hr hin hm
    rcases route cop with _ | ⟨b, _ | ⟨b2, rest⟩⟩ <;> intro hr hin hm
    · exact absurd hin (hm (by simp))
    · obtain ⟨s', o, hst, rfl⟩ := runChecked_one hr
      simp only [phasesWith, hst, List.mem_cons, List.not_mem_nil, or_false] at hin
      exact hin.symm
    · exact absurd hin (hm (by simp))
  forwards_fault := by
    intro x s cop x' ops os t hs _ hp hph
    obtain ⟨rfl, hr⟩ := forward_plan hp
    unfold fwdPhase at hph; revert hr hph
    rcases route cop with _ | ⟨b, _ | ⟨b2, rest⟩⟩ <;> intro hph hr <;> try cases hph
    obtain ⟨s', o, hst, rfl⟩ := runChecked_one hr
    rw [Lifecycle.final_cons, Lifecycle.apply_of_ok hst]
    exact S.fault_dead hs hst hph

/-! ## The composite of `heat P` and `pattern` -/

/-- The composite operations: one for each side, and a reset of an instance of each side. -/
inductive PairOp where
  | heat (op : StatefulLifecycle.Op)
  | pat (op : DerivedReuse.Op)
  | resetBoth (a b : Nat)

/-- The routing of the composite operations. -/
def route : PairOp → List (StatefulLifecycle.Op ⊕ DerivedReuse.Op)
  | .heat op => [.inl op]
  | .pat op => [.inr op]
  | .resetBoth a b => [.inl (.reset a), .inr (.reset b)]

/-- H6: the composite layer over `heat P ⊗ pattern`. -/
def composite (P : HeatGrid.Params) := forward (prod (heat P) pattern) route

/-- The composite reference: the same layer over the product of the two references. -/
def compositeRef (P : HeatGrid.Params) := (forward (prod (heatRef P) patRef) route).toLifecycle

def compositeRefines (P : HeatGrid.Params) : Refinement (composite P).toLifecycle (compositeRef P) :=
  forwardRefines ((heatRefines P).prod patRefines) route

theorem composite_checked (P : HeatGrid.Params) : (composite P).Checked := forward_checked route

/-- The phases of the composite: those of the product of the two points facets. -/
def compositeOrder (P : HeatGrid.Params) : (composite P).Order ((heatPoints P).prod patPoints).toSteps :=
  forwardOrder _ route fun cop s t hl => by
    cases cop with
    | heat | pat => exact absurd rfl hl
    | resetBoth a b =>
      have h1 : ∀ o, ((heatPoints P).prod patPoints).phase (.inl (.reset a)) o ≠ some (.completed t) := by
        intro o; cases o <;> simp [Points.prod, heatPoints, heatPhase, Phase.map]
      have h2 : ∀ o, ((heatPoints P).prod patPoints).phase (.inr (.reset b)) o ≠ some (.completed t) := by
        intro o; cases o <;> simp [Points.prod, patPoints, patPhase, Phase.map]
      simp only [route, phasesWith, List.mem_cons, List.not_mem_nil, or_false, not_or]
      constructor <;> split <;> first | exact fun e => h1 _ e.symm | exact fun e => h2 _ e.symm | simp

/-- The composite satisfies obligation (ii) of the points facet. -/
theorem composite_commit_order (P : HeatGrid.Params) :
    CommitOrder (composite P).toLifecycle (compositeOrder P).phase (compositeOrder P).declaredPartial :=
  (Layer.Order.steps _ (compositeOrder P)).commit_after_completion

end LifecycleCompose

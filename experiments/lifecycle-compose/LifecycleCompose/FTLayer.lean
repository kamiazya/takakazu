import LifecycleCompose.Composite
import FailureTransitions

/-!
# failure-transitions as a forwarding layer (H7)

`layer cfg`: the component of failure-transitions as a layer over `heat cfg.P ⊗ pattern`, in mode
`unchecked`. Its own state (`Own`) is everything of a component but its two parts; `plan` is
`FailureTransitions.transition` on the component joined from the two (`join`), and forwards the
heat operations `Eff.hops` and then the pattern operations `Eff.pops` of the effect. `apply_eq`:
the generic `apply` of the layer is `FailureTransitions.apply` on the split component (`parts`), so
are `final` (`final_eq`) and `results` (`results_eq`); the left and right forwarded operations are
`fwdH`, `fwdP` (`lefts_fwd`, `rights_fwd`) and, over a sequence, `hopsOf`, `popsOf`.
-/

namespace LifecycleCompose.FT

open FailureTransitions

/-- The own state of the layer. -/
structure Own where
  jobs : Nat → Option Job
  lostH : Nat → Bool
  lostP : Nat → Bool
  nextTicket : Nat

/-- The state of the layer: its own state and the two parts. -/
abbrev St := Own × (StatefulLifecycle.Comp × DerivedReuse.Comp)

def join (xs : St) : Comp := ⟨xs.2.1, xs.2.2, xs.1.jobs, xs.1.lostH, xs.1.lostP, xs.1.nextTicket⟩

def parts (c : Comp) : St := (⟨c.jobs, c.lostH, c.lostP, c.nextTicket⟩, (c.heat, c.pat))

/-- The base operations of an effect: the heat operations, then the pattern operations. -/
def fwdOps (e : Eff) : List (StatefulLifecycle.Op ⊕ DerivedReuse.Op) := e.hops.map .inl ++ e.pops.map .inr

/-- The layer of failure-transitions over the product of the two adapters. -/
def layer (cfg : Cfg) : Layer (prod (heat cfg.P) pattern) Op Failure where
  X := Own
  CObs := Obs
  x0 := ⟨fun _ => none, fun _ => false, fun _ => false, 0⟩
  plan xs op := match transition cfg (join xs) op with
    | .ok (e, o) => .ok (⟨e.jobs, e.lostH, e.lostP, e.nextTicket⟩, fwdOps e, o)
    | .error f => .error f
  ccls | .outOfMemory => .declared .resource | _ => .unsupported
  LInv _ := True
  inv0 := trivial
  plan_inv _ _ _ := trivial

theorem lefts_append {α β : Type} (a b : List (α ⊕ β)) : lefts (a ++ b) = lefts a ++ lefts b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [lefts, ih]

theorem rights_append {α β : Type} (a b : List (α ⊕ β)) : rights (a ++ b) = rights a ++ rights b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [rights, ih]

@[simp] theorem lefts_fwdOps (e : Eff) : lefts (fwdOps e) = e.hops := by
  have : ∀ l : List DerivedReuse.Op, lefts (l.map (Sum.inr (α := StatefulLifecycle.Op))) = [] := by
    intro l; induction l <;> simp_all [lefts]
  simp [fwdOps, lefts_append, lefts_map_inl, this]

@[simp] theorem rights_fwdOps (e : Eff) : rights (fwdOps e) = e.pops := by
  have : ∀ l : List StatefulLifecycle.Op, rights (l.map (Sum.inl (β := DerivedReuse.Op))) = [] := by
    intro l; induction l <;> simp_all [rights]
  simp [fwdOps, rights_append, rights_map_inr, this]

theorem plan_eq (cfg : Cfg) (c : Comp) (op : Op) : (layer cfg).plan (parts c) op =
    match transition cfg c op with
    | .ok (e, o) => .ok (⟨e.jobs, e.lostH, e.lostP, e.nextTicket⟩, fwdOps e, o)
    | .error f => .error f := rfl

/-- The generic `apply` of the layer is `FailureTransitions.apply`. -/
theorem apply_eq (cfg : Cfg) (c : Comp) (op : Op) :
    (layer cfg).toLifecycle.apply (parts c) op = (parts (apply cfg c op).1, (apply cfg c op).2) := by
  simp only [Lifecycle.apply, Layer.toLifecycle, plan_eq]
  cases h : transition cfg c op with
  | ok r =>
    obtain ⟨e, o⟩ := r
    simp [apply, h, final_prod, heat_final, pattern_final, parts, Comp.run]
    -- `simp` may stop at the product's `final` when its state type is the layer's, not `St`.
    try (refine Prod.ext (Prod.ext rfl ?_) rfl
         exact (final_prod _ _).trans (by simp [heat_final, pattern_final] <;> rfl))
  | error f => simp [apply, h] <;> rfl

theorem final_eq (cfg : Cfg) (c : Comp) (ops : List Op) :
    (layer cfg).toLifecycle.final (parts c) ops = parts (final cfg c ops) := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    first
      | (rw [Lifecycle.final_cons, apply_eq, ih]; rfl)
      | exact (congrArg (fun s => (layer cfg).toLifecycle.final s ops)
          (congrArg Prod.fst (apply_eq cfg c op))).trans (ih _)

theorem results_eq (cfg : Cfg) (c : Comp) (ops : List Op) :
    (layer cfg).toLifecycle.results (parts c) ops = results cfg c ops := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih => simp only [Lifecycle.results, results, apply_eq, ih] <;> rfl

theorem lefts_fwd (cfg : Cfg) (c : Comp) (op : Op) : lefts ((layer cfg).fwd (parts c) op) = fwdH cfg c op := by
  simp only [Layer.fwd, plan_eq, fwdH]
  cases transition cfg c op <;> simp [lefts, rights]

theorem rights_fwd (cfg : Cfg) (c : Comp) (op : Op) : rights ((layer cfg).fwd (parts c) op) = fwdP cfg c op := by
  simp only [Layer.fwd, plan_eq, fwdP]
  cases transition cfg c op <;> simp [lefts, rights]

theorem lefts_fwdOf (cfg : Cfg) (c : Comp) (ops : List Op) :
    lefts ((layer cfg).fwdOf (parts c) ops) = hopsOf cfg c ops := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    first
      | rw [Layer.fwdOf, lefts_append, apply_eq, ih, lefts_fwd, hopsOf]
      | exact (lefts_append ((layer cfg).fwd (parts c) op)
            ((layer cfg).fwdOf ((layer cfg).toLifecycle.apply (parts c) op).1 ops)).trans
          (congr (congrArg HAppend.hAppend (lefts_fwd cfg c op))
            ((congrArg (fun s => lefts ((layer cfg).fwdOf s ops))
              (congrArg Prod.fst (apply_eq cfg c op))).trans (ih _)))

theorem rights_fwdOf (cfg : Cfg) (c : Comp) (ops : List Op) :
    rights ((layer cfg).fwdOf (parts c) ops) = popsOf cfg c ops := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    first
      | rw [Layer.fwdOf, rights_append, apply_eq, ih, rights_fwd, popsOf]
      | exact (rights_append ((layer cfg).fwd (parts c) op)
            ((layer cfg).fwdOf ((layer cfg).toLifecycle.apply (parts c) op).1 ops)).trans
          (congr (congrArg HAppend.hAppend (rights_fwd cfg c op))
            ((congrArg (fun s => rights ((layer cfg).fwdOf s ops))
              (congrArg Prod.fst (apply_eq cfg c op))).trans (ih _)))

end LifecycleCompose.FT

import LifecycleCompose.Facets

/-!
# The independent product (H4)

`prod L₁ L₂`: the state is a pair, an operation is routed to its side by its constructor (`inl`,
`inr`) and leaves the other side unchanged, observations and failures are sums, and the invariant
is the conjunction. `final_prod`: after any interleaving, each side is the `final` of its own
operations (`lefts`, `rights`). The reference (`Refinement.prod`), the identity, the points and the
reuse facets of the product are built from those of the components only.
-/

namespace LifecycleCompose

variable {Op₁ Op₂ F₁ F₂ : Type}

/-- The operations of the left side, in order. -/
def lefts {α β : Type} : List (α ⊕ β) → List α
  | [] => []
  | .inl a :: r => a :: lefts r
  | .inr _ :: r => lefts r

/-- The operations of the right side, in order. -/
def rights {α β : Type} : List (α ⊕ β) → List β
  | [] => []
  | .inl _ :: r => rights r
  | .inr b :: r => b :: rights r

/-- The independent product. -/
def prod (L₁ : Lifecycle Op₁ F₁) (L₂ : Lifecycle Op₂ F₂) : Lifecycle (Op₁ ⊕ Op₂) (F₁ ⊕ F₂) where
  State := L₁.State × L₂.State
  Obs := L₁.Obs ⊕ L₂.Obs
  empty := (L₁.empty, L₂.empty)
  step s
    | .inl op => match L₁.step s.1 op with
      | .ok (s', o) => .ok ((s', s.2), .inl o)
      | .error e => .error (.inl e)
    | .inr op => match L₂.step s.2 op with
      | .ok (s', o) => .ok ((s.1, s'), .inr o)
      | .error e => .error (.inr e)
  cls | .inl e => L₁.cls e | .inr e => L₂.cls e
  Inv s := L₁.Inv s.1 ∧ L₂.Inv s.2
  empty_inv := ⟨L₁.empty_inv, L₂.empty_inv⟩
  step_inv := by
    intro s s' op o hs h
    cases op with
    | inl op => simp only at h; split at h <;> cases h; exact ⟨L₁.step_inv hs.1 (by assumption), hs.2⟩
    | inr op => simp only at h; split at h <;> cases h; exact ⟨hs.1, L₂.step_inv hs.2 (by assumption)⟩

variable {L₁ : Lifecycle Op₁ F₁} {L₂ : Lifecycle Op₂ F₂}

theorem prod_step_inl {s : (prod L₁ L₂).State} {op : Op₁} {s' : (prod L₁ L₂).State} {o}
    (h : (prod L₁ L₂).step s (.inl op) = .ok (s', o)) :
    ∃ s₁ o₁, L₁.step s.1 op = .ok (s₁, o₁) ∧ s' = (s₁, s.2) ∧ o = .inl o₁ := by
  simp only [prod] at h; split at h <;> cases h; exact ⟨_, _, by assumption, rfl, rfl⟩

theorem prod_step_inr {s : (prod L₁ L₂).State} {op : Op₂} {s' : (prod L₁ L₂).State} {o}
    (h : (prod L₁ L₂).step s (.inr op) = .ok (s', o)) :
    ∃ s₂ o₂, L₂.step s.2 op = .ok (s₂, o₂) ∧ s' = (s.1, s₂) ∧ o = .inr o₂ := by
  simp only [prod] at h; split at h <;> cases h; exact ⟨_, _, by assumption, rfl, rfl⟩

theorem prod_apply_inl (s : (prod L₁ L₂).State) (op : Op₁) :
    ((prod L₁ L₂).apply s (.inl op)).1 = ((L₁.apply s.1 op).1, s.2) := by
  cases h : L₁.step s.1 op with
  | ok r => simp [Lifecycle.apply, prod, h]
  | error e => simp [Lifecycle.apply, prod, h]; rfl

theorem prod_apply_inr (s : (prod L₁ L₂).State) (op : Op₂) :
    ((prod L₁ L₂).apply s (.inr op)).1 = (s.1, (L₂.apply s.2 op).1) := by
  cases h : L₂.step s.2 op with
  | ok r => simp [Lifecycle.apply, prod, h]
  | error e => simp [Lifecycle.apply, prod, h]; rfl

/-- After any interleaving, each side is the `final` of its own operations. -/
theorem final_prod (s : (prod L₁ L₂).State) (ops : List (Op₁ ⊕ Op₂)) :
    (prod L₁ L₂).final s ops = (L₁.final s.1 (lefts ops), L₂.final s.2 (rights ops)) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp only [Lifecycle.final_cons, prod_apply_inl, prod_apply_inr, lefts, rights] <;>
      exact ih _

/-- The product of two references. -/
def Refinement.prod {A₁ : Lifecycle Op₁ F₁} {A₂ : Lifecycle Op₂ F₂} (ρ₁ : Refinement L₁ A₁)
    (ρ₂ : Refinement L₂ A₂) : Refinement (LifecycleCompose.prod L₁ L₂) (LifecycleCompose.prod A₁ A₂) where
  RObs
    | .inl o, .inl o' => ρ₁.RObs o o'
    | .inr o, .inr o' => ρ₂.RObs o o'
    | _, _ => False
  R s a := ρ₁.R s.1 a.1 ∧ ρ₂.R s.2 a.2
  init := ⟨ρ₁.init, ρ₂.init⟩
  step := by
    intro s a op hs hr
    cases op with
    | inl op =>
      have h := ρ₁.step (op := op) hs.1 hr.1
      simp only [LifecycleCompose.prod]; revert h
      rcases L₁.step s.1 op with _ | ⟨_, _⟩ <;> rcases A₁.step a.1 op with _ | ⟨_, _⟩ <;>
        simp only [RelRes, Sum.inl.injEq, imp_self, false_implies]
      exact fun h => ⟨⟨h.1, hr.2⟩, h.2⟩
    | inr op =>
      have h := ρ₂.step (op := op) hs.2 hr.2
      simp only [LifecycleCompose.prod]; revert h
      rcases L₂.step s.2 op with _ | ⟨_, _⟩ <;> rcases A₂.step a.2 op with _ | ⟨_, _⟩ <;>
        simp only [RelRes, Sum.inr.injEq, imp_self, false_implies]
      exact fun h => ⟨⟨hr.1, h.1⟩, h.2⟩

/-- The identity facet of the product. -/
def Identity.prod (I₁ : Identity L₁) (I₂ : Identity L₂) : Identity (LifecycleCompose.prod L₁ L₂) where
  Id := I₁.Id ⊕ I₂.Id
  Slot := I₁.Slot ⊕ I₂.Slot
  target | .inl op => (I₁.target op).map .inl | .inr op => (I₂.target op).map .inr
  inst s | .inl a => .inl (I₁.inst s.1 a) | .inr a => .inr (I₂.inst s.2 a)
  frame := by
    intro s op a b ht hb
    cases op with
    | inl op =>
      rw [prod_apply_inl]
      cases b with
      | inl b =>
        obtain ⟨a₁, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only; rw [I₁.frame ha (fun h => hb (h ▸ rfl))]
      | inr b => rfl
    | inr op =>
      rw [prod_apply_inr]
      cases b with
      | inl b => rfl
      | inr b =>
        obtain ⟨a₂, ha, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only; rw [I₂.frame ha (fun h => hb (h ▸ rfl))]
  frame_none := by
    intro s op ht
    cases op with
    | inl op =>
      obtain ⟨a, ha⟩ := I₁.frame_none (s := s.1) (Option.map_eq_none_iff.mp ht)
      refine ⟨.inl a, fun b hb => ?_⟩
      rw [prod_apply_inl]
      cases b with
      | inl b => simp only; rw [ha b (fun h => hb (h ▸ rfl))]
      | inr b => rfl
    | inr op =>
      obtain ⟨a, ha⟩ := I₂.frame_none (s := s.2) (Option.map_eq_none_iff.mp ht)
      refine ⟨.inr a, fun b hb => ?_⟩
      rw [prod_apply_inr]
      cases b with
      | inl b => rfl
      | inr b => simp only; rw [ha b (fun h => hb (h ▸ rfl))]

/-- The points facet of the product: tickets, committed states and phases are those of the
components, tagged with their side. -/
def Points.prod {Id₁ Id₂ : Type} (P₁ : Points L₁ Id₁) (P₂ : Points L₂ Id₂) :
    Points (LifecycleCompose.prod L₁ L₂) (Id₁ ⊕ Id₂) where
  Tk := P₁.Tk ⊕ P₂.Tk
  C := P₁.C ⊕ P₂.C
  owner | .inl t => .inl (P₁.owner t) | .inr t => .inr (P₂.owner t)
  phase
    | .inl op, .inl o => (P₁.phase op o).map (Phase.map .inl .inl)
    | .inr op, .inr o => (P₂.phase op o).map (Phase.map .inr .inr)
    | _, _ => none
  declaredPartial
    | .committed (.inl t) => P₁.declaredPartial (.committed t)
    | .committed (.inr t) => P₂.declaredPartial (.committed t)
    | _ => false
  committed s | .inl a => (P₁.committed s.1 a).map .inl | .inr a => (P₂.committed s.2 a).map .inr
  advance := by
    intro s s' op o a x x' hs h hx hx' hne
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      cases a with
      | inl a =>
        obtain ⟨x₁, hx₁, rfl⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨x₁', hx₁', rfl⟩ := Option.map_eq_some_iff.mp hx'
        rcases P₁.advance hs.1 h₁ hx₁ hx₁' (fun e => hne (e ▸ rfl)) with ⟨t, ht, ho⟩ | ht | ht | ht
        · exact .inl ⟨.inl t, by simp only [ht, Option.map_some, Phase.map], by simp only [ho]⟩
        all_goals simp only [ht, Option.map_some, Phase.map, true_or, or_true]
      | inr a => exact absurd (Option.some.inj (hx.symm.trans hx')) hne
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      cases a with
      | inl a => exact absurd (Option.some.inj (hx.symm.trans hx')) hne
      | inr a =>
        obtain ⟨x₂, hx₂, rfl⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨x₂', hx₂', rfl⟩ := Option.map_eq_some_iff.mp hx'
        rcases P₂.advance hs.2 h₂ hx₂ hx₂' (fun e => hne (e ▸ rfl)) with ⟨t, ht, ho⟩ | ht | ht | ht
        · exact .inl ⟨.inr t, by simp only [ht, Option.map_some, Phase.map], by simp only [ho]⟩
        all_goals simp only [ht, Option.map_some, Phase.map, true_or, or_true]
  Can | .inl t => fun s => P₁.Can t s.1 | .inr t => fun s => P₂.Can t s.2
  Dead | .inl t => fun s => P₁.Dead t s.1 | .inr t => fun s => P₂.Dead t s.2
  can_empty | .inl t => P₁.can_empty t | .inr t => P₂.can_empty t
  commit_can := by
    intro s s' op o t hs h hp hd
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      obtain ⟨p₁, hp₁, hq⟩ := Option.map_eq_some_iff.mp hp
      cases p₁ <;> cases hq
      exact P₁.commit_can hs.1 h₁ hp₁ hd
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      obtain ⟨p₂, hp₂, hq⟩ := Option.map_eq_some_iff.mp hp
      cases p₂ <;> cases hq
      exact P₂.commit_can hs.2 h₂ hp₂ hd
  can_step := by
    intro s s' op o t hs h hc
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      cases t with
      | inl t => exact (P₁.can_step hs.1 h₁ hc).imp id fun e => by simp only [e, Option.map_some, Phase.map]
      | inr t => exact .inl hc
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      cases t with
      | inl t => exact .inl hc
      | inr t => exact (P₂.can_step hs.2 h₂ hc).imp id fun e => by simp only [e, Option.map_some, Phase.map]
  fault_dead := by
    intro s s' op o t hs h hp
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      obtain ⟨p₁, hp₁, hq⟩ := Option.map_eq_some_iff.mp hp
      cases p₁ <;> cases hq
      exact P₁.fault_dead hs.1 h₁ hp₁
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      obtain ⟨p₂, hp₂, hq⟩ := Option.map_eq_some_iff.mp hp
      cases p₂ <;> cases hq
      exact P₂.fault_dead hs.2 h₂ hp₂
  dead_step := by
    intro s s' op o t hs h hd
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      cases t with
      | inl t => exact P₁.dead_step hs.1 h₁ hd
      | inr t => exact hd
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      cases t with
      | inl t => exact hd
      | inr t => exact P₂.dead_step hs.2 h₂ hd
  dead_can := by
    intro s t hs hd
    cases t with
    | inl t => exact P₁.dead_can hs.1 hd
    | inr t => exact P₂.dead_can hs.2 hd

theorem lefts_map_inl {α β : Type} (l : List α) : lefts (l.map (Sum.inl (β := β))) = l := by
  induction l <;> simp_all [lefts]

theorem rights_map_inr {α β : Type} (l : List β) : rights (l.map (Sum.inr (α := α))) = l := by
  induction l <;> simp_all [rights]

/-- The reuse facet of the product: a key and the history it is permitted by are those of its side. -/
def Reuse.prod (U₁ : Reuse L₁) (U₂ : Reuse L₂) : Reuse (LifecycleCompose.prod L₁ L₂) where
  Key := U₁.Key ⊕ U₂.Key
  hit
    | .inl op, .inl o => (U₁.hit op o).map .inl
    | .inr op, .inr o => (U₂.hit op o).map .inr
    | _, _ => none
  Permits ops | .inl κ => U₁.Permits (lefts ops) κ | .inr κ => U₂.Permits (rights ops) κ
  hits_permitted := by
    intro ops op s' o κ h hk
    rw [final_prod] at h
    cases op with
    | inl op =>
      obtain ⟨s₁, o₁, h₁, rfl, rfl⟩ := prod_step_inl h
      obtain ⟨κ₁, hk₁, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact U₁.hits_permitted h₁ hk₁
    | inr op =>
      obtain ⟨s₂, o₂, h₂, rfl, rfl⟩ := prod_step_inr h
      obtain ⟨κ₂, hk₂, rfl⟩ := Option.map_eq_some_iff.mp hk
      exact U₂.hits_permitted h₂ hk₂
  vacuity := by
    obtain ⟨ops, κ, h⟩ := U₁.vacuity
    exact ⟨ops.map .inl, .inl κ, by simpa only [lefts_map_inl] using h⟩

end LifecycleCompose

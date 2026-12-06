import FiniteGraphs.Walk

/-!
# Identifier independence: relabelling and edge order (H6)

A relabelling (`Relabel n`) is a bijection of `Fin n` given with its inverse (Lean core has no
`Equiv`). `relabel σ` maps every endpoint of a directed graph by `σ.f`, `relabelU σ` every
unordered pair of an undirected one. `rename f` does the same for any map `f`, with or without
inverse; only the controls use it with a map that is not a bijection.

* H6, relabelling: `relabel_valid`, `relabelU_isSimple`, `symmetricB_relabel`, `adj_relabel`,
  `uadj_relabel`, `dreach_relabel`, `walkCount_relabel`, `walkWeight_relabel`, `minAdj_relabel`,
  `relabel_comp`, `relabel_inv` (relabelling back gives the same edge list, which is stronger than
  `Equiv`);
* H6, edge order: `adj_equiv`, `dreach_equiv`, `walkCount_equiv`, `minAdj_equiv`,
  `isSimple_equiv`.

Depends on Lean core only.
-/

namespace FiniteGraphs

variable {n : Nat}

/-- A bijection of the vertices, with its inverse. -/
structure Relabel (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

def Relabel.inv (σ : Relabel n) : Relabel n := ⟨σ.g, σ.f, σ.fg, σ.gf⟩

def Relabel.comp (σ τ : Relabel n) : Relabel n :=
  ⟨σ.f ∘ τ.f, τ.g ∘ σ.g, fun x => by simp [σ.gf, τ.gf], fun x => by simp [σ.fg, τ.fg]⟩

def Edge.map (f : Fin n → Fin n) (e : Edge n) : Edge n := (f e.1, f e.2.1, e.2.2)

/-- Every endpoint mapped by `f`. -/
def rename (f : Fin n → Fin n) (G : DGraph n) : DGraph n := ⟨G.edges.map (Edge.map f)⟩

def relabel (σ : Relabel n) (G : DGraph n) : DGraph n := rename σ.f G

def UPair.map (f : Fin n → Fin n) (p : UPair n) : UPair n := UPair.mk (f p.val.1) (f p.val.2)

def renameU (f : Fin n → Fin n) (g : UGraph n) : UGraph n :=
  ⟨g.edges.map fun e => (UPair.map f e.1, e.2)⟩

def relabelU (σ : Relabel n) (g : UGraph n) : UGraph n := renameU σ.f g

/-! ## Relabelling -/

theorem relabel_comp (σ τ : Relabel n) (G : DGraph n) :
    relabel (σ.comp τ) G = relabel σ (relabel τ G) := by
  simp only [relabel, rename, List.map_map]; rfl

theorem relabel_inv (σ : Relabel n) (G : DGraph n) : relabel σ.inv (relabel σ G) = G := by
  obtain ⟨es⟩ := G
  simp only [relabel, rename, List.map_map, Relabel.inv, DGraph.mk.injEq]
  conv => rhs; rw [← List.map_id es]
  exact List.map_congr_left fun e _ => by simp [Edge.map, σ.gf]

theorem relabel_valid (σ : Relabel n) (G : DGraph n) : (relabel σ G).toRaw.Valid :=
  DGraph.toRaw_valid _

theorem mem_relabel (σ : Relabel n) (G : DGraph n) (x y : Fin n) (w : Option Nat) :
    (x, y, w) ∈ (relabel σ G).edges ↔ (σ.g x, σ.g y, w) ∈ G.edges := by
  simp only [relabel, rename, List.mem_map]
  constructor
  · rintro ⟨⟨u, v, w'⟩, he, h⟩
    simp only [Edge.map, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa [σ.gf] using he
  · intro h
    exact ⟨_, h, by simp [Edge.map, σ.fg]⟩

theorem adj_relabel (σ : Relabel n) (G : DGraph n) (a b : Fin n) :
    adj (relabel σ G) (σ.f a) (σ.f b) = adj G a b := by
  apply Bool.eq_iff_iff.mpr
  rw [adj_iff, adj_iff]
  simp only [mem_relabel, σ.gf]

theorem dreach_rename (f : Fin n → Fin n) {G : DGraph n} {a b : Fin n} {d : Nat}
    (h : DReach G a b d) : DReach (rename f G) (f a) (f b) d := by
  induction h with
  | nil => exact .nil
  | step _ he ih => exact .step ih (List.mem_map_of_mem he)

theorem dreach_relabel (σ : Relabel n) (G : DGraph n) (a b : Fin n) (d : Nat) :
    DReach (relabel σ G) (σ.f a) (σ.f b) d ↔ DReach G a b d := by
  constructor
  · intro h
    have := dreach_rename σ.g h
    rw [σ.gf, σ.gf] at this
    have e : rename σ.g (relabel σ G) = G := relabel_inv σ G
    rwa [e] at this
  · exact dreach_rename σ.f

theorem walkEnd_relabel (σ : Relabel n) (G : DGraph n) (a : Fin n) (is : List Nat) :
    walkEnd (relabel σ G) (σ.f a) is = (walkEnd G a is).map σ.f := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [walkEnd, relabel, rename, List.getElem?_map]
    cases G.edges[i]? with
    | none => rfl
    | some e =>
      obtain ⟨u, v, w⟩ := e
      simp only [Option.map, Edge.map]
      by_cases hu : u = a
      · subst hu; simp only [if_true]; exact ih v
      · have : σ.f u ≠ σ.f a := fun h => hu (by rw [← σ.gf u, h, σ.gf])
        simp only [hu, this, if_false]

theorem walkCount_relabel (σ : Relabel n) (G : DGraph n) (a b : Fin n) (d : Nat) :
    walkCount (relabel σ G) (σ.f a) (σ.f b) d = walkCount G a b d := by
  have hl : (relabel σ G).edges.length = G.edges.length := List.length_map ..
  simp only [walkCount, hl, walkEnd_relabel]
  refine congrArg (fun p => (allIdx G.edges.length d).countP p) (funext fun is => ?_)
  cases walkEnd G a is with
  | none => rfl
  | some c =>
    show (some (σ.f c) == some (σ.f b)) = (some c == some b)
    by_cases h : c = b
    · subst h; simp
    · have : σ.f c ≠ σ.f b := fun e => h (by rw [← σ.gf c, e, σ.gf])
      simp only [Option.some_beq_some, beq_false_of_ne h, beq_false_of_ne this]

theorem walkWeight_relabel (σ : Relabel n) (G : DGraph n) (is : List Nat) :
    walkWeight (relabel σ G) is = walkWeight G is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [walkWeight, relabel, rename, List.getElem?_map]
    cases G.edges[i]? with
    | none => rfl
    | some e =>
      obtain ⟨u, v, w⟩ := e
      cases w <;> simp [Edge.map, ← ih, relabel, rename]

/-- `minAdj` depends only on the weights of the edges between its two vertices. -/
theorem minAdj_congr {G H : DGraph n} {a b a' b' : Fin n}
    (h : ∀ w, (a', b', some w) ∈ H.edges ↔ (a, b, some w) ∈ G.edges) :
    minAdj H a' b' = minAdj G a b := by
  cases hm : minAdj G a b with
  | none =>
    exact (minAdj_eq_none H a' b').mpr fun w hw => (minAdj_eq_none G a b).mp hm w ((h w).mp hw)
  | some w =>
    obtain ⟨hw, hmin⟩ := (minAdj_eq_some G a b w).mp hm
    exact (minAdj_eq_some H a' b' w).mpr ⟨(h w).mpr hw, fun w' h' => hmin w' ((h w').mp h')⟩

theorem minAdj_relabel (σ : Relabel n) (G : DGraph n) (a b : Fin n) :
    minAdj (relabel σ G) (σ.f a) (σ.f b) = minAdj G a b :=
  minAdj_congr fun w => by rw [mem_relabel, σ.gf, σ.gf]

theorem count_map_inj {α : Type} [BEq α] [LawfulBEq α] (F Gi : α → α) (hinv : ∀ x, Gi (F x) = x)
    (l : List α) (x : α) : (l.map F).count (F x) = l.count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases h : y = x
    · subst h; simp
    · have : F y ≠ F x := fun e => h (by rw [← hinv y, e, hinv])
      simp [h, this]

theorem symmetric_relabel (σ : Relabel n) (G : DGraph n) (hG : G.Symmetric) :
    (relabel σ G).Symmetric := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = Edge.map σ.f y := ⟨Edge.map σ.g x, by simp [Edge.map, σ.fg]⟩
  have hinv : ∀ e, Edge.map σ.g (Edge.map σ.f e) = e := fun e => by simp [Edge.map, σ.gf]
  simp only [relabel, rename]
  rw [show (Edge.map σ.f y).rev = Edge.map σ.f y.rev from rfl, count_map_inj _ _ hinv,
    count_map_inj _ _ hinv]
  exact hG y

theorem symmetricB_relabel (σ : Relabel n) (G : DGraph n) :
    (relabel σ G).symmetricB = G.symmetricB := by
  apply Bool.eq_iff_iff.mpr
  rw [DGraph.symmetricB_iff, DGraph.symmetricB_iff]
  refine ⟨fun h => ?_, symmetric_relabel σ G⟩
  have := symmetric_relabel σ.inv _ h
  rwa [relabel_inv] at this

/-! ## Edge order -/

theorem adj_equiv {G H : DGraph n} (h : G.Equiv H) (a b : Fin n) : adj G a b = adj H a b := by
  apply Bool.eq_iff_iff.mpr
  rw [adj_iff, adj_iff]
  exact exists_congr fun w => h.mem_iff

theorem dreach_equiv {G H : DGraph n} (h : G.Equiv H) {a b : Fin n} {d : Nat}
    (hr : DReach G a b d) : DReach H a b d := by
  induction hr with
  | nil => exact .nil
  | step _ he ih => exact .step ih (h.mem_iff.mp he)

theorem walkCount_equiv {G H : DGraph n} (h : G.Equiv H) (a b : Fin n) (d : Nat) :
    walkCount G a b d = walkCount H a b d := by
  induction d generalizing b with
  | zero => rw [walkCount_zero, walkCount_zero]
  | succ d ih =>
    rw [walkCount_succ, walkCount_succ]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    rw [ih c, edgeCount, edgeCount, h.countP_eq]

theorem minAdj_equiv {G H : DGraph n} (h : G.Equiv H) (a b : Fin n) : minAdj G a b = minAdj H a b :=
  (minAdj_congr (G := G) (H := H) (a := a) (b := b) (a' := a) (b' := b)
    fun _ => h.mem_iff.symm).symm

theorem isSimple_equiv {g h : UGraph n} (e : g.Equiv h) : g.IsSimple ↔ h.IsSimple := by
  have key : ∀ {g h : UGraph n}, g.Equiv h → g.IsSimple → h.IsSimple := by
    intro g h e ⟨h1, h2, h3⟩
    exact ⟨fun x hx => h1 x (e.mem_iff.mpr hx), (e.map _).nodup_iff.mp h2,
      fun x hx => h3 x (e.mem_iff.mpr hx)⟩
  exact ⟨key e, key e.symm⟩

/-! ## Undirected relabelling -/

theorem UPair.map_val_eq {f : Fin n → Fin n} (p : UPair n) :
    ((UPair.map f p).val = (f p.val.1, f p.val.2)) ∨ ((UPair.map f p).val = (f p.val.2, f p.val.1)) := by
  unfold UPair.map UPair.mk
  by_cases h : f p.val.1 ≤ f p.val.2 <;> simp [h]

theorem UPair.map_inv (σ : Relabel n) (p : UPair n) : UPair.map σ.g (UPair.map σ.f p) = p := by
  have h0 : UPair.map σ.g (UPair.map σ.f p) =
      UPair.mk (σ.g (UPair.map σ.f p).val.1) (σ.g (UPair.map σ.f p).val.2) := rfl
  rcases UPair.map_val_eq (f := σ.f) p with h | h
  · rw [h0, h]; simp only [σ.gf]; exact UPair.mk_val p
  · rw [h0, h]; simp only [σ.gf]; rw [UPair.mk_comm]; exact UPair.mk_val p

theorem perm_flatMap {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, (f a).Perm (g a)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (h a (List.mem_cons_self ..)).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem toEdges_map (σ : Relabel n) (p : UPair n) (w : Option Nat) :
    (toEdges (UPair.map σ.f p, w)).Perm ((toEdges (p, w)).map (Edge.map σ.f)) := by
  have inj : ∀ x y, σ.f x = σ.f y ↔ x = y := fun x y =>
    ⟨fun e => by rw [← σ.gf x, e, σ.gf], fun e => e ▸ rfl⟩
  dsimp only [toEdges]
  by_cases hp : p.val.1 = p.val.2
  · rcases UPair.map_val_eq (f := σ.f) p with h | h <;> rw [h] <;> simp [inj, hp, Edge.map]
  · have hp' : ¬ p.val.2 = p.val.1 := Ne.symm hp
    rcases UPair.map_val_eq (f := σ.f) p with h | h <;> rw [h]
    · simp [inj, hp, Edge.map]
    · simp only [inj, hp, hp', if_false, List.map_cons, List.map_nil, Edge.map]
      exact List.Perm.swap _ _ _

theorem orient_relabelU (σ : Relabel n) (g : UGraph n) :
    (relabelU σ g).orient.Equiv (relabel σ g.orient) := by
  unfold DGraph.Equiv
  simp only [UGraph.orient, relabelU, renameU, relabel, rename, List.flatMap_map, List.map_flatMap]
  exact perm_flatMap fun e _ => toEdges_map σ e.1 e.2

theorem uadj_relabel (σ : Relabel n) (g : UGraph n) (a b : Fin n) :
    uadj (relabelU σ g) (σ.f a) (σ.f b) = uadj g a b := by
  unfold uadj
  rw [adj_equiv (orient_relabelU σ g), adj_relabel]

theorem relabelU_inv (σ : Relabel n) (g : UGraph n) : relabelU σ.inv (relabelU σ g) = g := by
  obtain ⟨es⟩ := g
  simp only [relabelU, renameU, List.map_map, Relabel.inv, UGraph.mk.injEq]
  conv => rhs; rw [← List.map_id es]
  exact List.map_congr_left fun e _ => by simp [UPair.map_inv σ]

theorem isSimple_relabelU (σ : Relabel n) (g : UGraph n) (h : g.IsSimple) : (relabelU σ g).IsSimple := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [relabelU, renameU, List.mem_map] at he
    obtain ⟨⟨p, w⟩, hp, rfl⟩ := he
    have hne : p.val.1 ≠ p.val.2 := h1 (p, w) hp
    have : σ.f p.val.1 ≠ σ.f p.val.2 := fun e => hne (by rw [← σ.gf p.val.1, e, σ.gf])
    show (UPair.map σ.f p).val.1 ≠ (UPair.map σ.f p).val.2
    rcases UPair.map_val_eq (f := σ.f) p with h | h <;> rw [h]
    · exact this
    · exact Ne.symm this
  · simp only [relabelU, renameU, List.map_map]
    have : ((·.1) ∘ fun e : UPair n × Option Nat => (UPair.map σ.f e.1, e.2)) =
        UPair.map σ.f ∘ (·.1) := rfl
    rw [this, ← List.map_map]
    unfold List.Nodup at *
    rw [List.pairwise_map]
    exact h2.imp fun {x y} hne heq => hne (by rw [← UPair.map_inv σ x, ← UPair.map_inv σ y, heq])
  · intro e he
    simp only [relabelU, renameU, List.mem_map] at he
    obtain ⟨⟨p, w⟩, hp, rfl⟩ := he
    exact h3 (p, w) hp

theorem relabelU_isSimple (σ : Relabel n) (g : UGraph n) : (relabelU σ g).IsSimple ↔ g.IsSimple := by
  refine ⟨fun h => ?_, isSimple_relabelU σ g⟩
  have := isSimple_relabelU σ.inv _ h
  rwa [relabelU_inv] at this

end FiniteGraphs

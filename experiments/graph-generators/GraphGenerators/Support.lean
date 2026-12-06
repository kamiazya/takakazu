import GraphGenerators.Generators

/-!
# Support, separately from distribution

Which graphs a generator can produce at all, whatever the probability of each:

- the unconstrained generator, and the filter around it, produce every graph of the family
  (`anyCore_complete`, `genAny_complete`, `filterAny_complete`);
- the acyclic generator produces every acyclic graph within the bounds, as a labelled edge list
  in its order (`dagCore_complete`, `genDag_complete`), through a ranking by the longest walk
  that starts at each vertex;
- the connected and the disconnected generators do not: each misses a graph of its family
  (`genConnected_incomplete`, `genDisconnected_incomplete`);
- an exhaustive enumerator lists exactly the graphs of a family (`mem_enumerate`).

Nothing here says how likely a graph is.
-/

namespace GraphGenerators

open Graph

/-! ## Choice sequences that produce a given graph -/

/-- The choices of the endpoints of an edge list. -/
def edgeChoices (es : List (Nat × Nat)) : List Nat := es.flatMap fun e => [e.1, e.2]

theorem drawEdges_encode {n : Nat} (rest : List Nat) :
    ∀ es : List (Nat × Nat), (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      drawEdges n es.length (edgeChoices es ++ rest) = (es, rest)
  | [], _ => rfl
  | e :: es, h => by
    have ih := drawEdges_encode rest es fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e (List.mem_cons_self ..)
    simp only [edgeChoices, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, drawEdges] at ih ⊢
    rw [draw_cons he.1, draw_cons he.2]
    simp only [List.append_assoc] at ih ⊢
    rw [ih]

theorem anyCore_complete (s : Spec) (g : Graph) (h : WithinBounds s g) :
    ∃ cs, (anyCore s cs).1 = some g := by
  obtain ⟨⟨hn, hE⟩, h1, h2, h3⟩ := h
  refine ⟨(g.n - max s.minN 1) :: g.edges.length :: edgeChoices g.edges, ?_⟩
  unfold anyCore
  dsimp only
  rw [if_neg (by omega), draw_cons (by omega), draw_cons (by omega)]
  have : max s.minN 1 + (g.n - max s.minN 1) = g.n := by omega
  simp only [this]
  have := drawEdges_encode (n := g.n) [] g.edges hE
  rw [List.append_nil] at this
  rw [this]

theorem withinBounds_of_satisfies {s : Spec} {g : Graph} (h : Satisfies s g) : WithinBounds s g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem genAny_complete (s : Spec) (hs : s.boundsOnly = true) (g : Graph) (h : Satisfies s g) :
    ∃ cs, (genAny s cs).1 = some g := by
  obtain ⟨cs, hcs⟩ := anyCore_complete s g (withinBounds_of_satisfies h)
  exact ⟨cs, by simp only [genAny, hs, if_true]; exact hcs⟩

/-- The filter around the unconstrained generator reaches every graph of every family, on one
try. -/
theorem filterAny_complete (s : Spec) (g : Graph) (h : Satisfies s g) :
    ∃ tries, filterAt (anyCore s) s tries = some (0, g) :=
  filterAt_complete _ s g h (anyCore_complete s g (withinBounds_of_satisfies h))

/-! ## The acyclic generator is complete -/

/-- The largest `j ≤ k` such that a walk of `j` edges starts at `v`. -/
def height (g : Graph) (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if g.walkFrom (k + 1) v then k + 1 else height g v k

theorem height_le (g : Graph) (v : Nat) : ∀ k, height g v k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold height
    split
    · exact Nat.le_refl _
    · have := height_le g v k; omega

theorem walkFrom_height (g : Graph) {v : Nat} (hv : v < g.n) :
    ∀ k, g.walkFrom (height g v k) v = true
  | 0 => by simp [height, walkFrom, walkFromArr, look_tab, hv]
  | k + 1 => by
    unfold height
    split
    · assumption
    · exact walkFrom_height g hv k

theorem le_height (g : Graph) (v : Nat) :
    ∀ k j, g.walkFrom j v = true → j ≤ k → j ≤ height g v k
  | 0, _, _, hj => hj
  | k + 1, j, hw, hj => by
    unfold height
    split
    · exact hj
    · rename_i hk
      have : j ≠ k + 1 := fun e => hk (e ▸ hw)
      exact le_height g v k j hw (by omega)

theorem height_lt (g : Graph) (hE : g.EdgesIn) (ha : g.Acyclic) {v : Nat} (hv : v < g.n) :
    height g v g.n < g.n := by
  have hle := height_le g v g.n
  have hw := walkFrom_height g hv g.n
  have hab := (g.acyclicB_iff hE).mpr ha
  simp only [acyclicB, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hab
  have := hab v hv
  by_cases heq : height g v g.n = g.n
  · rw [heq] at hw; exact absurd hw this
  · omega

/-- The rank of the acyclic generator that reproduces `g`: `n - 1` minus the longest walk that
starts at the vertex. -/
def dagRank (g : Graph) (v : Nat) : Nat := g.n - 1 - height g v g.n

theorem dagRank_lt (g : Graph) (hE : g.EdgesIn) (ha : g.Acyclic) :
    ∀ e ∈ g.edges, dagRank g e.1 < dagRank g e.2 := by
  intro e he
  have h1 := (hE e he).1
  have h2 := (hE e he).2
  have hv := height_lt g hE ha h2
  have hu := height_lt g hE ha h1
  -- a walk of `height v` edges from `v`, with the edge `(u, v)` before it
  obtain ⟨_, vs, hw, hlen⟩ := (g.walkFrom_iff hE _ e.2).mp (walkFrom_height g h2 g.n)
  have hstep : g.walkFrom (height g e.2 g.n + 1) e.1 = true :=
    (g.walkFrom_iff hE _ e.1).mpr ⟨h1, e.2 :: vs, ⟨he, hw⟩, by simp [hlen]⟩
  have := le_height g e.1 g.n _ hstep (by omega)
  unfold dagRank
  omega

theorem drawList_encode {b : Nat} (rest : List Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x < b) → drawList b xs.length (xs ++ rest) = (xs, rest)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.length_cons, List.cons_append, drawList]
    rw [draw_cons (h x (List.mem_cons_self ..))]
    simp only [drawList_encode rest xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem drawDagEdges_encode {n : Nat} (r : Nat → Nat) (rest : List Nat) :
    ∀ es : List (Nat × Nat), (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ r e.1 < r e.2) →
      drawDagEdges true n r es.length (edgeChoices es ++ rest) = (es, rest)
  | [], _ => rfl
  | e :: es, h => by
    have ih := drawDagEdges_encode r rest es fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e (List.mem_cons_self ..)
    simp only [edgeChoices, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, drawDagEdges] at ih ⊢
    rw [draw_cons he.1, draw_cons he.2.1]
    simp only [List.append_assoc] at ih ⊢
    simp only [dagEdge, if_pos he.2.2, ih]

theorem dagCore_complete (s : Spec) (g : Graph) (h : WithinBounds s g) (ha : g.Acyclic) :
    ∃ cs, (dagCore true s cs).1 = some g := by
  obtain ⟨⟨hn, hE⟩, h1, h2, h3⟩ := h
  let ranks := (List.range g.n).map (dagRank g)
  have hranks : ∀ x ∈ ranks, x < g.n := by
    intro x hx
    simp only [ranks, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    unfold dagRank; omega
  have hlen : ranks.length = g.n := by simp [ranks]
  have hget : ∀ v, v < g.n → ranks.getD v 0 = dagRank g v := by
    intro v hv
    simp [ranks, hv]
  refine ⟨(g.n - max s.minN 1) :: (ranks ++ g.edges.length :: edgeChoices g.edges), ?_⟩
  unfold dagCore
  dsimp only
  rw [if_neg (by omega), draw_cons (by omega)]
  have : max s.minN 1 + (g.n - max s.minN 1) = g.n := by omega
  simp only [this]
  have hl := drawList_encode (b := g.n) (g.edges.length :: edgeChoices g.edges) ranks hranks
  rw [hlen] at hl
  rw [hl]
  dsimp only
  rw [draw_cons (by omega)]
  dsimp only
  have := drawDagEdges_encode (n := g.n) (fun v => ranks.getD v 0) [] g.edges (by
    intro e he
    refine ⟨(hE e he).1, (hE e he).2, ?_⟩
    simp only [hget _ (hE e he).1, hget _ (hE e he).2]
    exact dagRank_lt g hE ha e he)
  rw [List.append_nil] at this
  rw [this]

theorem genDag_complete (s : Spec) (hs : s.onlyAcyclic = true) (g : Graph) (h : Satisfies s g) :
    ∃ cs, (genDag s cs).1 = some g := by
  have ha : g.Acyclic := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := s
    simp only [Spec.onlyAcyclic, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩ := hs
    exact h.2.2.2.2.2.2.2.2
  obtain ⟨cs, hcs⟩ := dagCore_complete s g (withinBounds_of_satisfies h) ha
  exact ⟨cs, by simp only [genDag, hs, if_true]; exact hcs⟩

/-- The generator of the vectors is complete for every family that does not constrain weak
connectivity (its base is then the acyclic or the unconstrained generator). -/
theorem generate_complete (s : Spec) (hc : s.connected = none) (g : Graph) (h : Satisfies s g) :
    ∃ tries, generate s tries = some (0, g) := by
  unfold generate
  by_cases ha : s.acyclic = some true
  · have hb : baseFor s = dagCore true s := by simp [baseFor, hc, ha]
    rw [hb]
    refine filterAt_complete _ s g h (dagCore_complete s g (withinBounds_of_satisfies h) ?_)
    have := h.2.2.2.2.2.2.2.2
    simp only [ha, Constraint] at this
    exact this
  · have hb : baseFor s = anyCore s := by simp [baseFor, hc, ha]
    rw [hb]
    exact filterAt_complete _ s g h (anyCore_complete s g (withinBounds_of_satisfies h))

/-! ## The connected and the disconnected generators are not complete -/

theorem draw_one (cs : List Nat) : (draw 1 cs).1 = 0 := by
  cases cs <;> simp [draw, Nat.mod_one]

/-- Every graph of the connected generator with two vertices or more has an edge between `0`
and `1`: the tree edge of vertex `1`, whose parent is drawn below `1`. -/
theorem connectedCore_edge01 (s : Spec) (cs : List Nat) (g : Graph)
    (h : (connectedCore false s cs).1 = some g) (h2 : 2 ≤ g.n) :
    (0, 1) ∈ g.edges ∨ (1, 0) ∈ g.edges := by
  unfold connectedCore at h
  dsimp only at h
  simp only [Bool.false_eq_true, if_false] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    have h2' : 2 ≤ max s.minN 1 + (draw (min s.maxN (s.maxM + 1) - max s.minN 1 + 1) cs).1 := h2
    dsimp only
    generalize draw (min s.maxN (s.maxM + 1) - max s.minN 1 + 1) cs = d at h2' ⊢
    obtain ⟨p, hp, he⟩ := drawTree_parent 1 (max s.minN 1 + d.1 - 1) d.2 (by omega) 1
      (Nat.le_refl 1) (by omega)
    have : p = 0 := by omega
    subst this
    exact he.elim (fun h => Or.inl (List.mem_append_left _ h))
      (fun h => Or.inr (List.mem_append_left _ h))

/-- The family of the counterexample: weakly connected, at most 3 vertices and 4 edges. -/
def connectedSpec : Spec := { minN := 1, maxN := 3, maxM := 4, connected := some true }

/-- The path `0 – 2 – 1`. -/
def pathGraph : Graph := ⟨3, [(0, 2), (2, 1)]⟩

theorem pathGraph_satisfies : Satisfies connectedSpec pathGraph := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, trivial, trivial, trivial, ?_,
    trivial⟩
  intro v hv
  simp only [connectedSpec, pathGraph] at hv
  match v, hv with
  | 0, _ => exact ⟨[], trivial, rfl⟩
  | 1, _ => exact ⟨[2, 0], ⟨Or.inr (by decide), Or.inr (by decide), trivial⟩, rfl⟩
  | 2, _ => exact ⟨[0], ⟨Or.inr (by decide), trivial⟩, rfl⟩

/-- Support completeness of the connected generator is refuted: the path `0 – 2 – 1` is in its
family and is the output of no choice sequence. -/
theorem genConnected_incomplete :
    Satisfies connectedSpec pathGraph ∧ ∀ cs, (genConnected connectedSpec cs).1 ≠ some pathGraph := by
  refine ⟨pathGraph_satisfies, fun cs h => ?_⟩
  have h' : (connectedCore false connectedSpec cs).1 = some pathGraph := by
    simpa [genConnected, Spec.onlyConnected, connectedSpec] using h
  have := connectedCore_edge01 connectedSpec cs pathGraph h' (by decide)
  revert this
  decide

/-- Every graph of the disconnected generator has a split `0 < k < n` that no edge crosses. -/
theorem disconnectedCore_split (s : Spec) (cs : List Nat) (g : Graph)
    (h : (disconnectedCore s cs).1 = some g) :
    ∃ k, 0 < k ∧ k < g.n ∧ ∀ e ∈ g.edges, (e.1 < k ∧ e.2 < k) ∨ (k ≤ e.1 ∧ k ≤ e.2) := by
  unfold disconnectedCore at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hlo
    simp only [Option.some.injEq] at h
    subst h
    have hd := draw_lt (b := s.maxN - max s.minN 2 + 1) (by omega) cs
    generalize draw (s.maxN - max s.minN 2 + 1) cs = d at hd ⊢
    generalize hn : max s.minN 2 + d.1 = n
    have hk := draw_lt (b := n - 1) (by omega) d.2
    generalize draw (n - 1) d.2 = k at hk ⊢
    generalize draw (s.maxM + 1) k.2 = m
    have ⟨_, hes⟩ := drawSplitEdges_spec (n := n) (k := k.1 + 1) (by omega) (by omega) m.1 m.2
    refine ⟨k.1 + 1, by omega, by dsimp only; omega, fun e he => ?_⟩
    exact (hes e he).elim Or.inl (fun h => Or.inr ⟨h.1, h.2.1⟩)

/-- The family of the counterexample: not weakly connected, at most 3 vertices and 4 edges. -/
def disconnectedSpec : Spec := { minN := 1, maxN := 3, maxM := 4, connected := some false }

/-- The edge `(0, 2)` on three vertices; vertex `1` is alone. -/
def gapGraph : Graph := ⟨3, [(0, 2)]⟩

theorem gapGraph_satisfies : Satisfies disconnectedSpec gapGraph := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, trivial, trivial, trivial, ?_,
    trivial⟩
  intro hc
  obtain ⟨vs, hw, hl⟩ := hc 1 (by decide)
  cases vs with
  | nil => simp [last] at hl
  | cons w _ =>
    rcases hw.1 with h | h <;> simp [gapGraph] at h

/-- Support completeness of the disconnected generator is refuted: the graph with the single
edge `(0, 2)` on three vertices is in its family and is the output of no choice sequence (its
parts `{0, 2}` and `{1}` are not intervals). -/
theorem genDisconnected_incomplete :
    Satisfies disconnectedSpec gapGraph ∧
      ∀ cs, (genDisconnected disconnectedSpec cs).1 ≠ some gapGraph := by
  refine ⟨gapGraph_satisfies, fun cs h => ?_⟩
  have h' : (disconnectedCore disconnectedSpec cs).1 = some gapGraph := by
    simpa [genDisconnected, Spec.onlyDisconnected, disconnectedSpec] using h
  obtain ⟨k, hk0, hkn, he⟩ := disconnectedCore_split disconnectedSpec cs gapGraph h'
  have := he (0, 2) (by decide)
  simp only [gapGraph] at this hkn
  omega

/-! ## Exhaustive enumeration for small bounds -/

/-- Every list of at most `k` elements of `xs`. -/
def listsUpTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: xs.flatMap fun x => (listsUpTo xs k).map (x :: ·)

theorem mem_listsUpTo {α : Type} (xs : List α) :
    ∀ k (l : List α), l ∈ listsUpTo xs k ↔ l.length ≤ k ∧ ∀ y ∈ l, y ∈ xs
  | 0, l => by cases l <;> simp [listsUpTo]
  | k + 1, l => by
    cases l with
    | nil => simp [listsUpTo]
    | cons y l =>
      simp only [listsUpTo, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_map,
        List.cons.injEq, false_or, List.length_cons, Nat.add_le_add_iff_right, forall_eq_or_imp]
      constructor
      · rintro ⟨x, hx, l', hl', rfl, rfl⟩
        have := (mem_listsUpTo xs k l').mp hl'
        exact ⟨this.1, hx, this.2⟩
      · rintro ⟨hlen, hy, hl⟩
        exact ⟨y, hy, l, (mem_listsUpTo xs k l).mpr ⟨hlen, hl⟩, rfl, rfl⟩

/-- Every ordered pair of vertices below `n`. -/
def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a => (List.range n).map fun b => (a, b)

theorem mem_allPairs (n : Nat) (e : Nat × Nat) : e ∈ allPairs n ↔ e.1 < n ∧ e.2 < n := by
  obtain ⟨a, b⟩ := e
  simp [allPairs]

/-- Every graph within the bounds of `s` that satisfies it, as labelled edge lists: each order
of the edges is a separate graph, and isomorphic graphs are separate graphs. -/
def enumerate (s : Spec) : List Graph :=
  let lo := max s.minN 1
  ((List.range' lo (s.maxN + 1 - lo)).flatMap fun n =>
    (listsUpTo (allPairs n) s.maxM).map fun es => (⟨n, es⟩ : Graph)).filter (satisfiesB s)

theorem mem_enumerate (s : Spec) (g : Graph) : g ∈ enumerate s ↔ Satisfies s g := by
  simp only [enumerate, List.mem_filter, List.mem_flatMap, List.mem_range'_1, List.mem_map,
    satisfiesB_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨g.n, ?_, g.edges, ?_, rfl⟩, h⟩
    · have := h.1.1; have := h.2.1; have := h.2.2.1; omega
    · exact (mem_listsUpTo _ _ _).mpr ⟨h.2.2.2.1, fun e he => (mem_allPairs _ _).mpr (h.1.2 e he)⟩

end GraphGenerators

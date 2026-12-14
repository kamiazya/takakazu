import GraphRepresentations.Sparse

/-!
# The dense matrix and the policy combine-with-min

`minW es u v` is the least weight of the edges `(u, v, ·)` of `es`, `none` if there is none: the
simple weighted graph of the policy combine-with-min (`minAbs` of PREREGISTRATION.md), stated by
`minW_eq_some_iff` and `minW_eq_none_iff`. It depends only on the members of `es`
(`minW_congr`), not on their order or multiplicity. The dense matrix stores it row-major: entry
`u * n + v` is `minW es u v` (`get_ofEdgeList`).

* H1: `Dense.validB_iff`.
* H3: `Dense.ofEdgeList_valid`, `Dense.toEdgeList_valid`.
* H6.3: `Dense.ofEdgeList_toEdgeList` (dense → edge list → dense) and `Dense.toCsr_toDense`
  (dense → CSR → dense) are the identity on valid matrices.
* H6.4: `Dense.roundtrip_perm_iff`: edge list → dense → edge list is a permutation of a valid
  edge list exactly when it has no repeated pair.
* H6.5: `Csr.dense_roundtrip_iff`: CSR → dense → CSR is the identity on a valid weighted CSR
  exactly when its rows have strictly increasing columns (`Csr.Canonical`).

The proofs of H6.4 and H6.5 were obtained after the H6 cap of PREREGISTRATION.md (section 11),
outside the pre-registration: as pre-registered results they are unknown (README.md).
-/

namespace GraphRepresentations

/-- `w` combined with the least weight so far. -/
def omin (w : Nat) : Option Nat → Option Nat
  | none => some w
  | some a => some (min w a)

/-- The least weight of the edges `(u, v, ·)` of `es`, `none` if there is none. -/
def minW (es : List Edge) (u v : Nat) : Option Nat :=
  es.foldr (fun e acc => if e.1 = u ∧ e.2.1 = v then omin e.2.2 acc else acc) none

/-- What `minW` is: `none` when there is no edge `(u, v, ·)`, otherwise the least weight. -/
def MinSpec (es : List Edge) (u v : Nat) : Option Nat → Prop
  | none => ∀ w, (u, v, w) ∉ es
  | some w => (u, v, w) ∈ es ∧ ∀ w', (u, v, w') ∈ es → w ≤ w'

theorem minW_spec (u v : Nat) : ∀ es : List Edge, MinSpec es u v (minW es u v)
  | [] => fun _ h => by simp at h
  | e :: t => by
    have ih := minW_spec u v t
    obtain ⟨a, b, x⟩ := e
    simp only [minW, List.foldr_cons] at ih ⊢
    rw [← minW] at ih ⊢
    by_cases hc : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := hc
      rw [if_pos ⟨rfl, rfl⟩]
      cases hm : minW t a b with
      | none =>
        rw [hm] at ih
        refine ⟨List.mem_cons_self .., fun w' hw' => ?_⟩
        rcases List.mem_cons.mp hw' with h | h
        · cases h; exact Nat.le_refl _
        · exact absurd h (ih w')
      | some y =>
        rw [hm] at ih
        refine ⟨?_, fun w' hw' => ?_⟩
        · by_cases hxy : x ≤ y
          · rw [Nat.min_def, if_pos hxy]; exact List.mem_cons_self ..
          · rw [Nat.min_def, if_neg hxy]; exact List.mem_cons_of_mem _ ih.1
        · rcases List.mem_cons.mp hw' with h | h
          · cases h; exact Nat.min_le_left _ _
          · exact Nat.le_trans (Nat.min_le_right _ _) (ih.2 w' h)
    · rw [if_neg hc]
      have hne : ∀ w, (u, v, w) ∈ (a, b, x) :: t ↔ (u, v, w) ∈ t := fun w => by
        constructor
        · intro h
          rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd ⟨rfl, rfl⟩ hc
          · exact h
        · exact List.mem_cons_of_mem _
      cases hm : minW t u v with
      | none => rw [hm] at ih; exact fun w h => ih w ((hne w).mp h)
      | some y =>
        rw [hm] at ih
        exact ⟨(hne y).mpr ih.1, fun w' h => ih.2 w' ((hne w').mp h)⟩

theorem minW_eq_some_iff {es : List Edge} {u v w : Nat} :
    minW es u v = some w ↔ (u, v, w) ∈ es ∧ ∀ w', (u, v, w') ∈ es → w ≤ w' := by
  have h := minW_spec u v es
  constructor
  · intro e; rw [e] at h; exact h
  · intro ⟨hm, hl⟩
    cases e : minW es u v with
    | none => rw [e] at h; exact absurd hm (h w)
    | some y =>
      rw [e] at h
      exact congrArg some (Nat.le_antisymm (h.2 w hm) (hl y h.1))

theorem minW_eq_none_iff {es : List Edge} {u v : Nat} : minW es u v = none ↔ ∀ w, (u, v, w) ∉ es := by
  have h := minW_spec u v es
  constructor
  · intro e; rw [e] at h; exact h
  · intro hn
    cases e : minW es u v with
    | none => rfl
    | some y => rw [e] at h; exact absurd h.1 (hn y)

theorem minW_isSome_iff {es : List Edge} {u v : Nat} : (minW es u v).isSome ↔ ∃ w, (u, v, w) ∈ es := by
  cases e : minW es u v with
  | none => simp [minW_eq_none_iff.mp e]
  | some y => simp [(minW_eq_some_iff.mp e).1]; exact ⟨y, (minW_eq_some_iff.mp e).1⟩

/-- `minW` depends only on the members of the list. -/
theorem minW_congr {es es' : List Edge} (h : ∀ e, e ∈ es ↔ e ∈ es') (u v : Nat) :
    minW es u v = minW es' u v := by
  cases e : minW es' u v with
  | none => exact minW_eq_none_iff.mpr fun w hw => minW_eq_none_iff.mp e w ((h _).mp hw)
  | some y =>
    have := minW_eq_some_iff.mp e
    exact minW_eq_some_iff.mpr ⟨(h _).mpr this.1, fun w' hw' => this.2 w' ((h _).mp hw')⟩

/-! ## The dense matrix -/

structure Dense where
  n : Nat
  cells : List (Option Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Dense

def Valid (d : Dense) : Prop := d.cells.length = d.n * d.n

def validB (d : Dense) : Bool := d.cells.length == d.n * d.n

theorem validB_iff (d : Dense) : d.validB = true ↔ d.Valid := by simp [validB, Valid]

/-- Entry `(u, v)`, row-major. -/
def get (d : Dense) (u v : Nat) : Option Nat := d.cells.getD (u * d.n + v) none

/-- The dense matrix of an edge list: the least weight of each pair. -/
def ofEdgeList (g : EdgeList) : Dense :=
  ⟨g.n, (List.range (g.n * g.n)).map fun k => minW g.edges (k / g.n) (k % g.n)⟩

/-- The edges of row `u`, one for each entry that is not `none`, by increasing column. -/
def rowEdges (d : Dense) (u : Nat) : List Edge :=
  (List.range d.n).filterMap fun v => (d.get u v).map fun w => (u, v, w)

def toEdgeList (d : Dense) : EdgeList := ⟨d.n, blocks d.n d.rowEdges⟩

def toCsr (d : Dense) : Csr := Csr.ofEdgeList d.toEdgeList

theorem idx_lt {n u v : Nat} (hu : u < n) (hv : v < n) : u * n + v < n * n := by
  have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
  rw [Nat.succ_mul] at this
  omega

theorem idx_div {n u v : Nat} (hv : v < n) : (u * n + v) / n = u := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]

theorem idx_mod {n u v : Nat} (hv : v < n) : (u * n + v) % n = v := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

theorem get_ofEdgeList {g : EdgeList} {u v : Nat} (hu : u < g.n) (hv : v < g.n) :
    (ofEdgeList g).get u v = minW g.edges u v := by
  simp [get, ofEdgeList, List.getD_eq_getElem?_getD, idx_lt hu hv, idx_div hv, idx_mod hv]

theorem mem_toEdgeList {d : Dense} {e : Edge} :
    e ∈ d.toEdgeList.edges ↔ e.1 < d.n ∧ e.2.1 < d.n ∧ d.get e.1 e.2.1 = some e.2.2 := by
  obtain ⟨a, b, c⟩ := e
  simp only [toEdgeList, mem_blocks, rowEdges, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, he⟩
    cases he; exact ⟨hu, hv, hw⟩
  · rintro ⟨hu, hv, hw⟩
    exact ⟨a, hu, b, hv, c, hw, rfl⟩

theorem ofEdgeList_valid (g : EdgeList) : (ofEdgeList g).Valid := by simp [Valid, ofEdgeList]

theorem toEdgeList_valid (d : Dense) : d.toEdgeList.Valid := fun _ he =>
  ⟨(mem_toEdgeList.mp he).1, (mem_toEdgeList.mp he).2.1⟩

/-- The dense matrix of an edge list depends only on its members. -/
theorem ofEdgeList_congr {n : Nat} {es es' : List Edge} (h : ∀ e, e ∈ es ↔ e ∈ es') :
    ofEdgeList ⟨n, es⟩ = ofEdgeList ⟨n, es'⟩ := by
  simp only [ofEdgeList, mk.injEq, true_and]
  exact List.map_congr_left fun k _ => minW_congr h _ _

theorem minW_toEdgeList {d : Dense} {u v : Nat} (hu : u < d.n) (hv : v < d.n) :
    minW d.toEdgeList.edges u v = d.get u v := by
  cases e : d.get u v with
  | none =>
    exact minW_eq_none_iff.mpr fun w hw => by
      have := (mem_toEdgeList.mp hw).2.2; simp at this; rw [this] at e; cases e
  | some y =>
    refine minW_eq_some_iff.mpr ⟨mem_toEdgeList.mpr ⟨hu, hv, e⟩, fun w' hw' => ?_⟩
    have := (mem_toEdgeList.mp hw').2.2; simp at this; rw [this] at e; cases e; exact Nat.le_refl _

/-- H6.3: dense → edge list → dense is the identity on valid matrices. -/
theorem ofEdgeList_toEdgeList {d : Dense} (hd : d.Valid) : ofEdgeList d.toEdgeList = d := by
  obtain ⟨n, cells⟩ := d
  simp only [ofEdgeList, toEdgeList, mk.injEq, true_and]
  conv => rhs; rw [← map_range_getD cells none hd]
  refine List.map_congr_left fun k hk => ?_
  have hk : k < n * n := List.mem_range.mp hk
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; simp at hk
  have h1 : k / n < n := (Nat.div_lt_iff_lt_mul hn).mpr hk
  have h2 : k % n < n := Nat.mod_lt _ hn
  have := minW_toEdgeList (d := ⟨n, cells⟩) h1 h2
  simp only [toEdgeList] at this
  rw [this, get]
  simp only
  rw [Nat.mul_comm (k / n) n, Nat.div_add_mod]

/-- H6.3: dense → CSR → dense is the identity on valid matrices. -/
theorem toCsr_toDense {d : Dense} (hd : d.Valid) : ofEdgeList d.toCsr.toEdgeList = d := by
  rw [toCsr, Csr.toEdgeList_ofEdgeList]
  have hp := grouped_perm (toEdgeList_valid d)
  simp only [toEdgeList] at hp ⊢
  rw [ofEdgeList_congr fun e => hp.mem_iff]
  exact ofEdgeList_toEdgeList hd

/-! ## Order of the edges of a dense matrix -/

/-- Lexicographic order on `(u, v)`. -/
def Lex (a b : Edge) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)

theorem rowEdges_sorted (d : Dense) (u : Nat) : (d.rowEdges u).Pairwise fun a b => a.2.1 < b.2.1 := by
  rw [rowEdges, List.pairwise_filterMap]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro a b hab x hx y hy
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact hab

theorem rowEdges_src (d : Dense) : ∀ u, ∀ e ∈ d.rowEdges u, e.1 = u := by
  intro u e he
  simp only [rowEdges, List.mem_filterMap, Option.map_eq_some_iff] at he
  obtain ⟨_, _, _, _, rfl⟩ := he
  rfl

/-- Blocks whose edges start at their index and are sorted by target are sorted by `Lex`. -/
theorem blocks_lex {n : Nat} {B : Nat → List Edge} (hs : ∀ u, ∀ e ∈ B u, e.1 = u)
    (hp : ∀ u, u < n → (B u).Pairwise fun a b => a.2.1 < b.2.1) : (blocks n B).Pairwise Lex := by
  rw [blocks, List.pairwise_flatMap]
  refine ⟨fun u hu => (hp u (List.mem_range.mp hu)).imp_of_mem fun ha hb h => ?_, ?_⟩
  · exact Or.inr ⟨by rw [hs _ _ ha, hs _ _ hb], h⟩
  · refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro u u' h x hx y hy
    exact Or.inl (by rw [hs _ _ hx, hs _ _ hy]; exact h)

theorem noDupPairs_of_lex {es : List Edge} (h : es.Pairwise Lex) : NoDupPairs es := by
  rw [NoDupPairs, pairs, List.Nodup, List.pairwise_map]
  refine h.imp fun {a b} hab e => ?_
  simp only [Prod.mk.injEq] at e
  rcases hab with h | h <;> omega

theorem toEdgeList_noDupPairs (d : Dense) : NoDupPairs d.toEdgeList.edges :=
  noDupPairs_of_lex (blocks_lex d.rowEdges_src fun u _ => d.rowEdges_sorted u)

/-- Under `NoDupPairs`, edge list → dense → edge list has the members of a valid edge list. -/
theorem mem_roundtrip {g : EdgeList} (hg : g.Valid) (hd : NoDupPairs g.edges) (e : Edge) :
    e ∈ (ofEdgeList g).toEdgeList.edges ↔ e ∈ g.edges := by
  rw [mem_toEdgeList]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [get_ofEdgeList h1 h2] at h3
    exact (minW_eq_some_iff.mp h3).1
  · intro he
    have hb := hg e he
    refine ⟨hb.1, hb.2, ?_⟩
    rw [get_ofEdgeList hb.1 hb.2]
    cases hm : minW g.edges e.1 e.2.1 with
    | none => exact absurd he (minW_eq_none_iff.mp hm e.2.2)
    | some y =>
      have := NoDupPairs.eq hd (minW_eq_some_iff.mp hm).1 he rfl rfl
      rw [← this]

/-- H6.4: on a valid edge list, edge list → dense → edge list is a permutation of the edges
exactly when no pair is repeated. -/
theorem roundtrip_perm_iff {g : EdgeList} (hg : g.Valid) :
    (ofEdgeList g).toEdgeList.edges.Perm g.edges ↔ NoDupPairs g.edges := by
  constructor
  · intro h
    exact ((h.map _).nodup_iff).mp (toEdgeList_noDupPairs _)
  · intro hd
    exact perm_of_nodup (toEdgeList_noDupPairs _).nodup hd.nodup (mem_roundtrip hg hd)

end Dense

/-! ## H6.5: CSR → dense → CSR -/

namespace Csr

def toDense (c : Csr) : Dense := Dense.ofEdgeList c.toEdgeList

/-- Every row has strictly increasing columns. -/
def Canonical (c : Csr) : Prop := ∀ u, u < c.n → (c.block u).Pairwise fun a b => a.2.1 < b.2.1

def canonicalB (c : Csr) : Bool :=
  (List.range c.n).all fun u => decide ((c.block u).Pairwise fun a b => a.2.1 < b.2.1)

theorem canonicalB_iff (c : Csr) : c.canonicalB = true ↔ c.Canonical := by
  simp [canonicalB, Canonical]

/-- The rows of a canonical CSR are its columns, strictly increasing. -/
theorem canonical_iff_cols (c : Csr) :
    c.Canonical ↔ ∀ u, u < c.n → ((c.slice u).map (c.col.getD · 0)).Pairwise (· < ·) := by
  simp only [Canonical, block, List.pairwise_map]

/-- The CSR of the edges of a dense matrix is canonical. -/
theorem canonical_toCsr (d : Dense) : d.toCsr.Canonical := by
  intro u hu
  change u < d.n at hu
  have h1 := edgesUnchecked_ofEdgeList d.toEdgeList
  have h2 : d.toCsr.block u = rowOf d.toCsr.edgesUnchecked u :=
    (rowOf_blocks (block_src _) hu).symm
  rw [h2, Dense.toCsr, h1]
  simp only [Dense.toEdgeList]
  rw [rowOf_grouped _ hu, rowOf_blocks d.rowEdges_src hu]
  exact d.rowEdges_sorted u

/-- H6.5: on a valid weighted CSR, CSR → dense → CSR is the identity exactly when every row has
strictly increasing columns. -/
theorem dense_roundtrip_iff {c : Csr} (h : c.Valid true) : c.toDense.toCsr = c ↔ c.Canonical := by
  constructor
  · intro e; rw [← e]; exact canonical_toCsr _
  · intro hc
    have hv := toEdgeList_valid h
    have hlex : c.edgesUnchecked.Pairwise Dense.Lex := Dense.blocks_lex (block_src c) hc
    have hd : NoDupPairs c.toEdgeList.edges := Dense.noDupPairs_of_lex hlex
    have hm := Dense.mem_roundtrip hv hd
    conv => rhs; rw [← ofEdgeList_toEdgeList h]
    apply ofEdgeList_congr
    intro u hu
    change u < c.n at hu
    have hD : rowOf (Dense.toEdgeList (Dense.ofEdgeList c.toEdgeList)).edges u =
        (Dense.ofEdgeList c.toEdgeList).rowEdges u := rowOf_blocks (Dense.rowEdges_src _) hu
    have hE : rowOf c.toEdgeList.edges u = c.block u := rowOf_blocks (block_src c) hu
    show rowOf (Dense.ofEdgeList c.toEdgeList).toEdgeList.edges u = rowOf c.toEdgeList.edges u
    rw [hD, hE]
    refine eq_of_sorted_mem (Dense.rowEdges_sorted _ u) (hc u hu) fun e => ?_
    rw [← hD, ← hE, mem_rowOf, mem_rowOf, hm]
end Csr

end GraphRepresentations

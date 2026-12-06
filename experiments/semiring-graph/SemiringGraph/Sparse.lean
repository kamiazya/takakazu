import SemiringGraph.Graph

/-!
# Sparse realizations: an entry list and a CSR layout

`vmulCoo S x es` is the vector-matrix product over a list of entries `(u, v, a)`: for each entry,
in order, `y v := y v ⊕ (x u ⊗ a)`, from `y = zero` (`pushAll`). `Csr` holds the row pointers,
the columns and the values; `buildCsr n es` takes the entries row by row (`grouped`), keeping their
order inside a row; `vmulCsr` pushes the entries of the rows `0, …, n - 1` in that layout.

* `vmulCoo_eq`: for a lawful semiring and entries whose rows are below `n`, `vmulCoo` is the dense
  `vmul` with `toDense` of the entries, on every index (the order of the entries and repeated
  entries do not matter);
* `vmulCsr_eq`: `vmulCsr (buildCsr n es)` is `vmulCoo es` on every index.

`buildCsr` is defined by its result (rows in order, stable inside a row), not as a counting-sort
loop; the counting sort is the Rust one (`semiring_graph.rs`), tested on the vectors.
-/

namespace SemiringGraph

variable {α : Type}

/-- One entry pushed: `y v := y v ⊕ (x u ⊗ a)`. -/
def push (S : SR α) (x y : Vec α) (e : Nat × Nat × α) : Vec α :=
  fun j => if j = e.2.1 then S.add (y j) (S.mul (x e.1) e.2.2) else y j

/-- The entries pushed in order, from `y`. -/
def pushAll (S : SR α) (x y : Vec α) (es : List (Nat × Nat × α)) : Vec α :=
  es.foldl (push S x) y

/-- The sum, at `j`, of `x u ⊗ a` over the entries `(u, j, a)`. -/
def cooSum (S : SR α) (x : Vec α) (es : List (Nat × Nat × α)) : Vec α := fun j =>
  es.foldr (fun e acc => if j = e.2.1 then S.add (S.mul (x e.1) e.2.2) acc else acc) S.zero

/-- The vector-matrix product over a list of entries. -/
def vmulCoo (S : SR α) (x : Vec α) (es : List (Nat × Nat × α)) : Vec α :=
  pushAll S x (fun _ => S.zero) es

section Lawful

variable {S : SR α} (h : S.Lawful)
include h

theorem pushAll_eq (x y : Vec α) (es : List (Nat × Nat × α)) (j : Nat) :
    pushAll S x y es j = S.add (y j) (cooSum S x es j) := by
  haveI : Std.Associative S.add := ⟨h.add_assoc⟩
  haveI : Std.Commutative S.add := ⟨h.add_comm⟩
  induction es generalizing y with
  | nil => simp only [pushAll, List.foldl_nil, cooSum, List.foldr_nil]; rw [h.add_comm, h.zero_add]
  | cons e es ih =>
    simp only [pushAll, List.foldl_cons] at ih ⊢
    rw [ih]; simp only [push, cooSum, List.foldr_cons]
    split
    · ac_rfl
    · rfl

theorem cooSum_eq_vmul {n : Nat} (x : Vec α) (es : List (Nat × Nat × α))
    (hes : ∀ e ∈ es, e.1 < n) (j : Nat) : cooSum S x es j = vmul S n x (toDense S es) j := by
  induction es with
  | nil =>
    simp only [cooSum, List.foldr_nil, vmul, toDense, h.mul_zero]
    exact (sumR_zero h n).symm
  | cons e es ih =>
    have ih := ih fun e' he' => hes e' (List.mem_cons_of_mem _ he')
    have hu := hes e (List.mem_cons_self ..)
    obtain ⟨u, v, a⟩ := e
    simp only [cooSum, List.foldr_cons] at ih ⊢
    rw [ih]; simp only [vmul, toDense, List.foldr_cons]
    by_cases hj : j = v
    · subst hj
      simp only [and_true, if_true]
      rw [h.add_comm, ← sumR_single h hu (fun l => S.mul (x l) a), ← sumR_add h]
      apply sumR_congr; intro l _
      by_cases hl : u = l
      · subst hl; simp only [if_true, h.left_distrib]; rw [h.add_comm]
      · simp only [hl, if_false, show l ≠ u from fun e => hl e.symm]; rw [h.add_comm, h.zero_add]
    · have hvj : ¬ v = j := fun e => hj e.symm
      simp only [hj, hvj, if_false, and_false]

/-- H5: the product over a list of entries is the dense product, on every index. -/
theorem vmulCoo_eq {n : Nat} (x : Vec α) (es : List (Nat × Nat × α)) (hes : ∀ e ∈ es, e.1 < n)
    (j : Nat) : vmulCoo S x es j = vmul S n x (toDense S es) j := by
  rw [vmulCoo, pushAll_eq h, h.zero_add, cooSum_eq_vmul h x es hes]

end Lawful

/-! ## CSR -/

/-- The entries of row `u`, in their order. -/
def rowEntries (es : List (Nat × Nat × α)) (u : Nat) : List (Nat × Nat × α) :=
  es.filter fun e => e.1 == u

/-- The entries of the rows `0, …, n - 1`, row after row. -/
def grouped (n : Nat) (es : List (Nat × Nat × α)) : List (Nat × Nat × α) :=
  (List.range n).flatMap (rowEntries es)

/-- Compressed sparse rows: row `u` holds the positions `rowPtr[u]` to `rowPtr[u + 1] - 1` of
`col` and `val`. -/
structure Csr (α : Type) where
  rowPtr : Array Nat
  col : Array Nat
  val : Array α

/-- The CSR layout of the entries whose rows are below `n`. -/
def buildCsr (n : Nat) (es : List (Nat × Nat × α)) : Csr α :=
  { rowPtr := ((List.range (n + 1)).map fun u => (grouped u es).length).toArray
    col := ((grouped n es).map (·.2.1)).toArray
    val := ((grouped n es).map (·.2.2)).toArray }

/-- The entries in the order in which `vmulCsr` reads them. -/
def csrEntries (zero : α) (n : Nat) (c : Csr α) : List (Nat × Nat × α) :=
  (List.range n).flatMap fun u =>
    (List.range' (c.rowPtr.getD u 0) (c.rowPtr.getD (u + 1) 0 - c.rowPtr.getD u 0)).map
      fun p => (u, c.col.getD p 0, c.val.getD p zero)

/-- The product over a CSR layout of `n` rows. -/
def vmulCsr (S : SR α) (n : Nat) (x : Vec α) (c : Csr α) : Vec α :=
  pushAll S x (fun _ => S.zero) (csrEntries S.zero n c)

theorem grouped_succ (u : Nat) (es : List (Nat × Nat × α)) :
    grouped (u + 1) es = grouped u es ++ rowEntries es u := by
  simp [grouped, List.range_succ, List.flatMap_append]

theorem grouped_prefix (es : List (Nat × Nat × α)) {u N : Nat} (h : u ≤ N) :
    ∃ t, grouped N es = grouped u es ++ t := by
  induction N with
  | zero => exact ⟨[], by rw [show u = 0 by omega]; simp⟩
  | succ N ih =>
    by_cases e : u = N + 1
    · exact ⟨[], by rw [e]; simp⟩
    · obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t ++ rowEntries es N, by rw [grouped_succ, ht, List.append_assoc]⟩

theorem rowEntries_fst {es : List (Nat × Nat × α)} {u : Nat} {e : Nat × Nat × α}
    (he : e ∈ rowEntries es u) : e.1 = u := by
  simp only [rowEntries, List.mem_filter, beq_iff_eq] at he; exact he.2

theorem flatMap_congr' {β γ : Type} {l : List β} {f g : β → List γ} (hfg : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [hfg a (List.mem_cons_self ..), ih fun b hb => hfg b (List.mem_cons_of_mem _ hb)]

/-- The CSR layout read back gives the entries row after row. -/
theorem csrEntries_buildCsr (zero : α) (n : Nat) (es : List (Nat × Nat × α)) :
    csrEntries zero n (buildCsr n es) = grouped n es := by
  unfold csrEntries grouped
  apply flatMap_congr'
  intro u hu
  have hu : u < n := List.mem_range.mp hu
  have hp : ∀ r, r ≤ n → (buildCsr n es).rowPtr.getD r 0 = (grouped r es).length := by
    intro r hr
    simp [buildCsr, Array.getD, List.getElem_map, List.getElem_range, show r < n + 1 by omega]
  rw [hp u (by omega), hp (u + 1) hu, grouped_succ, List.length_append, Nat.add_sub_cancel_left]
  obtain ⟨t, ht⟩ := grouped_prefix es (show u + 1 ≤ n from hu)
  rw [grouped_succ] at ht
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  have hr := rowEntries_fst (List.getElem_mem h2)
  have hi : (grouped u es).length + i < (grouped n es).length := by
    rw [ht]; simp; omega
  have hg : (grouped n es)[(grouped u es).length + i] = (rowEntries es u)[i] := by
    simp only [ht, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left]
  have hc : (buildCsr n es).col.getD ((grouped u es).length + i) 0 =
      ((grouped n es)[(grouped u es).length + i]).2.1 := by
    simp [buildCsr, Array.getD, hi]
  have hv : (buildCsr n es).val.getD ((grouped u es).length + i) zero =
      ((grouped n es)[(grouped u es).length + i]).2.2 := by
    simp [buildCsr, Array.getD, hi]
  rw [List.getElem_map, List.getElem_range', Nat.one_mul, hc, hv, hg]
  exact Prod.ext hr.symm rfl

section Lawful

variable {S : SR α} (h : S.Lawful)
include h

theorem cooSum_append (x : Vec α) (a b : List (Nat × Nat × α)) (j : Nat) :
    cooSum S x (a ++ b) j = S.add (cooSum S x a j) (cooSum S x b j) := by
  haveI : Std.Associative S.add := ⟨h.add_assoc⟩
  induction a with
  | nil => simp only [List.nil_append, cooSum, List.foldr_nil, h.zero_add]
  | cons e a ih =>
    simp only [List.cons_append, cooSum, List.foldr_cons] at ih ⊢
    split
    · rw [ih]; ac_rfl
    · exact ih

/-- Splitting the entries by a predicate into two disjoint ones. -/
theorem cooSum_split (x : Vec α) (p q r : Nat × Nat × α → Bool)
    (hpqr : ∀ e, p e = (q e || r e)) (hqr : ∀ e, ¬ (q e = true ∧ r e = true))
    (es : List (Nat × Nat × α)) (j : Nat) :
    cooSum S x (es.filter p) j =
      S.add (cooSum S x (es.filter q) j) (cooSum S x (es.filter r) j) := by
  haveI : Std.Associative S.add := ⟨h.add_assoc⟩
  haveI : Std.Commutative S.add := ⟨h.add_comm⟩
  induction es with
  | nil => simp only [List.filter_nil, cooSum, List.foldr_nil, h.zero_add]
  | cons e es ih =>
    have he := hqr e
    have hp := hpqr e
    simp only [List.filter_cons]
    by_cases hj : j = e.2.1
    · cases hq : q e <;> cases hr : r e <;> rw [hq, hr] at hp <;>
        simp only [hp, hq, hr, Bool.or_false, Bool.false_or, Bool.or_true, if_true, if_false,
          reduceCtorEq, cooSum, List.foldr_cons, hj] at ih he ⊢
      · exact ih
      · rw [ih]; ac_rfl
      · rw [ih]; ac_rfl
      · simp at he
    · cases hq : q e <;> cases hr : r e <;> rw [hq, hr] at hp <;>
        simp only [hp, hq, hr, Bool.or_false, Bool.false_or, Bool.or_true, if_true, if_false,
          reduceCtorEq, cooSum, List.foldr_cons, hj] at ih he ⊢ <;> first | exact ih | simp at he

theorem cooSum_grouped (x : Vec α) (n : Nat) (es : List (Nat × Nat × α)) (j : Nat) :
    cooSum S x (grouped n es) j = cooSum S x (es.filter fun e => decide (e.1 < n)) j := by
  induction n with
  | zero =>
    have : es.filter (fun e => decide (e.1 < 0)) = [] := List.filter_eq_nil_iff.mpr (by simp)
    rw [this]; rfl
  | succ n ih =>
    rw [grouped_succ, cooSum_append h, ih, rowEntries,
      cooSum_split h x (fun e => decide (e.1 < n + 1)) (fun e => decide (e.1 < n))
        (fun e => e.1 == n)]
    · intro e
      by_cases h1 : e.1 < n
      · simp [h1, show e.1 < n + 1 by omega]
      · by_cases h2 : e.1 = n
        · simp [h2]
        · simp [h1, h2, show ¬ e.1 < n + 1 by omega]
    · intro e; simp only [decide_eq_true_eq, beq_iff_eq]; omega

/-- H5: the CSR product is the product over the list of entries, on every index. -/
theorem vmulCsr_eq {n : Nat} (x : Vec α) (es : List (Nat × Nat × α)) (hes : ∀ e ∈ es, e.1 < n)
    (j : Nat) : vmulCsr S n x (buildCsr n es) j = vmulCoo S x es j := by
  rw [vmulCsr, vmulCoo, pushAll_eq h, pushAll_eq h, csrEntries_buildCsr, cooSum_grouped h,
    List.filter_eq_self.mpr (fun e he => by simpa using hes e he)]

end Lawful

end SemiringGraph

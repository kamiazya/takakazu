import SemiringGraph.Traversal

/-!
# Static costs: the realizations with an operation counter

Each realization is written again with a counter of the additions and multiplications of the
semiring that it evaluates (`Cnt`: additions, multiplications). For each, a theorem says that the
value is that of the realization without the counter (the result unchanged) and that the count is
a closed form (H10):

| realization | additions and multiplications |
|---|---|
| dense `vmul` (all `n` entries) | `n * n` each |
| dense `mmul` | `n * (n * n)` each |
| `k` dense vector steps | `k * (n * n)` each |
| `k` dense matrix products | `k * (n * (n * n))` each |
| `vmulCoo`, `vmulCsr` (`m` entries below `n`) | `m` each |
| `bfJacobi`, `k` rounds | `k * m` each |

The count is a statement about the model (one unit per operation of the semiring), not about time:
memory traffic, branches and the cost of each operation are not counted.
-/

namespace SemiringGraph

variable {α β : Type}

/-- Additions and multiplications. -/
abbrev Cnt := Nat × Nat

def Cnt.plus (a b : Cnt) : Cnt := (a.1 + b.1, a.2 + b.2)

/-- `f 0 ⊗ g 0 ⊕ … ⊕ f (n - 1) ⊗ g (n - 1)` with its count. -/
def dotC (S : SR α) (f g : Nat → α) : Nat → α × Cnt
  | 0 => (S.zero, (0, 0))
  | n + 1 => let r := dotC S f g n; (S.add r.1 (S.mul (f n) (g n)), (r.2.1 + 1, r.2.2 + 1))

theorem dotC_eq (S : SR α) (f g : Nat → α) (n : Nat) :
    dotC S f g n = (sumR S n (fun l => S.mul (f l) (g l)), (n, n)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dotC, ih, sumR]

/-- The first `m` entries of the dense product `x A`, with the count. -/
def vmulC (S : SR α) (n : Nat) (x : Vec α) (A : Mat α) : Nat → List α × Cnt
  | 0 => ([], (0, 0))
  | m + 1 =>
    let r := vmulC S n x A m
    let d := dotC S x (fun l => A l m) n
    (r.1 ++ [d.1], r.2.plus d.2)

theorem vmulC_eq (S : SR α) (n : Nat) (x : Vec α) (A : Mat α) (m : Nat) :
    vmulC S n x A m = ((List.range m).map (vmul S n x A), (m * n, m * n)) := by
  induction m with
  | zero => simp [vmulC]
  | succ m ih =>
    simp only [vmulC, ih, dotC_eq, Cnt.plus, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, Nat.succ_mul]
    rfl

/-- A list read as a vector. -/
def toVec (zero : α) (ys : List α) : Vec α := fun j => ys.getD j zero

/-- `k` dense vector steps from `x`, with the count. -/
def kstepC (S : SR α) (n : Nat) (A : Mat α) (x : Vec α) : Nat → Vec α × Cnt
  | 0 => (x, (0, 0))
  | k + 1 =>
    let r := kstepC S n A x k
    let v := vmulC S n r.1 A n
    (toVec S.zero v.1, r.2.plus v.2)

theorem getD_map_range (f : Nat → β) (d : β) {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem kstepC_eq (S : SR α) (n : Nat) (A : Mat α) (x : Vec α) (k : Nat) :
    (kstepC S n A x k).2 = (k * (n * n), k * (n * n)) ∧
      ∀ j, j < n → (kstepC S n A x k).1 j = viter S n A x k j := by
  induction k with
  | zero => exact ⟨by simp [kstepC], fun _ _ => rfl⟩
  | succ k ih =>
    constructor
    · simp [kstepC, vmulC_eq, Cnt.plus, ih.1, Nat.succ_mul]
    · intro j hj
      simp only [kstepC, vmulC_eq]
      rw [toVec, getD_map_range _ _ hj]
      exact sumR_congr fun l hl => by rw [ih.2 l hl]

/-- The first `m` rows of the dense product `A B`, with the count. -/
def mmulC (S : SR α) (n : Nat) (A B : Mat α) : Nat → List (List α) × Cnt
  | 0 => ([], (0, 0))
  | i + 1 =>
    let r := mmulC S n A B i
    let v := vmulC S n (A i) B n
    (r.1 ++ [v.1], r.2.plus v.2)

theorem mmulC_eq (S : SR α) (n : Nat) (A B : Mat α) (m : Nat) :
    mmulC S n A B m =
      ((List.range m).map (fun i => (List.range n).map (mmul S n A B i)), (m * (n * n), m * (n * n))) := by
  induction m with
  | zero => simp [mmulC]
  | succ m ih =>
    simp only [mmulC, ih, vmulC_eq, Cnt.plus, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, Nat.succ_mul]
    rfl

/-- Rows read as a matrix. -/
def toMat (zero : α) (rows : List (List α)) : Mat α := fun i j => (rows.getD i []).getD j zero

/-- `k` dense matrix products from `ident`, with the count. -/
def mpowC (S : SR α) (n : Nat) (A : Mat α) : Nat → Mat α × Cnt
  | 0 => (ident S, (0, 0))
  | k + 1 =>
    let r := mpowC S n A k
    let m := mmulC S n r.1 A n
    (toMat S.zero m.1, r.2.plus m.2)

theorem mpowC_eq (S : SR α) (n : Nat) (A : Mat α) (k : Nat) :
    (mpowC S n A k).2 = (k * (n * (n * n)), k * (n * (n * n))) ∧
      ∀ i j, i < n → j < n → (mpowC S n A k).1 i j = mpow S n A k i j := by
  induction k with
  | zero => exact ⟨by simp [mpowC], fun _ _ _ _ => rfl⟩
  | succ k ih =>
    constructor
    · simp [mpowC, mmulC_eq, Cnt.plus, ih.1, Nat.succ_mul]
    · intro i j hi hj
      simp only [mpowC, mmulC_eq]
      rw [toMat, getD_map_range _ _ hi, getD_map_range _ _ hj]
      exact sumR_congr fun l hl => by rw [ih.2 i l hi hl]

/-- The entries pushed in order, with the count. -/
def pushAllC (S : SR α) (x : Vec α) (y : Vec α) (es : List (Nat × Nat × α)) : Vec α × Cnt :=
  es.foldl (fun r e => (push S x r.1 e, (r.2.1 + 1, r.2.2 + 1))) (y, (0, 0))

theorem pushAllC_eq (S : SR α) (x y : Vec α) (es : List (Nat × Nat × α)) :
    pushAllC S x y es = (pushAll S x y es, (es.length, es.length)) := by
  suffices h : ∀ (c : Cnt) y, es.foldl (fun r e => (push S x r.1 e, (r.2.1 + 1, r.2.2 + 1))) (y, c)
      = (pushAll S x y es, (c.1 + es.length, c.2 + es.length)) by
    simpa [pushAllC] using h (0, 0) y
  induction es with
  | nil => intro c y; rfl
  | cons e es ih =>
    intro c y
    simp only [List.foldl_cons, pushAll] at ih ⊢
    rw [ih]; simp only [List.length_cons]; congr 2 <;> omega

/-- H10: the product over `m` entries counts `m` additions and `m` multiplications. -/
theorem vmulCoo_count (S : SR α) (x : Vec α) (es : List (Nat × Nat × α)) :
    pushAllC S x (fun _ => S.zero) es = (vmulCoo S x es, (es.length, es.length)) :=
  pushAllC_eq S x _ es

theorem length_grouped (n : Nat) (es : List (Nat × Nat × α)) :
    (grouped n es).length = (es.filter fun e => decide (e.1 < n)).length := by
  induction n with
  | zero => rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
  | succ n ih =>
    rw [grouped_succ, List.length_append, ih, rowEntries]
    clear ih
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.filter_cons]
      by_cases h1 : e.1 < n
      · simp [h1, show e.1 < n + 1 by omega, show e.1 ≠ n by omega] at ih ⊢; omega
      · by_cases h2 : e.1 = n
        · simp [h2] at ih ⊢; omega
        · simp [h1, h2, show ¬ e.1 < n + 1 by omega] at ih ⊢; omega

/-- H10: the CSR product over `m` entries whose rows are below `n` counts `m` additions and `m`
multiplications. -/
theorem vmulCsr_count (S : SR α) (n : Nat) (x : Vec α) (es : List (Nat × Nat × α))
    (hes : ∀ e ∈ es, e.1 < n) :
    pushAllC S x (fun _ => S.zero) (csrEntries S.zero n (buildCsr n es)) =
      (vmulCsr S n x (buildCsr n es), (es.length, es.length)) := by
  rw [pushAllC_eq, vmulCsr, csrEntries_buildCsr, length_grouped,
    List.filter_eq_self.mpr (fun e he => by simpa using hes e he)]

/-- `k` Jacobi Bellman-Ford rounds, with the count. -/
def bfJacobiC (g : WGraph) (s : Nat) : Nat → Vec MinPlus × Cnt
  | 0 => (unit minPlus s, (0, 0))
  | k + 1 =>
    let r := bfJacobiC g s k
    let p := pushAllC minPlus r.1 r.1 g.entries
    (p.1, r.2.plus p.2)

/-- H10: `k` Jacobi rounds over `m` edges count `k * m` additions and multiplications, and give
`bfJacobi`. -/
theorem bfJacobiC_eq (g : WGraph) (s k : Nat) :
    bfJacobiC g s k = (bfJacobi g s k, (k * g.edges.length, k * g.edges.length)) := by
  induction k with
  | zero => simp [bfJacobiC, bfJacobi]
  | succ k ih =>
    simp only [bfJacobiC, ih, pushAllC_eq, Cnt.plus, bfJacobi, WGraph.entries, List.length_map,
      Nat.succ_mul]

/-- H10, the static counts of section 10 of the pre-registration for single-source
at-most-`(n - 1)` reachability with `n = 2^10` and `m = 2^12`, decided by the kernel: dense
`(n - 1) n^2`, sparse `(n - 1) m`, ratio `n^2 / m = 256`. -/
theorem prediction_counts :
    (2 ^ 10 - 1) * (2 ^ 10 * 2 ^ 10) = 1072693248 ∧ (2 ^ 10 - 1) * 2 ^ 12 = 4190208 ∧
      (2 ^ 10 * 2 ^ 10) / 2 ^ 12 = 256 ∧ 4190208 * 256 = 1072693248 := by decide

end SemiringGraph

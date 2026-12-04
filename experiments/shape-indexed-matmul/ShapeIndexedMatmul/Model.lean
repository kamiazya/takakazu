/-!
# Matrices indexed by their shape, over the integers modulo 2^32

`Matrix m n` is the type of the functions from `Fin m` and `Fin n` to `BitVec 32`: mathlib's
`Matrix (Fin m) (Fin n) (BitVec 32)` unfolded, with mathlib's names for the definitions and
theorems, written here on Lean core only. The entries are integers modulo `2^32`, so the
product is exact.

* `Matrix.mul`, `Matrix.one`: the product `(A * B) i k = ∑ j, A i j * B j k`, defined only when
  the number of columns of `A` is the number of rows of `B`, and the identity matrix.
* `Matrix.mul_assoc`, `Matrix.one_mul`, `Matrix.mul_one`: the laws.
* `Matrix.flat`, `Matrix.ofFlat`: the words in row-major order, and a matrix read back from
  them; `Matrix.getElem?_flat`, `Matrix.ofFlat_flat`, `Matrix.flat_ofFlat`.

`sum n f` is the sum of `f` over `Fin n`. Lean core has no such sum; it is a recursion on `n`.
-/

namespace ShapeIndexedMatmul

/-- An integer modulo `2^32`: `+` and `*` of `BitVec 32` wrap. -/
abbrev Word := BitVec 32

/-- The sum of `f` over `Fin n`, as `f 0 + (f 1 + (… + 0))`. -/
def sum : (n : Nat) → (Fin n → Word) → Word
  | 0, _ => 0
  | n + 1, f => f 0 + sum n fun i => f i.succ

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih]; exact BitVec.add_zero _

theorem sum_add (n : Nat) (f g : Fin n → Word) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    ac_rfl

theorem mul_sum (n : Nat) (a : Word) (f : Fin n → Word) :
    a * sum n f = sum n fun i => a * f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, BitVec.mul_add, ih]

theorem sum_mul (n : Nat) (f : Fin n → Word) (a : Word) :
    sum n f * a = sum n fun i => f i * a := by
  rw [BitVec.mul_comm, mul_sum]
  exact congrArg _ (funext fun i => BitVec.mul_comm _ _)

theorem sum_comm (m n : Nat) (f : Fin m → Fin n → Word) :
    (sum m fun i => sum n fun j => f i j) = sum n fun j => sum m fun i => f i j := by
  induction m with
  | zero => simp only [sum]; exact (sum_zero n).symm
  | succ m ih => simp only [sum, ih, sum_add]

theorem sum_ite_eq (n : Nat) (i : Fin n) (f : Fin n → Word) :
    (sum n fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [sum]
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then f j.succ else 0) = fun _ => 0 :=
        funext fun j => if_neg (Fin.succ_ne_zero j).symm
      rw [h, sum_zero, if_pos rfl]; exact BitVec.add_zero _
    | succ i =>
      have h : (fun j : Fin n => if i.succ = j.succ then f j.succ else 0) =
          fun j => if i = j then f j.succ else 0 :=
        funext fun j => by simp only [Fin.succ_inj]
      rw [h, ih i fun j => f j.succ, if_neg (Fin.succ_ne_zero i)]; exact BitVec.zero_add _

/-- The sum as a right fold over `List.range n`, for a function `g` on the natural numbers
that agrees with `f` below `n`: the form in which the kernel's expression is evaluated. -/
theorem sum_eq_foldr (n : Nat) (f : Fin n → Word) (g : Nat → Word)
    (h : ∀ (l : Nat) (hl : l < n), g l = f ⟨l, hl⟩) :
    sum n f = ((List.range n).map g).foldr (· + ·) 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map, sum,
      ih (fun i => f i.succ) (g ∘ Nat.succ) fun l hl => h (l + 1) (Nat.succ_lt_succ hl),
      h 0 (Nat.succ_pos n)]
    rfl

/-- An `m × n` matrix of words: mathlib's `Matrix (Fin m) (Fin n) (BitVec 32)` unfolded. -/
def Matrix (m n : Nat) : Type := Fin m → Fin n → Word

namespace Matrix

variable {l m n o : Nat}

@[ext] theorem ext {A B : Matrix m n} (h : ∀ i j, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

/-- The product: `(A * B) i k = ∑ j, A i j * B j k`. -/
def mul (A : Matrix l m) (B : Matrix m n) : Matrix l n :=
  fun i k => sum m fun j => A i j * B j k

instance : HMul (Matrix l m) (Matrix m n) (Matrix l n) := ⟨mul⟩

/-- The identity matrix. -/
def one (n : Nat) : Matrix n n := fun i j => if i = j then 1 else 0

theorem mul_apply (A : Matrix l m) (B : Matrix m n) (i : Fin l) (k : Fin n) :
    (A * B) i k = sum m fun j => A i j * B j k := rfl

theorem one_apply (i j : Fin n) : one n i j = if i = j then 1 else 0 := rfl

protected theorem mul_assoc (A : Matrix l m) (B : Matrix m n) (C : Matrix n o) :
    (A * B) * C = A * (B * C) := by
  refine Matrix.ext fun i k => ?_
  simp only [mul_apply, sum_mul, mul_sum, BitVec.mul_assoc]
  exact sum_comm _ _ _

protected theorem one_mul (A : Matrix m n) : one m * A = A := by
  refine Matrix.ext fun i k => ?_
  simp only [mul_apply, one_apply]
  have h := sum_ite_eq m i fun j => A j k
  rw [← h]
  exact congrArg (sum m) (funext fun j => by split <;> simp)

protected theorem mul_one (A : Matrix m n) : A * one n = A := by
  refine Matrix.ext fun i k => ?_
  simp only [mul_apply, one_apply]
  have h := sum_ite_eq n k fun j => A i j
  rw [← h]
  exact congrArg (sum n) (funext fun j => by
    by_cases hjk : j = k
    · subst hjk; simp
    · have : ¬ k = j := fun h => hjk h.symm
      simp [hjk, this])

/-! ## The flat row-major representation -/

/-- The entry at the natural-number indices `i`, `j`, and `0` outside the shape. -/
def getD (A : Matrix m n) (i j : Nat) : Word :=
  if h : i < m ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem getD_fin (A : Matrix m n) (i : Fin m) (j : Fin n) : A.getD i j = A i j := by
  simp only [getD, i.isLt, j.isLt, and_self, dite_true]

/-- The words of `A` in row-major order: entry `(i, j)` is word `i * n + j`. -/
def flat (A : Matrix m n) : List Word :=
  (List.range (m * n)).map fun p => A.getD (p / n) (p % n)

/-- The matrix whose entry `(i, j)` is word `i * n + j` of `w` (`0` beyond its end). -/
def ofFlat (m n : Nat) (w : List Word) : Matrix m n := fun i j => w.getD (i * n + j) 0

theorem flat_length (A : Matrix m n) : A.flat.length = m * n := by
  simp only [flat, List.length_map, List.length_range]

theorem index_lt (i : Fin m) (j : Fin n) : i * n + j < m * n :=
  calc i * n + j < i * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i + 1) * n := (Nat.succ_mul _ _).symm
    _ ≤ m * n := Nat.mul_le_mul_right n i.isLt

/-- Word `i * n + j` of the flat representation is the entry `(i, j)`. -/
theorem getElem?_flat (A : Matrix m n) (i : Fin m) (j : Fin n) :
    A.flat[i * n + j]? = some (A i j) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [flat, List.getElem?_map, List.getElem?_range (index_lt i j), Option.map_some', hdiv,
    hmod, getD_fin]

/-- Reading a matrix back from its flat representation gives the matrix. -/
theorem ofFlat_flat (A : Matrix m n) : ofFlat m n A.flat = A := by
  refine Matrix.ext fun i j => ?_
  simp only [ofFlat, List.getD_eq_getElem?_getD, getElem?_flat, Option.getD_some]

/-- Every list of `m * n` words is the flat representation of a matrix: of the one read from
it. -/
theorem flat_ofFlat (w : List Word) (h : w.length = m * n) : (ofFlat m n w).flat = w := by
  apply List.ext_getElem (by rw [flat_length, h])
  intro p hp _
  rw [flat_length] at hp
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hp; exact absurd hp (Nat.not_lt_zero _)
  have hi : p / n < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp)
  have hj : p % n < n := Nat.mod_lt _ hn
  have hpn : p / n * n + p % n = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p n
  simp only [flat, List.getElem_map, List.getElem_range, getD, hi, hj, and_self, dite_true, ofFlat,
    hpn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h ▸ hp),
    Option.getD_some]

end Matrix

end ShapeIndexedMatmul

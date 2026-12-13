import ShapeIndexedMatmul.Model
import Evidentc.Ir.IndexedLower

/-!
# The product of one shape as an indexed program

`kernel r k c` is an indexed program of the evidentc library (`Evidentc.Ir.IndexedProgram`) on
one array of `r * k + k * c + r * c` words: an `r × k` matrix, a `k × c` matrix and their
product, each in row-major order. The shape is fixed when the program is built: the IR has no
value parameters, so there is one program, and one emitted function, per shape.

* `kernel_runWith`: on every array of that length the program leaves the input words followed
  by `flatProduct`, the product computed on the words, under every behavior of an access out
  of range.
* `flatProduct_flat`, `kernel_runWith_flat`: on the flat representations of `A` and `B` that
  is the flat representation of `A * B` of the model.
* `kernelOf?`: the shape check of the generator. `kernelOf?_ok_iff`: a pair of shapes has a
  program exactly when the inner dimensions agree.
* `kernelRust_run`, `kernelWgsl_run`: the functions that the checked lowerings produce leave
  the same words.

The theorems about the program hold for `r * k + k * c ≤ maxWords`: the names of the
declarations are proven distinct by evaluation up to that number (`names_nodup_max`).

This module depends on Lean core and evidentc only.
-/

namespace ShapeIndexedMatmul

open Evidentc Evidentc.Ir

variable {r k c : Nat}

/-- The name of the declaration that holds word `p` of the array. -/
def name (p : Nat) : String := "w" ++ toString p

/-- The largest number of input words, `r * k + k * c`, for which the names are proven
distinct. -/
def maxWords : Nat := 64

theorem names_nodup_max : ((List.range maxWords).map name).Nodup := by decide +kernel

theorem names_nodup {n : Nat} (h : n ≤ maxWords) : ((List.range n).map name).Nodup := by
  refine List.Nodup.sublist ?_ names_nodup_max
  apply List.Sublist.map
  rw [List.range_eq_range', List.range_eq_range']
  exact List.range'_sublist_right.mpr h

/-- The literal `p`. -/
def lit (p : Nat) : Expr := .lit (BitVec.ofNat 32 p)

/-- `t₀ + (t₁ + (… + tₙ₋₁))`, and the literal `0` for no term. -/
def sumExpr : List Expr → Expr
  | [] => lit 0
  | [t] => t
  | t :: u :: us => .add t (sumExpr (u :: us))

/-- The product of entry `(q / c, l)` of the left matrix and entry `(l, q % c)` of the right
one, read from the declarations of their words. -/
def term (r k c q l : Nat) : Expr :=
  .mul (.var (name (q / c * k + l))) (.var (name (r * k + l * c + q % c)))

/-- Word `q` of the product: the sum over `l` of the terms. -/
def cell (r k c q : Nat) : Expr := sumExpr ((List.range k).map (term r k c q))

/-- The product of an `r × k` and a `k × c` matrix on one array of `r * k + k * c + r * c`
words: the words of the left matrix, then those of the right one, then those of the product,
each in row-major order. The program reads every input word once and writes the words of the
product. -/
def kernel (r k c : Nat) : IndexedProgram where
  len := r * k + k * c + r * c
  body :=
    ((List.range (r * k + k * c)).map fun p => IStmt.load (name p) (lit p)) ++
      (List.range (r * c)).map fun q => IStmt.store (lit (r * k + k * c + q)) (cell r k c q)

/-- The words of the product, computed on the words `s` of the array. -/
def flatProduct (r k c : Nat) (s : List Word) : List Word :=
  (List.range (r * c)).map fun q =>
    ((List.range k).map fun l => s.getD (q / c * k + l) 0 * s.getD (r * k + l * c + q % c) 0).foldr
      (· + ·) 0

/-! ## The program computes `flatProduct` -/

/-- The environment after the loads of the first `n` words of `s`. -/
def loaded (s : List Word) (n : Nat) : Env :=
  ((List.range n).map fun p => (name p, false, s.getD p 0)).reverse

theorem lookup_of_mem : ∀ (env : Env) (b : String × Bool × BitVec 32),
    (env.map (·.1)).Nodup → b ∈ env → Env.lookup env b.1 = some b.2
  | [], _, _, h => by cases h
  | (m, mu, v) :: rest, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · simp only [Env.lookup, if_true]
    · have hne : m ≠ b.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) h)
      simp only [Env.lookup, if_neg hne]
      exact lookup_of_mem rest b hnd.2 h

theorem lookup_loaded (s : List Word) {n p : Nat} (hn : n ≤ maxWords) (hp : p < n) :
    Env.lookup (loaded s n) (name p) = some (false, s.getD p 0) := by
  apply lookup_of_mem (loaded s n) (name p, false, s.getD p 0)
  · rw [loaded, List.map_reverse, List.map_map]
    exact (List.reverse_perm _).nodup_iff.mpr (names_nodup hn)
  · rw [loaded, List.mem_reverse]
    exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩

theorem lit_toNat {p : Nat} (h : p < 2 ^ 32) : (BitVec.ofNat 32 p).toNat = p := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem exec_loads (o : Oob) (s : List Word) (hs : s.length < 2 ^ 32) :
    ∀ n, n ≤ s.length →
      execIStmts o ([], s) ((List.range n).map fun p => IStmt.load (name p) (lit p)) =
        some (loaded s n, s)
  | 0, _ => rfl
  | n + 1, hn => by
    have hlt : n < s.length := hn
    have hk : (BitVec.ofNat 32 n).toNat < s.length := by rw [lit_toNat (Nat.lt_trans hlt hs)]; exact hlt
    rw [List.range_succ, List.map_append, execIStmts_append, exec_loads o s hs n (Nat.le_of_lt hlt)]
    simp only [Option.bind_some, List.map_cons, List.map_nil, execIStmts, IStmt.exec, lit, Expr.eval,
      Option.bind_eq_bind, Oob.load_eq o hk, Option.pure_def, loaded,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      lit_toNat (Nat.lt_trans hlt hs), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nil_append,
      List.getElem?_eq_getElem hlt, Option.getD_some]

theorem sumExpr_eval (env : Env) (f : Nat → Expr) (g : Nat → Word) :
    ∀ xs : List Nat, (∀ x ∈ xs, (f x).eval env = some (g x)) →
      (sumExpr (xs.map f)).eval env = some ((xs.map g).foldr (· + ·) 0)
  | [], _ => rfl
  | [x], h => by
    simp only [List.map_cons, List.map_nil, sumExpr, h x (List.mem_singleton.mpr rfl), List.foldr_cons,
      List.foldr_nil]
    exact congrArg some (BitVec.add_zero _).symm
  | x :: y :: ys, h => by
    have ih := sumExpr_eval env f g (y :: ys) fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, sumExpr, Expr.eval, List.foldr_cons] at ih ⊢
    simp only [h x (List.mem_cons_self), ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem mul_add_lt {i r l k : Nat} (hi : i < r) (hl : l < k) : i * k + l < r * k :=
  calc i * k + l < i * k + k := Nat.add_lt_add_left hl _
    _ = (i + 1) * k := (Nat.succ_mul _ _).symm
    _ ≤ r * k := Nat.mul_le_mul_right k hi

theorem cell_eval (r k c : Nat) (s : List Word) (hw : r * k + k * c ≤ maxWords) {q : Nat}
    (hq : q < r * c) :
    (cell r k c q).eval (loaded s (r * k + k * c)) = some ((flatProduct r k c s).getD q 0) := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hq; exact absurd hq (Nat.not_lt_zero _)
  have hi : q / c < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hj : q % c < c := Nat.mod_lt _ hc
  rw [cell, sumExpr_eval _ _ (fun l => s.getD (q / c * k + l) 0 * s.getD (r * k + l * c + q % c) 0)]
  · simp only [flatProduct, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
      Option.map_some, Option.getD_some]
  · intro l hl
    have hl := List.mem_range.mp hl
    have h1 : q / c * k + l < r * k + k * c := Nat.lt_of_lt_of_le (mul_add_lt hi hl) (Nat.le_add_right _ _)
    have h2 : r * k + l * c + q % c < r * k + k * c := by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (mul_add_lt hl hj) _
    simp only [term, Expr.eval, lookup_loaded s hw h1, lookup_loaded s hw h2, Option.map_some,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem set_append_cons {α : Type} (xs : List α) (y v : α) (zs : List α) :
    (xs ++ y :: zs).set xs.length v = xs ++ v :: zs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem exec_stores (o : Oob) (env : Env) (base : Nat) (val : Nat → Expr) (v : Nat → Word)
    (t : List Word) (ht : t.length < 2 ^ 32) :
    ∀ m, base + m ≤ t.length → (∀ q, q < m → (val q).eval env = some (v q)) →
      execIStmts o (env, t) ((List.range m).map fun q => IStmt.store (lit (base + q)) (val q)) =
        some (env, t.take base ++ (List.range m).map v ++ t.drop (base + m))
  | 0, _, _ => by
    simp only [List.range_zero, List.map_nil, execIStmts, List.append_nil, Nat.add_zero,
      List.take_append_drop]
  | m + 1, hm, hv => by
    have hlt : base + m < t.length := hm
    have ih := exec_stores o env base val v t ht m (Nat.le_of_lt hlt) fun q hq => hv q (Nat.lt_succ_of_lt hq)
    have hlen : (t.take base ++ (List.range m).map v).length = base + m := by
      simp only [List.length_append, List.length_take, List.length_map, List.length_range,
        Nat.min_eq_left (Nat.le_trans (Nat.le_add_right base m) (Nat.le_of_lt hlt))]
    have hk : (BitVec.ofNat 32 (base + m)).toNat <
        (t.take base ++ (List.range m).map v ++ t.drop (base + m)).length := by
      rw [lit_toNat (Nat.lt_trans hlt ht), List.length_append, hlen, List.length_drop]
      omega
    rw [List.range_succ, List.map_append, execIStmts_append, ih]
    simp only [Option.bind_some, List.map_cons, List.map_nil, execIStmts, IStmt.exec, lit, Expr.eval,
      Option.bind_eq_bind, hv m (Nat.lt_succ_self m), Oob.store_eq o hk, Option.pure_def,
      lit_toNat (Nat.lt_trans hlt ht)]
    rw [List.drop_eq_getElem_cons hlt]
    have hset := set_append_cons (t.take base ++ (List.range m).map v) t[base + m] (v m)
      (t.drop (base + m + 1))
    rw [hlen] at hset
    rw [hset, List.map_append, List.map_cons, List.map_nil, Nat.add_assoc]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- On every array `s` of `r * k + k * c + r * c` words, the program leaves the input words
and, after them, the words of `flatProduct`; under every behavior `o` of an access out of
range, so no access is out of range. For shapes with at most `maxWords` input words and an
array of fewer than `2^32` words. -/
theorem kernel_runWith (o : Oob) (r k c : Nat) (hw : r * k + k * c ≤ maxWords) (s : List Word)
    (hs : s.length = r * k + k * c + r * c) (h32 : r * k + k * c + r * c < 2 ^ 32) :
    (kernel r k c).runWith o s = some (s.take (r * k + k * c) ++ flatProduct r k c s) := by
  have hs32 : s.length < 2 ^ 32 := hs ▸ h32
  have hs' : s.length = (kernel r k c).len := hs
  rw [IndexedProgram.runWith, if_pos hs']
  simp only [kernel]
  rw [execIStmts_append, exec_loads o s hs32 _ (by omega), Option.bind_some,
    exec_stores o _ _ _ (fun q => (flatProduct r k c s).getD q 0) s hs32 _ (by omega)
      fun q hq => cell_eval r k c s hw hq]
  have hd : s.drop (r * k + k * c + r * c) = [] := List.drop_eq_nil_of_le (by omega)
  have hm : (List.range (r * c)).map (fun q => (flatProduct r k c s).getD q 0) = flatProduct r k c s := by
    apply List.ext_getElem (by simp [flatProduct])
    intro q h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  rw [hd, hm, List.append_nil]
  rfl

/-! ## On flat representations, `flatProduct` is the product of the model -/

theorem getD_flat_left (A : Matrix r k) (rest : List Word) (i : Fin r) (l : Fin k) :
    (A.flat ++ rest).getD (i * k + l) 0 = A i l := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [Matrix.flat_length]; exact Matrix.index_lt i l),
    Matrix.getElem?_flat, Option.getD_some]

theorem getD_flat_right (A : Matrix r k) (B : Matrix k c) (rest : List Word) (l : Fin k)
    (j : Fin c) : (A.flat ++ B.flat ++ rest).getD (r * k + l * c + j) 0 = B l j := by
  rw [List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [Matrix.flat_length, Nat.add_assoc]; exact Nat.le_add_right _ _),
    Matrix.flat_length, Nat.add_assoc, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD,
    getD_flat_left]

/-- On an array that starts with the flat representations of `A` and `B`, `flatProduct` is the
flat representation of `A * B`. -/
theorem flatProduct_flat (A : Matrix r k) (B : Matrix k c) (rest : List Word) :
    flatProduct r k c (A.flat ++ B.flat ++ rest) = (A * B).flat := by
  apply List.ext_getElem (by simp only [flatProduct, List.length_map, List.length_range, Matrix.flat_length])
  intro q hq _
  simp only [flatProduct, List.length_map, List.length_range] at hq
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hq; exact absurd hq (Nat.not_lt_zero _)
  have hi : q / c < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq)
  have hj : q % c < c := Nat.mod_lt _ hc
  simp only [flatProduct, Matrix.flat, List.getElem_map, List.getElem_range, Matrix.getD, hi, hj,
    and_self, dite_true, Matrix.mul_apply]
  refine (sum_eq_foldr k _ _ fun l hl => ?_).symm
  have h1 := getD_flat_left A (B.flat ++ rest) ⟨q / c, hi⟩ ⟨l, hl⟩
  have h2 := getD_flat_right A B rest ⟨l, hl⟩ ⟨q % c, hj⟩
  rw [← List.append_assoc] at h1
  exact h1 ▸ h2 ▸ rfl

/-- The program on the flat representations of `A` and `B`, followed by any `r * c` words:
it leaves the two inputs and, in place of those words, the flat representation of `A * B`,
under every behavior `o` of an access out of range. For shapes with at most `maxWords` input
words and an array of fewer than `2^32` words. -/
theorem kernel_runWith_flat (o : Oob) (A : Matrix r k) (B : Matrix k c) (out : List Word)
    (hw : r * k + k * c ≤ maxWords) (hout : out.length = r * c)
    (h32 : r * k + k * c + r * c < 2 ^ 32) :
    (kernel r k c).runWith o (A.flat ++ B.flat ++ out) = some (A.flat ++ B.flat ++ (A * B).flat) := by
  have hlen : (A.flat ++ B.flat).length = r * k + k * c := by
    rw [List.length_append, Matrix.flat_length, Matrix.flat_length]
  rw [kernel_runWith o r k c hw _ (by rw [List.length_append, hlen, hout]) h32, flatProduct_flat,
    List.take_left' hlen]

/-! ## The shape check of the generator, and the lowered functions -/

/-- The shape of a matrix. -/
structure Shape where
  rows : Nat
  cols : Nat
  deriving DecidableEq, Repr

/-- The program for the product of a matrix of shape `a` and one of shape `b`: only when the
inner dimensions agree. This is where the shape is checked for the targets whose types do not
carry it: a mismatched pair has no program, so no code. -/
def kernelOf? (a b : Shape) : Except String IndexedProgram :=
  if a.cols = b.rows then .ok (kernel a.rows a.cols b.cols)
  else .error s!"shape mismatch: the left matrix has {a.cols} columns and the right one {b.rows} rows"

theorem kernelOf?_ok_iff (a b : Shape) : (∃ p, kernelOf? a b = .ok p) ↔ a.cols = b.rows := by
  unfold kernelOf?
  constructor
  · intro ⟨p, h⟩
    split at h
    · assumption
    · cases h
  · intro h
    exact ⟨_, if_pos h⟩

theorem kernelOf?_eq (a b : Shape) (p : IndexedProgram) (h : kernelOf? a b = .ok p) :
    p = kernel a.rows a.cols b.cols := by
  unfold kernelOf? at h
  split at h
  · cases h; rfl
  · cases h

/-- The name of the array in the emitted functions. -/
def stateName : String := "state"

/-- The two shapes for which code is emitted and tested: `2×3 · 3×2` and `3×3 · 3×3`. -/
def shipped : List (Nat × Nat × Nat) := [(2, 3, 2), (3, 3, 3)]

/-- The programs of the shipped shapes pass the check of the indexed lowerings. -/
theorem shipped_checked :
    (kernel 2 3 2).stateChecked stateName = true ∧ (kernel 3 3 3).stateChecked stateName = true := by
  decide +kernel

/-- The Rust function lowered from the program, called on an array that holds the flat
representations of `A` and `B` and then `r * c` words, leaves `A`, `B` and the flat
representation of `A * B` in it. Rust panics on an index out of range, to which the semantics
gives no value, so no index is out of range. -/
theorem kernelRust_run (fn : String) (f : Rust.IndexedFnDef)
    (hf : (kernel r k c).toRust? fn stateName = .ok f) (A : Matrix r k) (B : Matrix k c)
    (out : List Word) (hw : r * k + k * c ≤ maxWords) (hout : out.length = r * c)
    (h32 : r * k + k * c + r * c < 2 ^ 32) :
    f.run (A.flat ++ B.flat ++ out) = some (A.flat ++ B.flat ++ (A * B).flat) := by
  rw [Ir.IndexedProgram.toRust?_run fn stateName (kernel r k c) f hf]
  exact kernel_runWith_flat Oob.trap A B out hw hout h32

/-- The same for the WGSL function, for every outcome `o` of an out-of-bounds access that the
semantics is given: no access is out of range. -/
theorem kernelWgsl_run (fn : String) (f : Wgsl.IndexedFnDef)
    (hf : (kernel r k c).toWgsl? fn stateName = .ok f) (o : Oob) (A : Matrix r k) (B : Matrix k c)
    (out : List Word) (hw : r * k + k * c ≤ maxWords) (hout : out.length = r * c)
    (h32 : r * k + k * c + r * c < 2 ^ 32) :
    f.run o (A.flat ++ B.flat ++ out) = some (A.flat ++ B.flat ++ (A * B).flat) := by
  rw [Ir.IndexedProgram.toWgsl?_run fn stateName (kernel r k c) f hf o]
  exact kernel_runWith_flat Oob.trap A B out hw hout h32

end ShapeIndexedMatmul

import WaveGrid.Model

/-!
# The loop program computes the five-point step at every interior cell

`next ops P cur prev` is the reference: the array `prev` with every interior cell `k` (row and
column between `1` and `n - 2`) replaced by `cellValue`, the formula of `cellExpr` over the
binary32 interface `ops`, applied to the cells `k - 1`, `k + 1`, `k - n`, `k + n` and `k` of
`cur` and the cell `k` of `prev`; the border cells keep the values of `prev`.

`program_runWith` proves that the loop program leaves `cur` and `next ops P cur prev` in its
two arrays, for every binary32 interface `ops`, every valid `P` and all arrays of `n²`
values. With the lowering theorems (`stepRust_runWith`, `stepWgsl_runWith`, in
`WaveGrid.Kernel`), the Rust and WGSL ASTs of `wave_step` compute the step at every cell over
the same interface (`stepRust_next`, `stepWgsl_next`).

The proof follows the loops: after the iterations of the rows before `j` and of the cells
before `i` in row `j`, `prev` holds `next` at those interior cells and its old values elsewhere
(`mid`). Each iteration reads its own cell of `prev` before it writes it, and no later
iteration reads that cell of `prev` again, so the update in place is the step.
-/

namespace WaveGrid

open Evidentc

section

variable {F : Type} (ops : Binary32Ops F)

/-- `x + t` or `x - t`, as `addTerm`. -/
def addTermV (x : F) (neg : Bool) (t : F) : F := if neg then ops.sub x t else ops.add x t

/-- The coefficient's literal over `ops`. -/
def coefV (q : Coef) : F := ops.ofDecimal q.decimal.1 q.decimal.2

/-- The value of `cellExpr` over `ops`. -/
def cellValue (P : Params) (w e no s c p : F) : F :=
  addTermV ops
    (addTermV ops (ops.mul (coefV ops (coefA P)) (ops.add (ops.add w e) (ops.add no s))) (coefB P).neg
      (ops.mul (coefV ops (coefB P)) c))
    (!(coefD P).neg) (ops.mul (coefV ops (coefD P)) p)

/-- Cell `k` of an `n × n` grid is an interior cell. -/
def Interior (n k : Nat) : Prop := 1 ≤ k / n ∧ k / n + 2 ≤ n ∧ 1 ≤ k % n ∧ k % n + 2 ≤ n

instance (n k : Nat) : Decidable (Interior n k) := by unfold Interior; infer_instance

/-- The default value of `getD`, never read in range. -/
def zero : F := ops.ofDecimal 0 0

/-- The next field at cell `k`, an interior cell. -/
def cellNext (P : Params) (cur prev : List F) (k : Nat) : F :=
  cellValue ops P (cur.getD (k - 1) (zero ops)) (cur.getD (k + 1) (zero ops))
    (cur.getD (k - P.n) (zero ops)) (cur.getD (k + P.n) (zero ops)) (cur.getD k (zero ops))
    (prev.getD k (zero ops))

/-- The reference: `prev` with every interior cell replaced by the step. -/
def next (P : Params) (cur prev : List F) : List F :=
  (List.range (P.n * P.n)).map fun k =>
    if Interior P.n k then cellNext ops P cur prev k else prev.getD k (zero ops)

/-- The cells that the loops have done before iteration `(j, i)`: the rows before `j`, and the
cells before `i` in row `j` (rows and columns of the interior counted from `0`). -/
def Done (n j i k : Nat) : Prop := k / n - 1 < j ∨ (k / n - 1 = j ∧ k % n - 1 < i)

instance (n j i k : Nat) : Decidable (Done n j i k) := by unfold Done; infer_instance

/-- `prev` after the iterations before `(j, i)`. -/
def mid (P : Params) (cur prev : List F) (j i : Nat) : List F :=
  (List.range (P.n * P.n)).map fun k =>
    if Interior P.n k ∧ Done P.n j i k then cellNext ops P cur prev k else prev.getD k (zero ops)

end

/-! ## Arithmetic of the indices -/

theorem toNat_ofNat_lt {k : Nat} (h : k < 2 ^ 32) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The value of the index of cell `k = (j + 1) * n + (i + 1)`, and its neighbours. -/
theorem cellIndex_eval (P : Params) (hP : P.valid = true) (j i : Nat) (hj : j + 2 < P.n)
    (hi : i + 2 < P.n) (env : Ir.Env) (hJ : env.lookup "j" = some (false, BitVec.ofNat 32 j))
    (hI : env.lookup "i" = some (false, BitVec.ofNat 32 i)) (d : Nat) (hd : d < 2 ^ 32) :
    ∃ x, (plus (cellIndex P) d).eval env = some x ∧
      x.toNat = ((j + 1) * P.n + (i + 1) + d) % 2 ^ 32 := by
  simp only [Params.valid, Bool.and_eq_true, decide_eq_true_eq] at hP
  simp only [maxSide] at hP
  have hn : P.n ≤ 64 := hP.1.1.2
  refine ⟨_, by simp [plus, cellIndex, Ir.Expr.eval, hJ, hI]; rfl, ?_⟩
  have hk : (j + 1) * P.n + (i + 1) < 2 ^ 32 := by
    have : (j + 1) * P.n ≤ 64 * 64 := Nat.mul_le_mul (by omega) hn
    omega
  have hmul : (j + 1) * P.n < 2 ^ 32 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (show j < 2 ^ 32 by omega),
    toNat_ofNat_lt (show i < 2 ^ 32 by omega), toNat_ofNat_lt (show (1 : Nat) < 2 ^ 32 by omega),
    toNat_ofNat_lt (show P.n < 2 ^ 32 by omega), toNat_ofNat_lt hd, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := j + 1) (by omega), Nat.mod_eq_of_lt hmul,
    Nat.mod_eq_of_lt (a := i + 1) (by omega), Nat.mod_eq_of_lt hk]

/-- `k - d` as the wrapping sum `k + (2^32 - d)`. -/
theorem wrap_sub {k d : Nat} (hd : 1 ≤ d) (hdk : d ≤ k) (hk : k < 2 ^ 32) :
    (k + (2 ^ 32 - d)) % 2 ^ 32 = k - d := by
  rw [Ir.mod_two_pow_32_of_wrap (by omega) (by omega)]
  omega

/-- The row and column of cell `(j + 1) * n + (i + 1)`. -/
theorem div_mod_cell {n j i : Nat} (hi : i + 1 < n) :
    ((j + 1) * n + (i + 1)) / n = j + 1 ∧ ((j + 1) * n + (i + 1)) % n = i + 1 := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  omega

/-- A cell is determined by its row and column. -/
theorem eq_of_div_mod {n k k' : Nat} (h1 : k / n = k' / n) (h2 : k % n = k' % n) : k = k' := by
  rw [← Nat.div_add_mod k n, ← Nat.div_add_mod k' n, h1, h2]

/-! ## One iteration -/

section

variable {F : Type} (ops : Binary32Ops F)

theorem exec_load (o : OobOf F) (st : Ir.FState F) (n : String) (a : Nat) (e : Ir.Expr) (x : BitVec 32)
    (arr : List F) (v : F) (he : e.eval st.1 = some x) (ha : st.2.2[a]? = some arr)
    (hl : o.load arr x = some v) :
    (Ir.FIStmt.load n a e).exec ops o st = some (st.1, (n, v) :: st.2.1, st.2.2) := by
  simp only [Ir.FIStmt.exec, Option.bind_eq_bind, he, ha, hl, Option.bind_some]
  rfl

theorem exec_store (o : OobOf F) (st : Ir.FState F) (a : Nat) (e : Ir.Expr) (val : Ir.FExpr)
    (x : BitVec 32) (v : F) (arr arr' : List F) (he : e.eval st.1 = some x)
    (hv : val.evalWith ops st.1 st.2.1 = some v) (ha : st.2.2[a]? = some arr)
    (hs : o.store arr x v = some arr') :
    (Ir.FIStmt.store a e val).exec ops o st = some (st.1, st.2.1, st.2.2.set a arr') := by
  simp only [Ir.FIStmt.exec, Option.bind_eq_bind, he, hv, ha, hs, Option.bind_some]
  rfl

theorem execFIStmts_cons (o : OobOf F) (st st' : Ir.FState F) (s : Ir.FIStmt) (ss : List Ir.FIStmt)
    (h : s.exec ops o st = some st') : Ir.execFIStmts ops o st (s :: ss) = Ir.execFIStmts ops o st' ss := by
  simp only [Ir.execFIStmts, Option.bind_eq_bind, h, Option.bind_some]

theorem length_mid (P : Params) (cur prev : List F) (j i : Nat) :
    (mid ops P cur prev j i).length = P.n * P.n := by simp [mid]

theorem load_getD (a : List F) (x : BitVec 32) (m : Nat) (hx : x.toNat = m) (hm : m < a.length) :
    OobOf.trap.load a x = some (a.getD m (zero ops)) := by
  subst hx
  rw [OobOf.load_eq _ hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  rfl

theorem cellExpr_eval (P : Params) (env : Ir.Env) (fenv : List (String × F)) (w e no s c p : F)
    (hw : fenv.lookup "west" = some w) (he : fenv.lookup "east" = some e)
    (hno : fenv.lookup "north" = some no) (hs : fenv.lookup "south" = some s)
    (hc : fenv.lookup "centre" = some c) (hp : fenv.lookup "old" = some p) :
    (cellExpr P (.var "west") (.var "east") (.var "north") (.var "south") (.var "centre")
      (.var "old")).evalWith ops env fenv = some (cellValue ops P w e no s c p) := by
  unfold cellExpr cellValue addTerm addTermV
  cases (coefB P).neg <;> cases (coefD P).neg <;>
    simp [Ir.FExpr.evalWith, Coef.lit, coefV, hw, he, hno, hs, hc, hp]

/-- Writing cell `k` of `mid` at `(j, i)`, the cell of the iteration, gives `mid` at
`(j, i + 1)`. -/
theorem set_mid (P : Params) (cur prev : List F) (j i : Nat) (hi : i + 2 < P.n) (hj : j + 2 < P.n) :
    (mid ops P cur prev j i).set ((j + 1) * P.n + (i + 1))
      (cellNext ops P cur prev ((j + 1) * P.n + (i + 1))) = mid ops P cur prev j (i + 1) := by
  obtain ⟨hdiv, hmod⟩ := div_mod_cell (n := P.n) (j := j) (i := i) (by omega)
  apply List.ext_getElem (by simp [mid])
  intro k h1 h2
  simp only [mid, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases hk : (j + 1) * P.n + (i + 1) = k
  · subst hk
    rw [if_pos rfl, if_pos ⟨by unfold Interior; omega, by unfold Done; omega⟩]
  · rw [if_neg hk]
    have : (Interior P.n k ∧ Done P.n j i k) ↔ (Interior P.n k ∧ Done P.n j (i + 1) k) := by
      unfold Done
      constructor
      · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, h' | ⟨h', h''⟩⟩
        · exact ⟨h, Or.inl h'⟩
        · refine ⟨h, Or.inr ⟨h', ?_⟩⟩
          rcases Nat.lt_or_ge (k % P.n - 1) i with hlt | hge
          · exact hlt
          · exfalso
            unfold Interior at h
            exact hk (eq_of_div_mod (n := P.n) (by omega) (by omega))
    by_cases hc : Interior P.n k ∧ Done P.n j i k
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]

/-- One iteration of the inner loop does the cell `(j + 1) * n + (i + 1)`. -/
theorem iter (P : Params) (hP : P.valid = true) (cur prev : List F) (hc : cur.length = P.n * P.n)
    (j i : Nat) (hj : j + 2 < P.n) (hi : i + 2 < P.n) :
    Ir.fLoopIter ops OobOf.trap "i" (cellBody P) i
      ([("j", false, BitVec.ofNat 32 j)], [], [cur, mid ops P cur prev j i]) =
      some ([("j", false, BitVec.ofNat 32 j)], [], [cur, mid ops P cur prev j (i + 1)]) := by
  have hv := hP
  simp only [Params.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [maxSide] at hv
  have hJ : Ir.Env.lookup [("i", false, BitVec.ofNat 32 i), ("j", false, BitVec.ofNat 32 j)] "j" =
      some (false, BitVec.ofNat 32 j) := by simp [Ir.Env.lookup]
  have hI : Ir.Env.lookup [("i", false, BitVec.ofNat 32 i), ("j", false, BitVec.ofNat 32 j)] "i" =
      some (false, BitVec.ofNat 32 i) := by simp [Ir.Env.lookup]
  obtain ⟨hdiv, hmod⟩ := div_mod_cell (n := P.n) (j := j) (i := i) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, (j + 1) * P.n + (i + 1) = k := ⟨_, rfl⟩
  rw [hk] at hdiv hmod
  have hk' : k = j * P.n + P.n + (i + 1) := by rw [← hk, Nat.succ_mul]
  have hkN : k + P.n < P.n * P.n := by
    have h1 : (j + 2) * P.n ≤ (P.n - 1) * P.n := Nat.mul_le_mul_right _ (by omega)
    have h2 : (P.n - 1) * P.n = P.n * P.n - P.n := by rw [Nat.sub_mul, Nat.one_mul]
    have h3 : P.n ≤ P.n * P.n := Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.add_mul, h2] at h1
    omega
  have hkn : P.n + 1 ≤ k := by omega
  have hk32 : k + P.n < 2 ^ 32 := by
    have : P.n * P.n ≤ 64 * 64 := Nat.mul_le_mul hv.1.1.2 hv.1.1.2
    omega
  -- The six indices.
  obtain ⟨x0, e0, t0⟩ := cellIndex_eval P hP j i (by omega) (by omega) _ hJ hI 0 (by omega)
  obtain ⟨x1, e1, t1⟩ := cellIndex_eval P hP j i (by omega) (by omega) _ hJ hI (2 ^ 32 - 1) (by omega)
  obtain ⟨x2, e2, t2⟩ := cellIndex_eval P hP j i (by omega) (by omega) _ hJ hI 1 (by omega)
  obtain ⟨x3, e3, t3⟩ := cellIndex_eval P hP j i (by omega) (by omega) _ hJ hI (2 ^ 32 - P.n) (by omega)
  obtain ⟨x4, e4, t4⟩ := cellIndex_eval P hP j i (by omega) (by omega) _ hJ hI P.n (by omega)
  rw [hk] at t0 t1 t2 t3 t4
  have e0' : (cellIndex P).eval [("i", false, BitVec.ofNat 32 i), ("j", false, BitVec.ofNat 32 j)] =
      some x0 := by simpa [plus, Ir.Expr.eval] using e0
  have t0' : x0.toNat = k := by rw [t0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have t1' : x1.toNat = k - 1 := by rw [t1, wrap_sub (by omega) (by omega) (by omega)]
  have t2' : x2.toNat = k + 1 := by rw [t2, Nat.mod_eq_of_lt (by omega)]
  have t3' : x3.toNat = k - P.n := by rw [t3, wrap_sub (by omega) (by omega) (by omega)]
  have t4' : x4.toNat = k + P.n := by rw [t4, Nat.mod_eq_of_lt (by omega)]
  have hmlen := length_mid ops P cur prev j i
  -- The old value of the cell in `mid` is the one of `prev`.
  have hold : (mid ops P cur prev j i).getD k (zero ops) = prev.getD k (zero ops) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hmlen]; omega)]
    simp only [mid, List.getElem_map, List.getElem_range, Option.getD_some]
    rw [if_neg (by unfold Done; omega)]
  have hstore : OobOf.trap.store (mid ops P cur prev j i) x0 (cellNext ops P cur prev k) =
      some (mid ops P cur prev j (i + 1)) := by
    rw [OobOf.store_eq _ (by rw [t0', hmlen]; omega), t0', ← hk]
    exact congrArg some (set_mid ops P cur prev j i hi hj)
  have hval := cellExpr_eval ops P [("i", false, BitVec.ofNat 32 i), ("j", false, BitVec.ofNat 32 j)]
    [("old", (mid ops P cur prev j i).getD k (zero ops)), ("south", cur.getD (k + P.n) (zero ops)),
      ("north", cur.getD (k - P.n) (zero ops)), ("east", cur.getD (k + 1) (zero ops)),
      ("west", cur.getD (k - 1) (zero ops)), ("centre", cur.getD k (zero ops))]
    (cur.getD (k - 1) (zero ops)) (cur.getD (k + 1) (zero ops)) (cur.getD (k - P.n) (zero ops))
    (cur.getD (k + P.n) (zero ops)) (cur.getD k (zero ops)) (prev.getD k (zero ops))
    (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup]) (by simp [List.lookup])
    (by simp [List.lookup]) (by rw [← hold]; simp [List.lookup])
  have l0 := load_getD ops cur x0 k t0' (by omega)
  have l1 := load_getD ops cur x1 _ t1' (by omega)
  have l2 := load_getD ops cur x2 _ t2' (by omega)
  have l3 := load_getD ops cur x3 _ t3' (by omega)
  have l4 := load_getD ops cur x4 _ t4' (by omega)
  have l5 := load_getD ops (mid ops P cur prev j i) x0 k t0' (by omega)
  have pc : ∀ (env : Ir.Env) (fenv : List (String × F)),
      ((env, fenv, [cur, mid ops P cur prev j i]) : Ir.FState F).2.2[curArray]? = some cur :=
    fun _ _ => rfl
  have pp : ∀ (env : Ir.Env) (fenv : List (String × F)),
      ((env, fenv, [cur, mid ops P cur prev j i]) : Ir.FState F).2.2[prevArray]? =
        some (mid ops P cur prev j i) := fun _ _ => rfl
  unfold Ir.fLoopIter cellBody
  rw [execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x0 _ _ e0' (pc _ _) l0),
    execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x1 _ _ e1 (pc _ _) l1),
    execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x2 _ _ e2 (pc _ _) l2),
    execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x3 _ _ e3 (pc _ _) l3),
    execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x4 _ _ e4 (pc _ _) l4),
    execFIStmts_cons ops _ _ _ _ _ (exec_load ops _ _ _ _ _ x0 _ _ e0' (pp _ _) l5),
    execFIStmts_cons ops _ _ _ _ _ (exec_store ops _ _ _ _ _ x0 _ _ _ e0' hval (pp _ _) hstore)]
  rfl

/-- The first `m` iterations of the inner loop do the first `m` cells of row `j`. -/
theorem inner_loop (P : Params) (hP : P.valid = true) (cur prev : List F) (hc : cur.length = P.n * P.n)
    (j : Nat) (hj : j + 2 < P.n) :
    ∀ m, m + 2 ≤ P.n → forRange (Ir.fLoopIter ops OobOf.trap "i" (cellBody P)) m
      ([("j", false, BitVec.ofNat 32 j)], [], [cur, mid ops P cur prev j 0]) =
      some ([("j", false, BitVec.ofNat 32 j)], [], [cur, mid ops P cur prev j m])
  | 0, _ => rfl
  | m + 1, hm => by
    rw [forRange_succ, inner_loop P hP cur prev hc j hj m (by omega), Option.bind_some,
      iter ops P hP cur prev hc j m hj (by omega)]

/-- The end of a row is the start of the next one. -/
theorem mid_row (P : Params) (cur prev : List F) (j : Nat) :
    mid ops P cur prev j (P.n - 2) = mid ops P cur prev (j + 1) 0 := by
  unfold mid
  apply List.map_congr_left
  intro k _
  have : (Interior P.n k ∧ Done P.n j (P.n - 2) k) ↔ (Interior P.n k ∧ Done P.n (j + 1) 0 k) := by
    unfold Interior Done
    omega
  by_cases h : Interior P.n k ∧ Done P.n j (P.n - 2) k
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]

/-- One iteration of the outer loop does row `j`. -/
theorem outer_iter (P : Params) (hP : P.valid = true) (cur prev : List F) (hc : cur.length = P.n * P.n)
    (j : Nat) (hj : j + 2 < P.n) :
    Ir.fLoopIter ops OobOf.trap "j" [.loop "i" (P.n - 2) (cellBody P)] j ([], [], [cur, mid ops P cur prev j 0]) =
      some ([], [], [cur, mid ops P cur prev (j + 1) 0]) := by
  unfold Ir.fLoopIter
  rw [execFIStmts_cons ops _ _ _ _ _ ((Ir.FIStmt.exec_loop ops _ _ _ _ _).trans
    (inner_loop ops P hP cur prev hc j hj (P.n - 2) (by omega)))]
  simp only [Ir.execFIStmts, Option.map_some, mid_row]

/-- The first `m` iterations of the outer loop do the first `m` rows. -/
theorem outer_loop (P : Params) (hP : P.valid = true) (cur prev : List F) (hc : cur.length = P.n * P.n) :
    ∀ m, m + 2 ≤ P.n → forRange (Ir.fLoopIter ops OobOf.trap "j" [.loop "i" (P.n - 2) (cellBody P)]) m
      ([], [], [cur, mid ops P cur prev 0 0]) = some ([], [], [cur, mid ops P cur prev m 0])
  | 0, _ => rfl
  | m + 1, hm => by
    rw [forRange_succ, outer_loop P hP cur prev hc m (by omega), Option.bind_some,
      outer_iter ops P hP cur prev hc m (by omega)]

theorem mid_start (P : Params) (cur prev : List F) (hp : prev.length = P.n * P.n) :
    mid ops P cur prev 0 0 = prev := by
  apply List.ext_getElem (by simp [mid, hp])
  intro k h1 h2
  simp only [mid, List.getElem_map, List.getElem_range]
  rw [if_neg (by unfold Done; omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

theorem mid_end (P : Params) (cur prev : List F) : mid ops P cur prev (P.n - 2) 0 = next ops P cur prev := by
  unfold mid next
  apply List.map_congr_left
  intro k _
  have : (Interior P.n k ∧ Done P.n (P.n - 2) 0 k) ↔ Interior P.n k := by
    unfold Interior Done
    omega
  by_cases h : Interior P.n k
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

/-- The loop program leaves `cur` and the next field in its two arrays, over every binary32
interface, for every valid `P` and all arrays of `n²` values. -/
theorem program_runWith (P : Params) (hP : P.valid = true) (cur prev : List F)
    (hc : cur.length = P.n * P.n) (hp : prev.length = P.n * P.n) :
    (program P).runWith ops OobOf.trap [cur, prev] = some [cur, next ops P cur prev] := by
  have hv := hP
  simp only [Params.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [Ir.F32IndexedProgram.runWith, if_pos ⟨rfl, by simp [hc, hp, program]⟩]
  simp only [program]
  rw [show [cur, prev] = [cur, mid ops P cur prev 0 0] by rw [mid_start ops P cur prev hp],
    execFIStmts_cons ops _ _ _ _ _ ((Ir.FIStmt.exec_loop ops _ _ _ _ _).trans
      (outer_loop ops P hP cur prev hc (P.n - 2) (by omega)))]
  simp only [Ir.execFIStmts, Option.map_some, mid_end]

end

end WaveGrid

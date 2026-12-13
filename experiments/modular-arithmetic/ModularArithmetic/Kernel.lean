import ModularArithmetic.Residue
import ModularArithmetic.Crt
import Evidentc.Ir.Loop
import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# Residue operations as programs over `u32` words

The operations of `Residue m` as programs of the evidentc IR, each proven to return the word of
the residue operation for every modulus and every input of its range, and the Chinese remainder
reconstruction (`garner`) as a program.

The IR computes with `u32` words: `+`, `-` and `*` modulo `2^32`, `%`, comparisons with `select`,
and constant-bound loops. It has no 64-bit type. The programs are written so that
every value they select equals the integer result; the only sums that wrap are the two's
complement subtractions, which wrap on purpose:

* `addE`, `subE`, `negE` (every `m < 2^32`): the sum is `a + b` only where `a < m - b`, and
  `a - (m - b)` elsewhere. `x - y` with `y ≤ x` is `x + (~y + 1)` with the wrapping sum, proven
  equal to the integer difference (`toNat_add_compl`), and `m - y` is `~y + (m + 1)`
  (`toNat_compl_add`). The wrapping `-` of the IR is not used: its check needs a first operand
  that reads a variable, which the constant `m` of `m - y` is not, and both differences are
  proven in the complement form. A `select` evaluates both values; the one that is not chosen
  may wrap and is discarded.
* `mulSmallE` (`m ≤ 2^16`): `(a * b) % m`, whose product is below `2^32`.
* `ladderProg op init`: `r = init; x = a; y = b`, then 32 times: `r = op r x` if the lowest bit
  of `y` is set, `x = op x x`, `y = y >> 1`. With the sum modulo `m` and `init = 0` it is the
  product for every modulus below `2^32` (`mulLadderProg`, double-and-add: no product is formed,
  so no 64-bit intermediate is needed); with the product modulo `m ≤ 2^16` and `init = 1` it is
  the power (`powSmallProg`, square-and-multiply). Both follow from one invariant, `iterW_spec`.
* `crtReconstructProg`, `crtMulProg`: Garner's formula on words (`garnerW_toNat`), for
  `u < m2 ≤ 2^16` and `m1 * m2 ≤ 2^32`.

The proofs go in two steps: the program returns a function of words (`binProg_eval`,
`ladderProg_eval`, `crtMulProg_eval'`: by the IR's semantics, for every modulus), and the
function of words computes the operation on natural numbers (`addW_toNat`, ..., under the range
hypotheses). The lowering theorems of evidentc carry the statements to the Rust and WGSL ASTs
of the emitted instances (`rust_eval`, `wgsl_eval`), which pass `Program.checked`
(`programs_checked`).
-/

namespace ModularArithmetic

open Evidentc Evidentc.Ir

/-! ## The operations on words -/

/-- `x + y` modulo `m`: with `t = m - y` (written `~y + (m + 1)`), `x + y` if `x < t` and
`x - t` (written `x + (~t + 1)`) otherwise. -/
def addW (m : Nat) (x y : BitVec 32) : BitVec 32 :=
  if x.ult (~~~y + BitVec.ofNat 32 (m + 1)) then x + y
  else x + (~~~(~~~y + BitVec.ofNat 32 (m + 1)) + 1)

/-- `x - y` modulo `m`: `x + (m - y)` if `x < y` and `x - y` otherwise. -/
def subW (m : Nat) (x y : BitVec 32) : BitVec 32 :=
  if x.ult y then x + (~~~y + BitVec.ofNat 32 (m + 1)) else x + (~~~y + 1)

/-- `-x` modulo `m`: `0` for `0` and `m - x` otherwise. -/
def negW (m : Nat) (x : BitVec 32) : BitVec 32 :=
  if x == 0 then x else ~~~x + BitVec.ofNat 32 (m + 1)

/-- `x * y` modulo `m` for `m ≤ 2^16`: the `u32` product, which does not wrap, then `%`. -/
def mulSmallW (m : Nat) (x y : BitVec 32) : BitVec 32 := (x * y) % BitVec.ofNat 32 m

theorem toNat_compl_add {m : Nat} {y : BitVec 32} (hm : m < 2 ^ 32) (hy : y.toNat ≤ m) :
    (~~~y + BitVec.ofNat 32 (m + 1)).toNat = m - y.toNat := by
  have := y.isLt
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  omega

theorem toNat_add_compl {x y : BitVec 32} (h : y.toNat ≤ x.toNat) :
    (x + (~~~y + 1)).toNat = x.toNat - y.toNat := by
  have := y.isLt
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_not]
  show (x.toNat + (2 ^ 32 - 1 - y.toNat + 1) % 2 ^ 32) % 2 ^ 32 = _
  omega

theorem mod_of_ge_of_lt {x m : Nat} (h1 : m ≤ x) (h2 : x < 2 * m) : x % m = x - m := by
  rw [Nat.mod_eq_sub_mod h1]
  exact Nat.mod_eq_of_lt (by omega)

theorem addW_toNat {m : Nat} {x y : BitVec 32} (hm : m < 2 ^ 32) (hx : x.toNat < m)
    (hy : y.toNat < m) : (addW m x y).toNat = (x.toNat + y.toNat) % m := by
  have ht := toNat_compl_add hm (Nat.le_of_lt hy)
  unfold addW
  by_cases h : x.toNat < m - y.toNat
  · rw [if_pos (by simp [BitVec.ult, ht, h]), BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat < m)]
    omega
  · rw [if_neg (by simp [BitVec.ult, ht, h]), toNat_add_compl (by omega), ht,
      mod_of_ge_of_lt (by omega) (by omega)]
    omega

theorem subW_toNat {m : Nat} {x y : BitVec 32} (hm : m < 2 ^ 32) (hx : x.toNat < m)
    (hy : y.toNat < m) : (subW m x y).toNat = (m - y.toNat + x.toNat) % m := by
  have ht := toNat_compl_add hm (Nat.le_of_lt hy)
  unfold subW
  by_cases h : x.toNat < y.toNat
  · rw [if_pos (by simp [BitVec.ult, h]), BitVec.toNat_add, ht,
      Nat.mod_eq_of_lt (by omega : m - y.toNat + x.toNat < m)]
    omega
  · rw [if_neg (by simp [BitVec.ult, h]), toNat_add_compl (by omega),
      mod_of_ge_of_lt (by omega) (by omega)]
    omega

theorem negW_toNat {m : Nat} {x : BitVec 32} (hm : m < 2 ^ 32) (hx : x.toNat < m) :
    (negW m x).toNat = (m - x.toNat) % m := by
  unfold negW
  by_cases h : x = 0
  · subst h
    simp
  · have h0 : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [if_neg (by simpa using h), toNat_compl_add hm (Nat.le_of_lt hx)]
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem mulSmallW_toNat {m : Nat} {x y : BitVec 32} (hm : m ≤ 2 ^ 16) (hx : x.toNat < m)
    (hy : y.toNat < m) : (mulSmallW m x y).toNat = x.toNat * y.toNat % m := by
  have hp : x.toNat * y.toNat ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  rw [mulSmallW, BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x.toNat * y.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]

/-! ## The expressions -/

/-- The literal of a natural number below `2^32`. -/
abbrev nat (n : Nat) : Expr := .lit (BitVec.ofNat 32 n)

/-- `x + y` modulo `m` (`addW`). -/
def addE (m : Nat) (x y : Expr) : Expr :=
  .select .lt x (.add (.not y) (nat (m + 1))) (.add x y)
    (.add x (.add (.not (.add (.not y) (nat (m + 1)))) (nat 1)))

/-- `x - y` modulo `m` (`subW`). -/
def subE (m : Nat) (x y : Expr) : Expr :=
  .select .lt x y (.add x (.add (.not y) (nat (m + 1)))) (.add x (.add (.not y) (nat 1)))

/-- `-x` modulo `m` (`negW`). -/
def negE (m : Nat) (x : Expr) : Expr :=
  .select .eq x (nat 0) x (.add (.not x) (nat (m + 1)))

/-- `x * y` modulo `m ≤ 2^16` (`mulSmallW`). -/
def mulSmallE (m : Nat) (x y : Expr) : Expr := .rem (.mul x y) (nat m)

/-- An expression of two operands computes `opW` on their values, and has no value where an
operand has none. -/
def Computes (op : Expr → Expr → Expr) (opW : BitVec 32 → BitVec 32 → BitVec 32) : Prop :=
  ∀ (env : Env) (x y : Expr),
    (op x y).eval env = (x.eval env).bind fun vx => (y.eval env).bind fun vy => some (opW vx vy)

theorem addE_computes (m : Nat) : Computes (addE m) (addW m) := by
  intro env x y
  cases hx : x.eval env <;> cases hy : y.eval env <;>
    simp [addE, Expr.eval, addW, CmpOp.apply, hx, hy] <;>
    -- The two `if`s test the same condition under different `Decidable` instances, so a
    -- second `split` finds no `if` to split (its condition is already a hypothesis); `if_pos`
    -- and `if_neg` take any instance.
    split <;> rename_i hc <;>
      first
        | rw [if_pos hc]
        | rw [if_neg hc]
        | (simp only [hc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; done)
        | (simp; done)
        | simp only [hc, eq_self_iff_true, ↓reduceIte]

theorem subE_computes (m : Nat) : Computes (subE m) (subW m) := by
  intro env x y
  cases hx : x.eval env <;> cases hy : y.eval env <;>
    simp [subE, Expr.eval, subW, CmpOp.apply, hx, hy] <;>
    -- The two `if`s test the same condition under different `Decidable` instances, so a
    -- second `split` finds no `if` to split (its condition is already a hypothesis); `if_pos`
    -- and `if_neg` take any instance.
    split <;> rename_i hc <;>
      first
        | rw [if_pos hc]
        | rw [if_neg hc]
        | (simp only [hc, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; done)
        | (simp; done)
        | simp only [hc, eq_self_iff_true, ↓reduceIte]

theorem mulSmallE_computes (m : Nat) : Computes (mulSmallE m) (mulSmallW m) := by
  intro env x y
  cases hx : x.eval env <;> cases hy : y.eval env <;>
    simp [mulSmallE, Expr.eval, mulSmallW, hx, hy]

/-! ## Programs of one expression -/

/-- A program of two parameters `a` and `b` that returns `op a b`. -/
def binProg (op : Expr → Expr → Expr) : Program :=
  { params := ["a", "b"], body := [], result := op (.var "a") (.var "b") }

theorem binProg_eval {op : Expr → Expr → Expr} {opW : BitVec 32 → BitVec 32 → BitVec 32}
    (h : Computes op opW) (a b : BitVec 32) : (binProg op).eval [a, b] = some (opW a b) := by
  simp [binProg, Program.eval, execStmts, paramEnv, h _ _ _, Expr.eval, Env.lookup]

/-- `add_m(a, b)`. -/
def addProg (m : Nat) : Program := binProg (addE m)
/-- `sub_m(a, b)`. -/
def subProg (m : Nat) : Program := binProg (subE m)
/-- `mul_m(a, b)` for `m ≤ 2^16`. -/
def mulSmallProg (m : Nat) : Program := binProg (mulSmallE m)
/-- `neg_m(a)`. -/
def negProg (m : Nat) : Program :=
  { params := ["a"], body := [], result := negE m (.var "a") }

theorem negProg_eval' (m : Nat) (a : BitVec 32) : (negProg m).eval [a] = some (negW m a) := by
  simp [negProg, negE, Program.eval, execStmts, paramEnv, Expr.eval, Env.lookup, negW, CmpOp.apply]

theorem eq_ofNat_of_toNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 32 n := by
  subst h; simp

/-- `add_m` returns the sum of the residues, for every modulus below `2^32` and every pair of
residues. -/
theorem addProg_eval {m : Nat} (hm : m < 2 ^ 32) (x y : Residue m) :
    (addProg m).eval [word x, word y] = some (word (x + y)) := by
  rw [addProg, binProg_eval (addE_computes m)]
  have hx := toNat_word (Nat.le_of_lt hm) x
  have hy := toNat_word (Nat.le_of_lt hm) y
  exact congrArg some (eq_ofNat_of_toNat (by
    rw [addW_toNat hm (hx ▸ x.isLt) (hy ▸ y.isLt), hx, hy, Fin.val_add]))

/-- `sub_m` returns the difference of the residues. -/
theorem subProg_eval {m : Nat} (hm : m < 2 ^ 32) (x y : Residue m) :
    (subProg m).eval [word x, word y] = some (word (x - y)) := by
  rw [subProg, binProg_eval (subE_computes m)]
  have hx := toNat_word (Nat.le_of_lt hm) x
  have hy := toNat_word (Nat.le_of_lt hm) y
  exact congrArg some (eq_ofNat_of_toNat (by
    rw [subW_toNat hm (hx ▸ x.isLt) (hy ▸ y.isLt), hx, hy, Fin.coe_sub]))

/-- `neg_m` returns the negation of the residue. -/
theorem negProg_eval {m : Nat} (hm : m < 2 ^ 32) (x : Residue m) :
    (negProg m).eval [word x] = some (word x.neg) := by
  rw [negProg_eval']
  have hx := toNat_word (Nat.le_of_lt hm) x
  exact congrArg some (eq_ofNat_of_toNat (by rw [negW_toNat hm (hx ▸ x.isLt), hx]; rfl))

/-- `mul_m` (one `u32` product and one `%`) returns the product of the residues, for every
modulus up to `2^16`. -/
theorem mulSmallProg_eval {m : Nat} (hm : m ≤ 2 ^ 16) (x y : Residue m) :
    (mulSmallProg m).eval [word x, word y] = some (word (x * y)) := by
  rw [mulSmallProg, binProg_eval (mulSmallE_computes m)]
  have hx := toNat_word (by omega : m ≤ 2 ^ 32) x
  have hy := toNat_word (by omega : m ≤ 2 ^ 32) y
  exact congrArg some (eq_ofNat_of_toNat (by
    rw [mulSmallW_toNat hm (hx ▸ x.isLt) (hy ▸ y.isLt), hx, hy, Fin.val_mul]))

/-! ## The binary ladder: a loop of 32 iterations -/

/-- One iteration over the variables `r`, `x`, `y`: if the lowest bit of `y` is set,
`r = op r x`; then `x = op x x` and `y = y >> 1`. -/
def ladderStmts (op : Expr → Expr → Expr) : List Stmt := [
  .assign "r" (.select .eq (.and (.var "y") (nat 1)) (nat 1) (op (.var "r") (.var "x")) (.var "r")),
  .assign "x" (op (.var "x") (.var "x")),
  .assign "y" (.shr (.var "y") 1)]

/-- `for _k in 0..32 { ladderStmts }`. -/
def ladderLoop (op : Expr → Expr → Expr) : Stmt := .loop "_k" 32 (ladderStmts op)

/-- `r = init; x = a; y = b; ladderLoop; r`. -/
def ladderProg (op : Expr → Expr → Expr) (init : Nat) : Program :=
  { params := ["a", "b"],
    body := [.decl "r" (nat init), .decl "x" (.var "a"), .decl "y" (.var "b"), ladderLoop op],
    result := .var "r" }

/-- The values of `r`, `x` and `y`. -/
abbrev State := BitVec 32 × BitVec 32 × BitVec 32

/-- One iteration on the values. -/
def stepW (opW : BitVec 32 → BitVec 32 → BitVec 32) (s : State) : State :=
  (if s.2.2 &&& 1 == 1 then opW s.1 s.2.1 else s.1, opW s.2.1 s.2.1, s.2.2 >>> 1)

/-- `k` iterations on the values. -/
def iterW (opW : BitVec 32 → BitVec 32 → BitVec 32) : Nat → State → State
  | 0, s => s
  | k + 1, s => stepW opW (iterW opW k s)

/-- The environment with the three variables in front of `rest`. -/
def ladderEnv (s : State) (rest : Env) : Env :=
  ("y", true, s.2.2) :: ("x", true, s.2.1) :: ("r", true, s.1) :: rest

theorem loopIter_ladder {op : Expr → Expr → Expr} {opW : BitVec 32 → BitVec 32 → BitVec 32}
    (h : Computes op opW) (k : Nat) (s : State) (rest : Env) :
    loopIter "_k" (ladderStmts op) k (ladderEnv s rest) = some (ladderEnv (stepW opW s) rest) := by
  obtain ⟨R, X, Y⟩ := s
  simp [loopIter, ladderStmts, ladderEnv, execStmts, Stmt.exec, Expr.eval, Env.lookup, Env.set,
    h _ _ _, stepW, dropScope, CmpOp.apply]

theorem loop_ladder {op : Expr → Expr → Expr} {opW : BitVec 32 → BitVec 32 → BitVec 32}
    (h : Computes op opW) (k : Nat) (s : State) (rest : Env) :
    (Stmt.loop "_k" k (ladderStmts op)).exec (ladderEnv s rest) =
      some (ladderEnv (iterW opW k s) rest) := by
  induction k with
  | zero => rw [Stmt.exec_loop]; rfl
  | succ k ih => rw [Stmt.exec_loop_succ, ih, Option.bind_some, loopIter_ladder h]; rfl

/-- The ladder program returns `r` after 32 iterations from `(init, a, b)`. -/
theorem ladderProg_eval {op : Expr → Expr → Expr} {opW : BitVec 32 → BitVec 32 → BitVec 32}
    (h : Computes op opW) (init : Nat) (a b : BitVec 32) :
    (ladderProg op init).eval [a, b] = some (iterW opW 32 (BitVec.ofNat 32 init, a, b)).1 := by
  have hl : (ladderLoop op).exec _ = _ :=
    loop_ladder h 32 (BitVec.ofNat 32 init, a, b) [("a", false, a), ("b", false, b)]
  simp only [ladderEnv] at hl
  simp [ladderProg, Program.eval, execStmts, Stmt.exec, Expr.eval, paramEnv, Env.lookup, hl]

/-- The invariant of the ladder, for an operation `opW` that computes `opN` on numbers below
`m`, where `opN (f i % m) (f j % m) = f (i + j) % m`: after `k` iterations from `r = f 0 % m`,
`x = f 1 % m` and `y`, the variables hold `f (y % 2^k) % m`, `f (2^k) % m` and `y / 2^k`. -/
theorem iterW_spec {m : Nat} (hm : 0 < m) {opW : BitVec 32 → BitVec 32 → BitVec 32}
    {opN : Nat → Nat → Nat} (f : Nat → Nat)
    (hopW : ∀ x y : BitVec 32, x.toNat < m → y.toNat < m → (opW x y).toNat = opN x.toNat y.toNat)
    (hf : ∀ i j, opN (f i % m) (f j % m) = f (i + j) % m)
    {R X : BitVec 32} (Y : BitVec 32) (hR : R.toNat = f 0 % m) (hX : X.toNat = f 1 % m) (k : Nat) :
    (iterW opW k (R, X, Y)).1.toNat = f (Y.toNat % 2 ^ k) % m ∧
      (iterW opW k (R, X, Y)).2.1.toNat = f (2 ^ k) % m ∧
      (iterW opW k (R, X, Y)).2.2.toNat = Y.toNat / 2 ^ k := by
  induction k with
  | zero => simp [iterW, hR, hX, Nat.mod_one]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hstep : iterW opW (k + 1) (R, X, Y) = stepW opW (iterW opW k (R, X, Y)) := rfl
    rw [hstep]
    generalize iterW opW k (R, X, Y) = s at h1 h2 h3 ⊢
    obtain ⟨Rk, Xk, Yk⟩ := s
    simp only at h1 h2 h3
    have hXlt : Xk.toNat < m := h2 ▸ Nat.mod_lt _ hm
    have hRlt : Rk.toNat < m := h1 ▸ Nat.mod_lt _ hm
    have hbit : (Yk &&& 1 == 1) = decide (Y.toNat / 2 ^ k % 2 = 1) := by
      have e : (Yk &&& 1).toNat = Yk.toNat % 2 := by
        rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod Yk.toNat 1
      rw [← h3, ← e, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun hb => by rw [hb]; rfl, fun hb => BitVec.eq_of_toNat_eq hb⟩
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    refine ⟨?_, ?_, ?_⟩
    · show (if Yk &&& 1 == 1 then opW Rk Xk else Rk).toNat = _
      rw [hbit, Nat.mod_pow_succ]
      by_cases hb : Y.toNat / 2 ^ k % 2 = 1
      · rw [if_pos (by simpa using hb), hopW _ _ hRlt hXlt, h1, h2, hf, hb, Nat.mul_one]
      · rw [if_neg (by simpa using hb), h1, show Y.toNat / 2 ^ k % 2 = 0 by omega, Nat.mul_zero,
          Nat.add_zero]
    · show (opW Xk Xk).toNat = _
      rw [hopW _ _ hXlt hXlt, h2, hf, hpow]
    · show (Yk >>> 1).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h3, Nat.div_div_eq_div_mul]
      rfl

/-- `mul_m(a, b)` for every modulus below `2^32`: double-and-add, `r = 0`, `x = a`, and for
each bit of `b` from the lowest, `r = r + x` modulo `m` if it is set and `x = x + x` modulo
`m`. No product is formed. -/
def mulLadderProg (m : Nat) : Program := ladderProg (addE m) 0

/-- `pow_m(a, e)` for `m ≤ 2^16`: square-and-multiply, `r = 1`, `x = a`, and for each bit of
`e` from the lowest, `r = r * x` modulo `m` if it is set and `x = x * x` modulo `m`. -/
def powSmallProg (m : Nat) : Program := ladderProg (mulSmallE m) 1

/-- The double-and-add program returns `a * b` modulo `m` for every word `a` below `m` and
every word `b`, for every non-zero modulus below `2^32`. -/
theorem mulLadderProg_toNat {m : Nat} (hm0 : 0 < m) (hm : m < 2 ^ 32) (a b : BitVec 32)
    (ha : a.toNat < m) :
    (mulLadderProg m).eval [a, b] = some (BitVec.ofNat 32 (a.toNat * b.toNat % m)) := by
  rw [mulLadderProg, ladderProg_eval (addE_computes m)]
  have h := (iterW_spec hm0 (opN := fun x y => (x + y) % m) (fun j => a.toNat * j)
    (fun x y hx hy => addW_toNat hm hx hy)
    (fun i j => by simp only [← Nat.add_mod, Nat.mul_add]) b
    (R := BitVec.ofNat 32 0) (X := a) (by simp) (by simp [Nat.mod_eq_of_lt ha]) 32).1
  rw [Nat.mod_eq_of_lt b.isLt] at h
  exact congrArg some (eq_ofNat_of_toNat h)

/-- `mul_m` by double-and-add returns the product of the residues. -/
theorem mulLadderProg_eval {m : Nat} (hm : m < 2 ^ 32) (x y : Residue m) :
    (mulLadderProg m).eval [word x, word y] = some (word (x * y)) := by
  have hx := toNat_word (Nat.le_of_lt hm) x
  have hy := toNat_word (Nat.le_of_lt hm) y
  rw [mulLadderProg_toNat x.pos hm _ _ (hx ▸ x.isLt), hx, hy]
  rfl

/-- The square-and-multiply program returns `a ^ e` modulo `m` for every word `a` below `m`
and every word `e`, for every modulus from `2` to `2^16`. -/
theorem powSmallProg_toNat {m : Nat} (hm1 : 1 < m) (hm : m ≤ 2 ^ 16) (a e : BitVec 32)
    (ha : a.toNat < m) :
    (powSmallProg m).eval [a, e] = some (BitVec.ofNat 32 (a.toNat ^ e.toNat % m)) := by
  rw [powSmallProg, ladderProg_eval (mulSmallE_computes m)]
  have h := (iterW_spec (by omega : 0 < m) (opN := fun x y => x * y % m) (fun j => a.toNat ^ j)
    (fun x y hx hy => mulSmallW_toNat hm hx hy)
    (fun i j => by simp only [← Nat.mul_mod, Nat.pow_add]) e
    (R := BitVec.ofNat 32 1) (X := a) (by simp [Nat.mod_eq_of_lt hm1])
    (by simp [Nat.mod_eq_of_lt ha]) 32).1
  rw [Nat.mod_eq_of_lt e.isLt] at h
  exact congrArg some (eq_ofNat_of_toNat h)

/-! ## The Chinese remainder reconstruction -/

/-- Garner's reconstruction on words (`garner`): `s = r1 % m2`, `d = r2 - s` modulo `m2`,
`t = d * u % m2`, and `t * m1 + r1`. -/
def garnerW (m1 m2 u : Nat) (r1 r2 : BitVec 32) : BitVec 32 :=
  (subW m2 r2 (r1 % BitVec.ofNat 32 m2) * BitVec.ofNat 32 u) % BitVec.ofNat 32 m2 *
    BitVec.ofNat 32 m1 + r1

/-- The statements of the reconstruction from the variables `r1` and `r2`. -/
def garnerStmts (m2 u : Nat) : List Stmt := [
  .decl "s" (.rem (.var "r1") (nat m2)),
  .decl "d" (subE m2 (.var "r2") (.var "s")),
  .decl "t" (.rem (.mul (.var "d") (nat u)) (nat m2))]

/-- `t * m1 + r1`. -/
def garnerResult (m1 : Nat) : Expr := .add (.mul (.var "t") (nat m1)) (.var "r1")

/-- `crt_reconstruct(r1, r2)`: the number below `m1 * m2` with the residues `r1` and `r2`. -/
def crtReconstructProg (m1 m2 u : Nat) : Program :=
  { params := ["r1", "r2"], body := garnerStmts m2 u, result := garnerResult m1 }

/-- `crt_mul(a, b)`: the residues of `a` and `b` modulo `m1` and `m2`, their products in each
residue channel, and the reconstruction. -/
def crtMulProg (m1 m2 u : Nat) : Program :=
  { params := ["a", "b"],
    body := [
      .decl "r1" (mulSmallE m1 (.rem (.var "a") (nat m1)) (.rem (.var "b") (nat m1))),
      .decl "r2" (mulSmallE m2 (.rem (.var "a") (nat m2)) (.rem (.var "b") (nat m2)))] ++
      garnerStmts m2 u,
    result := garnerResult m1 }

theorem crtReconstructProg_eval' (m1 m2 u : Nat) (r1 r2 : BitVec 32) :
    (crtReconstructProg m1 m2 u).eval [r1, r2] = some (garnerW m1 m2 u r1 r2) := by
  simp [crtReconstructProg, garnerStmts, garnerResult, Program.eval, execStmts, Stmt.exec,
    Expr.eval, paramEnv, Env.lookup, subE_computes m2 _ _ _, garnerW]

theorem crtMulProg_eval' (m1 m2 u : Nat) (a b : BitVec 32) :
    (crtMulProg m1 m2 u).eval [a, b] = some (garnerW m1 m2 u
      (mulSmallW m1 (a % BitVec.ofNat 32 m1) (b % BitVec.ofNat 32 m1))
      (mulSmallW m2 (a % BitVec.ofNat 32 m2) (b % BitVec.ofNat 32 m2))) := by
  simp [crtMulProg, garnerStmts, garnerResult, Program.eval, execStmts, Stmt.exec,
    Expr.eval, paramEnv, Env.lookup, subE_computes m2 _ _ _, garnerW, mulSmallE, mulSmallW]

/-- The words compute Garner's formula: every selected value equals the integer result, and
the only sums that wrap are the two's complement subtractions of `subW`,
for `m2 ≤ 2^16`, `u < m2` and `m1 * m2 ≤ 2^32`, on residues `r1 < m1` and `r2 < m2`. -/
theorem garnerW_toNat {m1 m2 u : Nat} {r1 r2 : BitVec 32} (hm1 : m1 < 2 ^ 32) (hm2 : m2 ≤ 2 ^ 16)
    (hu : u < m2) (hM : m1 * m2 ≤ 2 ^ 32) (hr1 : r1.toNat < m1) (hr2 : r2.toNat < m2) :
    (garnerW m1 m2 u r1 r2).toNat = garner m1 m2 u r1.toNat r2.toNat := by
  have hm2p : 0 < m2 := by omega
  have hs : (r1 % BitVec.ofNat 32 m2).toNat = r1.toNat % m2 := by
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 32)]
  have hd := subW_toNat (m := m2) (x := r2) (y := r1 % BitVec.ofNat 32 m2) (by omega) hr2
    (hs ▸ Nat.mod_lt _ hm2p)
  rw [hs] at hd
  unfold garnerW
  generalize subW m2 r2 (r1 % BitVec.ofNat 32 m2) = d at hd ⊢
  have hdlt : d.toNat < m2 := hd ▸ Nat.mod_lt _ hm2p
  have hp : d.toNat * u ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
  have ht : ((d * BitVec.ofNat 32 u) % BitVec.ofNat 32 m2).toNat = d.toNat * u % m2 := by
    rw [BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d.toNat * u < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : m2 < 2 ^ 32)]
  have htlt : d.toNat * u % m2 + 1 ≤ m2 := Nat.mod_lt _ hm2p
  have hmul := Nat.mul_le_mul_left m1 htlt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  rw [BitVec.toNat_add, BitVec.toNat_mul, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1,
    Nat.mul_comm _ m1, Nat.mod_eq_of_lt (by omega : m1 * (d.toNat * u % m2) < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega), garner, hd, Nat.add_comm]

theorem lt_two_pow_of_inverse {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hM : m1 * m2 ≤ 2 ^ 32) :
    m1 < 2 ^ 32 := by
  have h1 : m2 ≠ 1 := by intro h; subst h; simp [Nat.mod_one] at hu
  by_cases h0 : m2 = 0
  · subst h0
    rw [Nat.mod_zero] at hu
    have := Nat.eq_one_of_dvd_one ⟨u, hu.symm⟩
    omega
  · have := Nat.mul_le_mul_left m1 (by omega : 2 ≤ m2)
    omega

/-- `crt_reconstruct` returns Garner's reconstruction of two residues. -/
theorem crtReconstructProg_toNat {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hul : u < m2)
    (hm2 : m2 ≤ 2 ^ 16) (hM : m1 * m2 ≤ 2 ^ 32) (r1 r2 : BitVec 32) (hr1 : r1.toNat < m1)
    (hr2 : r2.toNat < m2) :
    (crtReconstructProg m1 m2 u).eval [r1, r2] =
      some (BitVec.ofNat 32 (garner m1 m2 u r1.toNat r2.toNat)) := by
  rw [crtReconstructProg_eval']
  exact congrArg some (eq_ofNat_of_toNat
    (garnerW_toNat (lt_two_pow_of_inverse hu hM) hm2 hul hM hr1 hr2))

/-- `crt_reconstruct` on the residues of a number below `m1 * m2` returns the number: for
moduli with `m1 * u % m2 = 1` (so coprime), `u < m2 ≤ 2^16` and `m1 * m2 ≤ 2^32`. -/
theorem crtReconstructProg_eval {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hul : u < m2)
    (hm2 : m2 ≤ 2 ^ 16) (hM : m1 * m2 ≤ 2 ^ 32) (x : Nat) (hx : x < m1 * m2) :
    (crtReconstructProg m1 m2 u).eval [BitVec.ofNat 32 (x % m1), BitVec.ofNat 32 (x % m2)] =
      some (BitVec.ofNat 32 x) := by
  have hm1p : 0 < m1 := by
    rcases Nat.eq_zero_or_pos m1 with h | h
    · subst h; simp at hx
    · exact h
  have hm2p : 0 < m2 := by omega
  have hm1 := lt_two_pow_of_inverse hu hM
  have h1 : (BitVec.ofNat 32 (x % m1)).toNat = x % m1 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x hm1p) hm1)
  have h2 : (BitVec.ofNat 32 (x % m2)).toNat = x % m2 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x hm2p) (by omega))
  rw [crtReconstructProg_toNat hu hul hm2 hM _ _ (by rw [h1]; exact Nat.mod_lt x hm1p)
    (by rw [h2]; exact Nat.mod_lt x hm2p), h1, h2, garner_reconstruct hu hm1p hm2p hx]

/-- `crt_mul` returns the product modulo `m1 * m2` of every two `u32` words, though the integer
product does not fit a word: for moduli with `m1 * u % m2 = 1`, `u < m2`, and `m1, m2 ≤ 2^16`. -/
theorem crtMulProg_eval {m1 m2 u : Nat} (hu : m1 * u % m2 = 1) (hul : u < m2) (hm1 : m1 ≤ 2 ^ 16)
    (hm2 : m2 ≤ 2 ^ 16) (a b : BitVec 32) :
    (crtMulProg m1 m2 u).eval [a, b] =
      some (BitVec.ofNat 32 (a.toNat * b.toNat % (m1 * m2))) := by
  have hm1p : 0 < m1 := by
    rcases Nat.eq_zero_or_pos m1 with h | h
    · subst h; simp at hu
    · exact h
  have hm2p : 0 < m2 := by omega
  have hM : m1 * m2 ≤ 2 ^ 32 := by
    have := Nat.mul_le_mul hm1 hm2
    omega
  have hres : ∀ m, 0 < m → m ≤ 2 ^ 16 →
      (mulSmallW m (a % BitVec.ofNat 32 m) (b % BitVec.ofNat 32 m)).toNat =
        a.toNat * b.toNat % m := by
    intro m hp hm
    have e : ∀ w : BitVec 32, (w % BitVec.ofNat 32 m).toNat = w.toNat % m := fun w => by
      rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)]
    rw [mulSmallW_toNat hm (e a ▸ Nat.mod_lt _ hp) (e b ▸ Nat.mod_lt _ hp), e, e, ← Nat.mul_mod]
  rw [crtMulProg_eval']
  have h1 := hres m1 hm1p hm1
  have h2 := hres m2 hm2p hm2
  exact congrArg some (eq_ofNat_of_toNat (by
    rw [garnerW_toNat (by omega) hm2 hul hM (h1 ▸ Nat.mod_lt _ hm1p) (h2 ▸ Nat.mod_lt _ hm2p),
      h1, h2, garner_mod _ hu hm1p hm2p]))

/-! ## The emitted instances -/

/-- The modulus of `add_p`, `sub_p`, `neg_p` and `mul_p`: `2^32 - 5`. -/
def P : Nat := 4294967291
/-- The two coprime moduli of the residue channels, both below `2^16`. -/
def M1 : Nat := 65521
def M2 : Nat := 65519
/-- An inverse of `M1` modulo `M2`. -/
def U : Nat := 32760

/-- `U` is an inverse of `M1` modulo `M2`, so the two are coprime (`gcd_eq_one_of_inverse`),
and their product `4292870399` is below `2^32`. -/
theorem instance_moduli : M1 * U % M2 = 1 ∧ U < M2 ∧ M1 ≤ 2 ^ 16 ∧ M2 ≤ 2 ^ 16 ∧
    M1 * M2 = 4292870399 ∧ P < 2 ^ 32 := by decide

/-- The functions, by name. -/
def kernelFns : List (String × Program) := [
  ("add_p", addProg P), ("sub_p", subProg P), ("neg_p", negProg P), ("mul_p", mulLadderProg P),
  ("mul_m1", mulSmallProg M1), ("mul_m2", mulSmallProg M2), ("pow_m1", powSmallProg M1),
  ("crt_reconstruct", crtReconstructProg M1 M2 U), ("crt_mul", crtMulProg M1 M2 U)]

theorem programs_checked : kernelFns.all (·.2.checked) = true := by decide +kernel

/-- `crt_mul` of the instance: the product of every two words modulo `4292870399`. -/
theorem crtMul_instance (a b : BitVec 32) :
    (crtMulProg M1 M2 U).eval [a, b] = some (BitVec.ofNat 32 (a.toNat * b.toNat % 4292870399)) :=
  crtMulProg_eval (by decide) (by decide) (by decide) (by decide) a b

/-! ## Rust and WGSL -/

/-- Rust and WGSL ASTs of a program, from the checked lowerings. -/
def rustOf (name : String) (p : Program) : Rust.U32FnDef := p.toRust name
def wgslOf (name : String) (p : Program) : Wgsl.U32FnDef := p.toWgsl name

/-- For a checked program, the Rust AST returns what the program returns on every list of
arguments (`Ir.Program.toRust?_eval`). -/
theorem rust_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (rustOf name p).eval args = p.eval args :=
  p.toRust?_eval name _ (by unfold Program.toRust?; rw [if_pos h]; rfl) args

theorem wgsl_eval (name : String) (p : Program) (h : p.checked = true) (args : List (BitVec 32)) :
    (wgslOf name p).eval args = p.eval args :=
  p.toWgsl?_eval name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl) args

theorem wgsl_noConstArith (name : String) (p : Program) (h : p.checked = true) :
    (wgslOf name p).noConstArith = true :=
  p.toWgsl?_noConstArith name _ (by unfold Program.toWgsl?; rw [if_pos h]; rfl)

end ModularArithmetic

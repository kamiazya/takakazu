import Evidentc.Ir

/-!
# A constant-bound loop is its body unrolled

`Ir.Stmt.loop i n body` runs `body` `n` times (`Ir.Stmt.exec_loop`, `Ir.loopIter`). This
module relates it to the loop-free IR, so that what was proven about a program whose body was
repeated by hand carries over to the same program written with a loop.

For a body of assignments, none to the counter `i` (`Ir.assignsOnly`), the loop equals the
straight-line statements `Ir.unroll i n body`: the body `n` times, the `k`-th copy with every
read of `i` replaced by the literal `k` (`Ir.substAssigns`, `Ir.Expr.subst`). That is
`Ir.Stmt.exec_loop_unroll`, for every environment, both `none` included. When the body does
not read `i` at all, the unrolled statements are the body repeated, `(List.replicate n
body).flatten` (`Ir.unroll_of_not_reads`), which is how a repeated body was written before the
IR had loops.

For any body, including one that declares block-scoped names, the loop is its iterations one
after the other: `Ir.Stmt.exec_loop` (by definition), `Ir.Stmt.exec_loop_succ` (the last
iteration peeled off) and `Ir.Stmt.exec_loop_add` (the first `m` iterations, then the rest).
A body with declarations has no loop-free equivalent with the same environment, since the
unrolled declarations would stay in scope; its iterations are `Ir.loopIter`, which drops them.

`Ir.counter_toNat`: the value of the counter in the `k`-th iteration of a checked loop is the
`u32` whose number is `k`, below the count.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- `e` with every read of the variable `n` replaced by the literal `v`. -/
def Expr.subst (n : String) (v : BitVec 32) : Expr → Expr
  | .var m => if m = n then .lit v else .var m
  | .lit w => .lit w
  | .xor a b => .xor (a.subst n v) (b.subst n v)
  | .and a b => .and (a.subst n v) (b.subst n v)
  | .or a b => .or (a.subst n v) (b.subst n v)
  | .not a => .not (a.subst n v)
  | .shl a k => .shl (a.subst n v) k
  | .shr a k => .shr (a.subst n v) k
  | .add a b => .add (a.subst n v) (b.subst n v)
  | .sub a b => .sub (a.subst n v) (b.subst n v)
  | .mul a b => .mul (a.subst n v) (b.subst n v)
  | .rotl a k => .rotl (a.subst n v) k
  | .rem a b => .rem (a.subst n v) (b.subst n v)
  | .div a b => .div (a.subst n v) (b.subst n v)
  | .shlBy a b => .shlBy (a.subst n v) (b.subst n v)
  | .shrBy a b => .shrBy (a.subst n v) (b.subst n v)
  | .select op a b t f => .select op (a.subst n v) (b.subst n v) (t.subst n v) (f.subst n v)

theorem lookup_cons_ne (env : Env) {n m : String} (mu : Bool) (v : BitVec 32) (h : n ≠ m) :
    Env.lookup ((n, mu, v) :: env) m = Env.lookup env m := by
  simp [Env.lookup, h]

theorem set_cons_ne (env : Env) {n m : String} (mu : Bool) (v w : BitVec 32) (h : n ≠ m) :
    Env.set ((n, mu, v) :: env) m w = (n, mu, v) :: Env.set env m w := by
  simp [Env.set, h]

theorem length_set (env : Env) (n : String) (w : BitVec 32) : (Env.set env n w).length = env.length := by
  induction env with
  | nil => rfl
  | cons b env ih =>
    obtain ⟨m, mu, v⟩ := b
    simp only [Env.set]
    split <;> simp [ih]

/-- Reading the substituted expression is reading the original one with `n` bound to `v`
innermost. -/
theorem Expr.eval_subst (env : Env) (n : String) (v : BitVec 32) :
    ∀ e : Expr, (e.subst n v).eval env = e.eval ((n, false, v) :: env)
  | .var m => by
    by_cases h : m = n
    · subst h; simp [Expr.subst, Expr.eval, Env.lookup]
    · simp [Expr.subst, Expr.eval, Env.lookup, h, Ne.symm h]
  | .lit _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b | .shlBy a b | .shrBy a b => by
    simp only [Expr.subst, Expr.eval, a.eval_subst env n v, b.eval_subst env n v]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by
    simp only [Expr.subst, Expr.eval, a.eval_subst env n v]
  | .select _ a b t f => by
    simp only [Expr.subst, Expr.eval, a.eval_subst env n v, b.eval_subst env n v,
      t.eval_subst env n v, f.eval_subst env n v]

/-- An expression that does not read `n` is unchanged by the substitution. -/
theorem Expr.subst_of_not_reads (n : String) (v : BitVec 32) :
    ∀ e : Expr, e.reads n = false → e.subst n v = e
  | .var m, h => by
    simp only [Expr.reads, beq_eq_false_iff_ne, ne_eq] at h
    simp [Expr.subst, h]
  | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.subst, a.subst_of_not_reads n v h.1, b.subst_of_not_reads n v h.2]
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Expr.reads] at h
    simp only [Expr.subst, a.subst_of_not_reads n v h]
  | .select _ a b t f, h => by
    simp only [Expr.reads, Bool.or_eq_false_iff] at h
    simp only [Expr.subst, a.subst_of_not_reads n v h.1.1.1, b.subst_of_not_reads n v h.1.1.2,
      t.subst_of_not_reads n v h.1.2, f.subst_of_not_reads n v h.2]

/-- The statements are assignments, and none assigns `i`. -/
def assignsOnly (i : String) : List Stmt → Bool
  | [] => true
  | .assign n _ :: ss => n != i && assignsOnly i ss
  | _ :: _ => false

/-- Assignments with every read of `i` replaced by the literal `v` (other statements are kept
as they are). -/
def substAssigns (i : String) (v : BitVec 32) : List Stmt → List Stmt
  | [] => []
  | .assign n e :: ss => .assign n (e.subst i v) :: substAssigns i v ss
  | s :: ss => s :: substAssigns i v ss

/-- The loop `loop i n body` unrolled: the body `n` times, the `k`-th copy with the counter
replaced by the literal `k`. Loop-free when the body is (`Ir.assignsOnly`). -/
def unroll (i : String) (n : Nat) (body : List Stmt) : List Stmt :=
  (List.range n).flatMap fun k => substAssigns i (BitVec.ofNat 32 k) body

/-- Assignments keep the length of the environment. -/
theorem length_execStmts_assigns (i : String) :
    ∀ (ss : List Stmt), assignsOnly i ss = true → ∀ (env env' : Env),
      execStmts env ss = some env' → env'.length = env.length
  | [], _, env, env', h => by
    simp only [execStmts, Option.some.injEq] at h
    rw [h]
  | .assign n e :: ss, ha, env, env', h => by
    simp only [assignsOnly, Bool.and_eq_true] at ha
    simp only [execStmts, Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e₁, ⟨⟨mu, w₀⟩, -, he₁⟩, h⟩ := h
    split at he₁
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at he₁
      obtain ⟨w, -, rfl⟩ := he₁
      rw [length_execStmts_assigns i ss ha.2 _ env' h, length_set]
    · cases he₁
  | .decl _ _ :: _, ha, _, _, _ | .loop _ _ _ :: _, ha, _, _, _ => by simp [assignsOnly] at ha

/-- Running assignments with `i` bound innermost is running the substituted assignments
below that binding. -/
theorem execStmts_substAssigns (i : String) (v : BitVec 32) :
    ∀ (ss : List Stmt), assignsOnly i ss = true → ∀ env : Env,
      execStmts ((i, false, v) :: env) ss =
        (execStmts env (substAssigns i v ss)).map ((i, false, v) :: ·)
  | [], _, _ => rfl
  | .assign n e :: ss, ha, env => by
    simp only [assignsOnly, Bool.and_eq_true, bne_iff_ne, ne_eq] at ha
    have hin : i ≠ n := fun h => ha.1 h.symm
    simp only [substAssigns, execStmts, Stmt.exec, lookup_cons_ne env false v hin,
      ← e.eval_subst env i v, set_cons_ne env false v _ hin]
    cases Env.lookup env n with
    | none => rfl
    | some b =>
      obtain ⟨mu, w₀⟩ := b
      cases mu with
      | false => rfl
      | true =>
        cases (e.subst i v).eval env with
        | none => rfl
        | some w => exact execStmts_substAssigns i v ss ha.2 _
  | .decl _ _ :: _, ha, _ | .loop _ _ _ :: _, ha, _ => by simp [assignsOnly] at ha

/-- One iteration of a loop of assignments is the substituted assignments. -/
theorem loopIter_assigns (i : String) (body : List Stmt) (h : assignsOnly i body = true)
    (k : Nat) (env : Env) :
    loopIter i body k env = execStmts env (substAssigns i (BitVec.ofNat 32 k) body) := by
  have hs : assignsOnly i (substAssigns i (BitVec.ofNat 32 k) body) = true := by
    clear env
    induction body with
    | nil => rfl
    | cons s ss ih =>
      cases s with
      | assign n e =>
        simp only [assignsOnly, Bool.and_eq_true] at h
        simp only [substAssigns, assignsOnly, h.1, ih h.2, Bool.and_self]
      | decl _ _ | loop _ _ _ => simp [assignsOnly] at h
  rw [loopIter, execStmts_substAssigns i _ body h env]
  cases he : execStmts env (substAssigns i (BitVec.ofNat 32 k) body) with
  | none => rfl
  | some env' =>
    show some (dropScope env ([_] ++ env')) = some env'
    rw [dropScope_append env env' _ (length_execStmts_assigns i _ hs env env' he)]

/-- **A loop of assignments is its body unrolled.** For a body of assignments, none to the
counter `i`, `for i in 0..n { body }` runs as the loop-free statements `unroll i n body`, on
every environment. -/
theorem Stmt.exec_loop_unroll (i : String) (n : Nat) (body : List Stmt)
    (h : assignsOnly i body = true) (env : Env) :
    (Stmt.loop i n body).exec env = execStmts env (unroll i n body) := by
  rw [Stmt.exec_loop]
  induction n generalizing env with
  | zero => rfl
  | succ n ih =>
    rw [forRange_succ, ih]
    simp only [unroll, List.range_succ, List.flatMap_append, execStmts_append]
    congr 1
    funext env'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact loopIter_assigns i body h n env'

/-- The same, for a program body: a loop of assignments can be replaced by its unrolled
statements wherever it occurs. -/
theorem execStmts_loop_unroll (i : String) (n : Nat) (body : List Stmt)
    (h : assignsOnly i body = true) (env : Env) (pre post : List Stmt) :
    execStmts env (pre ++ Stmt.loop i n body :: post) =
      execStmts env (pre ++ unroll i n body ++ post) := by
  rw [execStmts_append, List.append_assoc, execStmts_append]
  congr 1
  funext env'
  simp only [execStmts, Stmt.exec_loop_unroll i n body h, execStmts_append]
  cases execStmts env' (unroll i n body) <;> rfl

/-- The statements do not read `i`. -/
def notReads (i : String) : List Stmt → Bool
  | [] => true
  | .assign _ e :: ss | .decl _ e :: ss => !e.reads i && notReads i ss
  | .loop _ _ _ :: _ => false

/-- A body that does not read the counter is unrolled to itself, repeated. -/
theorem unroll_of_not_reads (i : String) (n : Nat) (body : List Stmt)
    (h : notReads i body = true) : unroll i n body = (List.replicate n body).flatten := by
  have hb : ∀ v, substAssigns i v body = body := by
    intro v
    clear n
    induction body with
    | nil => rfl
    | cons s ss ih =>
      cases s with
      | assign m e =>
        simp only [notReads, Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [substAssigns, e.subst_of_not_reads i v h.1, ih h.2]
      | decl m e =>
        simp only [notReads, Bool.and_eq_true] at h
        simp only [substAssigns, ih h.2]
      | loop _ _ _ => simp [notReads] at h
  simp only [unroll, hb]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatten_append]
    simp

/-- The loop of `n + 1` iterations is the loop of `n` iterations, then the iteration `n`. -/
theorem Stmt.exec_loop_succ (env : Env) (i : String) (n : Nat) (body : List Stmt) :
    (Stmt.loop i (n + 1) body).exec env = ((Stmt.loop i n body).exec env).bind (loopIter i body n) := by
  simp only [Stmt.exec_loop, forRange_succ]

/-- `m + n` iterations are `m` iterations, then `n` iterations whose counters start at `m`. -/
theorem Stmt.exec_loop_add (env : Env) (i : String) (m n : Nat) (body : List Stmt) :
    (Stmt.loop i (m + n) body).exec env =
      ((Stmt.loop i m body).exec env).bind (forRange (fun k => loopIter i body (m + k)) n) := by
  simp only [Stmt.exec_loop, forRange_add]

/-- In the `k`-th iteration of a loop whose count `n` is below `2^32`, the counter is the `u32`
whose number is `k`, so the body reads a counter below the count. -/
theorem counter_toNat {k n : Nat} (hk : k < n) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hk hn)

#guard unroll "i" 2 [.assign "s" (.add (.var "s") (.var "i"))] =
  [.assign "s" (.add (.var "s") (.lit 0)), .assign "s" (.add (.var "s") (.lit 1))]

end Evidentc.Ir

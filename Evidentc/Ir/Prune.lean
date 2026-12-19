import Evidentc.Ir.Indexed
import Evidentc.Transform.Program

/-!
# Removing variables whose values nothing observes (candidate)

**Candidate, research only, no guarantee.** This module is not imported by `Evidentc.lean` nor by
any entry module, and no generator, pipeline, capability table or backend target uses it. Its
pre-registration and findings are in `Evidentc/Ir/Prune/RESEARCH.md`.

A **dead set** `D` of a `u32` program (`Program`, `ArrayProgram`) is a list of names such that no
statement that is kept (a declaration or an assignment of a name outside `D`) and no result reads
a name of `D`, and no parameter and no loop counter is in `D` (`pruneOk`, `Program.pruneOk`).
`pruneStmts D` removes every declaration and every assignment of a name of `D`, at every depth,
and every loop whose body becomes empty. The unit of removal is the variable, not the
declaration: removing `decl x e` alone would leave the assignments to `x` without a binding, which
the IR gives no value.

* **Refinement, on every program** (`Program.pruneWith_eval_of_some`,
  `ArrayProgram.pruneWith_eval_of_some`): where the original program has a value, the pruned
  one has the same value. The proof is a simulation in which the pruned program runs on the
  original environment with every binding of a name of `D` removed (`Env.without`).
* **Exactness, on every program that passes the scope check** (`Program.Scoped`, which
  `Program.checked` contains: `Program.scoped_of_checked`): `Program.pruneWith_eval`,
  `ArrayProgram.pruneWith_eval`. The scope check makes the original program total on every list
  of arguments of the right length (`Program.eval_isSome_of_scoped`), so the refinement is an
  equality.
* Without the scope check it is not an equality: `unscopedProgram` has no value and its pruned
  form has one (`unscoped_refined` in `Evidentc.Ir.Prune.Chain`, by `decide`).

`deadNames` computes a dead set: the declared names that are neither parameters, nor loop
counters, nor read by a result, shrunk until no kept statement reads one; the result is used only
when `pruneOk` accepts it (otherwise nothing is removed), so the proofs do not depend on how it
was computed. `Program.prune` and `ArrayProgram.prune` use it.

The passes `pruneChecked` and `arrayPruneChecked` (`Evidentc.Transform.Checked`) refuse a
program that fails the scope check and are exact; composed with the checked lowerings they give
`prunedRust_eval`, `prunedWgsl_eval`, `arrayPrunedRust_eval`, `arrayPrunedWgsl_eval`: what the
chain accepts returns, on every list of arguments, what the original program returns.

What this does **not** give: removing a variable can leave a declaration of a *kept* variable
whose value is overwritten before any read (`partialProgram` in `Evidentc.Ir.Prune.Chain`), so
the pruned form of a checked program need not be checked (`partial_not_checked`), and the chain
then refuses it. The
observations are those of `Program.eval`: there is no trap in the IR (division by zero and long
shifts have values), and a failure of the IR (`none`) is not an observation that the pass keeps.
The pass therefore removes a dead `a / 0`, which panics in Rust in every build profile, without
any evidence that it cannot fail, and the chain then lowers a program whose original the checked
lowering refuses (`trapping_rust_ok` in `Evidentc.Ir.Prune.Chain`, a negative result).

`pruneSafe` (third round) removes a variable only if every declaration and assignment of it has an
`Expr.checked` expression (`safeToRemove`, `Program.deadSafe_safe`), so that each removed
expression has a value in the Rust and WGSL AST semantics wherever its names are bound
(`Expr.checked_targets_isSome`). It keeps the theorems of `prune` (`Program.pruneSafe_eval`,
`Program.pruneSafe_eval_of_some`, `Program.size_pruneSafe`, `Program.size_pruneSafe_lt` and the
array forms) and removes exactly what `prune` removes on a block of checked statements
(`Program.pruneSafe_of_checked`). It may keep work that cannot fail but that `Expr.checked`
does not admit (`oddDivisor_kept` in `Evidentc.Ir.Prune.Chain`).

Fourth round. `Runs E ss F t` follows the execution of a block to the environment `F` in which a
statement `t` starts, inside loops with the counter bound. Under the scope check, every
declaration or assignment that `pruneSafe` removes has, in every such environment of the
original program's execution, the IR's value in the Rust and WGSL AST semantics
(`Program.deadSafe_runs_isSome`, `ArrayProgram.deadSafe_runs_isSome`); `Runs` reaches every
statement after a prefix that has run, at the top level and in an iteration of a loop
(`Runs.append`, `Runs.of_execStmts`, `Runs.of_loop`). `pruneSafe'` is
`pruneSafe` unless a loop of the body has a count that `Stmt.checked` rejects
(`countsChecked`), in which case it removes nothing (`Program.pruneSafe'_of_not_counts`); it
keeps the theorems of `pruneSafe` (`Program.pruneSafe'_eval`, `Program.pruneSafe'_eval_of_some`,
`Program.size_pruneSafe'`, `Program.size_pruneSafe'_lt` and the array forms).

This module depends on Lean core and evident.
-/

namespace Evidentc.Ir

/-! ## The pass -/

mutual
/-- What remains of a statement once the variables of `D` are removed. -/
def Stmt.pruned (D : List String) : Stmt → List Stmt
  | .decl m e => if D.contains m then [] else [.decl m e]
  | .assign m e => if D.contains m then [] else [.assign m e]
  | .loop i c body =>
    match pruneStmts D body with
    | [] => []
    | b :: bs => [.loop i c (b :: bs)]

/-- What remains of a block once the variables of `D` are removed. -/
def pruneStmts (D : List String) : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.pruned D ++ pruneStmts D ss
end

mutual
/-- No kept declaration or assignment reads a name of `D`, and no loop counter is in `D`. -/
def Stmt.pruneOk (D : List String) : Stmt → Bool
  | .decl m e | .assign m e => D.contains m || D.all (fun n => !e.reads n)
  | .loop i _ body => !D.contains i && pruneOk D body

/-- `Stmt.pruneOk` of every statement. -/
def pruneOk (D : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => s.pruneOk D && pruneOk D ss
end

mutual
/-- The number of statements, loop bodies included. -/
def Stmt.size : Stmt → Nat
  | .decl .. | .assign .. => 1
  | .loop _ _ body => 1 + stmtsSize body

/-- The number of statements of a block, loop bodies included. -/
def stmtsSize : List Stmt → Nat
  | [] => 0
  | s :: ss => s.size + stmtsSize ss
end

mutual
/-- The counters of the loops of a statement, at every depth. -/
def Stmt.counters : Stmt → List String
  | .decl .. | .assign .. => []
  | .loop i _ body => i :: counters body

/-- The counters of the loops of a block, at every depth. -/
def counters : List Stmt → List String
  | [] => []
  | s :: ss => s.counters ++ counters ss
end

mutual
/-- A kept statement (one that declares or assigns a name outside `D`) reads `n`. -/
def Stmt.keptReads (D : List String) (n : String) : Stmt → Bool
  | .decl m e | .assign m e => !D.contains m && e.reads n
  | .loop _ _ body => keptReads D n body

/-- `Stmt.keptReads` of some statement. -/
def keptReads (D : List String) (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.keptReads D n || keptReads D n ss
end

/-- Remove from `D` every name that a kept statement reads, at most `fuel` times, stopping when
nothing changes. -/
def shrinkDead (ss : List Stmt) : Nat → List String → List String
  | 0, D => D
  | k + 1, D =>
    let D' := D.filter (fun n => !keptReads D n ss)
    if D'.length = D.length then D else shrinkDead ss k D'

/-- A dead set of a block: the declared names that are not in `keep`, not loop counters and not
read by the observations (`obs`), shrunk by `shrinkDead`; `[]` if `pruneOk` does not accept
it. -/
def deadNames (keep : List String) (obs : String → Bool) (ss : List Stmt) : List String :=
  let D0 := ((declNames ss).filter fun n =>
    !keep.contains n && !(counters ss).contains n && !obs n).eraseDups
  let D := shrinkDead ss (D0.length + 1) D0
  if pruneOk D ss && D.all (fun n => !keep.contains n && !obs n) then D else []

/-! ### Programs -/

/-- `D` is a dead set of the program. -/
def Program.pruneOk (D : List String) (p : Program) : Bool :=
  p.params.all (fun n => !D.contains n) && Ir.pruneOk D p.body && D.all (fun n => !p.result.reads n)

def Program.pruneWith (D : List String) (p : Program) : Program :=
  { p with body := pruneStmts D p.body }

def Program.dead (p : Program) : List String := deadNames p.params p.result.reads p.body

/-- The program without its dead variables (`deadNames`). -/
def Program.prune (p : Program) : Program := p.pruneWith p.dead

/-- `D` is a dead set of the program. -/
def ArrayProgram.pruneOk (D : List String) (p : ArrayProgram) : Bool :=
  p.params.all (fun n => !D.contains n) && Ir.pruneOk D p.body &&
    D.all (fun n => p.results.all (fun r => !r.reads n))

def ArrayProgram.pruneWith (D : List String) (p : ArrayProgram) : ArrayProgram :=
  { p with body := pruneStmts D p.body }

def ArrayProgram.dead (p : ArrayProgram) : List String :=
  deadNames p.params (fun n => p.results.any (·.reads n)) p.body

/-- The program without its dead variables (`deadNames`). -/
def ArrayProgram.prune (p : ArrayProgram) : ArrayProgram := p.pruneWith p.dead

/-- The scope check of `Program.checked`, on its own. -/
def Program.Scoped (p : Program) : Prop :=
  Ir.inScope p.params [] (fun vs => p.result.within vs) p.body = true

/-- The scope check of `ArrayProgram.checked`, on its own. -/
def ArrayProgram.Scoped (p : ArrayProgram) : Prop :=
  Ir.inScope p.params [] (fun vs => p.results.all (·.within vs)) p.body = true

instance (p : Program) : Decidable p.Scoped := inferInstanceAs (Decidable (_ = true))
instance (p : ArrayProgram) : Decidable p.Scoped := inferInstanceAs (Decidable (_ = true))

theorem Program.scoped_of_checked {p : Program} (h : p.checked = true) : p.Scoped := by
  rw [Program.checked_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem ArrayProgram.scoped_of_checked {p : ArrayProgram} (h : p.checked = true) : p.Scoped := by
  rw [ArrayProgram.checked_eq] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-! ## Environments without the bindings of `D` -/

/-- The environment without the bindings of the names of `D`. -/
def Env.without (D : List String) (E : Env) : Env := E.filter (fun b => !D.contains b.1)

theorem Env.without_cons_mem {D : List String} {m : String} (hm : D.contains m = true) (mu : Bool)
    (v : BitVec 32) (E : Env) : Env.without D ((m, mu, v) :: E) = Env.without D E := by
  have h : m ∈ D := by simpa using hm
  simp [Env.without, h]

theorem Env.without_cons_not {D : List String} {m : String} (hm : D.contains m = false) (mu : Bool)
    (v : BitVec 32) (E : Env) : Env.without D ((m, mu, v) :: E) = (m, mu, v) :: Env.without D E := by
  have h : m ∉ D := by simpa using hm
  simp [Env.without, h]

theorem Env.lookup_without {D : List String} {n : String} (hn : D.contains n = false) :
    ∀ E : Env, (Env.without D E).lookup n = E.lookup n
  | [] => rfl
  | (m, mu, v) :: E => by
    cases hm : D.contains m with
    | true =>
      rw [Env.without_cons_mem hm, Env.lookup_without hn E, Env.lookup]
      have : m ≠ n := fun h => by subst h; rw [hm] at hn; cases hn
      simp only [this, ↓reduceIte]
    | false =>
      rw [Env.without_cons_not hm, Env.lookup, Env.lookup, Env.lookup_without hn E]

theorem Env.set_without_not {D : List String} {n : String} (hn : D.contains n = false)
    (w : BitVec 32) : ∀ E : Env, Env.without D (E.set n w) = (Env.without D E).set n w
  | [] => rfl
  | (m, mu, v) :: E => by
    cases hm : D.contains m with
    | true =>
      have : m ≠ n := fun h => by subst h; rw [hm] at hn; cases hn
      rw [Env.set]; simp only [this, ↓reduceIte]; rw [Env.without_cons_mem hm, Env.without_cons_mem hm,
        Env.set_without_not hn w E]
    | false =>
      rw [Env.without_cons_not hm, Env.set, Env.set]
      split
      · rw [Env.without_cons_not hm]
      · rw [Env.without_cons_not hm, Env.set_without_not hn w E]

theorem Env.set_without_mem {D : List String} {n : String} (hn : D.contains n = true)
    (w : BitVec 32) : ∀ E : Env, Env.without D (E.set n w) = Env.without D E
  | [] => rfl
  | (m, mu, v) :: E => by
    rw [Env.set]
    split
    · next h => subst h; rw [Env.without_cons_mem hn, Env.without_cons_mem hn]
    · next h =>
      cases hm : D.contains m with
      | true => rw [Env.without_cons_mem hm, Env.without_cons_mem hm, Env.set_without_mem hn w E]
      | false => rw [Env.without_cons_not hm, Env.without_cons_not hm, Env.set_without_mem hn w E]

/-- Two environments with the same names keep the same number of bindings. -/
theorem Env.Same.length_without (D : List String) :
    ∀ {a b : Env}, Env.Same a b → (Env.without D a).length = (Env.without D b).length
  | [], [], _ => rfl
  | (m, mu, v) :: a, (m', mu', v') :: b, ⟨h1, _, _, h⟩ => by
    subst h1
    cases hm : D.contains m with
    | true => rw [Env.without_cons_mem hm, Env.without_cons_mem hm, Env.Same.length_without D h]
    | false =>
      rw [Env.without_cons_not hm, Env.without_cons_not hm, List.length_cons, List.length_cons,
        Env.Same.length_without D h]
  | [], (_, _, _) :: _, h | (_, _, _) :: _, [], h => absurd h id

theorem Env.without_append (D : List String) (a b : Env) :
    Env.without D (a ++ b) = Env.without D a ++ Env.without D b := List.filter_append ..

/-- Dropping the scope of a loop body commutes with removing the bindings of `D`. -/
theorem Env.dropScope_without {D : List String} {r e : Env} {b : String × Bool × BitVec 32}
    (h : Env.Ext r (b :: e)) :
    Evidentc.dropScope (Env.without D e) (Env.without D r) =
      Env.without D (Evidentc.dropScope e r) := by
  obtain ⟨d, r', rfl, hs⟩ := h
  obtain ⟨m, mu, v⟩ := b
  match r', hs with
  | (m', mu', v') :: r'', ⟨_, _, _, hs'⟩ =>
    have hl := Env.Same.length hs'
    have hd : d ++ (m', mu', v') :: r'' = (d ++ [(m', mu', v')]) ++ r'' := by simp
    rw [hd, Evidentc.dropScope_append e r'' _ hl, Env.without_append,
      Evidentc.dropScope_append _ _ _ (Env.Same.length_without D hs')]

/-! ## Expressions -/

theorem Expr.eval_congr {E E' : Env} :
    ∀ e : Expr, (∀ n, e.reads n = true → E'.lookup n = E.lookup n) → e.eval E' = e.eval E
  | .var n, h => by simp only [Expr.eval, h n (by simp [Expr.reads])]
  | .lit _, _ => rfl
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.eval,
      Expr.eval_congr a (fun n hn => h n (by simp [Expr.reads, hn])),
      Expr.eval_congr b (fun n hn => h n (by simp [Expr.reads, hn]))]
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Expr.eval, Expr.eval_congr a (fun n hn => h n (by simp [Expr.reads, hn]))]
  | .select _ a b c d, h => by
    simp only [Expr.eval,
      Expr.eval_congr a (fun n hn => h n (by simp [Expr.reads, hn])),
      Expr.eval_congr b (fun n hn => h n (by simp [Expr.reads, hn])),
      Expr.eval_congr c (fun n hn => h n (by simp [Expr.reads, hn])),
      Expr.eval_congr d (fun n hn => h n (by simp [Expr.reads, hn]))]

/-- An expression that reads no name of `D` has the same value without the bindings of `D`. -/
theorem Expr.eval_without {D : List String} {e : Expr} (h : D.all (fun n => !e.reads n) = true)
    (E : Env) : e.eval (Env.without D E) = e.eval E := by
  refine Expr.eval_congr e fun n hn => Env.lookup_without ?_ E
  cases hc : D.contains n with
  | false => rfl
  | true =>
    have := (List.all_eq_true.1 h) n (by simpa using hc)
    simp [hn] at this

/-- An expression whose names are all bound has a value: the IR has no trap. -/
theorem Expr.eval_isSome {vars : List String} {E : Env}
    (hv : ∀ v ∈ vars, (E.lookup v).isSome = true) :
    ∀ e : Expr, e.within vars = true → ∃ w, e.eval E = some w
  | .var n, h => by
    simp only [Expr.within] at h
    obtain ⟨⟨mu, w⟩, hw⟩ := Option.isSome_iff_exists.1 (hv n (by simpa using h))
    exact ⟨w, by simp [Expr.eval, hw]⟩
  | .lit v, _ => ⟨v, rfl⟩
  | .xor a b, h | .and a b, h | .or a b, h | .add a b, h | .sub a b, h | .mul a b, h | .rem a b, h
  | .div a b, h | .shlBy a b, h | .shrBy a b, h => by
    simp only [Expr.within, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Expr.eval_isSome hv a h.1
    obtain ⟨y, hy⟩ := Expr.eval_isSome hv b h.2
    simp [Expr.eval, hx, hy]
  | .not a, h | .shl a _, h | .shr a _, h | .rotl a _, h => by
    simp only [Expr.within] at h
    obtain ⟨x, hx⟩ := Expr.eval_isSome hv a h
    simp [Expr.eval, hx]
  | .select _ a b c d, h => by
    simp only [Expr.within, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Expr.eval_isSome hv a h.1.1.1
    obtain ⟨y, hy⟩ := Expr.eval_isSome hv b h.1.1.2
    obtain ⟨z, hz⟩ := Expr.eval_isSome hv c h.1.2
    obtain ⟨u, hu⟩ := Expr.eval_isSome hv d h.2
    simp [Expr.eval, hx, hy, hz, hu]

/-! ## Refinement: where the original runs, the pruned block runs alike -/

/-- A loop whose steps are simulated by the steps of another, through `f`. -/
theorem forRange_sim {α : Type} (step step' : Nat → α → Option α) (f : α → α)
    (h : ∀ k a b, step k a = some b → step' k (f a) = some (f b)) :
    ∀ (n : Nat) (a b : α), forRange step n a = some b → forRange step' n (f a) = some (f b)
  | 0, a, b, hb => by
    simp only [forRange_zero, Option.some.injEq] at hb ⊢
    rw [hb]
  | n + 1, a, b, hb => by
    rw [forRange_succ] at hb ⊢
    cases hm : forRange step n a with
    | none => rw [hm] at hb; cases hb
    | some c =>
      rw [hm, Option.bind_some] at hb
      rw [forRange_sim step step' f h n a c hm, Option.bind_some]
      exact h n c b hb

/-- A loop with an empty body changes nothing. -/
theorem forRange_loopIter_nil (i : String) : ∀ (n : Nat) (a : Env),
    forRange (loopIter i []) n a = some a
  | 0, _ => rfl
  | n + 1, a => by
    rw [forRange_succ, forRange_loopIter_nil i n a, Option.bind_some]
    simp only [loopIter, execStmts, Option.map_some]
    rw [show (i, false, BitVec.ofNat 32 n) :: a = [(i, false, BitVec.ofNat 32 n)] ++ a from rfl,
      Evidentc.dropScope_append a a _ rfl]

mutual
theorem Stmt.pruned_exec {D : List String} : ∀ (s : Stmt) (E F : Env), s.pruneOk D = true →
    s.exec E = some F → execStmts (Env.without D E) (s.pruned D) = some (Env.without D F)
  | .decl m e, E, F, hok, h => by
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, rfl⟩ := h
    simp only [Stmt.pruned]
    cases hm : D.contains m with
    | true => simp [execStmts, Env.without_cons_mem hm]
    | false =>
      simp only [Stmt.pruneOk, hm, Bool.false_or] at hok
      simp [execStmts, Stmt.exec, Expr.eval_without hok, hv, Env.without_cons_not hm]
  | .assign m e, E, F, hok, h => by
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨mu, old⟩, hl, h⟩ := h
    cases mu with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp only [Stmt.pruned]
      cases hm : D.contains m with
      | true => simp [execStmts, Env.set_without_mem hm]
      | false =>
        simp only [Stmt.pruneOk, hm, Bool.false_or] at hok
        simp [execStmts, Stmt.exec, Env.lookup_without hm, hl, Expr.eval_without hok, hw,
          Env.set_without_not hm]
  | .loop i c body, E, F, hok, h => by
    simp only [Stmt.pruneOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    rw [Stmt.exec_loop] at h
    have hsim := forRange_sim (loopIter i body) (loopIter i (pruneStmts D body)) (Env.without D)
      (fun k a b hab => by
        simp only [loopIter, Option.map_eq_some_iff] at hab ⊢
        obtain ⟨r, hr, rfl⟩ := hab
        refine ⟨Env.without D r, ?_, Env.dropScope_without (execStmts_ext body _ r hr)⟩
        have := pruneStmts_exec body _ r hok.2 hr
        rwa [Env.without_cons_not hok.1] at this) c E F h
    simp only [Stmt.pruned]
    split
    · next hb =>
      rw [hb, forRange_loopIter_nil] at hsim
      simp only [Option.some.injEq] at hsim
      simp [execStmts, hsim]
    · next b bs hb =>
      rw [hb] at hsim
      simp [execStmts, Stmt.exec_loop, hsim]

theorem pruneStmts_exec {D : List String} : ∀ (ss : List Stmt) (E F : Env), pruneOk D ss = true →
    execStmts E ss = some F → execStmts (Env.without D E) (pruneStmts D ss) = some (Env.without D F)
  | [], E, F, _, h => by
    simp only [execStmts, Option.some.injEq] at h
    subst h
    rfl
  | s :: ss, E, F, hok, h => by
    simp only [pruneOk, Bool.and_eq_true] at hok
    simp only [execStmts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨E', h1, h2⟩ := h
    simp only [pruneStmts]
    rw [execStmts_append, Stmt.pruned_exec s E E' hok.1 h1, Option.bind_some]
    exact pruneStmts_exec ss E' F hok.2 h2
end

/-! ## Totality under the scope check -/

/-- Every name of `vars` is bound, and every name of `muts` is bound to a mutable binding. -/
def Bound (vars muts : List String) (E : Env) : Prop :=
  (∀ v ∈ vars, (E.lookup v).isSome = true) ∧ ∀ m ∈ muts, ∃ w, E.lookup m = some (true, w)

theorem Env.lookup_set_flag (n : String) (w : BitVec 32) :
    ∀ (E : Env) (m : String) (mu : Bool) (v : BitVec 32), E.lookup m = some (mu, v) →
      ∃ v', (E.set n w).lookup m = some (mu, v')
  | [], _, _, _, h => by simp [Env.lookup] at h
  | (k, mu', u) :: E, m, mu, v, h => by
    simp only [Env.lookup] at h
    simp only [Env.set]
    by_cases hk : k = m
    · simp only [hk, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · exact ⟨w, by simp [Env.lookup, hk]⟩
      · exact ⟨u, by simp [Env.lookup, hk]⟩
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨v', hv'⟩ := Env.lookup_set_flag n w E m mu v h
      split
      · exact ⟨v, by simp [Env.lookup, hk, h]⟩
      · exact ⟨v', by simp [Env.lookup, hk, hv']⟩

theorem Env.Same.lookup_flag : ∀ {a b : Env}, Env.Same a b → ∀ (m : String) (mu : Bool)
    (v : BitVec 32), b.lookup m = some (mu, v) → ∃ v', a.lookup m = some (mu, v')
  | [], [], _, _, _, _, h => by simp [Env.lookup] at h
  | (k, mu1, w) :: a, (k', mu2, w') :: b, ⟨h1, h2, _, h4⟩, m, mu, v, h => by
    subst h1 h2
    simp only [Env.lookup] at h ⊢
    split
    · next hk =>
      simp only [hk, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w, rfl⟩
    · next hk =>
      simp only [hk, ↓reduceIte] at h
      exact Env.Same.lookup_flag h4 m mu v h
  | [], (_, _, _) :: _, h, _, _, _, _ | (_, _, _) :: _, [], h, _, _, _, _ => absurd h id

theorem Bound.of_flags {vars muts : List String} {E E' : Env}
    (h : ∀ m mu v, E.lookup m = some (mu, v) → ∃ v', E'.lookup m = some (mu, v'))
    (hb : Bound vars muts E) : Bound vars muts E' := by
  refine ⟨fun x hx => ?_, fun m hm => ?_⟩
  · obtain ⟨⟨mu, v⟩, hv⟩ := Option.isSome_iff_exists.1 (hb.1 x hx)
    obtain ⟨v', hv'⟩ := h x mu v hv
    simp [hv']
  · obtain ⟨w, hw⟩ := hb.2 m hm
    exact h m true w hw

theorem Bound.cons {vars muts : List String} {E : Env} (hb : Bound vars muts E) (n : String)
    (mu : Bool) (v : BitVec 32) :
    Bound (n :: vars) ((if mu then [n] else []) ++ muts.filter (· != n)) ((n, mu, v) :: E) := by
  refine ⟨fun x hx => ?_, fun m hm => ?_⟩
  · by_cases hxn : n = x
    · simp [Env.lookup, hxn]
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd rfl hxn
      · simpa [Env.lookup, hxn] using hb.1 x hx
  · by_cases hmn : n = m
    · subst hmn
      cases mu with
      | true => exact ⟨v, by simp [Env.lookup]⟩
      | false => simp at hm
    · have hm' : m ∈ muts := by
        have hm2 : m ∈ muts.filter (· != n) := by
          cases mu with
          | true =>
            simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons] at hm
            rcases hm with h | h
            · exact absurd h.symm hmn
            · exact h
          | false => simpa using hm
        exact (List.mem_filter.1 hm2).1
      obtain ⟨w, hw⟩ := hb.2 m hm'
      exact ⟨w, by simp [Env.lookup, hmn, hw]⟩

theorem Bound.mono_muts {vars muts muts' : List String} {E : Env} (hb : Bound vars muts E)
    (h : ∀ m ∈ muts', m ∈ muts) : Bound vars muts' E :=
  ⟨hb.1, fun m hm => hb.2 m (h m hm)⟩

/-- A loop whose every step runs and keeps an invariant runs. -/
theorem forRange_total {α : Type} (step : Nat → α → Option α) (P : α → Prop)
    (h : ∀ k a, P a → ∃ b, step k a = some b ∧ P b) :
    ∀ (n : Nat) (a : α), P a → ∃ b, forRange step n a = some b ∧ P b
  | 0, a, ha => ⟨a, rfl, ha⟩
  | n + 1, a, ha => by
    obtain ⟨b, hb, hpb⟩ := forRange_total step P h n a ha
    obtain ⟨c, hc, hpc⟩ := h n b hpb
    exact ⟨c, by rw [forRange_succ, hb, Option.bind_some, hc], hpc⟩

mutual
theorem Stmt.exec_total : ∀ (s : Stmt) (vars muts : List String) (E : Env),
    s.inScope vars muts = true → Bound vars muts E →
      ∃ F, s.exec E = some F ∧
        Bound (match s with | .decl n _ => n :: vars | _ => vars)
          (match s with | .decl n _ => n :: muts | _ => muts) F
  | .decl n e, vars, muts, E, hs, hb => by
    simp only [Stmt.inScope] at hs
    obtain ⟨w, hw⟩ := Expr.eval_isSome hb.1 e hs
    refine ⟨(n, true, w) :: E, by simp [Stmt.exec, hw], ?_⟩
    exact Bound.mono_muts (hb.cons n true w) (fun m hm => by
      by_cases hmn : m = n <;> simp_all)
  | .assign n e, vars, muts, E, hs, hb => by
    simp only [Stmt.inScope, Bool.and_eq_true] at hs
    obtain ⟨old, hold⟩ := hb.2 n (by simpa using hs.1)
    obtain ⟨w, hw⟩ := Expr.eval_isSome hb.1 e hs.2
    refine ⟨E.set n w, by simp [Stmt.exec, hold, hw], ?_⟩
    exact Bound.of_flags (Env.lookup_set_flag n w E) hb
  | .loop i c body, vars, muts, E, hs, hb => by
    simp only [Stmt.inScope] at hs
    rw [Stmt.exec_loop]
    refine forRange_total _ (Bound vars muts) (fun k a ha => ?_) c E hb
    have hb' := Bound.mono_muts (muts' := muts.filter (· != i)) (ha.cons i false (BitVec.ofNat 32 k))
      (fun m hm => by simpa using hm)
    obtain ⟨r, vs, hr, -, -⟩ := execStmts_total body (i :: vars) (muts.filter (· != i))
      (fun _ => true) _ hs hb'
    refine ⟨Evidentc.dropScope a r, by simp [loopIter, hr], ?_⟩
    exact Bound.of_flags (Env.Same.lookup_flag (Env.Ext.dropScope (execStmts_ext body _ r hr))) ha

theorem execStmts_total : ∀ (ss : List Stmt) (vars muts : List String) (after : List String → Bool)
    (E : Env), Ir.inScope vars muts after ss = true → Bound vars muts E →
      ∃ F vs, execStmts E ss = some F ∧ (∀ v ∈ vs, (F.lookup v).isSome = true) ∧ after vs = true
  | [], vars, _, _, E, hs, hb => ⟨E, vars, rfl, hb.1, hs⟩
  | s :: ss, vars, muts, after, E, hs, hb => by
    simp only [Ir.inScope, Bool.and_eq_true] at hs
    obtain ⟨F', h1, hb'⟩ := Stmt.exec_total s vars muts E hs.1 hb
    cases s with
    | decl n e =>
      obtain ⟨F, vs, h2, h3, h4⟩ := execStmts_total ss (n :: vars) (n :: muts) after F' hs.2 hb'
      exact ⟨F, vs, by simp [execStmts, h1, h2], h3, h4⟩
    | assign n e =>
      obtain ⟨F, vs, h2, h3, h4⟩ := execStmts_total ss vars muts after F' hs.2 hb'
      exact ⟨F, vs, by simp [execStmts, h1, h2], h3, h4⟩
    | loop i c body =>
      obtain ⟨F, vs, h2, h3, h4⟩ := execStmts_total ss vars muts after F' hs.2 hb'
      exact ⟨F, vs, by simp [execStmts, h1, h2], h3, h4⟩
end

theorem paramEnv_bound : ∀ (params : List String) (args : List (BitVec 32)),
    args.length = params.length → Bound params [] (paramEnv params args)
  | [], _, _ => ⟨by simp, by simp⟩
  | n :: params, a :: args, h => by
    have ih := paramEnv_bound params args (by simpa using h)
    refine ⟨fun v hv => ?_, by simp⟩
    by_cases hnv : n = v
    · simp [paramEnv, Env.lookup, hnv]
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact absurd rfl hnv
      · simpa [paramEnv, Env.lookup, hnv] using ih.1 v hv
  | _ :: _, [], h => by simp at h

theorem paramEnv_without {D : List String} : ∀ (params : List String) (args : List (BitVec 32)),
    params.all (fun n => !D.contains n) = true →
      Env.without D (paramEnv params args) = paramEnv params args
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: params, a :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    show Env.without D ((n, false, a) :: paramEnv params args) = _
    rw [Env.without_cons_not h.1, paramEnv_without params args h.2]
    rfl

/-- A program that passes the scope check has a value on every list of arguments of the right
length, if its parameters are distinct. -/
theorem Program.eval_isSome_of_scoped {p : Program} (h : p.Scoped) {args : List (BitVec 32)}
    (hp : p.params.Nodup ∧ args.length = p.params.length) : ∃ w, p.eval args = some w := by
  obtain ⟨F, vs, hF, hvs, hr⟩ := execStmts_total p.body p.params [] _ _ h
    (paramEnv_bound p.params args hp.2)
  obtain ⟨w, hw⟩ := Expr.eval_isSome hvs p.result hr
  exact ⟨w, by simp [Program.eval, hp, hF, hw]⟩

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, f a = some b) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨r, hr⟩ := mapM_isSome f l (fun x hx => h x (by simp [hx]))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

theorem mapM_congr {α β : Type} (f g : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a (by simp), mapM_congr f g l (fun x hx => h x (by simp [hx]))]

theorem ArrayProgram.eval_isSome_of_scoped {p : ArrayProgram} (h : p.Scoped)
    {args : List (BitVec 32)} (hp : p.params.Nodup ∧ args.length = p.params.length) :
    ∃ ws, p.eval args = some ws := by
  obtain ⟨F, vs, hF, hvs, hr⟩ := execStmts_total p.body p.params [] _ _ h
    (paramEnv_bound p.params args hp.2)
  obtain ⟨ws, hws⟩ := mapM_isSome (fun e => e.eval F) p.results
    (fun e he => Expr.eval_isSome hvs e (List.all_eq_true.1 hr e he))
  exact ⟨ws, by simp [ArrayProgram.eval, hp, hF, hws]⟩

/-! ## The programs -/

/-- **Refinement**, on every program: where the original program has a value, the program
without a dead set has the same value. -/
theorem Program.pruneWith_eval_of_some {D : List String} {p : Program} (hD : p.pruneOk D = true)
    {args : List (BitVec 32)} {w : BitVec 32} (h : p.eval args = some w) :
    (p.pruneWith D).eval args = some w := by
  simp only [Program.pruneOk, Bool.and_eq_true] at hD
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · simp only [Program.eval, Program.pruneWith, hp, and_self, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h ⊢
    obtain ⟨F, hF, hw⟩ := h
    have := pruneStmts_exec p.body _ F hD.1.2 hF
    rw [paramEnv_without _ _ hD.1.1] at this
    simp [this, Expr.eval_without hD.2, hw]
  · simp [Program.eval, hp] at h

theorem ArrayProgram.pruneWith_eval_of_some {D : List String} {p : ArrayProgram}
    (hD : p.pruneOk D = true) {args : List (BitVec 32)} {ws : List (BitVec 32)}
    (h : p.eval args = some ws) : (p.pruneWith D).eval args = some ws := by
  simp only [ArrayProgram.pruneOk, Bool.and_eq_true] at hD
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · simp only [ArrayProgram.eval, ArrayProgram.pruneWith, hp, and_self, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨F, hF, hw⟩ := h
    have := pruneStmts_exec p.body _ F hD.1.2 hF
    rw [paramEnv_without _ _ hD.1.1] at this
    refine ⟨_, this, ?_⟩
    rw [mapM_congr (fun x => Expr.eval (Env.without D F) x) (fun e => e.eval F) p.results
      (fun e he => Expr.eval_without (by
      simp only [List.all_eq_true] at hD ⊢
      intro n hn
      exact hD.2 n hn e he) F)]
    exact hw
  · simp [ArrayProgram.eval, hp] at h

/-- **Exactness** under the scope check (part of `Program.checked`): removing a dead set keeps the
value of the program on every list of arguments. -/
theorem Program.pruneWith_eval {D : List String} {p : Program} (hD : p.pruneOk D = true)
    (hs : p.Scoped) (args : List (BitVec 32)) : (p.pruneWith D).eval args = p.eval args := by
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · obtain ⟨w, hw⟩ := Program.eval_isSome_of_scoped hs hp
    rw [hw, Program.pruneWith_eval_of_some hD hw]
  · simp [Program.eval, Program.pruneWith, hp]

theorem ArrayProgram.pruneWith_eval {D : List String} {p : ArrayProgram} (hD : p.pruneOk D = true)
    (hs : p.Scoped) (args : List (BitVec 32)) : (p.pruneWith D).eval args = p.eval args := by
  by_cases hp : p.params.Nodup ∧ args.length = p.params.length
  · obtain ⟨w, hw⟩ := ArrayProgram.eval_isSome_of_scoped hs hp
    rw [hw, ArrayProgram.pruneWith_eval_of_some hD hw]
  · simp [ArrayProgram.eval, ArrayProgram.pruneWith, hp]

theorem pruneOk_nil : ∀ ss : List Stmt, pruneOk [] ss = true
  | [] => rfl
  | .decl _ _ :: ss | .assign _ _ :: ss => by simp [pruneOk, Stmt.pruneOk, pruneOk_nil ss]
  | .loop _ _ body :: ss => by simp [pruneOk, Stmt.pruneOk, pruneOk_nil body, pruneOk_nil ss]

theorem deadNames_ok {keep : List String} {obs : String → Bool} {ss : List Stmt} :
    pruneOk (deadNames keep obs ss) ss = true ∧
      (deadNames keep obs ss).all (fun n => !keep.contains n && !obs n) = true := by
  unfold deadNames
  dsimp only
  split
  · next h => simpa using h
  · exact ⟨pruneOk_nil ss, rfl⟩

theorem Program.dead_ok (p : Program) : p.pruneOk p.dead = true := by
  obtain ⟨h1, h2⟩ := deadNames_ok (keep := p.params) (obs := p.result.reads) (ss := p.body)
  simp only [Program.pruneOk, Program.dead, h1, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at h2 ⊢
  refine ⟨fun n hn => ?_, fun n hn => (h2 n hn).2⟩
  cases hc : (deadNames p.params p.result.reads p.body).contains n with
  | false => rfl
  | true =>
    have := (h2 n (by simpa using hc)).1
    simp [hn] at this

theorem ArrayProgram.dead_ok (p : ArrayProgram) : p.pruneOk p.dead = true := by
  obtain ⟨h1, h2⟩ := deadNames_ok (keep := p.params) (obs := fun n => p.results.any (·.reads n))
    (ss := p.body)
  simp only [ArrayProgram.pruneOk, ArrayProgram.dead, h1, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true', List.any_eq_false] at h2 ⊢
  refine ⟨fun n hn => ?_, fun n hn r hr => by simpa using (h2 n hn).2 r hr⟩
  cases hc : (deadNames p.params (fun n => p.results.any (·.reads n)) p.body).contains n with
  | false => rfl
  | true =>
    have := (h2 n (by simpa using hc)).1
    simp [hn] at this

/-- `Program.prune` keeps the value of every program that passes the scope check, on every list
of arguments. -/
theorem Program.prune_eval {p : Program} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.prune.eval args = p.eval args :=
  Program.pruneWith_eval p.dead_ok hs args

/-- `Program.prune` keeps the value of every checked program. -/
theorem Program.prune_eval_of_checked {p : Program} (h : p.checked = true) (args : List (BitVec 32)) :
    p.prune.eval args = p.eval args :=
  Program.prune_eval (Program.scoped_of_checked h) args

theorem ArrayProgram.prune_eval {p : ArrayProgram} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.prune.eval args = p.eval args :=
  ArrayProgram.pruneWith_eval p.dead_ok hs args

theorem ArrayProgram.prune_eval_of_checked {p : ArrayProgram} (h : p.checked = true)
    (args : List (BitVec 32)) : p.prune.eval args = p.eval args :=
  ArrayProgram.prune_eval (ArrayProgram.scoped_of_checked h) args

/-- On every program, `Program.prune` refines: a value of the original is kept. -/
theorem Program.prune_eval_of_some {p : Program} {args : List (BitVec 32)} {w : BitVec 32}
    (h : p.eval args = some w) : p.prune.eval args = some w :=
  Program.pruneWith_eval_of_some p.dead_ok h

theorem ArrayProgram.prune_eval_of_some {p : ArrayProgram} {args : List (BitVec 32)}
    {ws : List (BitVec 32)} (h : p.eval args = some ws) : p.prune.eval args = some ws :=
  ArrayProgram.pruneWith_eval_of_some p.dead_ok h

/-! ## Cost: the number of statements -/

theorem stmtsSize_append : ∀ (a b : List Stmt), stmtsSize (a ++ b) = stmtsSize a + stmtsSize b
  | [], _ => by simp [stmtsSize]
  | s :: a, b => by simp [stmtsSize, stmtsSize_append a b, Nat.add_assoc]

mutual
theorem Stmt.size_pruned (D : List String) : ∀ s : Stmt, stmtsSize (s.pruned D) ≤ s.size
  | .decl m e | .assign m e => by
    simp only [Stmt.pruned]
    split <;> simp [stmtsSize, Stmt.size]
  | .loop i c body => by
    have := stmtsSize_pruneStmts D body
    simp only [Stmt.pruned]
    split
    · simp [stmtsSize]
    · next b bs hb =>
      rw [hb] at this
      simp only [stmtsSize, Stmt.size] at this ⊢
      omega

theorem stmtsSize_pruneStmts (D : List String) : ∀ ss : List Stmt,
    stmtsSize (pruneStmts D ss) ≤ stmtsSize ss
  | [] => Nat.le_refl _
  | s :: ss => by
    simp only [pruneStmts, stmtsSize_append, stmtsSize]
    have := Stmt.size_pruned D s
    have := stmtsSize_pruneStmts D ss
    omega
end

mutual
/-- A statement that declares a name of `D` loses at least one statement. -/
theorem Stmt.size_pruned_lt (D : List String) : ∀ s : Stmt,
    (s.declNames.any D.contains) = true → (s.counters.any D.contains) = false →
      stmtsSize (s.pruned D) < s.size
  | .decl m e, h, _ => by
    simp only [Stmt.declNames, List.any_cons, List.any_nil, Bool.or_false] at h
    have hm : m ∈ D := by simpa using h
    simp [Stmt.pruned, hm, stmtsSize, Stmt.size]
  | .assign m e, h, _ => by simp [Stmt.declNames] at h
  | .loop i c body, h, hc => by
    simp only [Stmt.counters, List.any_cons, Bool.or_eq_false_iff] at hc
    simp only [Stmt.declNames, List.any_cons, hc.1, Bool.false_or] at h
    have := stmtsSize_pruneStmts_lt D body h hc.2
    simp only [Stmt.pruned]
    split
    · simp only [stmtsSize, Stmt.size]
      omega
    · next b bs hb =>
      rw [hb] at this
      simp only [stmtsSize, Stmt.size] at this ⊢
      omega

theorem stmtsSize_pruneStmts_lt (D : List String) : ∀ ss : List Stmt,
    ((declNames ss).any D.contains) = true → ((counters ss).any D.contains) = false →
      stmtsSize (pruneStmts D ss) < stmtsSize ss
  | [], h, _ => by simp [declNames] at h
  | s :: ss, h, hc => by
    simp only [counters, List.any_append, Bool.or_eq_false_iff] at hc
    have hd : declNames (s :: ss) = s.declNames ++ declNames ss := by
      cases s <;> simp [declNames, Stmt.declNames]
    rw [hd, List.any_append] at h
    simp only [pruneStmts, stmtsSize_append, stmtsSize]
    cases hs : s.declNames.any D.contains with
    | true =>
      have := Stmt.size_pruned_lt D s hs hc.1
      have := stmtsSize_pruneStmts D ss
      omega
    | false =>
      rw [hs, Bool.false_or] at h
      have := Stmt.size_pruned D s
      have := stmtsSize_pruneStmts_lt D ss h hc.2
      omega
end

/-- **Cost.** `Program.prune` never adds a statement. -/
theorem Program.size_prune (p : Program) : stmtsSize p.prune.body ≤ stmtsSize p.body :=
  stmtsSize_pruneStmts _ _

theorem ArrayProgram.size_prune (p : ArrayProgram) : stmtsSize p.prune.body ≤ stmtsSize p.body :=
  stmtsSize_pruneStmts _ _

theorem shrinkDead_sub (ss : List Stmt) : ∀ (k : Nat) (D : List String), ∀ n ∈ shrinkDead ss k D, n ∈ D
  | 0, _, _, h => h
  | k + 1, D, n, h => by
    simp only [shrinkDead] at h
    split at h
    · exact h
    · exact (List.mem_filter.1 (shrinkDead_sub ss k _ n h)).1

/-- The names of `deadNames` are declared by the block and none is a loop counter. -/
theorem deadNames_sub {keep : List String} {obs : String → Bool} {ss : List Stmt} :
    ∀ n ∈ deadNames keep obs ss, n ∈ declNames ss ∧ n ∉ counters ss := by
  intro n hn
  unfold deadNames at hn
  dsimp only at hn
  split at hn
  · have := (List.mem_filter.1 (List.mem_eraseDups.1 (shrinkDead_sub ss _ _ n hn)))
    simp at this
    exact ⟨this.1, this.2.1.2⟩
  · simp at hn

theorem lt_of_dead_ne_nil {ss : List Stmt} {D : List String} (hD : D ≠ [])
    (hsub : ∀ n ∈ D, n ∈ declNames ss ∧ n ∉ counters ss) :
    stmtsSize (pruneStmts D ss) < stmtsSize ss := by
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil D hD
  refine stmtsSize_pruneStmts_lt D ss ?_ ?_
  · exact List.any_eq_true.2 ⟨n, (hsub n hn).1, by simpa using hn⟩
  · refine List.any_eq_false.2 fun m hm hc => ?_
    have := (hsub m (by simpa using hc)).2
    exact this hm

/-- **Cost.** When the dead set is not empty, `Program.prune` removes at least one statement. -/
theorem Program.size_prune_lt (p : Program) (h : p.dead ≠ []) :
    stmtsSize p.prune.body < stmtsSize p.body :=
  lt_of_dead_ne_nil h fun _ hn => deadNames_sub _ hn

theorem ArrayProgram.size_prune_lt (p : ArrayProgram) (h : p.dead ≠ []) :
    stmtsSize p.prune.body < stmtsSize p.body :=
  lt_of_dead_ne_nil h fun _ hn => deadNames_sub _ hn

/-! ## Removing only work that cannot fail in the targets (`pruneSafe`)

`prune` removes a dead `a / 0`, which the Rust AST semantics gives no value (negative result (e)
in `Evidentc/Ir/Prune/RESEARCH.md`). `pruneSafe` removes a variable only if every declaration and
every assignment of it, at every depth, has an expression that is `Expr.checked`
(`Stmt.safeToRemove`): the rule that the lowering theorems use. A name that fails the rule is
treated as observed, so `deadNames` keeps it and every name it reads. -/

mutual
/-- Every declaration and every assignment of `n` in the statement, at every depth, has an
`Expr.checked` expression. -/
def Stmt.safeToRemove (n : String) : Stmt → Bool
  | .decl m e | .assign m e => m != n || e.checked
  | .loop _ _ body => safeToRemove n body

/-- `Stmt.safeToRemove` of every statement. -/
def safeToRemove (n : String) : List Stmt → Bool
  | [] => true
  | s :: ss => s.safeToRemove n && safeToRemove n ss
end

/-- `deadNames`, with every name that is not `safeToRemove` counted as observed. -/
def deadNamesSafe (keep : List String) (obs : String → Bool) (ss : List Stmt) : List String :=
  deadNames keep (fun n => obs n || !safeToRemove n ss) ss

def Program.deadSafe (p : Program) : List String :=
  deadNamesSafe p.params p.result.reads p.body

/-- The program without its dead variables whose every removed expression is checked. -/
def Program.pruneSafe (p : Program) : Program := p.pruneWith p.deadSafe

def ArrayProgram.deadSafe (p : ArrayProgram) : List String :=
  deadNamesSafe p.params (fun n => p.results.any (·.reads n)) p.body

def ArrayProgram.pruneSafe (p : ArrayProgram) : ArrayProgram := p.pruneWith p.deadSafe

/-- The names that `deadNamesSafe` returns are a dead set that is safe to remove. -/
theorem deadNamesSafe_ok {keep : List String} {obs : String → Bool} {ss : List Stmt} :
    pruneOk (deadNamesSafe keep obs ss) ss = true ∧
      ∀ n ∈ deadNamesSafe keep obs ss, !keep.contains n ∧ !obs n ∧ safeToRemove n ss := by
  obtain ⟨h1, h2⟩ := deadNames_ok (keep := keep) (obs := fun n => obs n || !safeToRemove n ss)
    (ss := ss)
  refine ⟨h1, fun n hn => ?_⟩
  have := (List.all_eq_true.1 h2) n hn
  simp only [Bool.not_or, Bool.not_not, Bool.and_eq_true] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem Program.deadSafe_ok (p : Program) : p.pruneOk p.deadSafe = true := by
  obtain ⟨h1, h2⟩ := deadNamesSafe_ok (keep := p.params) (obs := p.result.reads) (ss := p.body)
  simp only [Program.pruneOk, Program.deadSafe, h1, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true'] at h2 ⊢
  refine ⟨fun n hn => ?_, fun n hn => by simpa using (h2 n hn).2.1⟩
  cases hc : (deadNamesSafe p.params p.result.reads p.body).contains n with
  | false => rfl
  | true =>
    have := (h2 n (by simpa using hc)).1
    simp [hn] at this

theorem ArrayProgram.deadSafe_ok (p : ArrayProgram) : p.pruneOk p.deadSafe = true := by
  obtain ⟨h1, h2⟩ := deadNamesSafe_ok (keep := p.params)
    (obs := fun n => p.results.any (·.reads n)) (ss := p.body)
  simp only [ArrayProgram.pruneOk, ArrayProgram.deadSafe, h1, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, Bool.not_eq_true'] at h2 ⊢
  refine ⟨fun n hn => ?_, fun n hn r hr => ?_⟩
  · cases hc : (deadNamesSafe p.params (fun n => p.results.any (·.reads n)) p.body).contains n with
    | false => rfl
    | true =>
      have := (h2 n (by simpa using hc)).1
      simp [hn] at this
  · have := (h2 n hn).2.1
    simp only [List.any_eq_false] at this
    simpa using this r hr

/-- **Side condition.** Every name that `Program.pruneSafe` removes is `safeToRemove`. -/
theorem Program.deadSafe_safe (p : Program) : ∀ n ∈ p.deadSafe, safeToRemove n p.body = true :=
  fun _ hn => (deadNamesSafe_ok.2 _ hn).2.2

theorem ArrayProgram.deadSafe_safe (p : ArrayProgram) :
    ∀ n ∈ p.deadSafe, safeToRemove n p.body = true :=
  fun _ hn => (deadNamesSafe_ok.2 _ hn).2.2

/-- A removed expression has a value in the Rust and WGSL AST semantics wherever its names are
bound, the IR's value: `Ir.Expr.toRust_eval`, `Ir.Expr.toWgsl_eval`, `Expr.eval_isSome`. -/
theorem Expr.checked_targets_isSome {vars : List String} {E : Env}
    (hv : ∀ v ∈ vars, (E.lookup v).isSome = true) {e : Expr} (hc : e.checked = true)
    (hw : e.within vars = true) :
    ∃ w, e.eval E = some w ∧ Rust.Expr.eval E e.toRust = some w ∧
      Wgsl.Expr.eval E e.toWgsl = some w := by
  obtain ⟨w, h⟩ := Expr.eval_isSome hv e hw
  exact ⟨w, h, by rw [Ir.Expr.toRust_eval E e hc, h], by rw [Ir.Expr.toWgsl_eval E e hc, h]⟩

mutual
/-- In a block of checked statements, every name is safe to remove. -/
theorem Stmt.safeToRemove_of_checked (n : String) :
    ∀ s : Stmt, s.checked = true → s.safeToRemove n = true
  | .decl _ e, h | .assign _ e, h => by
    simp only [Stmt.checked] at h
    simp [Stmt.safeToRemove, h]
  | .loop _ _ body, h => by
    simp only [Stmt.checked, Bool.and_eq_true] at h
    exact safeToRemove_of_checked n body h.2

theorem safeToRemove_of_checked (n : String) :
    ∀ ss : List Stmt, stmtsChecked ss = true → safeToRemove n ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsChecked, Bool.and_eq_true] at h
    simp [safeToRemove, Stmt.safeToRemove_of_checked n s h.1, safeToRemove_of_checked n ss h.2]
end

/-- On a block whose statements are all checked, the safe dead set is the dead set. -/
theorem deadNamesSafe_of_checked {keep : List String} {obs : String → Bool} {ss : List Stmt}
    (h : stmtsChecked ss = true) : deadNamesSafe keep obs ss = deadNames keep obs ss := by
  unfold deadNamesSafe
  congr 1
  funext n
  simp [safeToRemove_of_checked n ss h]

/-- **Checked programs.** `pruneSafe` removes exactly what `prune` removes when the statements
are all checked (part of `Program.checked`). -/
theorem Program.pruneSafe_of_checked {p : Program} (h : stmtsChecked p.body = true) :
    p.deadSafe = p.dead ∧ p.pruneSafe = p.prune := by
  have : p.deadSafe = p.dead := deadNamesSafe_of_checked h
  exact ⟨this, by simp only [Program.pruneSafe, Program.prune, this]⟩

theorem ArrayProgram.pruneSafe_of_checked {p : ArrayProgram} (h : stmtsChecked p.body = true) :
    p.deadSafe = p.dead ∧ p.pruneSafe = p.prune := by
  have : p.deadSafe = p.dead := deadNamesSafe_of_checked h
  exact ⟨this, by simp only [ArrayProgram.pruneSafe, ArrayProgram.prune, this]⟩

/-- `pruneSafe` keeps the value of every program that passes the scope check. -/
theorem Program.pruneSafe_eval {p : Program} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.pruneSafe.eval args = p.eval args :=
  Program.pruneWith_eval p.deadSafe_ok hs args

theorem ArrayProgram.pruneSafe_eval {p : ArrayProgram} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.pruneSafe.eval args = p.eval args :=
  ArrayProgram.pruneWith_eval p.deadSafe_ok hs args

/-- On every program, `pruneSafe` refines: a value of the original is kept. -/
theorem Program.pruneSafe_eval_of_some {p : Program} {args : List (BitVec 32)} {w : BitVec 32}
    (h : p.eval args = some w) : p.pruneSafe.eval args = some w :=
  Program.pruneWith_eval_of_some p.deadSafe_ok h

theorem ArrayProgram.pruneSafe_eval_of_some {p : ArrayProgram} {args : List (BitVec 32)}
    {ws : List (BitVec 32)} (h : p.eval args = some ws) : p.pruneSafe.eval args = some ws :=
  ArrayProgram.pruneWith_eval_of_some p.deadSafe_ok h

theorem Program.size_pruneSafe (p : Program) : stmtsSize p.pruneSafe.body ≤ stmtsSize p.body :=
  stmtsSize_pruneStmts _ _

theorem ArrayProgram.size_pruneSafe (p : ArrayProgram) :
    stmtsSize p.pruneSafe.body ≤ stmtsSize p.body :=
  stmtsSize_pruneStmts _ _

theorem Program.size_pruneSafe_lt (p : Program) (h : p.deadSafe ≠ []) :
    stmtsSize p.pruneSafe.body < stmtsSize p.body :=
  lt_of_dead_ne_nil h fun _ hn => deadNames_sub _ hn

theorem ArrayProgram.size_pruneSafe_lt (p : ArrayProgram) (h : p.deadSafe ≠ []) :
    stmtsSize p.pruneSafe.body < stmtsSize p.body :=
  lt_of_dead_ne_nil h fun _ hn => deadNames_sub _ hn

/-! ## Fourth round: the removed expressions in the execution

`Runs E ss F t`: while the block `ss` runs from `E`, the statement `t` starts in the environment
`F`. It follows `Stmt.exec`: the statements before `t` have run (`next`), and a statement inside a
loop starts in an iteration `k` below the count, after the first `k` iterations have run, with the
counter bound to `k` (`inLoop`, the environment of `loopIter`). Under the scope check, every
statement that the execution starts reads only bound names (`Runs.inScope`), so every expression
that `pruneSafe` removes has, where it would have run, the IR's value in the Rust and WGSL AST
semantics (`Program.deadSafe_runs_isSome`, `ArrayProgram.deadSafe_runs_isSome`). -/

/-- While the block runs from the first environment, the statement starts in the second. -/
inductive Runs : Env → List Stmt → Env → Stmt → Prop
  | here {E : Env} {s : Stmt} {ss : List Stmt} : Runs E (s :: ss) E s
  | next {E E' F : Env} {s t : Stmt} {ss : List Stmt} :
      s.exec E = some E' → Runs E' ss F t → Runs E (s :: ss) F t
  | inLoop {E a F : Env} {i : String} {c k : Nat} {body ss : List Stmt} {t : Stmt} :
      k < c → forRange (loopIter i body) k E = some a →
      Runs ((i, false, BitVec.ofNat 32 k) :: a) body F t → Runs E (.loop i c body :: ss) F t

/-- An invariant of every step holds after the loop. -/
theorem forRange_inv {α : Type} (step : Nat → α → Option α) (P : α → Prop)
    (h : ∀ k a b, P a → step k a = some b → P b) :
    ∀ (n : Nat) (a b : α), P a → forRange step n a = some b → P b
  | 0, a, b, ha, hb => by
    simp only [forRange_zero, Option.some.injEq] at hb
    exact hb ▸ ha
  | n + 1, a, b, ha, hb => by
    rw [forRange_succ] at hb
    cases hm : forRange step n a with
    | none => rw [hm] at hb; cases hb
    | some c =>
      rw [hm, Option.bind_some] at hb
      exact h n c b (forRange_inv step P h n a c ha hm) hb

/-- An iteration of a loop keeps the names bound before it. -/
theorem loopIter_bound {i : String} {body : List Stmt} {vars muts : List String} :
    ∀ k a b, Bound vars muts a → loopIter i body k a = some b → Bound vars muts b := by
  intro k a b ha hab
  simp only [loopIter, Option.map_eq_some_iff] at hab
  obtain ⟨r, hr, rfl⟩ := hab
  exact Bound.of_flags (Env.Same.lookup_flag (Env.Ext.dropScope (execStmts_ext body _ r hr))) ha

/-- Under the scope check, every statement that the execution starts is in scope where it
starts: the names it reads are bound there, including the counters of the enclosing loops. -/
theorem Runs.inScope {E F : Env} {ss : List Stmt} {t : Stmt} (h : Runs E ss F t) :
    ∀ {vars muts : List String} {after : List String → Bool}, Ir.inScope vars muts after ss = true →
      Bound vars muts E → ∃ vars' muts', t.inScope vars' muts' = true ∧ Bound vars' muts' F := by
  induction h with
  | here =>
    intro vars muts after hs hb
    simp only [Ir.inScope, Bool.and_eq_true] at hs
    exact ⟨vars, muts, hs.1, hb⟩
  | @next E E' F s t ss hE _ ih =>
    intro vars muts after hs hb
    simp only [Ir.inScope, Bool.and_eq_true] at hs
    obtain ⟨F', h1, hb'⟩ := Stmt.exec_total s vars muts E hs.1 hb
    rw [hE, Option.some.injEq] at h1
    subst h1
    cases s with
    | decl n e => exact ih hs.2 hb'
    | assign n e => exact ih hs.2 hb'
    | loop i c body => exact ih hs.2 hb'
  | @inLoop E a F i c k body ss t _ hk _ ih =>
    intro vars muts after hs hb
    simp only [Ir.inScope, Stmt.inScope, Bool.and_eq_true] at hs
    have ha := forRange_inv _ (Bound vars muts) loopIter_bound k E a hb hk
    exact ih hs.1 (Bound.mono_muts (ha.cons i false (BitVec.ofNat 32 k)) (fun m hm => by simpa using hm))

/-- A statement that the execution starts is a statement of the block, at some depth. -/
theorem Runs.safeToRemove {n : String} {E F : Env} {ss : List Stmt} {t : Stmt} (h : Runs E ss F t) :
    Ir.safeToRemove n ss = true → t.safeToRemove n = true := by
  induction h with
  | here =>
    intro hs
    simp only [Ir.safeToRemove, Bool.and_eq_true] at hs
    exact hs.1
  | next _ _ ih =>
    intro hs
    simp only [Ir.safeToRemove, Bool.and_eq_true] at hs
    exact ih hs.2
  | inLoop _ _ _ ih =>
    intro hs
    simp only [Ir.safeToRemove, Stmt.safeToRemove, Bool.and_eq_true] at hs
    exact ih hs.1

/-- **Completeness of `Runs`, by blocks.** Where `Runs` reaches a statement from the environment
after a prefix has run, it reaches it from before the prefix. -/
theorem Runs.append {E' F : Env} {t : Stmt} {rest : List Stmt} (h : Runs E' rest F t) :
    ∀ (pre : List Stmt) (E : Env), execStmts E pre = some E' → Runs E (pre ++ rest) F t
  | [], E, hE => by
    simp only [execStmts, Option.some.injEq] at hE
    subst hE
    exact h
  | s :: pre, E, hE => by
    simp only [execStmts, Option.bind_eq_bind, Option.bind_eq_some_iff] at hE
    obtain ⟨E1, h1, h2⟩ := hE
    exact .next h1 (Runs.append h pre E1 h2)

/-- **Completeness of `Runs`, top level.** If a prefix of the block runs from `E` to `F`, the
statement after it starts in `F`. -/
theorem Runs.of_execStmts {E F : Env} {pre post : List Stmt} {t : Stmt}
    (h : execStmts E pre = some F) : Runs E (pre ++ t :: post) F t :=
  Runs.append .here pre E h

/-- **Completeness of `Runs`, in a loop.** If the first `k` iterations run from `E` to `a`,
`k` is below the count, and a prefix of the body runs from `a` with the counter bound to `k` to
`F`, the statement after it starts in `F`. -/
theorem Runs.of_loop {E a F : Env} {i : String} {c k : Nat} {pre post ss : List Stmt} {t : Stmt}
    (hk : k < c) (ha : forRange (loopIter i (pre ++ t :: post)) k E = some a)
    (h : execStmts ((i, false, BitVec.ofNat 32 k) :: a) pre = some F) :
    Runs E (.loop i c (pre ++ t :: post) :: ss) F t :=
  .inLoop hk ha (Runs.of_execStmts h)

/-- In a block in scope, a declaration or assignment of a name that is `safeToRemove` has, in
every environment where the execution starts it, the IR's value in the Rust and WGSL AST
semantics. -/
theorem Runs.removed_targets_isSome {E F : Env} {ss : List Stmt} {t : Stmt}
    {vars muts : List String} {after : List String → Bool} (hs : Ir.inScope vars muts after ss = true)
    (hb : Bound vars muts E) (h : Runs E ss F t) {n : String} (hn : Ir.safeToRemove n ss = true)
    {e : Expr} (ht : t = .decl n e ∨ t = .assign n e) :
    ∃ w, e.eval F = some w ∧ Rust.Expr.eval F e.toRust = some w ∧
      Wgsl.Expr.eval F e.toWgsl = some w := by
  obtain ⟨vars', muts', hin, hb'⟩ := h.inScope hs hb
  have hsafe := h.safeToRemove hn
  have hc : e.checked = true ∧ e.within vars' = true := by
    rcases ht with rfl | rfl <;>
      simp only [Stmt.safeToRemove, Stmt.inScope, bne_self_eq_false, Bool.false_or,
        Bool.and_eq_true] at hsafe hin
    · exact ⟨hsafe, hin⟩
    · exact ⟨hsafe, hin.2⟩
  exact Expr.checked_targets_isSome hb'.1 hc.1 hc.2

/-- **The removed expressions, where they would have run.** For a program that passes the scope
check and a list of arguments of the right length, every declaration or assignment of a name that
`pruneSafe` removes has, in every environment where the original program's execution starts it
(inside loops too, with the counters bound), a value in the IR, and its Rust and WGSL lowerings
have that value there. -/
theorem Program.deadSafe_runs_isSome {p : Program} (hs : p.Scoped) {args : List (BitVec 32)}
    (hp : args.length = p.params.length) {F : Env} {t : Stmt}
    (h : Runs (paramEnv p.params args) p.body F t) {n : String} (hn : n ∈ p.deadSafe) {e : Expr}
    (ht : t = .decl n e ∨ t = .assign n e) :
    ∃ w, e.eval F = some w ∧ Rust.Expr.eval F e.toRust = some w ∧
      Wgsl.Expr.eval F e.toWgsl = some w :=
  Runs.removed_targets_isSome hs (paramEnv_bound p.params args hp) h (p.deadSafe_safe n hn) ht

theorem ArrayProgram.deadSafe_runs_isSome {p : ArrayProgram} (hs : p.Scoped)
    {args : List (BitVec 32)} (hp : args.length = p.params.length) {F : Env} {t : Stmt}
    (h : Runs (paramEnv p.params args) p.body F t) {n : String} (hn : n ∈ p.deadSafe) {e : Expr}
    (ht : t = .decl n e ∨ t = .assign n e) :
    ∃ w, e.eval F = some w ∧ Rust.Expr.eval F e.toRust = some w ∧
      Wgsl.Expr.eval F e.toWgsl = some w :=
  Runs.removed_targets_isSome hs (paramEnv_bound p.params args hp) h (p.deadSafe_safe n hn) ht

/-! ## Fourth round: refusing to remove a loop whose count is rejected (`pruneSafe'`)

`pruneStmts` removes a loop whose body becomes empty without looking at its count, so `pruneSafe`
can turn a loop whose count `Stmt.checked` rejects into nothing. `pruneSafe'` removes nothing from
a body with such a loop at any depth, and is `pruneSafe` otherwise. The count rule is that of
`Stmt.checked`, applied to the loop with an empty body (`Stmt.checked_loop_nil`). -/

mutual
/-- Every loop of the statement, at every depth, has a count that `Stmt.checked` accepts. -/
def Stmt.countsChecked : Stmt → Bool
  | .decl .. | .assign .. => true
  | .loop i c body => (Stmt.loop i c []).checked && countsChecked body

/-- `Stmt.countsChecked` of every statement. -/
def countsChecked : List Stmt → Bool
  | [] => true
  | s :: ss => s.countsChecked && countsChecked ss
end

/-- On a loop with an empty body, `Stmt.checked` is its count rule. -/
theorem Stmt.checked_loop_nil (i : String) (c : Nat) :
    (Stmt.loop i c []).checked = decide (c < 2 ^ 32) := by
  simp [Stmt.checked, Ir.declNames, stmtsChecked]

mutual
theorem Stmt.countsChecked_of_checked : ∀ s : Stmt, s.checked = true → s.countsChecked = true
  | .decl .., _ | .assign .., _ => rfl
  | .loop i c body, h => by
    simp only [Stmt.checked, Bool.and_eq_true] at h
    simp only [Stmt.countsChecked, Stmt.checked_loop_nil, h.1.1, countsChecked_of_checked body h.2,
      Bool.and_self]

/-- In a block of checked statements, every count is accepted. -/
theorem countsChecked_of_checked : ∀ ss : List Stmt, stmtsChecked ss = true → countsChecked ss = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [stmtsChecked, Bool.and_eq_true] at h
    simp [countsChecked, Stmt.countsChecked_of_checked s h.1, countsChecked_of_checked ss h.2]
end

/-- `pruneSafe`, unless a loop of the body has a count that `Stmt.checked` rejects. -/
def Program.pruneSafe' (p : Program) : Program := if countsChecked p.body then p.pruneSafe else p

def ArrayProgram.pruneSafe' (p : ArrayProgram) : ArrayProgram :=
  if countsChecked p.body then p.pruneSafe else p

theorem Program.pruneSafe'_of_counts {p : Program} (h : countsChecked p.body = true) :
    p.pruneSafe' = p.pruneSafe := by simp [Program.pruneSafe', h]

theorem ArrayProgram.pruneSafe'_of_counts {p : ArrayProgram} (h : countsChecked p.body = true) :
    p.pruneSafe' = p.pruneSafe := by simp [ArrayProgram.pruneSafe', h]

/-- A program with a rejected count is left unchanged, and it is not checked. -/
theorem Program.pruneSafe'_of_not_counts {p : Program} (h : countsChecked p.body = false) :
    p.pruneSafe' = p ∧ p.pruneSafe'.checked = false := by
  have he : p.pruneSafe' = p := by simp [Program.pruneSafe', h]
  refine ⟨he, ?_⟩
  rw [he]
  cases hc : p.checked with
  | false => rfl
  | true =>
    have := countsChecked_of_checked _ (Program.checked_parts hc).1
    rw [h] at this
    cases this

theorem ArrayProgram.pruneSafe'_of_not_counts {p : ArrayProgram} (h : countsChecked p.body = false) :
    p.pruneSafe' = p ∧ p.pruneSafe'.checked = false := by
  have he : p.pruneSafe' = p := by simp [ArrayProgram.pruneSafe', h]
  refine ⟨he, ?_⟩
  rw [he]
  cases hc : p.checked with
  | false => rfl
  | true =>
    have := countsChecked_of_checked _ (ArrayProgram.checked_parts hc).1
    rw [h] at this
    cases this

/-- `pruneSafe'` keeps the value of every program that passes the scope check. -/
theorem Program.pruneSafe'_eval {p : Program} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.pruneSafe'.eval args = p.eval args := by
  unfold Program.pruneSafe'
  split
  · exact Program.pruneSafe_eval hs args
  · rfl

theorem ArrayProgram.pruneSafe'_eval {p : ArrayProgram} (hs : p.Scoped) (args : List (BitVec 32)) :
    p.pruneSafe'.eval args = p.eval args := by
  unfold ArrayProgram.pruneSafe'
  split
  · exact ArrayProgram.pruneSafe_eval hs args
  · rfl

/-- On every program, `pruneSafe'` refines: a value of the original is kept. -/
theorem Program.pruneSafe'_eval_of_some {p : Program} {args : List (BitVec 32)} {w : BitVec 32}
    (h : p.eval args = some w) : p.pruneSafe'.eval args = some w := by
  unfold Program.pruneSafe'
  split
  · exact Program.pruneSafe_eval_of_some h
  · exact h

theorem ArrayProgram.pruneSafe'_eval_of_some {p : ArrayProgram} {args : List (BitVec 32)}
    {ws : List (BitVec 32)} (h : p.eval args = some ws) : p.pruneSafe'.eval args = some ws := by
  unfold ArrayProgram.pruneSafe'
  split
  · exact ArrayProgram.pruneSafe_eval_of_some h
  · exact h

theorem Program.size_pruneSafe' (p : Program) : stmtsSize p.pruneSafe'.body ≤ stmtsSize p.body := by
  unfold Program.pruneSafe'
  split
  · exact p.size_pruneSafe
  · exact Nat.le_refl _

theorem ArrayProgram.size_pruneSafe' (p : ArrayProgram) :
    stmtsSize p.pruneSafe'.body ≤ stmtsSize p.body := by
  unfold ArrayProgram.pruneSafe'
  split
  · exact p.size_pruneSafe
  · exact Nat.le_refl _

theorem Program.size_pruneSafe'_lt (p : Program) (hc : countsChecked p.body = true)
    (h : p.deadSafe ≠ []) : stmtsSize p.pruneSafe'.body < stmtsSize p.body := by
  rw [Program.pruneSafe'_of_counts hc]
  exact p.size_pruneSafe_lt h

theorem ArrayProgram.size_pruneSafe'_lt (p : ArrayProgram) (hc : countsChecked p.body = true)
    (h : p.deadSafe ≠ []) : stmtsSize p.pruneSafe'.body < stmtsSize p.body := by
  rw [ArrayProgram.pruneSafe'_of_counts hc]
  exact p.size_pruneSafe_lt h

end Evidentc.Ir

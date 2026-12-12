import Evidentc.Ir
import Evidentc.Target.Memory

/-!
# Indexed access to one array of words, with indices proven in range

An indexed program (`IndexedProgram`) updates one array of `len` `u32` words in place. Its
body is a list of statements (`IStmt`):

* `stmt s`: a statement of the IR (`Stmt`), a declaration or an assignment of a `u32`
  variable; it does not touch the array;
* `load n e`: declare `n`, immutably, as word `e` of the array (`let n = state[e]`);
* `store e v`: replace word `e` of the array by the value of `v` (`state[e] = v`);
* `loop i n body`: `for i in 0..n { body }`, as `Stmt.loop`, with a body of indexed
  statements.

The index `e` and the stored value `v` are IR expressions (`Expr`), so an index can be any
`u32` expression of the variables, for instance the loop counter plus a constant. Expressions
read the array only through `load`: a value read from the array is named, as in a load/store
IR, and the expressions stay those of `Evidentc.Ir`, so that their lowering theorems
(`Ir.Expr.toRust_eval`, `Ir.Expr.toWgsl_eval`) apply unchanged.

## Semantics

The state is a pair of an environment (`Env`, as for `Stmt`) and the words of the array.
`load` and `store` evaluate their index to a word `k`; when `k` is below the length of the
array they read or replace word `k`. What an access out of range does is a parameter, an
`Oob` (`Evidentc.Target.Memory`): `IStmt.exec o`. The IR's own semantics is `Oob.trap`, under
which an access out of range has no value (`IndexedProgram.run`); the Rust lowering is
compared with it (Rust panics), and the WGSL lowering with every `Oob`, since WGSL leaves the
outcome of an out-of-bounds access open (§ 6.5.7 Out-of-Bounds Access).

## Boundary rule

The IR has no implicit rule at the edges of the array: no index wraps, is clamped or is
masked by the semantics. Every index of a checked program is proven below the length of the
array (below), so a program states what happens at its boundary itself: it accesses the edge
words with indices that stay in range, for instance with constant indices for the end cells
of a grid and a loop over the interior cells, or it clamps an index explicitly, as
`select .lt e (.lit N) e (.lit (N - 1))`, which is `e` when `e < N` and `N - 1` otherwise.

## The check

`Expr.bound ctx e` is an interval `[lo, hi)` that holds every value of `e`, computed from
the counters in scope (`Ctx`: each counter with its loop count): a literal `v` is in
`[v, v + 1)`, a counter of a loop of count `n` in `[0, n)`; `a + b` is in
`[la + lb, ha + hb - 1)` when no sum of values of `a` and `b` can wrap, and in that interval
shifted down by `2^32` when every such sum wraps exactly once; `a - b` is in
`[la - (hb - 1), ha - lb)` when no difference can wrap (`hb - 1 ≤ la`); `a * b` is in
`[la * lb, (ha - 1) * (hb - 1) + 1)` when no product can wrap; and a `select` is in the union
of the intervals of its two values, where the first value of the clamp
`select .lt a (.lit m) a f` is in `[0, m)` whatever `a` is (`Expr.guardBound`): the clamp
bounds an index that has no bound of its own. Other expressions have no interval.
`Expr.bound_sound` proves it, on every environment in which the names of `ctx` are bound to
values below their bounds (`HoldsAny`); the counters are bound immutably (`Holds`).

Within a run, a sequence of declarations, loads and stores of one block, no statement assigns
a variable, so a declaration keeps its value up to the end of the run: the check records the
upper end of the interval of its expression, if it has one, as the bound of the declared name
for the rest of the run (`IStmt.lets`), and an index may read it, as in
`let k = i + 1; state[k]`. An assignment or a loop ends the run and drops those bounds.

The lower end of the interval is what lets an index go below a value: the analysis proves
`e - k`, for a constant `k`, in range when the interval of `e` starts at `k` or above, as for
`(i + 1) - 1`, which is `i`, or, on a grid of rows of `N` cells, for the neighbour `c - N` of
a cell `c = (j + 1) * N + (i + 1)` in the row above. The same holds for the wrapping sum
`e + (2^32 - k)`, which is `e - k` whenever `e ≥ k`. A counter's own interval starts at `0`,
so `i - 1` and `i + (2^32 - 1)` have no interval and are rejected: both wrap to `2^32 - 1` at
`i = 0`.

`IndexedProgram.checked` requires every index to have a bound at most the length of the
array (`Expr.inBounds`), every expression to be `Expr.checked`, the length to be between `1`
and `2^32 - 1`, no statement to declare the name of a counter in scope (so that a counter
read by an index is the counter), scalar statements to be declarations and assignments (a
loop is written as an indexed loop), the counts below `2^32`, the declared names distinct and
each `Target.validName`, as for `ArrayProgram.checked`, and every name that is read in scope
and every assignment to a mutable variable in scope, whether or not the statement runs
(`iInScope`).

`IndexedProgram.runWith_eq_run` proves that a checked program has the same result under
every `Oob`: no access of a checked program is out of range. In particular, whenever `run`
returns words (and `run` gives an access out of range no value), every access was in range.
`IStmt.exec_inRange` is the step: the counters stay bound to values below their counts, the
declarations of the run to values below their recorded bounds, and the array keeps its
length.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- A statement of an indexed program. -/
inductive IStmt where
  /-- A declaration or an assignment of a `u32` variable. -/
  | stmt (s : Stmt)
  /-- Declare `name`, immutably, as the word of the array at `idx`. -/
  | load (name : String) (idx : Expr)
  /-- Replace the word of the array at `idx` by the value of `val`. -/
  | store (idx val : Expr)
  /-- `for var in 0..count { body }`, as `Stmt.loop`. -/
  | loop (var : String) (count : Nat) (body : List IStmt)
  deriving Repr

/-- An array of `len` words, updated in place by `body`, which starts on an empty
environment. -/
structure IndexedProgram where
  len : Nat
  body : List IStmt
  deriving Repr

/-! ## Semantics -/

mutual
/-- Run one statement on an environment and the words of the array; `o` is what an access
out of range does. -/
def IStmt.exec (o : Oob) (st : Env × List (BitVec 32)) : IStmt → Option (Env × List (BitVec 32))
  | .stmt s => (s.exec st.1).map (·, st.2)
  | .load n e => do
    let k ← e.eval st.1
    let v ← o.load st.2 k
    pure ((n, false, v) :: st.1, st.2)
  | .store e x => do
    let k ← e.eval st.1
    let v ← x.eval st.1
    let a ← o.store st.2 k v
    pure (st.1, a)
  | .loop i n body =>
    forRange (fun k st' => (execIStmts o ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2) body).map
      fun r => (dropScope st'.1 r.1, r.2)) n st

/-- Run the statements in order. -/
def execIStmts (o : Oob) (st : Env × List (BitVec 32)) : List IStmt → Option (Env × List (BitVec 32))
  | [] => some st
  | s :: ss => do execIStmts o (← s.exec o st) ss
end

/-- One iteration of an indexed loop, the `k`-th. -/
def iLoopIter (o : Oob) (i : String) (body : List IStmt) (k : Nat) (st : Env × List (BitVec 32)) :
    Option (Env × List (BitVec 32)) :=
  (execIStmts o ((i, false, BitVec.ofNat 32 k) :: st.1, st.2) body).map
    fun r => (dropScope st.1 r.1, r.2)

theorem IStmt.exec_loop (o : Oob) (st : Env × List (BitVec 32)) (i : String) (n : Nat)
    (body : List IStmt) : (IStmt.loop i n body).exec o st = forRange (iLoopIter o i body) n st := by
  simp only [IStmt.exec]; rfl

theorem execIStmts_append (o : Oob) (st : Env × List (BitVec 32)) (l₁ l₂ : List IStmt) :
    execIStmts o st (l₁ ++ l₂) = (execIStmts o st l₁).bind (execIStmts o · l₂) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons s l₁ ih =>
    simp only [List.cons_append, execIStmts, Option.bind_eq_bind]
    cases IStmt.exec o st s with
    | none => rfl
    | some st' => exact ih st'

/-- The words that the program leaves in an array whose words are `s`, with `o` for the
accesses out of range; `none` when `s` does not have `len` words. -/
def IndexedProgram.runWith (o : Oob) (p : IndexedProgram) (s : List (BitVec 32)) :
    Option (List (BitVec 32)) :=
  if s.length = p.len then (execIStmts o ([], s) p.body).map (·.2) else none

/-- The IR's semantics: an access out of range has no value. -/
def IndexedProgram.run (p : IndexedProgram) (s : List (BitVec 32)) : Option (List (BitVec 32)) :=
  p.runWith Oob.trap s

/-! ## Bounds of index expressions -/

/-- The loop counters in scope, innermost first: each counter's name and its loop's count. -/
abbrev Ctx := List (String × Nat)

/-- The counters of `ctx` are bound in `env`, immutably, to values below their counts. -/
def Holds (ctx : Ctx) (env : Env) : Prop :=
  ∀ n c, List.lookup n ctx = some c → ∃ v, env.lookup n = some (false, v) ∧ v.toNat < c

/-- The names of `ctx` are bound in `env`, mutably or not, to values below their bounds: what
`Expr.bound_sound` needs. The counters satisfy it (`Holds.any`), and so do the declarations
whose bounds the check records within a run of declarations, loads and stores
(`IStmt.lets`). -/
def HoldsAny (ctx : Ctx) (env : Env) : Prop :=
  ∀ n c, List.lookup n ctx = some c → ∃ mu v, env.lookup n = some (mu, v) ∧ v.toNat < c

theorem Holds.any {ctx : Ctx} {env : Env} (h : Holds ctx env) : HoldsAny ctx env := by
  intro n c hc
  obtain ⟨v, hv, hlt⟩ := h n c hc
  exact ⟨false, v, hv, hlt⟩

/-- The clamp `select .lt a (.lit m) a f`, that is `a` if `a < m` and `f` otherwise: its first
value, when it is chosen, is below `m`. -/
def Expr.guardBound : CmpOp → Expr → Expr → Expr → Option Nat
  | .lt, a, .lit m, t => if t = a then some m.toNat else none
  | _, _, _, _ => none

theorem Expr.guardBound_sound (env : Env) :
    ∀ (op : CmpOp) (a c t : Expr) (m : Nat) (x y vt : BitVec 32), Expr.guardBound op a c t = some m →
      a.eval env = some x → c.eval env = some y → t.eval env = some vt → op.apply x y = true →
      vt.toNat < m
  | .lt, a, .lit w, t, m, x, y, vt, hg, ha, hc, ht, hcmp => by
    simp only [Expr.guardBound] at hg
    split at hg
    · next hta =>
      subst hta
      simp only [Option.some.injEq] at hg
      subst hg
      rw [ha, Option.some.injEq] at ht
      simp only [Expr.eval, Option.some.injEq] at hc
      subst ht hc
      simpa [CmpOp.apply, BitVec.ult] using hcmp
    · cases hg
  | .eq, _, _, _, _, _, _, _, hg, _, _, _, _ => by simp [Expr.guardBound] at hg
  | .lt, _, .var _, _, _, _, _, _, hg, _, _, _, _ | .lt, _, .xor _ _, _, _, _, _, _, hg, _, _, _, _
  | .lt, _, .shl _ _, _, _, _, _, _, hg, _, _, _, _ | .lt, _, .shr _ _, _, _, _, _, _, hg, _, _, _, _
  | .lt, _, .add _ _, _, _, _, _, _, hg, _, _, _, _ | .lt, _, .mul _ _, _, _, _, _, _, hg, _, _, _, _
  | .lt, _, .rotl _ _, _, _, _, _, _, hg, _, _, _, _ | .lt, _, .rem _ _, _, _, _, _, _, hg, _, _, _, _
  | .lt, _, .select .., _, _, _, _, _, hg, _, _, _, _ => by simp [Expr.guardBound] at hg

/-- `x % 2^32` for `2^32 ≤ x < 2^33`: the sum of two words that wraps once. -/
theorem mod_two_pow_32_of_wrap {x : Nat} (h1 : 2 ^ 32 ≤ x) (h2 : x < 2 ^ 32 + 2 ^ 32) :
    x % 2 ^ 32 = x - 2 ^ 32 := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- An interval `[lo, hi)` that holds every value of the expression, from the counters in
scope (`Expr.bound_sound`); `none` when there is none of this form.

* A literal `v` is in `[v, v + 1)`, and a counter of a loop of count `n` in `[0, n)`.
* `a + b`, with `a` in `[la, ha)` and `b` in `[lb, hb)`: when no sum of such values reaches
  `2^32` (`ha + hb ≤ 2^32 + 1`), the sum does not wrap and is in `[la + lb, ha + hb - 1)`;
  when every such sum reaches `2^32` (`2^32 ≤ la + lb`), it wraps exactly once, and the
  wrapped sum is in `[la + lb - 2^32, ha + hb - 1 - 2^32)`, as for `(i + 1) + (2^32 - 1)`,
  which is `i`. Otherwise there is no interval.
* `a - b`, with `a` in `[la, ha)` and `b` in `[lb, hb)`: when the largest value `hb - 1` of
  `b` is at most the least value `la` of `a` (`hb - 1 ≤ la`), no difference wraps, and the
  difference is in `[la - (hb - 1), ha - lb)`, from the least `la - (hb - 1)` to the largest
  `(ha - 1) - lb`; when both intervals are nonempty, both ends are reached. This is the index
  below a value: `e - k`, for a constant `k`, has an interval whenever the interval of `e`
  starts at `k` or above, as for `(i + 1) - 1`, which is `i`. Otherwise, when both intervals
  are nonempty, some difference wraps, and there is no interval. (When an interval is empty,
  `hb = 0` among them, there is no value to bound, and the interval given is vacuously
  sound.)
* `a * b`, with `a` in `[la, ha)` and `b` in `[lb, hb)`: when the largest product
  `(ha - 1) * (hb - 1)` is below `2^32`, nothing wraps and the product is in
  `[la * lb, (ha - 1) * (hb - 1) + 1)`, as for the start `j * N` of row `j` of a grid.
* `select op a c t f`: the union of the intervals of its two values, where the first value
  of the clamp `select .lt a (.lit m) a f` is in `[0, m)` whatever `a` is
  (`Expr.guardBound`).

Other expressions have no interval. -/
def Expr.bound (ctx : Ctx) : Expr → Option (Nat × Nat)
  | .lit v => some (v.toNat, v.toNat + 1)
  | .var n => (List.lookup n ctx).map ((0, ·))
  | .add a b =>
    match a.bound ctx, b.bound ctx with
    | some (la, ha), some (lb, hb) =>
      if ha + hb ≤ 2 ^ 32 + 1 then some (la + lb, ha + hb - 1)
      else if 2 ^ 32 ≤ la + lb then some (la + lb - 2 ^ 32, ha + hb - 1 - 2 ^ 32)
      else none
    | _, _ => none
  | .sub a b =>
    match a.bound ctx, b.bound ctx with
    | some (la, ha), some (lb, hb) => if hb - 1 ≤ la then some (la - (hb - 1), ha - lb) else none
    | _, _ => none
  | .mul a b =>
    match a.bound ctx, b.bound ctx with
    | some (la, ha), some (lb, hb) =>
      if (ha - 1) * (hb - 1) < 2 ^ 32 then some (la * lb, (ha - 1) * (hb - 1) + 1) else none
    | _, _ => none
  | .select op a c t f =>
    match ((Expr.guardBound op a c t).map ((0, ·))).or (t.bound ctx), f.bound ctx with
    | some (lt, ht), some (lf, hf) => some (min lt lf, max ht hf)
    | _, _ => none
  | _ => none

/-- Where the counters of `ctx` hold, every value of an expression with an interval is in
it. -/
theorem Expr.bound_sound (ctx : Ctx) (env : Env) (hctx : HoldsAny ctx env) :
    ∀ (e : Expr) (lo hi : Nat) (v : BitVec 32), e.bound ctx = some (lo, hi) → e.eval env = some v →
      lo ≤ v.toNat ∧ v.toNat < hi
  | .lit w, lo, hi, v, hb, he => by
    simp only [Expr.bound, Option.some.injEq, Prod.mk.injEq] at hb
    simp only [Expr.eval, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := hb
    subst he
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | .var n, lo, hi, v, hb, he => by
    simp only [Expr.bound, Option.map_eq_some_iff, Prod.mk.injEq] at hb
    obtain ⟨c, hc, rfl, rfl⟩ := hb
    obtain ⟨_, w, hw, hlt⟩ := hctx n c hc
    simp only [Expr.eval, hw, Option.map_some, Option.some.injEq] at he
    subst he
    exact ⟨Nat.zero_le _, hlt⟩
  | .add a c, lo, hi, v, hb, he => by
    simp only [Expr.bound] at hb
    cases ha : a.bound ctx with
    | none => rw [ha] at hb; cases hb
    | some x =>
      cases hc : c.bound ctx with
      | none => rw [ha, hc] at hb; cases hb
      | some y =>
        obtain ⟨la, ha'⟩ := x
        obtain ⟨lb, hb'⟩ := y
        rw [ha, hc] at hb
        simp only at hb
        simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at he
        obtain ⟨va, hva, vc, hvc, rfl⟩ := he
        have h1 := Expr.bound_sound ctx env hctx a la ha' va ha hva
        have h2 := Expr.bound_sound ctx env hctx c lb hb' vc hc hvc
        have hva' := va.isLt
        have hvc' := vc.isLt
        rw [BitVec.toNat_add]
        split at hb
        · next hxy =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · split at hb
          · next hw =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            rw [mod_two_pow_32_of_wrap (by omega) (by omega)]
            omega
          · cases hb
  | .sub a c, lo, hi, v, hb, he => by
    simp only [Expr.bound] at hb
    cases ha : a.bound ctx with
    | none => rw [ha] at hb; cases hb
    | some x =>
      cases hc : c.bound ctx with
      | none => rw [ha, hc] at hb; cases hb
      | some y =>
        obtain ⟨la, ha'⟩ := x
        obtain ⟨lb, hb'⟩ := y
        rw [ha, hc] at hb
        simp only at hb
        split at hb
        · next hxy =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at he
          obtain ⟨va, hva, vc, hvc, rfl⟩ := he
          have h1 := Expr.bound_sound ctx env hctx a la ha' va ha hva
          have h2 := Expr.bound_sound ctx env hctx c lb hb' vc hc hvc
          have hva' := va.isLt
          have hvc' := vc.isLt
          rw [BitVec.toNat_sub, mod_two_pow_32_of_wrap (by omega) (by omega)]
          omega
        · cases hb
  | .mul a c, lo, hi, v, hb, he => by
    simp only [Expr.bound] at hb
    cases ha : a.bound ctx with
    | none => rw [ha] at hb; cases hb
    | some x =>
      cases hc : c.bound ctx with
      | none => rw [ha, hc] at hb; cases hb
      | some y =>
        obtain ⟨la, ha'⟩ := x
        obtain ⟨lb, hb'⟩ := y
        rw [ha, hc] at hb
        simp only at hb
        split at hb
        · next hxy =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at he
          obtain ⟨va, hva, vc, hvc, rfl⟩ := he
          have h1 := Expr.bound_sound ctx env hctx a la ha' va ha hva
          have h2 := Expr.bound_sound ctx env hctx c lb hb' vc hc hvc
          have hle : va.toNat * vc.toNat ≤ (ha' - 1) * (hb' - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
          exact ⟨Nat.mul_le_mul h1.1 h2.1, by omega⟩
        · cases hb
  | .select op a c t f, lo, hi, v, hb, he => by
    simp only [Expr.bound] at hb
    cases ht : ((Expr.guardBound op a c t).map ((0, ·))).or (t.bound ctx) with
    | none => rw [ht] at hb; cases hb
    | some x =>
      cases hf : f.bound ctx with
      | none => rw [ht, hf] at hb; cases hb
      | some y =>
        obtain ⟨lt, ht'⟩ := x
        obtain ⟨lf, hf'⟩ := y
        rw [ht, hf] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at he
        obtain ⟨va, hva, vc, hvc, vt, hvt, vf, hvf, rfl⟩ := he
        split
        · next hcmp =>
          have : lt ≤ vt.toNat ∧ vt.toNat < ht' := by
            cases hg : Expr.guardBound op a c t with
            | some m =>
              rw [hg, Option.map_some, Option.some_or, Option.some.injEq, Prod.mk.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              exact ⟨Nat.zero_le _, Expr.guardBound_sound env op a c t m va vc vt hg hva hvc hvt hcmp⟩
            | none =>
              rw [hg, Option.map_none, Option.none_or] at ht
              exact Expr.bound_sound ctx env hctx t lt ht' vt ht hvt
          omega
        · have := Expr.bound_sound ctx env hctx f lf hf' vf hf hvf
          omega
  | .xor _ _, _, _, _, hb, _ | .shl _ _, _, _, _, hb, _ | .shr _ _, _, _, _, hb, _
  | .rotl _ _, _, _, _, hb, _ | .rem _ _, _, _, _, hb, _ => by
    simp [Expr.bound] at hb

/-- The expression has a bound at most `len`: every value is an index into an array of `len`
words. -/
def Expr.inBounds (ctx : Ctx) (len : Nat) (e : Expr) : Bool :=
  match e.bound ctx with
  | some (_, hi) => decide (hi ≤ len)
  | none => false

theorem Expr.inBounds_sound {ctx : Ctx} {env : Env} {len : Nat} {e : Expr} {v : BitVec 32}
    (hctx : HoldsAny ctx env) (h : e.inBounds ctx len = true) (he : e.eval env = some v) :
    v.toNat < len := by
  unfold Expr.inBounds at h
  split at h
  · next lo hi hb =>
    have := Expr.bound_sound ctx env hctx e lo hi v hb he
    have := of_decide_eq_true h
    omega
  · cases h

/-! ## The check -/

mutual
/-- The names that the statement declares: by `stmt`, by `load`, and the counter of a loop
and the names its body declares. -/
def IStmt.declNames : IStmt → List String
  | .stmt s => s.declNames
  | .load n _ => [n]
  | .store _ _ => []
  | .loop i _ body => i :: iDeclNames body

/-- The names that the statements declare, in order. -/
def iDeclNames : List IStmt → List String
  | [] => []
  | s :: ss => s.declNames ++ iDeclNames ss
end

/-- `n` is not a counter in scope. -/
def Ctx.fresh (ctx : Ctx) (n : String) : Bool := (List.lookup n ctx).isNone

/-- The bounds of the declarations known after the statement, from those known before it
(`lets`) and the counters in scope (`ctx`). A run is a sequence of declarations, loads and
stores: none of them assigns a variable, so a declared variable keeps its value up to the end
of the run, and the interval of its expression (`Expr.bound`, from `lets ++ ctx`), if it has
one, bounds it there; its upper end is recorded, as for a counter. An assignment or a loop
ends the run, and with it every recorded bound. This lets an index read a declaration, as
`let k = i + 1; state[k]`, which the shared subexpressions of `Evidentc.Ir.IndexedRewrite`
write. -/
def IStmt.lets (ctx lets : Ctx) : IStmt → Ctx
  | .stmt (.decl n e) =>
    match e.bound (lets ++ ctx) with
    | some (_, hi) => (n, hi) :: lets
    | none => lets
  | .load _ _ | .store _ _ => lets
  | .stmt (.assign ..) | .stmt (.loop ..) | .loop .. => []

mutual
/-- The statement is checked for an array of `len` words, with the counters `ctx` in scope and
the bounds `lets` of the declarations before it in its run (`IStmt.lets`): its expressions are
`Expr.checked`, its indices are below `len` (`Expr.inBounds`, from `lets ++ ctx`), what it
declares is neither a counter in scope nor a name of `lets`, what it assigns is not a counter
in scope, a scalar statement is a declaration or an assignment, and a loop has a count below
`2^32` and a checked body, in which its counter is in scope, no bound of a declaration is
known, and which does not declare its counter. -/
def IStmt.checked (len : Nat) (ctx lets : Ctx) : IStmt → Bool
  | .stmt (.decl n e) => e.checked && (lets ++ ctx).fresh n
  | .stmt (.assign n e) => e.checked && ctx.fresh n
  | .stmt (.loop ..) => false
  | .load n e => e.checked && e.inBounds (lets ++ ctx) len && (lets ++ ctx).fresh n
  | .store e v => e.checked && v.checked && e.inBounds (lets ++ ctx) len
  | .loop i n body =>
    decide (n < 2 ^ 32) && ctx.fresh i && !(iDeclNames body).contains i &&
      iStmtsChecked len ((i, n) :: ctx) [] body

/-- Every statement is `IStmt.checked`, with the same counters in scope, and the bounds of the
declarations before it in its run (`IStmt.lets`). -/
def iStmtsChecked (len : Nat) (ctx lets : Ctx) : List IStmt → Bool
  | [] => true
  | s :: ss => s.checked len ctx lets && iStmtsChecked len ctx (s.lets ctx lets) ss
end

mutual
/-- The statement assigns the binding of `n` that is in scope before it (as `Stmt.assigns`). -/
def IStmt.assigns (n : String) : IStmt → Bool
  | .stmt s => s.assigns n
  | .load _ _ | .store _ _ => false
  | .loop i _ body => i != n && iAssigned n body

/-- The statements assign the binding of `n` that is in scope before them, before a
declaration or a load of `n` among them hides it (as `assigned`). -/
def iAssigned (n : String) : List IStmt → Bool
  | [] => false
  | .stmt (.decl m _) :: ss | .load m _ :: ss => m != n && iAssigned n ss
  | .stmt (.assign m _) :: ss => m == n || iAssigned n ss
  | .stmt (.loop i c body) :: ss => (Stmt.loop i c body).assigns n || iAssigned n ss
  | .store e v :: ss => (IStmt.store e v).assigns n || iAssigned n ss
  | .loop i c body :: ss => (IStmt.loop i c body).assigns n || iAssigned n ss
end

mutual
/-- The value of the binding of `n` in scope before the statement may be read (as
`Stmt.live`); a store reads its index and its value. -/
def IStmt.live (n : String) (k : Bool) : IStmt → Bool
  | .stmt s => s.live n k
  | .load m e => e.reads n || (m != n && k)
  | .store e v => e.reads n || v.reads n || k
  | .loop i _ body => (i != n && iLive n false body) || k

/-- The value of the binding of `n` in scope before the statements may be read (as `live`). -/
def iLive (n : String) (k : Bool) : List IStmt → Bool
  | [] => k
  | s :: ss => s.live n (iLive n k ss)
end

mutual
/-- The value that the statement writes may be read (as `Stmt.valuesRead`); a load writes the
value it reads from the array. -/
def IStmt.valuesRead (after : String → Bool) : IStmt → Bool
  | .stmt s => s.valuesRead after
  | .load m _ => after m
  | .store _ _ => true
  | .loop i _ body =>
    iValuesRead (fun m => (i != m && iLive m false body) || after m) (fun _ => false) [i] body

/-- The value of every declaration, assignment and load of the block may be read (as
`valuesRead`). -/
def iValuesRead (outer inner : String → Bool) (locals : List String) : List IStmt → Bool
  | [] => true
  | s :: ss =>
    let locals' := match s with
      | .stmt (.decl m _) | .load m _ => m :: locals
      | _ => locals
    s.valuesRead (fun n => iLive n (if locals'.contains n then inner n else outer n) ss) &&
      iValuesRead outer inner locals' ss
end

mutual
/-- The statement reads only names in `vars` and assigns only names in `muts`, the mutable
variables in scope (as `Stmt.inScope`); a load declares an immutable name, and a loop body is
analysed with its counter in scope and not mutable. -/
def IStmt.inScope (vars muts : List String) : IStmt → Bool
  | .stmt s => s.inScope vars muts
  | .load _ e => e.within vars
  | .store e v => e.within vars && v.within vars
  | .loop i _ body => iInScope (i :: vars) (muts.filter (· != i)) body

/-- The statements are `IStmt.inScope`, each with the names that the earlier ones declare in
scope: a declaration mutable, a load immutable (as `inScope`). -/
def iInScope (vars muts : List String) : List IStmt → Bool
  | [] => true
  | s :: ss => s.inScope vars muts && match s with
    | .stmt (.decl n _) => iInScope (n :: vars) (n :: muts) ss
    | .load n _ => iInScope (n :: vars) (muts.filter (· != n)) ss
    | _ => iInScope vars muts ss
end

/-- Every declaration, assignment and load of the body writes a value that may be read by a
later statement (`iValuesRead`; the program has no result expression). -/
def IndexedProgram.valuesRead (p : IndexedProgram) : Bool :=
  iValuesRead (fun _ => false) (fun _ => false) [] p.body

/-- The program is checked: its body is checked for `len` words with no counter in scope,
`1 ≤ len < 2^32`, the names that the body declares are distinct and each is
`Target.validName` (an identifier in Rust and WGSL, see `Evidentc.Target.Identifier`, and not a
predeclared identifier of WGSL), every declaration, assignment and load writes a value that
a later statement may read (`valuesRead`, for rustc's `unused_variables` and
`unused_assignments` lints; a loop counter that nothing reads is not rejected), and every name
that is read is in scope and every assignment assigns a mutable variable in scope, not a loop
counter or a loaded value (`iInScope`, starting with nothing in scope), whether or not the
statement runs: rustc rejects the printed code otherwise (E0425, E0384), and so does naga.

The length is printed as the length of the array type, `[u32; N]` in Rust and
`array<u32, N>` in WGSL, which must be at least `1` in WGSL (§ 6.2.9 Array Types), and every
index is a `u32` below it. The rules on names are those of `ArrayProgram.checked`: WGSL
rejects a second declaration of a name in a function's scope, and a declared name that is a
predeclared identifier could shadow `select`, which a printed expression may name; the rule
rejects the whole list (see `Evidentc.Target.WgslPredeclared`). -/
def IndexedProgram.checked (p : IndexedProgram) : Bool :=
  decide (0 < p.len) && decide (p.len < 2 ^ 32) && iStmtsChecked p.len [] [] p.body &&
    decide (iDeclNames p.body).Nodup && (iDeclNames p.body).all Target.validName && p.valuesRead &&
    iInScope [] [] p.body

/-- The check before a lowering with the array named `state`: the program is checked, and
`state` is not declared by the body (which would shadow the array) and is `Target.validName`. -/
def IndexedProgram.stateChecked (p : IndexedProgram) (state : String) : Bool :=
  p.checked && !(iDeclNames p.body).contains state && Target.validName state

/-- The error of the checked lowerings of indexed programs. -/
def IndexedProgram.uncheckedMessage : String :=
  "an expression is not checked (see Program.uncheckedMessage), or an index has no bound " ++
  "below the length of the array, or a statement declares the name of a loop counter in " ++
  "scope, or a scalar statement is a loop, or a loop count is 2^32 or more, or the length " ++
  "is 0 or 2^32 or more, or the body declares a name twice, or a declared name or the " ++
  "state name is not a lower snake case ASCII identifier, or is a keyword or reserved word " ++
  "of Rust or WGSL or a predeclared WGSL identifier, or the body declares the state name, " ++
  "or a declaration, an assignment or a load writes a value that no later statement reads, " ++
  "or a statement reads a name that is not in scope or assigns a name that is not a mutable " ++
  "variable in scope (a loop counter, a loaded value or an undeclared name), even where the " ++
  "statement never runs"

theorem IndexedProgram.checked_parts {p : IndexedProgram} (h : p.checked = true) :
    0 < p.len ∧ p.len < 2 ^ 32 ∧ iStmtsChecked p.len [] [] p.body = true ∧
      (iDeclNames p.body).Nodup := by
  simp only [IndexedProgram.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩

theorem IndexedProgram.stateChecked_parts {p : IndexedProgram} {state : String}
    (h : p.stateChecked state = true) : p.checked = true ∧ state ∉ iDeclNames p.body := by
  simp only [IndexedProgram.stateChecked, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun hs => ?_⟩
  have := h.1.2
  simp [hs] at this

/-! ## Environments keep their outer bindings -/

/-- Two environments with the same names and mutability, binding by binding, and the same
values for the immutable bindings. -/
def Env.Same : Env → Env → Prop
  | [], [] => True
  | (n, mu, v) :: r, (n', mu', v') :: e => n = n' ∧ mu = mu' ∧ (mu = false → v = v') ∧ Env.Same r e
  | _, _ => False

theorem Env.Same.refl : ∀ e : Env, Env.Same e e
  | [] => trivial
  | (_, _, _) :: e => ⟨rfl, rfl, fun _ => rfl, Env.Same.refl e⟩

theorem Env.Same.trans : ∀ {a b c : Env}, Env.Same a b → Env.Same b c → Env.Same a c
  | [], [], [], _, _ => trivial
  | (_, _, _) :: _, (_, _, _) :: _, (_, _, _) :: _, ⟨h1, h2, h3, h4⟩, ⟨h1', h2', h3', h4'⟩ =>
    ⟨h1.trans h1', h2.trans h2', fun hm => (h3 hm).trans (h3' (h2 ▸ hm)), Env.Same.trans h4 h4'⟩
  | [], (_, _, _) :: _, _, h, _ | (_, _, _) :: _, [], _, h, _ => absurd h id
  | [], [], (_, _, _) :: _, _, h | (_, _, _) :: _, (_, _, _) :: _, [], _, h => absurd h id

theorem Env.Same.length : ∀ {a b : Env}, Env.Same a b → a.length = b.length
  | [], [], _ => rfl
  | (_, _, _) :: _, (_, _, _) :: _, ⟨_, _, _, h⟩ => by simp [Env.Same.length h]
  | [], (_, _, _) :: _, h | (_, _, _) :: _, [], h => absurd h id

/-- An immutable binding found in `b` is found, with the same value, in `a`. -/
theorem Env.Same.lookup : ∀ {a b : Env}, Env.Same a b → ∀ (n : String) (v : BitVec 32),
    b.lookup n = some (false, v) → a.lookup n = some (false, v)
  | [], [], _, _, _, h => h
  | (m, mu, w) :: a, (m', mu', w') :: b, ⟨h1, h2, h3, h4⟩, n, v, h => by
    subst h1 h2
    simp only [Env.lookup] at h ⊢
    split
    · next hm =>
      rw [if_pos hm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [h3 rfl]
    · next hm =>
      rw [if_neg hm] at h
      exact Env.Same.lookup h4 n v h
  | [], (_, _, _) :: _, h, _, _, _ | (_, _, _) :: _, [], h, _, _, _ => absurd h id

/-- Splitting the second environment splits the first. -/
theorem Env.Same.append_right : ∀ {a : Env} (d e : Env), Env.Same a (d ++ e) →
    ∃ d' e', a = d' ++ e' ∧ Env.Same e' e
  | a, [], e, h => ⟨[], a, rfl, h⟩
  | [], (_, _, _) :: _, _, h => absurd h id
  | (m, mu, w) :: a, (_, _, _) :: d, e, ⟨_, _, _, h⟩ => by
    obtain ⟨d', e', rfl, he⟩ := Env.Same.append_right d e h
    exact ⟨(m, mu, w) :: d', e', rfl, he⟩

/-- Setting a mutable binding keeps names, mutability and immutable values. -/
theorem Env.Same.set : ∀ (e : Env) (n : String) (w v : BitVec 32), e.lookup n = some (true, v) →
    Env.Same (e.set n w) e
  | [], _, _, _, h => by simp [Env.lookup] at h
  | (m, mu, u) :: e, n, w, v, h => by
    simp only [Env.lookup] at h
    simp only [Env.set]
    split
    · next hm =>
      rw [if_pos hm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, (fun h => by cases h), Env.Same.refl e⟩
    · next hm =>
      rw [if_neg hm] at h
      exact ⟨rfl, rfl, fun _ => rfl, Env.Same.set e n w v h⟩

/-- `r` is `e` with bindings added in front and mutable values changed: what running
statements on `e` leaves. -/
def Env.Ext (r e : Env) : Prop := ∃ d r', r = d ++ r' ∧ Env.Same r' e

theorem Env.Ext.refl (e : Env) : Env.Ext e e := ⟨[], e, rfl, Env.Same.refl e⟩

theorem Env.Ext.cons {r e : Env} (b : String × Bool × BitVec 32) (h : Env.Ext r e) :
    Env.Ext (b :: r) e := by
  obtain ⟨d, r', rfl, hs⟩ := h
  exact ⟨b :: d, r', rfl, hs⟩

theorem Env.Ext.of_same {r e : Env} (h : Env.Same r e) : Env.Ext r e := ⟨[], r, rfl, h⟩

theorem Env.Ext.trans {a b c : Env} (h1 : Env.Ext a b) (h2 : Env.Ext b c) : Env.Ext a c := by
  obtain ⟨d1, a', rfl, hs1⟩ := h1
  obtain ⟨d2, b', rfl, hs2⟩ := h2
  obtain ⟨d', e', rfl, hs⟩ := Env.Same.append_right d2 b' hs1
  exact ⟨d1 ++ d', e', by rw [List.append_assoc], Env.Same.trans hs hs2⟩

/-- After a block that started on one binding in front of `e`, dropping the block's scope
gives an environment like `e`. -/
theorem Env.Ext.dropScope {r e : Env} {b : String × Bool × BitVec 32} (h : Env.Ext r (b :: e)) :
    Env.Same (Evidentc.dropScope e r) e := by
  obtain ⟨d, r', rfl, hs⟩ := h
  obtain ⟨m, mu, v⟩ := b
  match r', hs with
  | (m', mu', v') :: r'', ⟨_, _, _, hs'⟩ =>
    have hl := Env.Same.length hs'
    have : Evidentc.dropScope e (d ++ (m', mu', v') :: r'') = r'' := by
      simp only [Evidentc.dropScope, List.length_append, List.length_cons, hl]
      rw [show d.length + (e.length + 1) - e.length = d.length + 1 by omega, List.drop_length_add_append]
      rfl
    rw [this]
    exact hs'

theorem forRange_ext {α : Type} (step : Nat → α → Option α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R c b → R b a → R c a)
    (h : ∀ k a b, step k a = some b → R b a) :
    ∀ (n : Nat) (a b : α), forRange step n a = some b → R b a
  | 0, a, b, hb => by
    simp only [forRange_zero, Option.some.injEq] at hb
    exact hb ▸ hrefl a
  | n + 1, a, b, hb => by
    rw [forRange_succ] at hb
    cases hm : forRange step n a with
    | none => rw [hm] at hb; cases hb
    | some c =>
      rw [hm, Option.bind_some] at hb
      exact htrans a c b (h n c b hb) (forRange_ext step R hrefl htrans h n a c hm)

mutual
/-- A scalar statement keeps the outer bindings: names, mutability and immutable values. -/
theorem Stmt.exec_ext : ∀ (s : Stmt) (env r : Env), s.exec env = some r → Env.Ext r env
  | .decl n e, env, r, h => by
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, -, rfl⟩ := h
    exact Env.Ext.cons _ (Env.Ext.refl env)
  | .assign n e, env, r, h => by
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨mu, old⟩, hl, h⟩ := h
    cases mu with
    | false => simp at h
    | true =>
      simp only [if_true, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨w, -, rfl⟩ := h
      exact Env.Ext.of_same (Env.Same.set env n w old hl)
  | .loop i n body, env, r, h => by
    rw [Stmt.exec_loop] at h
    refine forRange_ext _ (fun b a => Env.Ext b a) Env.Ext.refl
      (by intro _ _ _ h1 h2; exact Env.Ext.trans h1 h2) ?_ n env r h
    intro k a b hab
    simp only [loopIter, Option.map_eq_some_iff] at hab
    obtain ⟨r', hr', rfl⟩ := hab
    exact Env.Ext.of_same (Env.Ext.dropScope (execStmts_ext body _ r' hr'))

theorem execStmts_ext : ∀ (ss : List Stmt) (env r : Env), execStmts env ss = some r → Env.Ext r env
  | [], env, r, h => by
    simp only [execStmts, Option.some.injEq] at h
    exact h ▸ Env.Ext.refl env
  | s :: ss, env, r, h => by
    simp only [execStmts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨env', h1, h2⟩ := h
    exact Env.Ext.trans (execStmts_ext ss env' r h2) (Stmt.exec_ext s env env' h1)
end

mutual
/-- An indexed statement keeps the outer bindings. -/
theorem IStmt.exec_ext (o : Oob) : ∀ (s : IStmt) (st r : Env × List (BitVec 32)),
    s.exec o st = some r → Env.Ext r.1 st.1
  | .stmt s, st, r, h => by
    simp only [IStmt.exec, Option.map_eq_some_iff] at h
    obtain ⟨env', h1, rfl⟩ := h
    exact Stmt.exec_ext s st.1 env' h1
  | .load n e, st, r, h => by
    simp only [IStmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact Env.Ext.cons _ (Env.Ext.refl _)
  | .store e x, st, r, h => by
    simp only [IStmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact Env.Ext.refl _
  | .loop i n body, st, r, h => by
    rw [IStmt.exec_loop] at h
    refine forRange_ext _ (fun b a => Env.Ext b.1 a.1) (fun a => Env.Ext.refl a.1)
      (by intro _ _ _ h1 h2; exact Env.Ext.trans h1 h2) ?_ n st r h
    intro k a b hab
    simp only [iLoopIter, Option.map_eq_some_iff] at hab
    obtain ⟨r', hr', rfl⟩ := hab
    exact Env.Ext.of_same (Env.Ext.dropScope (execIStmts_ext o body _ r' hr'))

theorem execIStmts_ext (o : Oob) : ∀ (ss : List IStmt) (st r : Env × List (BitVec 32)),
    execIStmts o st ss = some r → Env.Ext r.1 st.1
  | [], st, r, h => by
    simp only [execIStmts, Option.some.injEq] at h
    exact h ▸ Env.Ext.refl _
  | s :: ss, st, r, h => by
    simp only [execIStmts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨st', h1, h2⟩ := h
    exact Env.Ext.trans (execIStmts_ext o ss st' r h2) (IStmt.exec_ext o s st st' h1)
end

/-! ## Every access of a checked program is in range -/

theorem Holds.of_same {ctx : Ctx} {a b : Env} (h : Holds ctx b) (hs : Env.Same a b) : Holds ctx a := by
  intro n c hc
  obtain ⟨v, hv, hlt⟩ := h n c hc
  exact ⟨v, Env.Same.lookup hs n v hv, hlt⟩

theorem Holds.cons {ctx : Ctx} {env : Env} (h : Holds ctx env) {n : String} (hn : ctx.fresh n = true)
    (mu : Bool) (v : BitVec 32) : Holds ctx ((n, mu, v) :: env) := by
  intro m c hc
  have hne : n ≠ m := by
    intro he
    subst he
    simp [Ctx.fresh, hc] at hn
  obtain ⟨w, hw, hlt⟩ := h m c hc
  exact ⟨w, by simp [Env.lookup, hne, hw], hlt⟩

theorem Holds.counter {ctx : Ctx} {env : Env} (h : Holds ctx env) {i : String} {n k : Nat}
    (hk : k < n) (hn : n < 2 ^ 32) : Holds ((i, n) :: ctx) ((i, false, BitVec.ofNat 32 k) :: env) := by
  intro m c hc
  by_cases hm : i = m
  · subst hm
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hc
    subst hc
    refine ⟨BitVec.ofNat 32 k, by simp [Env.lookup], ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  · have hc' : List.lookup m ctx = some c := by
      rw [List.lookup, beq_false_of_ne (Ne.symm hm)] at hc
      exact hc
    obtain ⟨w, hw, hlt⟩ := h m c hc'
    exact ⟨w, by simp [Env.lookup, hm, hw], hlt⟩

/-- A property of the states that every step keeps, on which two steps agree, is kept by the
loop, and the two loops agree. -/
theorem forRange_congr_inv {α : Type} (step step' : Nat → α → Option α) (P : α → Prop) :
    ∀ (n : Nat), (∀ k, k < n → ∀ a, P a → step k a = step' k a ∧ ∀ b, step k a = some b → P b) →
      ∀ a, P a → forRange step n a = forRange step' n a ∧ ∀ b, forRange step n a = some b → P b
  | 0, _, a, ha => ⟨rfl, fun b hb => by simp only [forRange_zero, Option.some.injEq] at hb; exact hb ▸ ha⟩
  | n + 1, h, a, ha => by
    obtain ⟨heq, hP⟩ := forRange_congr_inv step step' P n (fun k hk => h k (Nat.lt_succ_of_lt hk)) a ha
    rw [forRange_succ, forRange_succ, ← heq]
    cases hm : forRange step n a with
    | none => exact ⟨rfl, fun b hb => by cases hb⟩
    | some c =>
      obtain ⟨h1, h2⟩ := h n (Nat.lt_succ_self n) c (hP c hm)
      exact ⟨h1, h2⟩

/-- `List.lookup` in an appended list: the first list first. (Lean core v4.19.0 has no such
lemma for `List.lookup`.) -/
theorem lookup_append (n : String) : ∀ (l₁ l₂ : Ctx),
    List.lookup n (l₁ ++ l₂) = (List.lookup n l₁).or (List.lookup n l₂)
  | [], _ => rfl
  | (m, c) :: l₁, l₂ => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append n l₁ l₂

theorem Ctx.fresh_append {l₁ l₂ : Ctx} {n : String} (h : (l₁ ++ l₂).fresh n = true) :
    l₁.fresh n = true ∧ l₂.fresh n = true := by
  simp only [Ctx.fresh, lookup_append, Option.isNone_iff_eq_none] at h ⊢
  cases h₁ : List.lookup n l₁ with
  | none => rw [h₁] at h; exact ⟨rfl, h⟩
  | some _ => rw [h₁] at h; cases h

theorem HoldsAny.append {lets ctx : Ctx} {env : Env} (hl : HoldsAny lets env) (hc : Holds ctx env) :
    HoldsAny (lets ++ ctx) env := by
  intro n c h
  rw [lookup_append] at h
  cases h₁ : List.lookup n lets with
  | none => rw [h₁] at h; exact hc.any n c h
  | some c' =>
    rw [h₁] at h
    exact Option.some.inj h ▸ hl n c' h₁

theorem HoldsAny.nil (env : Env) : HoldsAny [] env := fun _ _ h => by simp at h

/-- A binding of a name that `l` does not bound keeps `HoldsAny l`. -/
theorem HoldsAny.cons_fresh {l : Ctx} {env : Env} (h : HoldsAny l env) {n : String}
    (hn : l.fresh n = true) (mu : Bool) (v : BitVec 32) : HoldsAny l ((n, mu, v) :: env) := by
  intro m c hc
  have hne : n ≠ m := by
    intro he
    subst he
    simp [Ctx.fresh, hc] at hn
  obtain ⟨mu', w, hw, hlt⟩ := h m c hc
  exact ⟨mu', w, by simp [Env.lookup, hne, hw], hlt⟩

/-- A binding of `n` to a value below `c` gives `n` the bound `c`. -/
theorem HoldsAny.cons_bound {l : Ctx} {env : Env} (h : HoldsAny l env) {n : String} {c : Nat}
    (mu : Bool) {v : BitVec 32} (hv : v.toNat < c) : HoldsAny ((n, c) :: l) ((n, mu, v) :: env) := by
  intro m c' hc
  by_cases hm : n = m
  · subst hm
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hc
    subst hc
    exact ⟨mu, v, by simp [Env.lookup], hv⟩
  · have hc' : List.lookup m l = some c' := by
      rw [List.lookup, beq_false_of_ne (Ne.symm hm)] at hc
      exact hc
    obtain ⟨mu', w, hw, hlt⟩ := h m c' hc'
    exact ⟨mu', w, by simp [Env.lookup, hm, hw], hlt⟩

/-- The invariant of a checked program: the counters in scope hold, the array has `len`
words, and the declarations of the run hold their recorded bounds (`IStmt.lets`). -/
def Inv (len : Nat) (ctx lets : Ctx) (st : Env × List (BitVec 32)) : Prop :=
  Holds ctx st.1 ∧ st.2.length = len ∧ HoldsAny lets st.1

theorem Inv.drop {len : Nat} {ctx lets : Ctx} {st : Env × List (BitVec 32)} (h : Inv len ctx lets st) :
    Inv len ctx [] st := ⟨h.1, h.2.1, HoldsAny.nil _⟩

mutual
/-- A checked statement, run where the counters in scope hold, the array has `len` words and
the declarations of the run hold their bounds, does the same under every two behaviors out of
range (none of its accesses is out of range), and keeps the invariant, with the bounds known
after it. -/
theorem IStmt.exec_inRange (o o' : Oob) (len : Nat) :
    ∀ (ctx lets : Ctx) (s : IStmt), s.checked len ctx lets = true → ∀ st, Inv len ctx lets st →
      s.exec o st = s.exec o' st ∧ ∀ r, s.exec o st = some r → Inv len ctx (s.lets ctx lets) r
  | ctx, lets, .stmt (.decl n e), h, st, hi => by
    simp only [IStmt.checked, Bool.and_eq_true] at h
    have hf := Ctx.fresh_append h.2
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [IStmt.exec, Option.map_eq_some_iff] at hr
    obtain ⟨env', h1, rfl⟩ := hr
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    refine ⟨hi.1.cons hf.2 true v, hi.2.1, ?_⟩
    simp only [IStmt.lets]
    split
    · next lo hb₁ hb =>
      exact hi.2.2.cons_bound true
        (Expr.bound_sound _ _ (hi.2.2.append hi.1) e lo hb₁ v hb hv).2
    · exact hi.2.2.cons_fresh hf.1 true v
  | ctx, lets, .stmt (.assign n e), _, st, hi => by
    refine ⟨rfl, fun r hr => ?_⟩
    simp only [IStmt.exec, Option.map_eq_some_iff] at hr
    obtain ⟨env', h1, rfl⟩ := hr
    have hx := Stmt.exec_ext (.assign n e) st.1 env' h1
    simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨⟨mu, old⟩, hl, h1⟩ := h1
    cases mu with
    | false => simp at h1
    | true =>
      simp only [if_true, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
      obtain ⟨w, -, rfl⟩ := h1
      exact ⟨hi.1.of_same (Env.Same.set st.1 n w old hl), hi.2.1, HoldsAny.nil _⟩
  | _, _, .stmt (.loop ..), h, _, _ => by simp [IStmt.checked] at h
  | ctx, lets, .load n e, h, st, hi => by
    simp only [IStmt.checked, Bool.and_eq_true] at h
    have hf := Ctx.fresh_append h.2
    have heq : (IStmt.load n e).exec o st = (IStmt.load n e).exec o' st := by
      simp only [IStmt.exec]
      cases he : e.eval st.1 with
      | none => rfl
      | some k =>
        have hk := Expr.inBounds_sound (hi.2.2.append hi.1) h.1.2 he
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [Oob.load_of_lt o o' (hi.2.1 ▸ hk)]
    refine ⟨heq, fun r hr => ?_⟩
    simp only [IStmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨_, _, v, _, rfl⟩ := hr
    exact ⟨hi.1.cons hf.2 false v, hi.2.1, hi.2.2.cons_fresh hf.1 false v⟩
  | ctx, lets, .store e x, h, st, hi => by
    simp only [IStmt.checked, Bool.and_eq_true] at h
    cases he : e.eval st.1 with
    | none => simp [IStmt.exec, he]
    | some k =>
      have hk := hi.2.1 ▸ Expr.inBounds_sound (hi.2.2.append hi.1) h.2 he
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [IStmt.exec, he, Option.bind_eq_bind, Option.bind_some]
        cases x.eval st.1 with
        | none => rfl
        | some v => simp only [Option.bind_some]; rw [Oob.store_of_lt o o' hk]
      · simp only [IStmt.exec, he, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hr
        obtain ⟨v, _, a, ha, rfl⟩ := hr
        rw [Oob.store_eq o hk, Option.some.injEq] at ha
        subst ha
        exact ⟨hi.1, by simp [hi.2.1], hi.2.2⟩
  | ctx, lets, .loop i n body, h, st, hi => by
    simp only [IStmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hfresh⟩, -⟩, hb⟩ := h
    rw [IStmt.exec_loop, IStmt.exec_loop]
    apply forRange_congr_inv _ _ (Inv len ctx []) n _ st hi.drop
    intro k hk a ha
    have hbody := execIStmts_inRange o o' len ((i, n) :: ctx) [] body hb
      ((i, false, BitVec.ofNat 32 k) :: a.1, a.2) ⟨ha.1.counter hk hn, ha.2.1, HoldsAny.nil _⟩
    refine ⟨by simp only [iLoopIter, hbody.1], fun b hab => ?_⟩
    simp only [iLoopIter, Option.map_eq_some_iff] at hab
    obtain ⟨r', hr', rfl⟩ := hab
    have hs := Env.Ext.dropScope (execIStmts_ext o body _ r' hr')
    exact ⟨ha.1.of_same hs, (hbody.2 r' hr').2.1, HoldsAny.nil _⟩

theorem execIStmts_inRange (o o' : Oob) (len : Nat) :
    ∀ (ctx lets : Ctx) (ss : List IStmt), iStmtsChecked len ctx lets ss = true → ∀ st,
      Inv len ctx lets st →
      execIStmts o st ss = execIStmts o' st ss ∧ ∀ r, execIStmts o st ss = some r → Inv len ctx [] r
  | _, _, [], _, st, hi =>
    ⟨rfl, fun r hr => by simp only [execIStmts, Option.some.injEq] at hr; exact hr ▸ hi.drop⟩
  | ctx, lets, s :: ss, h, st, hi => by
    simp only [iStmtsChecked, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := IStmt.exec_inRange o o' len ctx lets s h.1 st hi
    simp only [execIStmts, Option.bind_eq_bind, ← h1]
    cases hs : s.exec o st with
    | none => exact ⟨rfl, fun r hr => by cases hr⟩
    | some st' => exact execIStmts_inRange o o' len ctx _ ss h.2 st' (h2 st' hs)
end

/-- A checked program has the same result under every behavior out of range: none of its
accesses is out of range. In particular, `run` gives an access out of range no value, so
whenever `run` returns words, every access that produced them was in range. -/
theorem IndexedProgram.runWith_eq_run (o : Oob) (p : IndexedProgram) (h : p.checked = true)
    (s : List (BitVec 32)) : p.runWith o s = p.run s := by
  obtain ⟨-, -, hb, -⟩ := IndexedProgram.checked_parts h
  simp only [IndexedProgram.run, IndexedProgram.runWith]
  split
  · next hs =>
    rw [(execIStmts_inRange o Oob.trap p.len [] [] p.body hb ([], s)
      ⟨fun n c hc => by simp at hc, hs, HoldsAny.nil _⟩).1]
  · rfl

/-- The array of a checked program keeps its length. -/
theorem IndexedProgram.length_run (p : IndexedProgram) (h : p.checked = true)
    (s r : List (BitVec 32)) (hr : p.run s = some r) : r.length = p.len := by
  obtain ⟨-, -, hb, -⟩ := IndexedProgram.checked_parts h
  simp only [IndexedProgram.run, IndexedProgram.runWith] at hr
  split at hr
  · next hs =>
    simp only [Option.map_eq_some_iff] at hr
    obtain ⟨st, hst, rfl⟩ := hr
    exact ((execIStmts_inRange Oob.trap Oob.trap p.len [] [] p.body hb ([], s)
      ⟨fun n c hc => by simp at hc, hs, HoldsAny.nil _⟩).2 st hst).2.1
  · cases hr

/-! ## Examples -/

-- Rotate an array of 3 words left by one: the loop shifts every word one place left, at the
-- indices `i` and `i + 1`, and the first word, read before the loop, is written last.
private def rotateLeftWords : IndexedProgram :=
  ⟨3, [.load "first" (.lit 0),
    .loop "i" 2 [.load "next" (.add (.var "i") (.lit 1)), .store (.var "i") (.var "next")],
    .store (.lit 2) (.var "first")]⟩

#guard rotateLeftWords.checked
#guard rotateLeftWords.run [1, 2, 3] = some [2, 3, 1]
#guard rotateLeftWords.run [1, 2] = none
-- An index past the end has no bound within the length.
#guard (IndexedProgram.mk 3 [.loop "i" 3 [.load "x" (.add (.var "i") (.lit 1)), .store (.lit 0) (.var "x")]]).checked = false
#guard (IndexedProgram.mk 3 [.load "x" (.lit 3), .store (.lit 0) (.var "x")]).checked = false
#guard (IndexedProgram.mk 3 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).checked
-- A loop must not assign its own counter: WGSL would run the assignment, the model stops.
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.stmt (.assign "i" (.lit 5))]]).checked = false
-- Predeclared WGSL identifiers are refused as declared names, counters and the state name.
#guard (IndexedProgram.mk 3 [.load "select" (.lit 2), .store (.lit 0) (.var "select")]).checked = false
#guard (IndexedProgram.mk 3 [.stmt (.decl "u32" (.lit 2)), .store (.lit 0) (.var "u32")]).checked = false
#guard (IndexedProgram.mk 3 [.stmt (.decl "y" (.lit 2)), .store (.lit 0) (.var "y")]).checked
#guard (IndexedProgram.mk 3 [.loop "min" 2 []]).checked = false
#guard (IndexedProgram.mk 3 [.loop "m" 2 []]).checked
#guard (IndexedProgram.mk 3 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).stateChecked "state"
#guard (IndexedProgram.mk 3 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).stateChecked "array" = false
-- Names that are not identifiers, or are keywords or reserved words of Rust or WGSL.
#guard (IndexedProgram.mk 3 [.load "let" (.lit 2), .store (.lit 0) (.var "let")]).checked = false
#guard (IndexedProgram.mk 3 [.stmt (.decl "a b" (.lit 2)), .store (.lit 0) (.var "a b")]).checked = false
#guard (IndexedProgram.mk 3 [.loop "struct" 2 []]).checked = false
#guard (IndexedProgram.mk 3 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).stateChecked "type" = false
#guard (IndexedProgram.mk 3 [.load "x" (.lit 2), .store (.lit 0) (.var "x")]).stateChecked "1a" = false
-- An index that is not a counter, a literal, or a sum, difference, product or select of those
-- has no bound.
#guard (IndexedProgram.mk 3 [.load "x" (.lit 0), .load "y" (.var "x"), .store (.lit 0) (.var "y")]).checked = false
#guard (IndexedProgram.mk 3 [.load "x" (.lit 0), .load "y" (.rem (.var "x") (.lit 3)), .store (.lit 0) (.var "y")]).checked = false
-- A clamped index: `select (i + 1 < 3) (i + 1) 2`.
#guard (IndexedProgram.mk 3 [.loop "i" 3 [.load "x" (.select .lt (.add (.var "i") (.lit 1)) (.lit 3)
  (.add (.var "i") (.lit 1)) (.lit 2)), .store (.lit 0) (.var "x")]]).checked
#guard (IndexedProgram.mk 3 [.loop "i" 3 [.load "x" (.select .lt (.add (.var "i") (.lit 1)) (.lit 4)
  (.add (.var "i") (.lit 1)) (.lit 2)), .store (.lit 0) (.var "x")]]).checked = false
#guard (IndexedProgram.mk 4 [.loop "i" 3 [.load "x" (.select .lt (.add (.var "i") (.lit 1)) (.lit 3)
  (.add (.var "i") (.lit 1)) (.lit 2)), .store (.lit 0) (.var "x")]]).checked
-- A counter shadowed by a declaration is rejected, as is a scalar loop.
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.stmt (.decl "j" (.var "i")), .store (.lit 0) (.var "j"), .loop "j" 1 []]]).checked = false
#guard (IndexedProgram.mk 3 [.stmt (.decl "j" (.lit 0)), .loop "i" 2 [.stmt (.decl "i" (.var "j")), .store (.lit 0) (.var "i")]]).checked
  = false
#guard (IndexedProgram.mk 3 [.stmt (.loop "i" 2 [])]).checked = false
-- An index below a value: `(i + 1) - 1`, written as the wrapping sum `(i + 1) + (2^32 - 1)`, is
-- proven in range from the lower end `1` of `i + 1`; `i - 1` itself is not, since `i` starts at `0`.
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.load "x" (.add (.add (.var "i") (.lit 1)) (.lit 0xFFFFFFFF)),
  .store (.lit 0) (.var "x")]]).checked
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.load "x" (.add (.var "i") (.lit 0xFFFFFFFF)),
  .store (.lit 0) (.var "x")]]).checked = false
#guard (Expr.bound [("i", 2)] (.add (.add (.var "i") (.lit 1)) (.lit 0xFFFFFFFF))) = some (0, 2)
#guard (Expr.bound [("i", 2)] (.add (.var "i") (.lit 0xFFFFFFFF))) = none
-- The same with the subtraction `(i + 1) - 1`; `i - 1` wraps at `i = 0` and has no interval.
#guard (Expr.bound [("i", 2)] (.sub (.add (.var "i") (.lit 1)) (.lit 1))) = some (0, 2)
#guard (Expr.bound [("i", 2)] (.sub (.var "i") (.lit 1))) = none
#guard (Expr.bound [("i", 2)] (.sub (.lit 5) (.var "i"))) = some (4, 6)
#guard (Expr.bound [("i", 7)] (.sub (.lit 5) (.var "i"))) = none
-- A 128 × 128 grid: each cell `c = (j + 1) * 128 + (i + 1)` of the 126 × 126 interior takes
-- the value of its left neighbour `c - 1`, proven in range. A loop that loads `i - 1` is
-- refused.
#guard (IndexedProgram.mk (128 * 128) [.loop "j" 126 [.loop "i" 126 [
  .load "l" (.sub (.add (.mul (.add (.var "j") (.lit 1)) (.lit 128)) (.add (.var "i") (.lit 1))) (.lit 1)),
  .store (.add (.mul (.add (.var "j") (.lit 1)) (.lit 128)) (.add (.var "i") (.lit 1))) (.var "l")]]]).checked
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.load "x" (.sub (.var "i") (.lit 1)),
  .store (.lit 0) (.var "x")]]).checked = false
-- Cells 1 and 2 of 3 take the value of their left neighbour `(i + 1) - 1`, left to right, so
-- that the first value spreads: `[1, 2, 3]` becomes `[1, 1, 1]`.
#guard (IndexedProgram.mk 3 [.loop "i" 2 [.load "l" (.add (.add (.var "i") (.lit 1)) (.lit 0xFFFFFFFF)),
  .store (.add (.var "i") (.lit 1)) (.var "l")]]).run [1, 2, 3] = some [1, 1, 1]
-- A 4 × 4 grid: the cell `c = (j + 1) * 4 + (i + 1)` of the 2 × 2 interior and its four
-- neighbours `c - 1`, `c + 1`, `c - 4` and `c + 4` are proven in range; `c + 6`, which is 16 at
-- the last interior cell, is not.
#guard (Expr.bound [("i", 2), ("j", 2)] (.add (.mul (.add (.var "j") (.lit 1)) (.lit 4))
  (.add (.var "i") (.lit 1)))) = some (5, 11)
#guard (IndexedProgram.mk 16 [.loop "j" 2 [.loop "i" 2 (
  ([0xFFFFFFFF, 1, 0xFFFFFFFC, 4].map fun d =>
    IStmt.load s!"n{d.toNat}" (.add (.add (.mul (.add (.var "j") (.lit 1)) (.lit 4)) (.add (.var "i") (.lit 1)))
      (.lit d))) ++
  [IStmt.store (.lit 0) (.xor (.xor (.var "n4294967295") (.var "n1")) (.xor (.var "n4294967292") (.var "n4")))])]]).checked
#guard (IndexedProgram.mk 16 [.loop "j" 2 [.loop "i" 2 [.load "x"
  (.add (.add (.mul (.add (.var "j") (.lit 1)) (.lit 4)) (.add (.var "i") (.lit 1))) (.lit 6)),
  .store (.lit 0) (.var "x")]]]).checked
  = false
-- A product that can wrap has no interval.
#guard (Expr.bound [("i", 2 ^ 16 + 1)] (.mul (.var "i") (.var "i"))) = none
#guard (Expr.bound [("i", 2 ^ 16 + 1)] (.mul (.var "i") (.lit 0xFFFF))) = some (0, 2 ^ 32 - 2 ^ 16 + 1)
-- An access out of range: no value under `Oob.trap`, a value under `Oob.zeroSkip`.
#guard (IndexedProgram.mk 2 [.load "x" (.lit 5), .store (.lit 0) (.var "x")]).run [1, 2] = none
#guard (IndexedProgram.mk 2 [.load "x" (.lit 5), .store (.lit 0) (.var "x")]).runWith Oob.zeroSkip
  [1, 2] = some [0, 2]
-- Scope: in a loop of count 0 the IR never runs the body, but the printed code assigns a loaded
-- value or a counter, or reads a name that is not in scope.
#guard (IndexedProgram.mk 2 [.load "x" (.lit 0), .loop "_k" 0 [.stmt (.assign "x" (.lit 1))],
  .store (.lit 1) (.var "x")]).run [1, 2] = some [1, 1]
#guard (IndexedProgram.mk 2 [.load "x" (.lit 0), .loop "_k" 0 [.stmt (.assign "x" (.lit 1))],
  .store (.lit 1) (.var "x")]).checked = false
#guard (IndexedProgram.mk 2 [.loop "i" 0 [.stmt (.assign "i" (.lit 1))]]).checked = false
#guard (IndexedProgram.mk 2 [.loop "_k" 0 [.store (.lit 0) (.var "zz")]]).run [1, 2] = some [1, 2]
#guard (IndexedProgram.mk 2 [.loop "_k" 0 [.store (.lit 0) (.var "zz")]]).checked = false
#guard (IndexedProgram.mk 2 [.loop "i" 2 [.load "x" (.var "i"), .store (.var "i") (.var "x")],
  .store (.lit 0) (.var "x")]).checked = false
#guard (IndexedProgram.mk 2 [.stmt (.decl "s" (.lit 0)), .loop "i" 2 [.load "x" (.var "i"),
  .stmt (.assign "s" (.xor (.var "s") (.var "x")))], .store (.lit 0) (.var "s")]).checked

end Evidentc.Ir

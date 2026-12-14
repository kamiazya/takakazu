import Evidentc.Ir.Indexed

/-!
# Indexed access to several arrays of `f32` values, with indices proven in range

An `f32` indexed program (`F32IndexedProgram`) reads and writes several arrays of `len`
`f32` values, named by their position in `arrays`, each with a name and whether the program
may write it. Its body is a list of statements (`FIStmt`):

* `load n a e`: declare the `f32` value `n`, immutably, as element `e` of array `a`
  (`let n = a[e]`);
* `store a e v`: replace element `e` of array `a` by the value of the `f32` expression `v`
  (`a[e] = v`);
* `loop i n body`: `for i in 0..n { body }`, as `IStmt.loop`.

The index `e` is a `u32` expression of the IR (`Expr`) that reads the loop counters, and the
stored value an `f32` expression (`FExpr`) that reads the values loaded before it (and, through
`FExpr.ofU32`, the counters). There are no other variables: the `u32` environment holds the
counters only, and the `f32` environment the loaded values, so nothing is assigned and an
iteration of a loop can only pass values to the next one through the arrays. The usual
scheme of a stencil, which reads the current and the previous field of a grid and writes
the next one, keeps the fields in two or three arrays.

## Semantics

The state is the `u32` environment, the `f32` environment and the arrays. The semantics is
stated for every binary32 interface `ops` (`Evidentc.Binary32Ops`), as for `F32Program`, and
for every behavior `o : OobOf F` of an access out of range (`Evidentc.Target.Memory`), as for
`IndexedProgram`: `F32IndexedProgram.runWith ops o`. The IR's semantics,
`F32IndexedProgram.run`, is the one with `Binary32.rne`, IEEE 754 binary32 with
round-to-nearest-even on bit patterns, and `OobOf.trap`, under which an access out of range
has no value. A loop drops at the end of each iteration what its body declared, and keeps
what it stored.

## The check

`F32IndexedProgram.checked` requires every index to be `Expr.checked` and to have an
interval within the length of the arrays (`Expr.inBounds`, from the loop counts, as for
`IndexedProgram.checked`; in particular an index may be below a value, as `c - 1` for a
cell `c ≥ 1`, see `Expr.bound`), every stored value to be `FExpr.checked`, every array that
a statement names to exist, every array that is stored to be writable, the length to be
between `1` and `2^32 - 1`, the counts below `2^32`, no loop body to declare its counter,
and the names of the arrays and of all declarations (counters and loaded values) together to
be distinct and each `Target.validName`. In Rust and WGSL the counters, the
loaded values and the arrays share one scope, so distinct names keep every read of a name
the read that the IR makes. Every name that is read must be in scope, whether or not the
statement runs (`fInScope`).

`F32IndexedProgram.runWith_eq_run` proves that a checked program has the same result under
every `OobOf`, over every binary32 interface: no access of a checked program is out of range.

This module depends on Lean core only.
-/

namespace Evidentc.Ir

/-- A statement of an `f32` indexed program. -/
inductive FIStmt where
  /-- Declare the `f32` value `name`, immutably, as the element at `idx` of array `arr`. -/
  | load (name : String) (arr : Nat) (idx : Expr)
  /-- Replace the element at `idx` of array `arr` by the value of `val`. -/
  | store (arr : Nat) (idx : Expr) (val : FExpr)
  /-- `for var in 0..count { body }`. -/
  | loop (var : String) (count : Nat) (body : List FIStmt)
  deriving Repr

/-- Arrays of `len` `f32` values each, read and written by `body`, which starts on empty
environments. Each array has a name and whether the program may write it. -/
structure F32IndexedProgram where
  len : Nat
  arrays : List (String × Bool)
  body : List FIStmt
  deriving Repr

/-- The state of an `f32` indexed program: the counters, the loaded values, the arrays. -/
abbrev FState (F : Type) := Env × List (String × F) × List (List F)

section Semantics

variable {F : Type} (ops : Binary32Ops F)

mutual
/-- Run one statement; `o` is what an access out of range does. -/
def FIStmt.exec (o : OobOf F) (st : FState F) : FIStmt → Option (FState F)
  | .load n a e => do
    let k ← e.eval st.1
    let arr ← st.2.2[a]?
    let v ← o.load arr k
    pure (st.1, (n, v) :: st.2.1, st.2.2)
  | .store a e x => do
    let k ← e.eval st.1
    let v ← x.evalWith ops st.1 st.2.1
    let arr ← st.2.2[a]?
    let arr' ← o.store arr k v
    pure (st.1, st.2.1, st.2.2.set a arr')
  | .loop i n body =>
    forRange (fun k st' => (execFIStmts o ((i, false, BitVec.ofNat 32 k) :: st'.1, st'.2.1, st'.2.2)
      body).map fun r => (st'.1, st'.2.1, r.2.2)) n st

/-- Run the statements in order. -/
def execFIStmts (o : OobOf F) (st : FState F) : List FIStmt → Option (FState F)
  | [] => some st
  | s :: ss => do execFIStmts o (← s.exec o st) ss
end

/-- One iteration of a loop, the `k`-th: the body runs with the counter bound to `k`, and the
environments are those before the iteration. -/
def fLoopIter (o : OobOf F) (i : String) (body : List FIStmt) (k : Nat) (st : FState F) :
    Option (FState F) :=
  (execFIStmts ops o ((i, false, BitVec.ofNat 32 k) :: st.1, st.2.1, st.2.2) body).map
    fun r => (st.1, st.2.1, r.2.2)

theorem FIStmt.exec_loop (o : OobOf F) (st : FState F) (i : String) (n : Nat) (body : List FIStmt) :
    (FIStmt.loop i n body).exec ops o st = forRange (fLoopIter ops o i body) n st := by
  simp only [FIStmt.exec]; rfl

theorem execFIStmts_append (o : OobOf F) (st : FState F) (l₁ l₂ : List FIStmt) :
    execFIStmts ops o st (l₁ ++ l₂) = (execFIStmts ops o st l₁).bind (execFIStmts ops o · l₂) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons s l₁ ih =>
    simp only [List.cons_append, execFIStmts, Option.bind_eq_bind]
    cases FIStmt.exec ops o st s with
    | none => rfl
    | some st' => exact ih st'

/-- The arrays that the program leaves, from the arrays `arrs`, over the binary32 interface
`ops` and with `o` for the accesses out of range; `none` unless there is one array of `len`
values for each array of the program. -/
def F32IndexedProgram.runWith (o : OobOf F) (p : F32IndexedProgram) (arrs : List (List F)) :
    Option (List (List F)) :=
  if arrs.length = p.arrays.length ∧ arrs.all (·.length == p.len) then
    (execFIStmts ops o ([], [], arrs) p.body).map (·.2.2)
  else none

end Semantics

/-- The IR's semantics: IEEE 754 binary32 with round-to-nearest-even (`Binary32.rne`), on bit
patterns, and an access out of range has no value. -/
def F32IndexedProgram.run (p : F32IndexedProgram) (arrs : List (List (BitVec 32))) :
    Option (List (List (BitVec 32))) :=
  p.runWith Binary32.rne OobOf.trap arrs

/-! ## The check -/

mutual
/-- The names that the statement declares: a loaded value, or the counter of a loop and the
names its body declares. -/
def FIStmt.declNames : FIStmt → List String
  | .load n _ _ => [n]
  | .store _ _ _ => []
  | .loop i _ body => i :: fDeclNames body

/-- The names that the statements declare, in order. -/
def fDeclNames : List FIStmt → List String
  | [] => []
  | s :: ss => s.declNames ++ fDeclNames ss
end

mutual
/-- The statement is checked for arrays of `len` values that may be written as `ws` says, with
the counters `ctx` in scope: its index is `Expr.checked` and within `len` (`Expr.inBounds`),
its array exists, a stored array is writable and a stored value `FExpr.checked`, and a loop
has a count below `2^32` and a checked body, which does not declare its counter. -/
def FIStmt.checked (len : Nat) (ws : List Bool) (ctx : Ctx) : FIStmt → Bool
  | .load _ a e => e.checked && e.inBounds ctx len && decide (a < ws.length)
  | .store a e x => e.checked && e.inBounds ctx len && x.checked && ws[a]? == some true
  | .loop i n body =>
    decide (n < 2 ^ 32) && !(fDeclNames body).contains i && fStmtsChecked len ws ((i, n) :: ctx) body

/-- Every statement is `FIStmt.checked`, with the same counters in scope. -/
def fStmtsChecked (len : Nat) (ws : List Bool) (ctx : Ctx) : List FIStmt → Bool
  | [] => true
  | s :: ss => s.checked len ws ctx && fStmtsChecked len ws ctx ss
end

mutual
/-- The statement reads the loaded value `n`: it stores a value that reads it, or it is a loop
whose body does. -/
def FIStmt.reads (n : String) : FIStmt → Bool
  | .load _ _ _ => false
  | .store _ _ v => v.reads n
  | .loop _ _ body => fReads n body

/-- One of the statements reads the loaded value `n`. -/
def fReads (n : String) : List FIStmt → Bool
  | [] => false
  | s :: ss => s.reads n || fReads n ss
end

mutual
/-- Every value that the statement loads is read (`fLoadsRead`), in a loop body by a later
statement of the body. -/
def FIStmt.loadsRead : FIStmt → Bool
  | .load _ _ _ | .store _ _ _ => true
  | .loop _ _ body => fLoadsRead body

/-- Every value that the statements load is read by a later statement of the same block. The
declared names are distinct (`F32IndexedProgram.checked`), so a later read of the name is a read
of that value. -/
def fLoadsRead : List FIStmt → Bool
  | [] => true
  | s :: ss => (match s with | .load n _ _ => fReads n ss | _ => s.loadsRead) && fLoadsRead ss
end

mutual
/-- The statement reads only names in scope: its index reads the `u32` names `us` (the counters
of the enclosing loops), and its stored value the counters (in conversions) and the loaded
values `fs`; a loop body is analysed with its counter in scope. -/
def FIStmt.inScope (us fs : List String) : FIStmt → Bool
  | .load _ _ e => e.within us
  | .store _ e v => e.within us && v.within us fs
  | .loop i _ body => fInScope (i :: us) (fs.filter (· != i)) body

/-- The statements are `FIStmt.inScope`, each with the values that the earlier ones load in
scope. -/
def fInScope (us fs : List String) : List FIStmt → Bool
  | [] => true
  | s :: ss => s.inScope us fs && match s with
    | .load n _ _ => fInScope (us.filter (· != n)) (n :: fs) ss
    | _ => fInScope us fs ss
end

/-- The names of the arrays, then the names that the body declares. -/
def F32IndexedProgram.names (p : F32IndexedProgram) : List String :=
  p.arrays.map (·.1) ++ fDeclNames p.body

/-- The program is checked: its body is checked for arrays of `len` values with no counter in
scope, `1 ≤ len < 2^32`, the names of the arrays and the declared names are distinct and each
is `Target.validName` (an identifier in Rust and WGSL, see `Evidentc.Target.Identifier`, and
not a predeclared identifier of WGSL), and every loaded value is read by a later statement
(`fLoadsRead`): rustc reports an unread `let` (`unused_variables`), which `-D warnings` makes
an error. An array or a loop counter that nothing reads draws the same lint and is not rejected.
Every name that is read is in scope (`fInScope`, starting with nothing in scope), whether or not
the statement runs: rustc (E0425) and naga reject the printed code otherwise.

The length is printed as the length of the array types, `[f32; N]` in Rust and
`array<f32, N>` in WGSL, which must be at least `1` in WGSL (§ 6.2.9 Array Types). A declared
name that is a predeclared identifier could shadow `f32` or `select`, which a printed
expression may name; the rule rejects the whole list (see `Evidentc.Target.WgslPredeclared`). -/
def F32IndexedProgram.checked (p : F32IndexedProgram) : Bool :=
  decide (0 < p.len) && decide (p.len < 2 ^ 32) && fStmtsChecked p.len (p.arrays.map (·.2)) [] p.body &&
    decide p.names.Nodup && p.names.all Target.validName && fLoadsRead p.body && fInScope [] [] p.body

/-- The error of the checked lowerings of `f32` indexed programs. -/
def F32IndexedProgram.uncheckedMessage : String :=
  "an index is not checked (see Program.uncheckedMessage) or has no bound below the length of " ++
  "the arrays, or a stored value is not checked (see F32Program.uncheckedMessage), or a " ++
  "statement names an array that does not exist or stores to an array that is not writable, " ++
  "or a loop count is 2^32 or more, or a loop body declares its counter, or the length is 0 " ++
  "or 2^32 or more, or the names of the arrays and the declared names are not distinct, or " ++
  "one of them is not a lower snake case ASCII identifier, or is a keyword or reserved word " ++
  "of Rust or WGSL or a predeclared WGSL identifier, or a loaded value is read by no later " ++
  "statement, or a statement reads a name that is not in scope, even where it never runs"

theorem F32IndexedProgram.checked_parts {p : F32IndexedProgram} (h : p.checked = true) :
    0 < p.len ∧ p.len < 2 ^ 32 ∧ fStmtsChecked p.len (p.arrays.map (·.2)) [] p.body = true ∧
      p.names.Nodup := by
  simp only [F32IndexedProgram.checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩

/-! ## Every access of a checked program is in range -/

/-- The invariant of a checked program: the counters in scope hold, and every array has `len`
values. -/
def FInv {F : Type} (len : Nat) (ctx : Ctx) (st : FState F) : Prop :=
  Holds ctx st.1 ∧ ∀ a ∈ st.2.2, a.length = len

section InRange

variable {F : Type} (ops : Binary32Ops F)

theorem FInv.set {F : Type} {len : Nat} {arrs : List (List F)} (h : ∀ a ∈ arrs, a.length = len)
    (i : Nat) {b : List F} (hb : b.length = len) : ∀ a ∈ arrs.set i b, a.length = len := by
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with ha | rfl
  · exact h a ha
  · exact hb

mutual
/-- A checked statement, run where the counters in scope hold and every array has `len`
values, does the same under every two behaviors out of range (none of its accesses is out of
range), and keeps the invariant. -/
theorem FIStmt.exec_inRange (o o' : OobOf F) (len : Nat) (ws : List Bool) :
    ∀ (ctx : Ctx) (s : FIStmt), s.checked len ws ctx = true → ∀ st, FInv len ctx st →
      s.exec ops o st = s.exec ops o' st ∧ ∀ r, s.exec ops o st = some r → FInv len ctx r
  | ctx, .load n a e, h, st, hi => by
    simp only [FIStmt.checked, Bool.and_eq_true] at h
    have heq : (FIStmt.load n a e).exec ops o st = (FIStmt.load n a e).exec ops o' st := by
      simp only [FIStmt.exec]
      cases he : e.eval st.1 with
      | none => rfl
      | some k =>
        have hk := Expr.inBounds_sound hi.1.any h.1.2 he
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases ha : st.2.2[a]? with
        | none => rfl
        | some arr =>
          have hl := hi.2 arr (List.mem_of_getElem? ha)
          simp only [Option.bind_some]
          rw [OobOf.load_of_lt o o' (hl ▸ hk)]
    refine ⟨heq, fun r hr => ?_⟩
    simp only [FIStmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hr
    exact hi
  | ctx, .store a e x, h, st, hi => by
    simp only [FIStmt.checked, Bool.and_eq_true] at h
    cases he : e.eval st.1 with
    | none => simp [FIStmt.exec, he]
    | some k =>
      have hk := Expr.inBounds_sound hi.1.any h.1.1.2 he
      refine ⟨?_, fun r hr => ?_⟩
      · simp only [FIStmt.exec, he, Option.bind_eq_bind, Option.bind_some]
        cases x.evalWith ops st.1 st.2.1 with
        | none => rfl
        | some v =>
          simp only [Option.bind_some]
          cases ha : st.2.2[a]? with
          | none => rfl
          | some arr =>
            have hl := hi.2 arr (List.mem_of_getElem? ha)
            simp only [Option.bind_some]
            rw [OobOf.store_of_lt o o' (hl ▸ hk)]
      · simp only [FIStmt.exec, he, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hr
        obtain ⟨v, _, arr, ha, arr', hs, rfl⟩ := hr
        have hl := hi.2 arr (List.mem_of_getElem? ha)
        rw [OobOf.store_eq o (hl ▸ hk), Option.some.injEq] at hs
        subst hs
        exact ⟨hi.1, FInv.set hi.2 a (by rw [List.length_set, hl])⟩
  | ctx, .loop i n body, h, st, hi => by
    simp only [FIStmt.checked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, -⟩, hb⟩ := h
    rw [FIStmt.exec_loop, FIStmt.exec_loop]
    apply forRange_congr_inv _ _ (FInv len ctx) n _ st hi
    intro k hk b hb'
    have hbody := execFIStmts_inRange o o' len ws ((i, n) :: ctx) body hb
      ((i, false, BitVec.ofNat 32 k) :: b.1, b.2.1, b.2.2) ⟨hb'.1.counter hk hn, hb'.2⟩
    refine ⟨by simp only [fLoopIter, hbody.1], fun c hc => ?_⟩
    simp only [fLoopIter, Option.map_eq_some_iff] at hc
    obtain ⟨r', hr', rfl⟩ := hc
    exact ⟨hb'.1, (hbody.2 r' hr').2⟩

theorem execFIStmts_inRange (o o' : OobOf F) (len : Nat) (ws : List Bool) :
    ∀ (ctx : Ctx) (ss : List FIStmt), fStmtsChecked len ws ctx ss = true → ∀ st, FInv len ctx st →
      execFIStmts ops o st ss = execFIStmts ops o' st ss ∧
        ∀ r, execFIStmts ops o st ss = some r → FInv len ctx r
  | _, [], _, st, hi => ⟨rfl, fun r hr => by simp only [execFIStmts, Option.some.injEq] at hr; exact hr ▸ hi⟩
  | ctx, s :: ss, h, st, hi => by
    simp only [fStmtsChecked, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := FIStmt.exec_inRange o o' len ws ctx s h.1 st hi
    simp only [execFIStmts, Option.bind_eq_bind, ← h1]
    cases hs : s.exec ops o st with
    | none => exact ⟨rfl, fun r hr => by cases hr⟩
    | some st' => exact execFIStmts_inRange o o' len ws ctx ss h.2 st' (h2 st' hs)
end

end InRange

/-- A checked program has the same result under every behavior out of range, over every
binary32 interface: none of its accesses is out of range. In particular, `run` gives an access
out of range no value, so whenever `run` returns arrays, every access that produced them was
in range. -/
theorem F32IndexedProgram.runWith_eq_run {F : Type} (ops : Binary32Ops F) (o : OobOf F)
    (p : F32IndexedProgram) (h : p.checked = true) (arrs : List (List F)) :
    p.runWith ops o arrs = p.runWith ops OobOf.trap arrs := by
  obtain ⟨-, -, hb, -⟩ := F32IndexedProgram.checked_parts h
  simp only [F32IndexedProgram.runWith]
  split
  · next hs =>
    have hl : ∀ a ∈ arrs, a.length = p.len := by
      intro a ha
      have := List.all_eq_true.mp hs.2 a ha
      simpa using this
    rw [(execFIStmts_inRange ops o OobOf.trap p.len _ [] p.body hb ([], [], arrs)
      ⟨fun n c hc => by simp at hc, hl⟩).1]
  · rfl

/-! ## Examples -/

-- Two arrays of 3 values: `b[i + 1] = a[i] + a[i + 2]` for the middle cell, from `a`, with
-- `a[(i + 1) - 1]` written as the wrapping sum `(i + 1) + (2^32 - 1)`.
private def middleSum : F32IndexedProgram :=
  ⟨3, [("a", false), ("b", true)],
    [.loop "i" 1 [.load "l" 0 (.add (.add (.var "i") (.lit 1)) (.lit 0xFFFFFFFF)),
      .load "r" 0 (.add (.var "i") (.lit 2)),
      .store 1 (.add (.var "i") (.lit 1)) (.add (.var "l") (.var "r"))]]⟩

#guard middleSum.checked
-- 1.0 + 2.0 = 3.0 (0x3F800000 + 0x40000000 = 0x40400000).
#guard middleSum.run [[0x3F800000, 0, 0x40000000], [0, 0, 0]] = some [[0x3F800000, 0, 0x40000000], [0, 0x40400000, 0]]
#guard middleSum.run [[0x3F800000, 0, 0x40000000], [0, 0]] = none
-- A store to an array that is not writable, an array that does not exist, an index out of
-- range, a name declared twice, an array named like a declaration: refused.
#guard (F32IndexedProgram.mk 3 [("a", false)] [.store 0 (.lit 0) (.lit 1 0)]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 1 (.lit 0), .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 0 (.lit 3), .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 0 (.lit 2), .load "x" 0 (.lit 1),
  .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "a" 0 (.lit 2), .store 0 (.lit 0) (.var "a")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.loop "i" 2 [.load "i" 0 (.var "i"), .store 0 (.lit 0) (.var "i")]]).checked = false
#guard (F32IndexedProgram.mk 3 [("f32", true)] [.load "x" 0 (.lit 2), .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "f32" 0 (.lit 2), .store 0 (.lit 0) (.var "f32")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.loop "select" 2 []]).checked = false
-- Names that are not identifiers, or are keywords or reserved words of Rust or WGSL.
#guard (F32IndexedProgram.mk 3 [("fn", true)] [.load "x" 0 (.lit 2), .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "a b" 0 (.lit 2), .store 0 (.lit 0) (.var "a b")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.loop "loop" 2 []]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "__x" 0 (.lit 2), .store 0 (.lit 0) (.var "__x")]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.loop "i" 2 [.load "x" 0 (.var "i"),
  .store 0 (.var "i") (.var "x")]]).checked
-- A loaded value that no later statement reads (rustc: unused_variables), also in a loop body
-- where only the next iteration's statements would follow.
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 0 (.lit 2)]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 0 (.lit 2), .store 0 (.lit 1) (.var "x")]).checked
#guard (F32IndexedProgram.mk 3 [("a", true)] [.store 0 (.lit 1) (.lit 1 0), .load "x" 0 (.lit 2)]).checked
  = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.loop "i" 2 [.store 0 (.var "i") (.lit 1 0),
  .load "x" 0 (.var "i")]]).checked = false
#guard (F32IndexedProgram.mk 3 [("a", true)] [.load "x" 0 (.lit 2),
  .loop "i" 2 [.store 0 (.var "i") (.var "x")]]).checked
-- An access out of range: no value under `OobOf.trap`.
#guard (F32IndexedProgram.mk 2 [("a", true)] [.load "x" 0 (.lit 5), .store 0 (.lit 0) (.var "x")]).run
  [[1, 2]] = none
-- Scope: in a loop of count 0 the IR never runs the body, but the printed code reads a name
-- that is not in scope; a value loaded in a loop body is not in scope after the loop.
#guard (F32IndexedProgram.mk 2 [("a", true)] [.loop "_k" 0 [.store 0 (.lit 0) (.var "zz")]]).run
  [[1, 2]] = some [[1, 2]]
#guard (F32IndexedProgram.mk 2 [("a", true)] [.loop "_k" 0 [.store 0 (.lit 0) (.var "zz")]]).checked
  = false
#guard (F32IndexedProgram.mk 2 [("a", true)] [.loop "_k" 0 [.store 0 (.var "j") (.lit 1 0)]]).checked
  = false
#guard (F32IndexedProgram.mk 2 [("a", true)] [.loop "i" 2 [.load "x" 0 (.var "i"),
  .store 0 (.var "i") (.var "x")], .store 0 (.lit 0) (.var "x")]).checked = false
#guard (F32IndexedProgram.mk 2 [("a", true)] [.loop "i" 2 [.store 0 (.var "i") (.ofU32 (.var "i"))]]).checked

end Evidentc.Ir

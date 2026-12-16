import Evidentc.Ir
import Evidentc.Target.Memory
import Evidentc.Outcomes

/-!
# A small language of `u32` programs and an execution semantics with abnormal results

A program has `u32` parameters, named arrays of `u32` words, a body of statements and a result
expression. It returns an outcome of evidentc's outcome semantics (`Evidentc.Outcomes.Outcome`,
moved there from failure-outcomes): a value, or a declared failure (a name and a payload of
words) through the statement `fail`.

Expressions (`Ex`): variables, literals, wrapping `+` and `-`, a checked `+` whose overflow is
abnormal (`addC`), `/` whose zero divisor is abnormal, the read `load arr i` of word `i` of an
array, the length of an array (`len`), the eager `select op a b t f`, which evaluates the
comparison `a op b` and both values before choosing (as `Evidentc.Ir.Expr.select` and WGSL's
`select`), and the lazy `ite op a b t f`, which evaluates the comparison and then only the
chosen value (as Rust's `if`). Operands are evaluated from left to right, the comparison first.
The comparisons are those of the `u32` IR (`Evidentc.Ir.CmpOp`: `==` and unsigned `<`).

Statements (`St`): assignment (`set`, which also declares), a store to an array at a computed
index (the index first, then the value), `cond` (an `if`/`else` with real control flow), `fail`
(an early exit with a declared failure), `abort` (an explicit panic), `loop i k m body` (a
counted loop: the body runs `m` times with `i` set to `k`, `k + 1`, ...), `budget op a b m name
body` (`while a op b`, at most `m` iterations, then the declared failure `name`: a modelled,
handled resource failure), and the unbounded `whileLoop`.

## Results

`exec pol n st ss` runs the statements with a fuel `n`, the interpreter's step budget (each
statement executed takes one step, and so does reaching the end of a list). Its result
(`Res`) is one of: `ok (next st)`, the end of the statements in state `st`; `ok (exit o)`, an
early exit with outcome `o`; `abn a`, an abnormal event `a` (`Abn`); `fuel`, the fuel ran out.
Fuel is not a resource of the program: a result `fuel` says only that the interpreter stopped
(`Diverges`, in `Evidentc.Outcomes.Execution.Props`, is `fuel` for every fuel).

## Policies

What an abnormal event does depends on the target, so it is a parameter (`Policy`): a value
substituted for a division by zero or an overflowing checked sum, the behaviour out of range
(evidentc's `Oob`, shared with the indexed IR), and a value for an uninitialized variable;
`none` stops with `abn`. `Policy.strict` stops at every event; it is the semantics that the
analysis is proven against. The target policies are assumptions about the targets:
`Policy.rustRelease` (overflow checks off: the checked `+` wraps), `Policy.wgsl o` (division by
zero gives the dividend, § 8.8 of the WGSL specification; `+` wraps; an access
out of range does what `o` says; a variable reads its zero value). Rust with overflow checks
on is `Policy.strict`.

This module depends on Lean core and evidentc (with `Evidentc.Outcomes`).
-/

namespace Evidentc.Outcomes.Execution

open Evidentc Evidentc.Outcomes

abbrev U32 := BitVec 32

/-- Expressions. -/
inductive Ex where
  | var (x : String)
  | lit (v : U32)
  /-- Wrapping sum. -/
  | add (a b : Ex)
  /-- Wrapping difference. -/
  | sub (a b : Ex)
  /-- Checked sum: an overflow is the abnormal event `overflow`. -/
  | addC (a b : Ex)
  /-- Unsigned quotient: a zero divisor is the abnormal event `divZero`. -/
  | div (a b : Ex)
  /-- Word `i` of the array `arr`. -/
  | load (arr : String) (i : Ex)
  /-- The length of the array `arr`, as a `u32`. -/
  | len (arr : String)
  /-- Eager: evaluates `a`, `b`, `t` and `f`, then is `t` if `a op b` and `f` otherwise. -/
  | select (op : Ir.CmpOp) (a b t f : Ex)
  /-- Lazy: evaluates `a` and `b`, then only `t` if `a op b`, only `f` otherwise. -/
  | ite (op : Ir.CmpOp) (a b t f : Ex)
  deriving DecidableEq, Repr

/-- Statements. -/
inductive St where
  | set (x : String) (e : Ex)
  | store (arr : String) (i e : Ex)
  | cond (op : Ir.CmpOp) (a b : Ex) (th el : List St)
  | fail (name : String) (payload : List Ex)
  | abort
  /-- `m` iterations with the counter `i` set to `k`, `k + 1`, ..., `k + m - 1`. -/
  | loop (i : String) (k m : Nat) (body : List St)
  /-- While `a op b`: at most `m` iterations, then the failure `name` with an empty payload. -/
  | budget (op : Ir.CmpOp) (a b : Ex) (m : Nat) (name : String) (body : List St)
  | whileLoop (op : Ir.CmpOp) (a b : Ex) (body : List St)
  deriving Repr

/-- An abnormal event. -/
inductive Abn where
  | divZero (dividend : U32)
  | overflow (a b : U32)
  | oobRead (arr : String) (index : Nat)
  | oobWrite (arr : String) (index : Nat)
  | uninit (x : String)
  | noArray (arr : String)
  | lenRange (arr : String)
  | abort
  deriving DecidableEq, Repr

/-- The classes of abnormal events. -/
inductive AbnKind where
  /-- An operation that has no value in the mathematical model (`/` by zero, an overflowing
  checked sum): a panic in Rust with overflow checks, a substituted value in WGSL. -/
  | numeric
  /-- An access out of range, or to an array the host did not bind with a `u32` length. -/
  | memory
  /-- A read of a variable that holds no value. -/
  | indeterminate
  /-- An explicit panic. -/
  | abort
  deriving DecidableEq, Repr

def Abn.kind : Abn → AbnKind
  | .divZero _ | .overflow _ _ => .numeric
  | .oobRead _ _ | .oobWrite _ _ | .noArray _ | .lenRange _ => .memory
  | .uninit _ => .indeterminate
  | .abort => .abort

/-- What a target does on an event: a substitute value, or `none` (stop, `abn`). -/
structure Policy where
  divZero : U32 → Option U32
  overflow : U32 → U32 → Option U32
  oob : Oob
  uninit : Option U32

/-- Every event stops. Also Rust with overflow checks on (a debug build): `/` by zero and an
overflowing `+` panic, an index out of range panics, and rustc rejects a read of a variable
that may be uninitialized. -/
def Policy.strict : Policy := ⟨fun _ => none, fun _ _ => none, Oob.trap, none⟩

/-- Rust with overflow checks off (a release build): the checked `+`, printed as `+`, wraps. -/
def Policy.rustRelease : Policy := ⟨fun _ => none, fun a b => some (a + b), Oob.trap, none⟩

/-- WGSL, with the behaviour `o` out of range: `a / 0u` is `a` (§ 8.8), `+` wraps (§ 6.2.3),
and a `var` without initializer holds the zero value. -/
def Policy.wgsl (o : Oob) : Policy := ⟨fun a => some a, fun a b => some (a + b), o, some 0⟩

/-- The binding of `n` in an association list, the first one. -/
def look {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (m, v) :: r, n => if m = n then some v else look r n

/-- The first binding of `n` replaced by `w`. -/
def put {α : Type} : List (String × α) → String → α → List (String × α)
  | [], _, _ => []
  | (m, v) :: r, n, w => if m = n then (m, w) :: r else (m, v) :: put r n w

structure State where
  vars : List (String × U32)
  arrs : List (String × List U32)

def State.setVar (st : State) (x : String) (v : U32) : State := ⟨(x, v) :: st.vars, st.arrs⟩

/-- The value of an expression, or the first abnormal event. -/
def Ex.eval (p : Policy) (st : State) : Ex → Except Abn U32
  | .var x => match look st.vars x with
    | some v => .ok v
    | none => match p.uninit with
      | some v => .ok v
      | none => .error (.uninit x)
  | .lit v => .ok v
  | .add a b => do pure ((← a.eval p st) + (← b.eval p st))
  | .sub a b => do pure ((← a.eval p st) - (← b.eval p st))
  | .addC a b => do
    let x ← a.eval p st
    let y ← b.eval p st
    if x.toNat + y.toNat < 2 ^ 32 then pure (x + y)
    else match p.overflow x y with
      | some v => pure v
      | none => throw (.overflow x y)
  | .div a b => do
    let x ← a.eval p st
    let y ← b.eval p st
    if y = 0 then
      match p.divZero x with
      | some v => pure v
      | none => throw (.divZero x)
    else pure (x / y)
  | .load arr i => do
    let k ← i.eval p st
    match look st.arrs arr with
    | none => throw (.noArray arr)
    | some a => match p.oob.load a k with
      | some v => pure v
      | none => throw (.oobRead arr k.toNat)
  | .len arr => match look st.arrs arr with
    | none => .error (.noArray arr)
    | some a => if a.length < 2 ^ 32 then .ok (BitVec.ofNat 32 a.length) else .error (.lenRange arr)
  | .select op a b t f => do
    let x ← a.eval p st
    let y ← b.eval p st
    let vt ← t.eval p st
    let vf ← f.eval p st
    pure (if op.apply x y then vt else vf)
  | .ite op a b t f => do
    let x ← a.eval p st
    let y ← b.eval p st
    if op.apply x y then t.eval p st else f.eval p st

/-- The values of a list of expressions, from left to right. -/
def Ex.evalAll (p : Policy) (st : State) : List Ex → Except Abn (List U32)
  | [] => .ok []
  | e :: es => do
    let v ← e.eval p st
    let vs ← Ex.evalAll p st es
    pure (v :: vs)

/-- How statements end: at the end of the list in a state, or by an early exit. -/
inductive Flow where
  | next (st : State)
  | exit (o : Outcome U32 (List U32))

/-- The result of a run. -/
inductive Res (α : Type) where
  | ok (a : α)
  | abn (e : Abn)
  | fuel

/-- One statement: a final result (`done`), or the state and the statements to run next
(`go`). A loop iteration continues with the body followed by the rest of the loop. -/
inductive Next where
  | done (r : Res Flow)
  | go (st : State) (l : List St)

/-- Continue with `k v` after an expression, or stop with its event. -/
def Next.of {α : Type} (e : Except Abn α) (k : α → Next) : Next :=
  match e with
  | .ok v => k v
  | .error a => .done (.abn a)

def step (p : Policy) (st : State) (s : St) (ss : List St) : Next :=
  match s with
  | .set x e => Next.of (e.eval p st) fun v => .go (st.setVar x v) ss
  | .store arr i e => Next.of (i.eval p st) fun k => Next.of (e.eval p st) fun v =>
    match look st.arrs arr with
    | none => .done (.abn (.noArray arr))
    | some a => match p.oob.store a k v with
      | none => .done (.abn (.oobWrite arr k.toNat))
      | some a' => .go ⟨st.vars, put st.arrs arr a'⟩ ss
  | .cond op a b th el => Next.of (a.eval p st) fun x => Next.of (b.eval p st) fun y =>
    .go st ((if op.apply x y then th else el) ++ ss)
  | .fail name ps => Next.of (Ex.evalAll p st ps) fun vs => .done (.ok (.exit (.err name vs)))
  | .abort => .done (.abn .abort)
  | .loop i k m body => match m with
    | 0 => .go st ss
    | m + 1 => .go (st.setVar i (BitVec.ofNat 32 k)) (body ++ .loop i (k + 1) m body :: ss)
  | .budget op a b m name body => Next.of (a.eval p st) fun x => Next.of (b.eval p st) fun y =>
    if op.apply x y then
      match m with
      | 0 => .done (.ok (.exit (.err name [])))
      | m + 1 => .go st (body ++ .budget op a b m name body :: ss)
    else .go st ss
  | .whileLoop op a b body => Next.of (a.eval p st) fun x => Next.of (b.eval p st) fun y =>
    if op.apply x y then .go st (body ++ .whileLoop op a b body :: ss) else .go st ss

/-- Run statements with fuel `n`. -/
def exec (p : Policy) : Nat → State → List St → Res Flow
  | 0, _, _ => .fuel
  | _ + 1, st, [] => .ok (.next st)
  | n + 1, st, s :: ss => match step p st s ss with
    | .done r => r
    | .go st' l => exec p n st' l

structure Program where
  params : List String
  arrays : List String
  body : List St
  result : Ex

/-- The arguments and the arrays a host passes. -/
structure Input where
  args : List U32
  arrs : List (List U32)

def Program.init (p : Program) (inp : Input) : State :=
  ⟨p.params.zip inp.args, p.arrays.zip inp.arrs⟩

/-- The outcome of a program: the result expression after the body, or the outcome of an early
exit. -/
def Program.run (pol : Policy) (n : Nat) (p : Program) (inp : Input) :
    Res (Outcome U32 (List U32)) :=
  match exec pol n (p.init inp) p.body with
  | .ok (.next st) => match p.result.eval pol st with
    | .ok v => .ok (.ok v)
    | .error a => .abn a
  | .ok (.exit o) => .ok o
  | .abn a => .abn a
  | .fuel => .fuel

end Evidentc.Outcomes.Execution

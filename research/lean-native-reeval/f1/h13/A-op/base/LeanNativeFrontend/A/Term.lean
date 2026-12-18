import Evidentc.Frontend.Term

/-!
# A: the term language, with instance tags and a law-tagged constructor

A copy of `Evidentc.Frontend.Term` (`Exp`, `Body`, `Model` and their denotation), extended as in
PHASE1.md 4.1 (H-A). `Evidentc.Frontend.Term` is not edited.

* **Instance tag.** Each binary operation carries an `Inst`: which instance the reader found in
  the source. The reader decides the tag by `Expr` identity with a reference term (L1). The
  denotation does not read the tag, so the kernel checks the value of a node, not its tag; the
  tag is what a realization or a diagnostic can tell apart (L4/L5), never a kernel claim.
* **Law-tagged constructor.** `addAssoc t w a b c` denotes `(a + b) + c`, the source form, and
  carries a witness `w` that `+` on `BitVec 32` is associative. The translation writes
  `a + (b + c)`, and its correctness theorem uses `w` (`Exp.toIr_eval`). So the model's theorem
  stays `rfl`, and the witness is a constant of the model.
-/

namespace LeanNativeFrontend.A

open Evidentc.Frontend (lookup)

/-- The instance an operation was read from. -/
inductive Inst where
  /-- The standard instance of Lean core on `BitVec 32`. -/
  | std
  /-- The standard instance of `UInt32`, on the word `UInt32.toBitVec`. -/
  | u32
  deriving Repr, DecidableEq

/-- An expression over `n` variables in scope (as `Evidentc.Frontend.Exp`, plus the tags and
`addAssoc`). -/
inductive Exp (n : Nat) : Type where
  | var (i : Nat) (h : i < n := by decide)
  | lit (v : BitVec 32)
  | xor (t : Inst) (a b : Exp n)
  | and (t : Inst) (a b : Exp n)
  | or (t : Inst) (a b : Exp n)
  | not (a : Exp n)
  | add (t : Inst) (a b : Exp n)
  | sub (t : Inst) (a b : Exp n)
  | mul (t : Inst) (a b : Exp n)
  | div (t : Inst) (a b : Exp n)
  | rem (t : Inst) (a b : Exp n)
  | shl (a : Exp n) (k : Nat)
  | shr (a : Exp n) (k : Nat)
  | rotl (a : Exp n) (k : Nat)
  | shlBy (a b : Exp n)
  | shrBy (a b : Exp n)
  /-- `(a + b) + c`, written by the translation as `a + (b + c)` with the witness `w`. -/
  | addAssoc (t : Inst) (w : Std.Associative (α := BitVec 32) (· + ·)) (a b c : Exp n)
  /-- `if a < b then t else f`, unsigned. -/
  | select (a b t f : Exp n)
  /-- `if a = b then t else f`. -/
  | selectEq (a b t f : Exp n)

inductive Body : Nat → Type where
  | ret {n : Nat} (e : Exp n) : Body n
  | let_ {n : Nat} (name : String) (e : Exp n) (rest : Body (n + 1)) : Body n

structure Model where
  params : List String
  body : Body params.length

def Exp.denote {n : Nat} (ρ : List (BitVec 32)) : Exp n → BitVec 32
  | .var i _ => lookup ρ i
  | .lit v => v
  | .xor _ a b => a.denote ρ ^^^ b.denote ρ
  | .and _ a b => a.denote ρ &&& b.denote ρ
  | .or _ a b => a.denote ρ ||| b.denote ρ
  | .not a => ~~~(a.denote ρ)
  | .add _ a b => a.denote ρ + b.denote ρ
  | .sub _ a b => a.denote ρ - b.denote ρ
  | .mul _ a b => a.denote ρ * b.denote ρ
  | .div _ a b => a.denote ρ / b.denote ρ
  | .rem _ a b => a.denote ρ % b.denote ρ
  | .shl a k => a.denote ρ <<< k
  | .shr a k => a.denote ρ >>> k
  | .rotl a k => (a.denote ρ).rotateLeft k
  | .shlBy a b => a.denote ρ <<< b.denote ρ
  | .shrBy a b => a.denote ρ >>> b.denote ρ
  | .addAssoc _ _ a b c => (a.denote ρ + b.denote ρ) + c.denote ρ
  | .select a b t f => if a.denote ρ < b.denote ρ then t.denote ρ else f.denote ρ
  | .selectEq a b t f => if a.denote ρ = b.denote ρ then t.denote ρ else f.denote ρ

def Body.denote {n : Nat} : Body n → List (BitVec 32) → BitVec 32
  | .ret e, ρ => e.denote ρ
  | .let_ _ e rest, ρ => rest.denote (e.denote ρ :: ρ)

def Model.denote (m : Model) (args : List (BitVec 32)) : BitVec 32 := m.body.denote args

end LeanNativeFrontend.A

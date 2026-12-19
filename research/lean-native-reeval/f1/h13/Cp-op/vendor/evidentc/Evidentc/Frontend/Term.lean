import Evidentc.Ir

/-!
# A well-scoped term language for `u32` models

The typed representation between a model's Lean definition and the shared `u32` IR
(`Evidentc.Ir.Program`). A model is a list of parameter names and a body; the body is a
sequence of `let` bindings followed by a result expression. Variables are de Bruijn indices
into the bindings in scope, the latest `let` first and then the parameters in order, each with
a proof that it is below the number `n` of bindings in scope, so a term that reads a variable
outside its scope does not elaborate. The index is a natural number with that proof, not a
`Fin n`: a numeral of `Fin n` is taken modulo `n` (`(1 : Fin 1) = 0`), which would read another
variable instead of failing. Every value has type
`BitVec 32`; the parameters are the model's typed inputs.

The denotation is exact `BitVec 32` arithmetic: `+`, `-` and `*` modulo `2^32`, `/` and `%`
as `BitVec.udiv` and `BitVec.umod` (with `a / 0 = 0` and `a % 0 = a`), shifts and the
rotation as in Lean core. It is the meaning of the Lean definition the model was read from,
not of a target: the IR check (`Ir.Program.checked`) and the lowerings decide which of these
the targets can compute.

Each `let` keeps its name, and the parameters theirs, so that the generated IR reads like a
hand-written one; the names do not take part in the denotation.
-/

namespace Evidentc.Frontend

/-- An expression over `n` variables in scope. -/
inductive Exp (n : Nat) : Type where
  /-- The variable at index `i`; the proof is found by `decide` when not given. -/
  | var (i : Nat) (h : i < n := by decide)
  | lit (v : BitVec 32)
  | xor (a b : Exp n)
  | and (a b : Exp n)
  | or (a b : Exp n)
  | not (a : Exp n)
  | add (a b : Exp n)
  | sub (a b : Exp n)
  | mul (a b : Exp n)
  | div (a b : Exp n)
  | rem (a b : Exp n)
  /-- `a <<< k` by a constant amount. -/
  | shl (a : Exp n) (k : Nat)
  /-- `a >>> k` by a constant amount (logical). -/
  | shr (a : Exp n) (k : Nat)
  /-- `a` rotated left by a constant amount. -/
  | rotl (a : Exp n) (k : Nat)
  /-- `a <<< b` by a `BitVec 32` amount. -/
  | shlBy (a b : Exp n)
  /-- `a >>> b` by a `BitVec 32` amount. -/
  | shrBy (a b : Exp n)
  /-- `if a = b then t else f`. -/
  | selectEq (a b t f : Exp n)
  deriving Repr, DecidableEq

/-- A body over `n` variables in scope: a result, or a named `let` and the rest, which has one
more variable in scope. -/
inductive Body : Nat → Type where
  | ret {n : Nat} (e : Exp n) : Body n
  | let_ {n : Nat} (name : String) (e : Exp n) (rest : Body (n + 1)) : Body n
  deriving Repr

/-- A model: its parameter names, in order, and its body over them. -/
structure Model where
  params : List String
  body : Body params.length
  deriving Repr

/-- The value of variable `i`: the `i`-th of the values in scope. -/
def lookup (ρ : List (BitVec 32)) (i : Nat) : BitVec 32 := ρ.getD i 0

/-- The value of an expression, with `ρ` the values in scope (the latest `let` first, then the
parameters in order). -/
def Exp.denote {n : Nat} (ρ : List (BitVec 32)) : Exp n → BitVec 32
  | .var i _ => lookup ρ i
  | .lit v => v
  | .xor a b => a.denote ρ ^^^ b.denote ρ
  | .and a b => a.denote ρ &&& b.denote ρ
  | .or a b => a.denote ρ ||| b.denote ρ
  | .not a => ~~~(a.denote ρ)
  | .add a b => a.denote ρ + b.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .div a b => a.denote ρ / b.denote ρ
  | .rem a b => a.denote ρ % b.denote ρ
  | .shl a k => a.denote ρ <<< k
  | .shr a k => a.denote ρ >>> k
  | .rotl a k => (a.denote ρ).rotateLeft k
  | .shlBy a b => a.denote ρ <<< b.denote ρ
  | .shrBy a b => a.denote ρ >>> b.denote ρ
  | .selectEq a b t f => if a.denote ρ = b.denote ρ then t.denote ρ else f.denote ρ

/-- The value of a body: each `let` adds its value in front of the values in scope. -/
def Body.denote {n : Nat} : Body n → List (BitVec 32) → BitVec 32
  | .ret e, ρ => e.denote ρ
  | .let_ _ e rest, ρ => rest.denote (e.denote ρ :: ρ)

/-- The value of a model on its arguments, in the order of its parameters. -/
def Model.denote (m : Model) (args : List (BitVec 32)) : BitVec 32 := m.body.denote args

end Evidentc.Frontend

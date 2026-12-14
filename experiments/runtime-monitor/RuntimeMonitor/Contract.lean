import RefinedValues.Erase
import Evidentc.Target.Binary32

/-!
# A decidable fragment of contracts over named `u32` words

A contract is a formula about named words: the inputs and the outputs of one call. Which names
are inputs and which are outputs is the caller's declaration; a formula that mentions both is a
relation between input and output.

* `Term`: a name, a literal, or a wrapping sum or product of terms (a cheap specification, such
  as `x * 3 + 1`).
* `Atom`: `a ≤ b` and `a = b` on words; `within a b tol`, the tolerance `|a - b| ≤ tol` with
  the tolerance written in the atom, read on natural numbers so that nothing wraps
  (`Atom.within_iff_natAbs`); `pred p a`, a property of one word from
  `RefinedValues.Pred` (`nonzero`, `below n`); and `withinF32 a b tol`, a tolerance between two
  binary32 values (`F32Within`), which is in the language and outside the fragment for which a
  monitor is generated (`Atom.inFragment`).
* `Contract`: atoms under `and`, `or` and `not`; `Contract.imp p q` is `not p or q`, the form
  of a precondition and a postcondition about one call.

`Contract.Holds ρ c` is the modeled predicate, on an environment `ρ` of named words
(`RefinedValues.Env`); it is decidable for every contract, including the binary32 atom. Nothing
in this file mentions a generator or the IR: `RuntimeMonitor.Monitor` relates a generated
program to `Holds`.

Searched before defining: `Evident.Verification.Contract` is a pair of predicates of one 32-bit state from
a vocabulary of one predicate (`nonzero`), with no relation between input and output;
`ContractVacuity.Spec` is a pair of arbitrary propositions, with no syntax to generate from
(`RuntimeMonitor.Kernel` gives the `Spec` of a contract); `RefinedValues.Pred` is the syntax of
a property of one word and is reused as the atom `pred`; `Evidentc.Ir.Expr` is the target of
generation, with no formula. No experiment has a formula language over named words.
-/

namespace RuntimeMonitor

open RefinedValues (Env Pred)

/-- A word: a named value, a literal, or a wrapping sum or product. -/
inductive Term where
  | var (name : String)
  | lit (v : BitVec 32)
  | add (a b : Term)
  | mul (a b : Term)
  deriving Repr, DecidableEq

def Term.val (ρ : Env) : Term → BitVec 32
  | .var n => ρ n
  | .lit v => v
  | .add a b => a.val ρ + b.val ρ
  | .mul a b => a.val ρ * b.val ρ

/-- The names a term reads. -/
def Term.names : Term → List String
  | .var n => [n]
  | .lit _ => []
  | .add a b | .mul a b => a.names ++ b.names

open Evidentc.Binary32 in
/-- The tolerance between two binary32 values, on the numbers they represent: `x`, `y` and `tol`
are finite and `|x - y| ≤ tol`, in units of `2^-149`, where every finite value is a whole number
of units (`Evidentc.Binary32.signedUnits`), so the difference is exact and not rounded. -/
def F32Within (x y tol : BitVec 32) : Prop :=
  isFinite x = true ∧ isFinite y = true ∧ isFinite tol = true ∧
    signedUnits x - signedUnits y ≤ signedUnits tol ∧ signedUnits y - signedUnits x ≤ signedUnits tol

instance (x y tol : BitVec 32) : Decidable (F32Within x y tol) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

inductive Atom where
  /-- `a ≤ b`, unsigned. -/
  | le (a b : Term)
  | eq (a b : Term)
  /-- `|a - b| ≤ tol` on natural numbers. -/
  | within (a b : Term) (tol : BitVec 32)
  /-- A property of one word (`RefinedValues.Pred`). -/
  | pred (p : Pred) (a : Term)
  /-- `|a - b| ≤ tol` on the binary32 values with these bits (`F32Within`). -/
  | withinF32 (a b : Term) (tol : BitVec 32)
  deriving Repr, DecidableEq

def Atom.Holds (ρ : Env) : Atom → Prop
  | .le a b => (a.val ρ).toNat ≤ (b.val ρ).toNat
  | .eq a b => a.val ρ = b.val ρ
  | .within a b tol =>
    (a.val ρ).toNat ≤ (b.val ρ).toNat + tol.toNat ∧ (b.val ρ).toNat ≤ (a.val ρ).toNat + tol.toNat
  | .pred p a => p.holds (a.val ρ)
  | .withinF32 a b tol => F32Within (a.val ρ) (b.val ρ) tol

instance (ρ : Env) (a : Atom) : Decidable (a.Holds ρ) :=
  match a with
  | .le .. => inferInstanceAs (Decidable (_ ≤ _))
  | .eq .. => inferInstanceAs (Decidable (_ = _))
  | .within .. => inferInstanceAs (Decidable (_ ∧ _))
  | .pred p t => inferInstanceAs (Decidable (p.holds (t.val ρ)))
  | .withinF32 .. => inferInstanceAs (Decidable (F32Within _ _ _))

/-- **The tolerance atom is the absolute difference of the two natural numbers.** -/
theorem Atom.within_iff_natAbs (ρ : Env) (a b : Term) (tol : BitVec 32) :
    (Atom.within a b tol).Holds ρ ↔
      (((a.val ρ).toNat : Int) - ((b.val ρ).toNat : Int)).natAbs ≤ tol.toNat := by
  show _ ∧ _ ↔ _
  omega

def Atom.names : Atom → List String
  | .le a b | .eq a b | .within a b _ | .withinF32 a b _ => a.names ++ b.names
  | .pred _ a => a.names

/-- The atom is in the fragment for which a monitor is generated: every atom but the binary32
tolerance. -/
def Atom.inFragment : Atom → Bool
  | .withinF32 .. => false
  | _ => true

inductive Contract where
  | atom (a : Atom)
  | and (p q : Contract)
  | or (p q : Contract)
  | not (p : Contract)
  deriving Repr, DecidableEq

/-- **The modeled predicate.** -/
def Contract.Holds (ρ : Env) : Contract → Prop
  | .atom a => a.Holds ρ
  | .and p q => p.Holds ρ ∧ q.Holds ρ
  | .or p q => p.Holds ρ ∨ q.Holds ρ
  | .not p => ¬ p.Holds ρ

instance Contract.decHolds (ρ : Env) : (c : Contract) → Decidable (c.Holds ρ)
  | .atom a => inferInstanceAs (Decidable (a.Holds ρ))
  | .and p q => @instDecidableAnd _ _ (decHolds ρ p) (decHolds ρ q)
  | .or p q => @instDecidableOr _ _ (decHolds ρ p) (decHolds ρ q)
  | .not p => @instDecidableNot _ (decHolds ρ p)

/-- `p` implies `q`: a precondition and a postcondition about one call. -/
def Contract.imp (p q : Contract) : Contract := .or (.not p) q

theorem Contract.imp_holds (ρ : Env) (p q : Contract) :
    (p.imp q).Holds ρ ↔ (p.Holds ρ → q.Holds ρ) := by
  show ¬ _ ∨ _ ↔ _
  exact Decidable.imp_iff_not_or.symm

def Contract.names : Contract → List String
  | .atom a => a.names
  | .and p q | .or p q => p.names ++ q.names
  | .not p => p.names

def Contract.inFragment : Contract → Bool
  | .atom a => a.inFragment
  | .and p q | .or p q => p.inFragment && q.inFragment
  | .not p => p.inFragment

/-- The contract is in the fragment and reads only names of the signature `sig`. -/
def Contract.supported (sig : List String) (c : Contract) : Bool :=
  c.inFragment && c.names.all sig.contains

end RuntimeMonitor

import ContractVacuity.Spec
import Evident.Verification.Contract

/-!
# The contracts of evident-std are not vacuous

evident-std's contracts (`Evident.Verification.Contract`) are pairs of predicates from a closed
vocabulary (`Evident.Verification.StatePred`) over `BitVec 32`. A contract is a specification here
(`Contract.toSpec`) with the same soundness (`Contract.sound_iff`).

Every predicate of the vocabulary has an input that satisfies it and one that does not
(`StatePred.yes`, `StatePred.no`), so every contract has a witness (`Contract.witness`)
and none is vacuous (`Contract.not_vacuous`). The proofs go by cases on the predicate: a
predicate added to the vocabulary does not compile here until it has both inputs, and a
predicate that every state satisfies (a trivial `ensures`) or none does (an unsatisfiable
`requires`) cannot have them.

The vocabulary has one predicate, so there is one contract, `⟨.nonzero, .nonzero⟩`
(`Contract.all`, `Contract.mem_all`): the contract of the xorshift32 step. Its
certificate (`stepCertificate`) has the witness input 1, output 0, and a proof that its
precondition covers the intended domain, every nonzero state. That this domain is the one
intended is not proven (`Review.none`).
-/

open Evident.Verification

namespace ContractVacuity

/-- An evident-std contract as a specification. -/
def Contract.toSpec (c : Contract) : Spec (BitVec 32) (BitVec 32) :=
  ⟨c.requires.holds, fun _ y => c.ensures.holds y⟩

theorem Contract.sound_iff (c : Contract) (f : BitVec 32 → BitVec 32) :
    c.Sound f ↔ (Contract.toSpec c).Sound f :=
  Iff.rfl

/-- A state that satisfies the predicate. -/
def StatePred.yes : StatePred → BitVec 32
  | .nonzero => 1

/-- A state that does not satisfy the predicate. -/
def StatePred.no : StatePred → BitVec 32
  | .nonzero => 0

theorem StatePred.holds_yes (p : StatePred) : p.holds (StatePred.yes p) := by
  cases p <;> simp only [StatePred.holds, StatePred.yes] <;> decide

theorem StatePred.not_holds_no (p : StatePred) : ¬ p.holds (StatePred.no p) := by
  cases p <;> simp only [StatePred.holds, StatePred.no] <;> decide

/-- The witness of a contract: an input that satisfies `requires`, and an output that does
not satisfy `ensures`. -/
def Contract.witness (c : Contract) : (Contract.toSpec c).Witness :=
  ⟨StatePred.yes c.requires, StatePred.no c.ensures, StatePred.holds_yes c.requires,
    StatePred.not_holds_no c.ensures⟩

/-- No contract of the vocabulary is vacuous. -/
theorem Contract.not_vacuous (c : Contract) : ¬ (Contract.toSpec c).Vacuous :=
  Spec.not_vacuous_of_witness _ (Contract.witness c)

/-- Every contract of the vocabulary. -/
def Contract.all : List Contract :=
  StatePred.all.flatMap fun r => StatePred.all.map fun e => ⟨r, e⟩

theorem Contract.mem_all (c : Contract) : c ∈ Contract.all := by
  simp only [Contract.all, List.mem_flatMap, List.mem_map]
  exact ⟨c.requires, StatePred.mem_all _, c.ensures, StatePred.mem_all _, by cases c; simp⟩

/-- The vocabulary has exactly one contract. -/
theorem Contract.all_eq : Contract.all = [⟨.nonzero, .nonzero⟩] := rfl

/-- The witness of the one contract: input 1, output 0. -/
theorem stepWitness_eq : (Contract.witness ⟨.nonzero, .nonzero⟩).input = 1 ∧
    (Contract.witness ⟨.nonzero, .nonzero⟩).output = 0 :=
  ⟨rfl, rfl⟩

/-- The certificate of the one contract, for the intended domain of nonzero states:
coverage proven, adequacy not reviewed. -/
def stepCertificate :
    Certificate (Contract.toSpec ⟨.nonzero, .nonzero⟩) (fun x => x ≠ 0) :=
  ⟨Contract.witness _, .proven fun _ h => h, .none⟩

end ContractVacuity

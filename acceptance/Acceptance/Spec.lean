import Acceptance.Model

/-!
# The specification of the decision

What `docs/experiment-acceptance-policy.md` (sections 2, 5 and 6) asks of a decision, stated as
propositions about the input and independently of `Acceptance.Evaluate`: the evaluator decides
requirement by requirement with a match on the requirement, this module states applicability
as the union of the rows of section 6 and the class by the strings the classifier prints.
`Acceptance.Properties` proves that the evaluator decides exactly this.

The specification is about the facts as supplied. That a fact is true of the repository is
the collector's responsibility and is outside the model.
-/

namespace Acceptance.Spec

open Acceptance

/-- A full commit name: 40 or 64 lowercase hexadecimal digits. -/
def Commit (s : String) : Prop :=
  (s.length = 40 ∨ s.length = 64) ∧
    ∀ c ∈ s.toList, ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')

/-- The signal is supplied exactly once, with the value `absent`. Every other case (present,
missing, repeated, another value) counts as the signal holding: unknown applies. -/
def Absent (i : Input) (s : Signal) : Prop :=
  ∃ x, i.signals.filter (·.signal == s.id) = [x] ∧ x.value = "absent"

/-- The requirements of every change of class N (policy, section 6, last paragraph but
three). -/
def everyN : List Req := [.cls, .revision, .checks, .run, .closure, .existing, .resources, .record]

/-- The requirements of every change of class R. -/
def everyR : List Req := [.cls, .revision, .checks]

/-- The requirements that each row of the table of section 6 adds, and the two sentences after
it (a tested claim adds A-reproducible and A-observed). The unit's `theorems` concern class R
only. -/
def adds : Signal → List Req
  | .proof => [.axioms, .binding]
  | .codegen => [.oracle, .generated, .license, .observed]
  | .assurance => [.binding, .observed]
  | .performance => [.environment]
  | .hardware => [.environment]
  | .testedClaim => [.reproducible, .observed]
  | .unitTheorems => []

/-- A requirement applies: for class N, one of every change's or one that a signal that is
not absent adds; for class R, one of every change's, or A-axioms and A-binding unless the
unit is known to have no theorems; for any other class (S, X, or a string that names no
class), every requirement, so that the report lists them all. -/
def Applies (i : Input) (r : Req) : Prop :=
  (i.cls = "N" ∧ (r ∈ everyN ∨ ∃ s, ¬ Absent i s ∧ r ∈ adds s)) ∨
  (i.cls = "R" ∧ (r ∈ everyR ∨ (¬ Absent i .unitTheorems ∧ (r = .axioms ∨ r = .binding)))) ∨
  (i.cls ≠ "N" ∧ i.cls ≠ "R")

/-- A requirement is met: A-class when the class is N or R; any other when exactly one fact
names it and its status is `met`. -/
def Met (i : Input) (r : Req) : Prop :=
  (r = .cls ∧ (i.cls = "N" ∨ i.cls = "R")) ∨
  (r ≠ .cls ∧ ∃ f, i.facts.filter (·.requirement == r.id) = [f] ∧ f.status = "met")

/-- The input is well formed: the schema and policy version are this evaluator's, the class is
one of the four, every fact names a requirement that is supplied (not A-class), and every
signal names a signal. -/
def WellFormed (i : Input) : Prop :=
  i.schema = factsSchema ∧ i.policyVersion = policyVersion ∧
  (i.cls = "N" ∨ i.cls = "R" ∨ i.cls = "S" ∨ i.cls = "X") ∧
  (∀ f ∈ i.facts, ∃ r : Req, r ≠ .cls ∧ r.id = f.requirement) ∧
  (∀ x ∈ i.signals, ∃ s : Signal, s.id = x.signal)

/-- Revision binding: the decision is for a base and a head named by full commit names,
under the policy of this evaluator's digest, and A-revision is met. -/
def Bound (i : Input) : Prop :=
  Commit i.base ∧ Commit i.head ∧ i.policyDigest = policyDigest ∧ Met i .revision

/-- Eligible (policy, section 2): a well-formed input of class N or R, every applicable
requirement met, and the revision binding holds. -/
def Eligible (i : Input) : Prop :=
  WellFormed i ∧ (i.cls = "N" ∨ i.cls = "R") ∧ (∀ r, Applies i r → Met i r) ∧ Bound i

end Acceptance.Spec

/-!
# The vocabulary of the experiment acceptance policy

This module gives the terms of `docs/experiment-acceptance-policy.md` (version 0.3.0) as Lean
types and data: the change classes (section 3), the mandatory requirements (section 5), the
signals that decide applicability by kind of experiment (section 6), and the input that a
collector supplies. It contains definitions only; the evaluation is `Acceptance.Evaluate`,
the specification `Acceptance.Spec`, and the theorems relating them `Acceptance.Properties`.

The input is deliberately made of strings, as a JSON document gives them: what a fact, a
signal or a class means is decided here, so that a malformed value (a status that is none of
the three, a missing or repeated entry, an unknown name) is a case of the model, with a proof
of how it is treated, and not something a parser decided before the model saw it.

Nothing here is trusted to be true of the repository: the input describes facts that a
collector supplies. Whether those facts are true is outside the model.
-/

namespace Acceptance

/-- The version of the policy that this evaluator implements. -/
def policyVersion : String := "0.3.0"

/-- The digest of the policy text that this evaluator implements: the SHA-256 of the bytes of
`docs/experiment-acceptance-policy.md` of version 0.3.0 (policy, section 5, "Decision
record"). A facts document for a base whose policy has another digest is not decided. The
self-test of the package compares this with the file. -/
def policyDigest : String :=
  "sha256:e299cc98ca94ccd477655eb92a6c15688d8cdc288dabdee3e0a667154659cc1d"

/-- The schema of the facts document. -/
def factsSchema : String := "takakazu.acceptance.facts/1"

/-- The change classes of the policy, section 3. -/
inductive Cls where
  | N
  | R
  | S
  | X
  deriving DecidableEq, Repr

def Cls.id : Cls → String
  | .N => "N"
  | .R => "R"
  | .S => "S"
  | .X => "X"

/-- The class named by a string of the classifier's output; `none` for anything else. -/
def Cls.ofString? : String → Option Cls
  | "N" => some .N
  | "R" => some .R
  | "S" => some .S
  | "X" => some .X
  | _ => none

/-- The mandatory requirements of the policy, section 5, in its order. -/
inductive Req where
  | cls
  | revision
  | checks
  | run
  | axioms
  | binding
  | observed
  | reproducible
  | oracle
  | generated
  | closure
  | license
  | existing
  | resources
  | record
  | environment
  deriving DecidableEq, Repr

/-- The identifier of a requirement, as in the policy. -/
def Req.id : Req → String
  | .cls => "A-class"
  | .revision => "A-revision"
  | .checks => "A-checks"
  | .run => "A-run"
  | .axioms => "A-axioms"
  | .binding => "A-binding"
  | .observed => "A-observed"
  | .reproducible => "A-reproducible"
  | .oracle => "A-oracle"
  | .generated => "A-generated"
  | .closure => "A-closure"
  | .license => "A-license"
  | .existing => "A-existing"
  | .resources => "A-resources"
  | .record => "A-record"
  | .environment => "A-environment"

/-- Every requirement, in the order of the policy. -/
def Req.all : List Req :=
  [.cls, .revision, .checks, .run, .axioms, .binding, .observed, .reproducible, .oracle,
    .generated, .closure, .license, .existing, .resources, .record, .environment]

/-- The facts that decide applicability (policy, section 6): the five kinds of experiment,
whether the experiment has a tested claim, and, for class R, whether the inserted unit has
`theorems`. Each is computed by the trusted side from the files of the change; the input has
no field for an author's label. -/
inductive Signal where
  | proof
  | codegen
  | assurance
  | performance
  | hardware
  | testedClaim
  | unitTheorems
  deriving DecidableEq, Repr

def Signal.id : Signal → String
  | .proof => "proof"
  | .codegen => "code-generation"
  | .assurance => "assurance"
  | .performance => "performance"
  | .hardware => "hardware-observation"
  | .testedClaim => "tested-claim"
  | .unitTheorems => "unit-theorems"

def Signal.all : List Signal :=
  [.proof, .codegen, .assurance, .performance, .hardware, .testedClaim, .unitTheorems]

/-- One fact as supplied: the requirement's identifier, a status (`met`, `unmet` or
`unknown`; any other string is malformed) and the reason. -/
structure RawFact where
  requirement : String
  status : String
  reason : String
  deriving DecidableEq, Repr

/-- One signal as supplied: its identifier, a value (`present` or `absent`; any other string
is malformed) and the reason. -/
structure RawSignal where
  signal : String
  value : String
  reason : String
  deriving DecidableEq, Repr

/-- The input of one decision, as the facts document gives it. `cls` is the class that the
classifier of the base printed; `policyDigest` is the digest of the policy at the base
(the empty string when the base has none). A-class is not supplied: it is the class. -/
structure Input where
  schema : String
  policyVersion : String
  policyDigest : String
  base : String
  head : String
  cls : String
  signals : List RawSignal
  facts : List RawFact
  deriving DecidableEq, Repr

/-- A fact after reading: met, unmet with a reason, or unknown with a reason. -/
inductive Fact where
  | met
  | unmet (reason : String)
  | unknown (reason : String)
  deriving DecidableEq, Repr

/-- A signal after reading. Unknown applies (policy, section 6). -/
inductive SignalValue where
  | present
  | absent
  | unknown
  deriving DecidableEq, Repr

/-- What the decision reports for one requirement. -/
inductive Outcome where
  | met
  | unmet (reason : String)
  | unknown (reason : String)
  | notApplicable
  deriving DecidableEq, Repr

/-- A decision: the identities it was computed for, the class, every requirement with its
outcome (all of them, in the order of the policy), the structural problems of the input, and
whether the change is eligible. -/
structure Decision where
  policyVersion : String
  policyDigest : String
  base : String
  head : String
  cls : Cls
  results : List (Req × Outcome)
  structural : List String
  eligible : Bool
  deriving DecidableEq, Repr

end Acceptance

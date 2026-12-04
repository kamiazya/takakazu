import Acceptance.Model

/-!
# The evaluation of the acceptance policy

The executable decision of `docs/experiment-acceptance-policy.md` (section 2): given the
facts that a collector supplies, it reads each fact and signal, decides which requirements
apply, reports every requirement with its outcome, lists the structural problems of the
input, and computes whether the change is eligible. Everything here is a total, Boolean
computation over all requirements, with no early exit; what it means is stated separately, as
propositions, in `Acceptance.Spec`, and `Acceptance.Properties` proves that the two agree.
-/

namespace Acceptance

namespace Input

variable (i : Input)

/-- The class: the one named, or X when the string names none (an unreadable class is X,
policy section 3). -/
def clsOf : Cls := (Cls.ofString? i.cls).getD .X

/-- The supplied facts about one requirement. -/
def factsFor (r : Req) : List RawFact := i.facts.filter (·.requirement == r.id)

/-- A fact as read. A-class is the class. Every other requirement needs exactly one entry
whose status is one of the three; anything else is unknown, with the reason. -/
def factOf (r : Req) : Fact :=
  if r = .cls then
    match i.clsOf with
    | .N | .R => .met
    | c => .unmet s!"the class is {c.id}"
  else
    match i.factsFor r with
    | [f] =>
      if f.status == "met" then .met
      else if f.status == "unmet" then .unmet f.reason
      else if f.status == "unknown" then .unknown f.reason
      else .unknown s!"malformed: the status `{f.status}` is none of met, unmet, unknown"
    | [] => .unknown "no fact was supplied"
    | _ => .unknown "malformed: more than one fact was supplied"

/-- A signal as read: exactly one entry with value `present` or `absent`; anything else is
unknown. -/
def signalOf (s : Signal) : SignalValue :=
  match i.signals.filter (·.signal == s.id) with
  | [x] => if x.value == "present" then .present else if x.value == "absent" then .absent
    else .unknown
  | _ => .unknown

/-- Whether a signal counts: everything but a well-formed `absent`. -/
def fires (s : Signal) : Bool := i.signalOf s != .absent

end Input

/-- Applicability for class N (policy, section 6): the requirements of every change of class
N, and those that each kind adds. -/
def appliesN (f : Signal → Bool) : Req → Bool
  | .cls | .revision | .checks | .run | .closure | .existing | .resources | .record => true
  | .axioms => f .proof
  | .binding => f .proof || f .assurance
  | .observed => f .codegen || f .assurance || f .testedClaim
  | .reproducible => f .testedClaim
  | .oracle | .generated | .license => f .codegen
  | .environment => f .performance || f .hardware

/-- Applicability for class R (policy, section 6, last paragraph but two). -/
def appliesR (f : Signal → Bool) : Req → Bool
  | .cls | .revision | .checks => true
  | .axioms | .binding => f .unitTheorems
  | _ => false

/-- Applicability. For classes S and X every requirement is reported: the change is not
eligible whatever they say, and the report then lists every fact. -/
def applies : Cls → (Signal → Bool) → Req → Bool
  | .N, f, r => appliesN f r
  | .R, f, r => appliesR f r
  | _, _, _ => true

def Fact.toOutcome : Fact → Outcome
  | .met => .met
  | .unmet w => .unmet w
  | .unknown w => .unknown w

/-- An outcome that does not prevent eligibility. -/
def Outcome.ok : Outcome → Bool
  | .met | .notApplicable => true
  | _ => false

def isHexLower (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A full commit name: 40 or 64 lowercase hexadecimal digits. -/
def isCommit (s : String) : Bool :=
  (s.length == 40 || s.length == 64) && s.toList.all isHexLower

/-- Requirement identifiers that a collector may supply (all but A-class). -/
def suppliable (name : String) : Bool := Req.all.any fun r => r != .cls && r.id == name

def knownSignal (name : String) : Bool := Signal.all.any (·.id == name)

namespace Input

variable (i : Input)

/-- The structural problems of the input. Each makes the decision not eligible, whatever the
facts say. -/
def structural : List String :=
  (if i.schema == factsSchema then [] else [s!"the schema is not {factsSchema}"]) ++
  (if i.policyVersion == Acceptance.policyVersion then []
    else [s!"the policy version is not {Acceptance.policyVersion}"]) ++
  (if i.policyDigest == Acceptance.policyDigest then []
    else ["the policy digest is not that of the policy this evaluator implements"]) ++
  (if isCommit i.base then [] else ["the base is not a full commit name"]) ++
  (if isCommit i.head then [] else ["the head is not a full commit name"]) ++
  (if (Cls.ofString? i.cls).isSome then [] else [s!"the class `{i.cls}` is not N, R, S or X"]) ++
  (i.facts.filter (!suppliable ·.requirement)).map
    (fun f => s!"a fact names `{f.requirement}`, which is not a requirement that is supplied") ++
  (i.signals.filter (!knownSignal ·.signal)).map
    (fun s => s!"a signal names `{s.signal}`, which is not a signal")

/-- The outcome of every requirement, in the order of the policy. -/
def results : List (Req × Outcome) :=
  Req.all.map fun r =>
    (r, if applies i.clsOf i.fires r then (i.factOf r).toOutcome else .notApplicable)

end Input

/-- The decision. Eligible exactly when the input has no structural problem, the class is N or
R and no requirement has an outcome other than met or not applicable. -/
def evaluate (i : Input) : Decision where
  policyVersion := i.policyVersion
  policyDigest := i.policyDigest
  base := i.base
  head := i.head
  cls := i.clsOf
  results := i.results
  structural := i.structural
  eligible := i.structural.isEmpty && (i.clsOf == .N || i.clsOf == .R) &&
    i.results.all (·.2.ok)

/-- A decision is current for a merge of `head` onto `base` under the policy of digest
`digest` when it is eligible and was computed for exactly those three. -/
def Decision.currentFor (d : Decision) (base head digest : String) : Bool :=
  d.eligible && d.base == base && d.head == head && d.policyDigest == digest

end Acceptance

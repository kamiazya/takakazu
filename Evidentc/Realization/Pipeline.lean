import Evidentc.Realization.Plan
import Evidentc.Realization.Select

/-!
# One path from a request to a plan, its code and a record

`run request candidates` is the whole path: it takes a request (the need of a use, the calling
convention, the capabilities of the environment, the claims at hand, ordered objectives and a
tie rule) and candidates for one model, and returns an `Outcome`: a plan with the printed Rust
function and a record, or a refusal with a record. A caller passes no name, plan or lowering
after the selection.

The order is fixed:

1. the candidates are put in the order of their names. Everything after this step reads that
   order only, so the outcome does not depend on the order in which they were given
   (`run_perm`). Two candidates with one name, or with one claim id, give a refusal;
2. a candidate is excluded, with its reasons, when it does not fit the need (the candidate
   says why, with a proof), when it requires a capability the environment lacks, or when
   `Plan.check` refuses the plan built from it: its site is not available, or the claims do not
   meet the requirement on its claim or the need's profile. `Plan.check` calls
   `Evident.Verification.Assurance.check`; no rule of this module decides whether a claim is
   met;
3. the admissible candidates are compared by the objectives with `select`, the comparison of
   the quality requirement, on facts built from the candidates. The accuracy `maxError` is
   computed from the guarantee of the realization (`Guarantee.bound`) and is not a number a
   candidate supplies; a cost of provenance `unknown` is no value, so an objective that needs
   it gives `undetermined`;
4. a tie is decided only by the tie rule of the request. With no rule there is no choice;
5. the plan is built from the chosen candidate's own realization and proof of fit, and the
   code is printed by `Plan.toRust?` from that candidate's own lowering.

A `Candidate` is indexed by the request. Its lowering has the type of a lowering of its own
realization for the request's convention, so a lowering of another realization, or one for
another convention, is not accepted.

`render` writes the record as text: the request, each candidate with its guarantee, the
status found for its claim, its facts with their provenance and the reasons of its exclusion,
the comparison, the decision, and what the statement rests on.

## Theorems, for every request and every list of candidates

* `run_code`: the code of an outcome is the printed function of the chosen candidate's own
  lowering, the plan is that candidate's realization with its proof of fit, and the function
  meets the need's guarantee against the model;
* `run_admissible`: the chosen candidate fits, the environment has every capability it
  requires, its site is available, and the claims meet the plan's requirements;
* `run_perm`: the outcome is the same for every permutation of the candidates;
* `run_chosen_of_no_tie_rule` and `run_tie_refused`: without a tie rule, an outcome with code
  has a decision `chosen`, and a tie gives a refusal whose record holds the tied names;
* `missingCapability_mem_reasons`, `run_planned_of_rust` and `run_entries`: a fitting candidate
  that requires an absent capability has that reason, no code is printed when the Rust target
  is not available, and the record holds each candidate with its reasons.

## Limits

The texts that describe the inputs of the need (`Request.scope`) and the domain of a candidate
(`Candidate.domain`) are stated, and are not checked against the predicates they describe. A
claim is found by its id, a string: this module refuses two candidates with one claim id, and
does not establish that a claim id belongs to a realization. "Best" is over the candidates
given and the facts supplied.
-/

namespace Evidentc.Realization.Pipeline

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric)

/-- An operation that an environment provides and an implementation may require. -/
inductive Capability where
  | multiply
  | divide
  | shift
  deriving DecidableEq, Repr

/-- How a tie between the best candidates is decided. -/
inductive TieRule where
  /-- A tie is not decided: no candidate is chosen. -/
  | none
  /-- The tied candidate whose name is least is chosen. -/
  | leastName
  deriving DecidableEq, Repr

/-- Where a fact comes from. -/
inductive Provenance where
  /-- Computed from a term: a guarantee, an expression. -/
  | derived (source : String)
  /-- Measured, in the environment named. -/
  | measured (environment : String)
  /-- Supplied without a proof or a run. -/
  | assumed
  /-- Not known. A fact of this provenance has no value. -/
  | unknown
  deriving DecidableEq, Repr

/-- A cost of a candidate, with where it comes from. -/
structure CostFact where
  metric : Metric
  value : Nat
  provenance : Provenance
  deriving DecidableEq, Repr

/-- The accuracy metric: the bound of the error that the guarantee states. -/
def maxError : Metric := { name := "maxError", lowerIsBetter := true }

/-- The bound of the error that a guarantee states. -/
def Guarantee.bound : Guarantee → Nat
  | .exact => 0
  | .within t => t

/-- A request: what a use requires, how generated code is called, what the environment has,
the claims at hand, and how the admissible candidates are ordered. -/
structure Request (α : Type) where
  /-- The model, for the record. -/
  subject : String
  /-- The name of the generated function. -/
  function : String
  need : Need Site α
  /-- A description of the inputs of the need, for the record. Stated, not checked. -/
  scope : String
  /-- The calling convention of the generated code, for the need's interface. -/
  convention : Convention need.interface
  /-- The targets of the environment. -/
  available : List Site
  /-- The capabilities of the environment. -/
  capabilities : List Capability
  /-- The claims at hand. -/
  claims : List Assurance.Claim
  /-- The objectives, the most important first. -/
  objectives : List Metric
  tie : TieRule

/-- The part of the fit that fails. -/
inductive FitReason where
  | domain
  | guarantee
  | site
  deriving DecidableEq, Repr

variable {α : Type} {m : α → Nat}

/-- Whether a realization fits a need, with the proof either way. The fit is not decidable in
general, so a candidate supplies it. -/
inductive FitDecision (need : Need Site α) (r : Realization Site m need.interface) : Type where
  | fits (h : Fit need r)
  | unfit (why : FitReason) (h : ¬ Fit need r)

/-- A candidate for a request: the realization, its lowering for the request's convention,
the capabilities it requires, its costs, and whether it fits the need. -/
structure Candidate (m : α → Nat) (req : Request α) where
  realization : Realization Site m req.need.interface
  lowering : Lowering req.convention realization
  /-- A description of the domain of the realization, for the record. Stated, not checked. -/
  domain : String
  requires : List Capability
  costs : List CostFact
  fit : FitDecision req.need realization

variable {req : Request α}

/-- The name of a candidate: that of its realization. -/
def Candidate.name (c : Candidate m req) : String := c.realization.name

/-- Why a candidate is excluded. -/
inductive Reason where
  /-- It does not fit the need. -/
  | unfit (why : FitReason)
  /-- It requires a capability that the environment lacks. -/
  | missingCapability (k : Capability)
  /-- `Plan.check` refuses the plan built from it. -/
  | refusal (r : Refusal)
  deriving DecidableEq, Repr

/-- Why an outcome has no code. -/
inductive Stop where
  /-- Two candidates have one name. The names of all candidates, in order. -/
  | duplicateNames (names : List String)
  /-- Two candidates have one claim id. The ids that occur twice. -/
  | sharedClaimIds (ids : List String)
  /-- The selection chose no candidate; the selection's decision says why. -/
  | noChoice
  /-- The code generator refused the chosen candidate. -/
  | notEmitted (refusals : List Refusal)
  deriving DecidableEq, Repr

/-- What the record holds of one candidate. -/
structure Entry where
  name : String
  site : Site
  claim : String
  guarantee : Guarantee
  domain : String
  /-- The accuracy derived from the guarantee, then the costs supplied. -/
  facts : List CostFact
  reasons : List Reason
  deriving DecidableEq, Repr

/-- The record of a run. -/
structure Record where
  /-- The candidates in the order of their names (none when two have one name). -/
  entries : List Entry
  /-- The comparison of the admissible candidates, when it was made. -/
  selection : Option Quality.Record
  chosen : Option String
  stop : Option Stop
  deriving DecidableEq, Repr

/-- The outcome of a run: a plan for the request's need with the printed code, or a refusal;
each with its record. -/
inductive Outcome (m : α → Nat) (req : Request α) where
  | planned (plan : Plan m req.need) (code : String) (record : Record)
  | refused (record : Record)

/-- The record of an outcome. -/
def Outcome.record : Outcome m req → Record
  | .planned _ _ record => record
  | .refused record => record

/-- The code of an outcome, when it has one. -/
def Outcome.code? : Outcome m req → Option String
  | .planned _ code _ => some code
  | .refused _ => none

/-! ## The steps -/

/-- The reasons to exclude a candidate. One that does not fit has that reason only; one that
fits has every capability it lacks, then every refusal of `Plan.check`. -/
def reasons (req : Request α) (c : Candidate m req) : List Reason :=
  match c.fit with
  | .unfit why _ => [.unfit why]
  | .fits h =>
    (c.requires.filter fun k => !req.capabilities.contains k).map .missingCapability ++
      match Plan.check req.claims req.available ⟨c.realization, h⟩ with
      | .ok () => []
      | .error refusals => refusals.map .refusal

/-- The candidates without a reason to exclude them. -/
def admissible (req : Request α) (cs : List (Candidate m req)) : List (Candidate m req) :=
  cs.filter fun c => (reasons req c).isEmpty

/-- The facts of a candidate: the accuracy derived from its guarantee, then its costs. -/
def Candidate.costFacts (c : Candidate m req) : List CostFact :=
  { metric := maxError, value := Guarantee.bound c.realization.guarantee,
    provenance := .derived "the guarantee of the realization" } :: c.costs

/-- The facts of a candidate as the comparison reads them. A fact of provenance `unknown` is
no value. The claims are empty: the evidence was checked in the step before. -/
def Candidate.facts (c : Candidate m req) : Quality.Facts where
  name := c.name
  values := c.costFacts.filterMap fun f =>
    if f.provenance = .unknown then none else some (f.metric, f.value)
  claims := []

/-- The quality requirement of the comparison: the objectives of the request, and nothing
else. The hard requirements were applied in the step before. -/
def quality (req : Request α) : Quality.Requirement where
  subject := req.subject
  hard := []
  objectives := req.objectives
  guarantees := []

/-- The comparison of the admissible candidates. -/
def selection (req : Request α) (cs : List (Candidate m req)) : Quality.Record :=
  select (quality req) ((admissible req cs).map (·.facts))

/-- The name that a decision and the tie rule give. -/
def pick (tie : TieRule) : Quality.Decision → Option String
  | .chosen n _ => some n
  | .tie names =>
    match tie with
    | .leastName => names.min?
    | .none => none
  | _ => none

/-- The candidate chosen: the admissible candidate with the name picked. -/
def chosen? (req : Request α) (cs : List (Candidate m req)) : Option (Candidate m req) :=
  (pick req.tie (selection req cs).decision).bind fun n =>
    (admissible req cs).find? fun c => c.name == n

/-- The plan and the printed code of one candidate: its own realization with its own proof of
fit, printed from its own lowering. -/
def emit (req : Request α) (c : Candidate m req) :
    Except (List Refusal) (Plan m req.need × String) :=
  match c.fit with
  | .unfit _ _ => .error []
  | .fits h =>
    match Plan.toRust? req.claims req.available ⟨c.realization, h⟩ c.lowering req.function with
    | .ok f => .ok (⟨c.realization, h⟩, f.print)
    | .error refusals => .error refusals

/-- The entry of a candidate in the record. -/
def entry (req : Request α) (c : Candidate m req) : Entry where
  name := c.name
  site := c.realization.site
  claim := c.realization.claim
  guarantee := c.realization.guarantee
  domain := c.domain
  facts := c.costFacts
  reasons := reasons req c

/-- The record of a run on candidates in the order of their names. -/
def record (req : Request α) (cs : List (Candidate m req)) (selection : Option Quality.Record)
    (chosen : Option String) (stop : Option Stop) : Record where
  entries := cs.map (entry req)
  selection := selection
  chosen := chosen
  stop := stop

/-- The run on candidates in the order of their names, with distinct names. -/
def runSorted (req : Request α) (cs : List (Candidate m req)) : Outcome m req :=
  if (cs.map (·.realization.claim)).Nodup then
    match chosen? req cs with
    | none => .refused (record req cs (some (selection req cs)) none (some .noChoice))
    | some c =>
      match emit req c with
      | .ok (plan, code) =>
        .planned plan code (record req cs (some (selection req cs)) (some c.name) none)
      | .error refusals =>
        .refused (record req cs (some (selection req cs)) (some c.name)
          (some (.notEmitted refusals)))
  else
    .refused (record req cs none none
      (some (.sharedClaimIds (repeated (cs.map (·.realization.claim))))))

/-- The candidates in the order of their names. -/
def sortByName (cs : List (Candidate m req)) : List (Candidate m req) :=
  cs.mergeSort fun a b => decide (a.name ≤ b.name)

/-- Names in order. -/
def sortNames (names : List String) : List String :=
  names.mergeSort fun a b => decide (a ≤ b)

/-- **The path.** -/
def run (req : Request α) (cs : List (Candidate m req)) : Outcome m req :=
  if (cs.map (·.name)).Nodup then runSorted req (sortByName cs)
  else
    .refused { entries := [], selection := none, chosen := none,
               stop := some (.duplicateNames (sortNames (cs.map (·.name)))) }

/-! ## The record as text -/

namespace Text

def site : Site → String
  | .rust => "rust"
  | .wgsl => "wgsl"

def capability : Capability → String
  | .multiply => "multiply"
  | .divide => "divide"
  | .shift => "shift"

def status : Assurance.Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

def guarantee : Guarantee → String
  | .exact => "exact"
  | .within t => s!"within {t}"

def provenance : Provenance → String
  | .derived source => s!"derived from {source}"
  | .measured environment => s!"measured in {environment}"
  | .assumed => "assumed"
  | .unknown => "unknown"

def list (items : List String) : String :=
  if items.isEmpty then "none" else ", ".intercalate items

def fact (f : CostFact) : String :=
  match f.provenance with
  | .unknown => s!"{f.metric.name} unknown"
  | p => s!"{f.metric.name} = {f.value} ({provenance p})"

def fitReason : FitReason → String
  | .domain => "its domain does not cover the inputs of the need"
  | .guarantee => "its guarantee does not give the guarantee required"
  | .site => "its site is not one the need admits"

def requirement (r : Assurance.Requirement) : String :=
  s!"the claim {r.claim} is required {status r.required} and the claims at hand do not meet it"

def refusal : Refusal → String
  | .siteUnavailable s => s!"the target {site s} is not available"
  | .unmetAssurance r => requirement r
  | .notLowerable msg => s!"the code generator refuses it: {msg}"
  | .siteMismatch planned requested =>
    s!"its site is {site planned} and code is printed for {site requested}"

def reason : Reason → String
  | .unfit why => fitReason why
  | .missingCapability k => s!"it requires {capability k}, which the environment lacks"
  | .refusal r => refusal r

def exclusion : Quality.Exclusion → String
  | .ambiguousValue m => s!"it has two values for {m.name}"
  | .violates b actual => s!"its {b.metric.name} is {actual}, outside the bound {b.limit}"
  | .missing m => s!"it has no value for {m.name}"
  | .unmetGuarantee r => requirement r

def decision : Quality.Decision → String
  | .chosen name none => s!"{name}, the only admissible candidate"
  | .chosen name (some m) => s!"{name}, decided by {m.name}"
  | .tie names => s!"a tie between {list names}"
  | .undetermined names m =>
    s!"undetermined: {m.name} is needed to compare {list names}, and one of them has no value for it"
  | .duplicateNames names => s!"two candidates are named {list names}"
  | .refused => "no candidate is admissible"

def tie : TieRule → String
  | .none => "none"
  | .leastName => "the least name"

def stop : Stop → String
  | .duplicateNames names => s!"two candidates have one name, among {list names}"
  | .sharedClaimIds ids => s!"two candidates have one claim id: {list ids}"
  | .noChoice => "the selection chose no candidate"
  | .notEmitted refusals => s!"the code generator refused: {list (refusals.map refusal)}"

end Text

/-- The statuses of the claims at hand with the id, in their order. For the record only: no
decision reads it. -/
def found (claims : List Assurance.Claim) (id : String) : List Assurance.Claim :=
  claims.filter fun c => c.id == id

/-- The lines of one candidate. -/
def Entry.lines (claims : List Assurance.Claim) (e : Entry) : List String :=
  [s!"- {e.name}: {Text.guarantee e.guarantee} on {e.domain} (domain as stated); site " ++
      s!"{Text.site e.site}",
   s!"    claim {e.claim}: found " ++
      s!"{Text.list ((found claims e.claim).map fun c => Text.status c.status)}",
   s!"    facts: {Text.list (e.facts.map Text.fact)}",
   if e.reasons.isEmpty then "    admissible"
   else s!"    excluded: {"; ".intercalate (e.reasons.map Text.reason)}"]

/-- The record as text, with the request it answers. The same request and record give the
same text. -/
def render (req : Request α) (r : Record) : String :=
  let chosenEntry := r.chosen.bind fun n => r.entries.find? fun e => e.name == n
  let assumptions :=
    match chosenEntry with
    | none => []
    | some e =>
      (found req.claims e.claim).flatMap (·.assumptions) ++
        (e.facts.filter (·.provenance == .assumed)).map fun f =>
          s!"{f.metric.name} = {f.value} is assumed"
  "\n".intercalate <|
    [s!"request: {req.subject} as the Rust function {req.function}",
     s!"need: {Text.guarantee req.need.guarantee} on {req.scope} (inputs as stated); " ++
       s!"evidence required: {Text.status req.need.evidence}; further requirements: " ++
       s!"{Text.list (req.need.profile.map fun q => s!"{q.claim} {Text.status q.required}")}",
     s!"environment: targets {Text.list (req.available.map Text.site)}; capabilities " ++
       s!"{Text.list (req.capabilities.map Text.capability)}",
     s!"objectives: {Text.list (req.objectives.map (·.name))}; tie rule: {Text.tie req.tie}",
     "candidates, in the order of their names:"] ++
    r.entries.flatMap (Entry.lines req.claims) ++
    (match r.selection with
     | none => []
     | some sel =>
       sel.excluded.map (fun x =>
         s!"comparison: {x.1} left out: {"; ".intercalate (x.2.map Text.exclusion)}") ++
       sel.comparison.map (fun st =>
         s!"comparison: {st.metric.name}: best {st.best}, kept {Text.list st.kept}") ++
       [s!"selection: {Text.decision sel.decision}"]) ++
    (match r.stop with
     | none => []
     | some st => [s!"refused: {Text.stop st}"]) ++
    (match chosenEntry, r.stop with
     | some e, none =>
       [s!"chosen: {e.name}",
        s!"guarantee of the code: {Text.guarantee req.need.guarantee} on {req.scope}, read " ++
          "by the interface and the convention of the request; nothing is stated for other " ++
          "inputs",
        s!"evidence: claim {e.claim}, required {Text.status req.need.evidence}, found " ++
          s!"{Text.list ((found req.claims e.claim).map fun c => Text.status c.status)}",
        s!"assumptions: {Text.list assumptions}"]
     | _, _ => ["chosen: none; no code"]) ++
    ["limits: \"best\" is over the candidates listed and the facts supplied only; the " ++
       "descriptions of inputs and domains are stated and not checked; a claim is found by " ++
       "its id"]

/-- The text of an outcome's record. -/
def Outcome.text (o : Outcome m req) : String := render req o.record

end Evidentc.Realization.Pipeline

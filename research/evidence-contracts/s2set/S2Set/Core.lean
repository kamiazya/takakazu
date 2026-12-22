import EvidenceContracts.ValuedS2

/-!
# S2 over a target whose meaning is a set of allowed results (PREREG-S2SET §3)

`RHandle` replaces S2's `Handle`: the implementation is a relation `allowed` between an input and
the results the target permits for it, with `det` naming the function when the relation is the
graph of one. `RContract.Holds` quantifies over every allowed result; `RContract.Nonempty` is the
row that keeps that quantifier from being vacuous. A proof-kind record carries both
(`RContract.Sound`).

A run record names the environment it ran on (`runEnv`, tied into the contract's environment
list and so into the claim's assumptions) and the results it observed (`pick`, allowed on the
range). A use names the deployment environment (`RUse.deployEnv`). A run value of a relational
target is served only to the deployment it ran on; for a function target the row is today's.

The observed value of a relational target is the maximum over the served run records, all of
one environment (PREREG-S2SET-AMEND §1, fix (a)); every other value keeps S2's minimum.

The evidence and candidate types are parametric in the soundness a proof-kind record carries
(`REvidG S`), and the value computation in its row, metric map and aggregation (`valuesWith`):
the registered design is the instance `RContract.Sound`, `usableR`, `metricOf`, maximum; the
mutants of `Controls.lean` are other instances.
-/

namespace EvidenceContracts.S2Set

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open EvidenceContracts

variable {α : Type} {m : α → Nat} {I : Interface α}

/-- An implementation whose meaning is a set of allowed results per input. -/
structure RHandle (I : Interface α) where
  subject : String
  allowed : I.ρ → I.σ → Prop
  /-- The function, when the relation is its graph; `none` for a relational target. -/
  det : Option (I.ρ → I.σ)
  det_spec : ∀ f, det = some f → ∀ x y, allowed x y ↔ y = f x

/-- A function target as a relation: its graph. -/
def RHandle.ofFun (h : Handle I) : RHandle I where
  subject := h.subject
  allowed := fun x y => y = h.run x
  det := some h.run
  det_spec := fun f hf x y => by
    cases hf
    exact Iff.rfl

/-- `EContract` with an `RHandle`. -/
structure RContract (m : α → Nat) (I : Interface α) where
  handle : RHandle I
  conv : Convention I
  convName : String
  errorDef : ErrorDef
  accuracy : Accuracy
  params : List String
  range : List Assurance.Interval
  env : List String

/-- `EContract.WF`, for an `RContract`. -/
structure RContract.WF (c : RContract m I) : Prop where
  len : c.params.length = c.range.length
  nodup : c.params.Nodup
  arity : ∀ x, (c.conv.args x).length = c.range.length

/-- What the contract states: the model's error definition, and the accuracy for every allowed
result of every input of the range. -/
def RContract.Holds (c : RContract m I) : Prop :=
  c.errorDef = .model ∧
    ∀ x, Within c.range (c.conv.args x) → ∀ y, c.handle.allowed x y →
      c.accuracy.Holds (m (I.readIn x)) (I.readOut y)

/-- Every input of the range has an allowed result. -/
def RContract.Nonempty (c : RContract m I) : Prop :=
  ∀ x, Within c.range (c.conv.args x) → ∃ y, c.handle.allowed x y

/-- What a proof-kind record carries in the registered design. -/
def RContract.Sound (c : RContract m I) : Prop := c.Holds ∧ c.Nonempty

/-- A piece of evidence over a relational contract: `Evid`'s invariants, a soundness `S` for
proof kind, the run's environment and the results it observed. -/
structure REvidG (S : RContract m I → Prop) where
  contract : RContract m I
  kind : Kind
  claim : Assurance.Claim
  wf : contract.WF
  subject_eq : claim.subject = some contract.handle.subject
  domain_eq : claim.domain = some (rangeOf contract.params contract.range)
  env_eq : claim.assumptions = contract.env
  proven_kind : claim.status = .proven → kind = .proof
  estimate_unknown : kind = .estimate → claim.status = .unknown
  sound : kind = .proof → S contract
  /-- The environment a run ran on. -/
  runEnv : Option String
  /-- The run's environment is one of the contract's, so the claim's assumptions carry it. -/
  runEnv_mem : ∀ r, runEnv = some r → r ∈ contract.env
  /-- A run of a relational target names its environment. -/
  rel_run_env : contract.handle.det = none → kind ≠ .proof → kind ≠ .estimate →
    runEnv.isSome = true
  /-- The results the run observed. -/
  pick : I.ρ → I.σ
  pick_allowed : kind ≠ .proof → kind ≠ .estimate →
    ∀ x, Within contract.range (contract.conv.args x) → contract.handle.allowed x (pick x)

/-- The registered evidence type. -/
abbrev REvid (m : α → Nat) (I : Interface α) := REvidG (m := m) (I := I) RContract.Sound

variable {S : RContract m I → Prop}

/-- The record's accuracy holds of the results it observed, on its range. Whether a record is
true of an actual run is outside the model, as for S2's K8f. -/
def REvidG.RunFact (e : REvidG S) : Prop :=
  ∀ x, Within e.contract.range (e.contract.conv.args x) →
    e.contract.accuracy.Holds (m (I.readIn x)) (I.readOut (e.pick x))

/-- A record that is not proof kind, as S2 evidence about the function it observed. -/
def REvidG.atPick (e : REvidG S) (hk : e.kind ≠ .proof) : Evid m I where
  contract := ⟨⟨e.contract.handle.subject, e.pick⟩, e.contract.conv, e.contract.convName,
    e.contract.errorDef, e.contract.accuracy, e.contract.params, e.contract.range,
    e.contract.env⟩
  kind := e.kind
  claim := e.claim
  wf := ⟨e.wf.len, e.wf.nodup, e.wf.arity⟩
  subject_eq := e.subject_eq
  domain_eq := e.domain_eq
  env_eq := e.env_eq
  proven_kind := e.proven_kind
  estimate_unknown := e.estimate_unknown
  sound := fun h => absurd h hk

/-- A use, with the environment it deploys on. -/
structure RUse (I : Interface α) extends Use I where
  deployEnv : Option String

/-- Both name one environment, the same. -/
def envMatch : Option String → Option String → Bool
  | some r, some d => r == d
  | _, _ => false

/-- The deployment row: proofs and estimates ignore it; a run of a function target passes it,
as today; a run of a relational target passes it only on the environment it ran on. -/
def deployRow (u : RUse I) (e : REvidG S) : Bool :=
  decide (e.kind = .proof) || decide (e.kind = .estimate) || e.contract.handle.det.isSome ||
    envMatch e.runEnv u.deployEnv

/-- `usable`'s four rows and the deployment row. -/
def usableR (u : RUse I) (e : REvidG S) : Bool :=
  decide (e.contract.errorDef = u.errorDef) && decide (e.contract.params = u.params) &&
    intervalsSub u.range e.contract.range && envSub e.contract.env u.env && deployRow u e

structure RValuedG (S : RContract m I → Prop) where
  name : String
  handle : RHandle I
  conv : Convention I
  evidence : List (REvidG S)
  tied : ∀ e ∈ evidence, e.contract.handle = handle ∧ e.contract.conv = conv

abbrev RValued (m : α → Nat) (I : Interface α) := RValuedG (m := m) (I := I) RContract.Sound

def rtolerance (e : REvidG S) : Nat := errorBound e.contract.accuracy

/-- `valueFor` over `REvidG`, with the metric map and the aggregation as parameters. -/
def rvalueForG (metric : Kind → Quality.Metric) (agg : Nat → Nat → Nat) (μ : Quality.Metric)
    (es : List (REvidG S)) : List (Quality.Metric × Nat) :=
  match (es.filter fun e => decide (metric e.kind = μ)).map rtolerance with
  | [] => []
  | n :: ns => [(μ, ns.foldl agg n)]

def RValuedG.servedWith (us : RUse I → REvidG S → Bool) (v : RValuedG S) (u : RUse I) :
    List (REvidG S) :=
  v.evidence.filter (us u)

def RValuedG.served (v : RValuedG S) (u : RUse I) : List (REvidG S) := v.servedWith usableR u

/-- The observed aggregation: the maximum for a relational target (when `relMax`), else the
minimum. -/
def obsAgg (relMax : Bool) (det : Option (I.ρ → I.σ)) : Nat → Nat → Nat :=
  if relMax && det.isNone then max else min

def RValuedG.valuesWith (us : RUse I → REvidG S → Bool) (metric : Kind → Quality.Metric)
    (relMax : Bool) (v : RValuedG S) (u : RUse I) : List (Quality.Metric × Nat) :=
  rvalueForG metric min maxErrorProven' (v.servedWith us u) ++
    rvalueForG metric (obsAgg relMax v.handle.det) maxErrorObserved (v.servedWith us u) ++
    rvalueForG metric min maxErrorEstimated (v.servedWith us u)

/-- The registered values: `usableR`, `metricOf`, the maximum for a relational observed value. -/
def RValuedG.values (v : RValuedG S) (u : RUse I) : List (Quality.Metric × Nat) :=
  v.valuesWith usableR metricOf true u

def RValuedG.toCandidateWith (vals : List (Quality.Metric × Nat)) (v : RValuedG S) :
    Selection.Candidate :=
  { name := v.name, subject := v.handle.subject, values := vals,
    claims := v.evidence.map (·.claim) }

def RValuedG.toCandidate (v : RValuedG S) (u : RUse I) (_ : v.conv = u.conv) :
    Selection.Candidate :=
  { name := v.name, subject := v.handle.subject, values := v.values u,
    claims := v.evidence.map (·.claim) }

def RValuedG.profileWith (us : RUse I → REvidG S → Bool) (v : RValuedG S) (u : RUse I) :
    Assurance.Profile :=
  ((v.servedWith us u).filter fun e => decide (e.kind = .exhaustiveRun)).map fun e =>
    { claim := e.claim.id, required := .tested, subject := some v.handle.subject,
      domain := some (rangeOf u.params u.range) }

def RValuedG.profile (v : RValuedG S) (u : RUse I) : Assurance.Profile :=
  v.profileWith usableR u

/-- `SelAsk` with the deployment environment. -/
structure RSelAsk (α : Type) extends SelAsk α where
  deployEnv : Option String := none

def RSelAsk.use (a : RSelAsk α) : RUse a.need.interface :=
  { toUse := a.toSelAsk.use, deployEnv := a.deployEnv }

structure RForAskG {m : α → Nat} (a : RSelAsk α) (S : RContract m a.need.interface → Prop) where
  v : RValuedG S
  conv_eq : v.conv = a.conv

abbrev RForAsk (m : α → Nat) (a : RSelAsk α) := RForAskG (m := m) a RContract.Sound

def RForAskG.candidate {a : RSelAsk α} {S : RContract m a.need.interface → Prop}
    (c : RForAskG a S) : Selection.Candidate :=
  c.v.toCandidate a.use c.conv_eq

def RForAskG.profile {a : RSelAsk α} {S : RContract m a.need.interface → Prop}
    (c : RForAskG a S) : Assurance.Profile :=
  c.v.profile a.use

def selectForR (a : RSelAsk α) {S : RContract m a.need.interface → Prop}
    (q : Quality.Requirement) (c : RForAskG a S) : List Selection.Exclusion :=
  exclusions q (c.candidate.facts c.profile)

/-- The selection under a chosen row, metric map and aggregation: the mutants' selection. -/
def selectWith (a : RSelAsk α) {S : RContract m a.need.interface → Prop}
    (us : RUse a.need.interface → REvidG S → Bool) (metric : Kind → Quality.Metric)
    (relMax : Bool) (q : Quality.Requirement) (c : RForAskG a S) : List Selection.Exclusion :=
  exclusions q ((c.v.toCandidateWith (c.v.valuesWith us metric relMax a.use)).facts
    (c.v.profileWith us a.use))

end EvidenceContracts.S2Set

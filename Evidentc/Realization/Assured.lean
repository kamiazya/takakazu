import Evidentc.Realization.AssuranceAdapter
import Evidentc.Realization.Pipeline

/-!
# The path from a request to code, on the assurance model with subjects and ranges

`run request candidates` is the path of `Evidentc.Realization.Pipeline` with one step changed:
the question "do the claims at hand support this candidate?" is put to the assurance model
with a subject, a range, the allowed assumptions and, when there is one, an inventory, through
`Evidentc.Realization.AssuranceAdapter`. This module decides none of it.

What a request adds:

* `range`, the range asked of the evidence, as data of the model (`Assurance.Domain`), with an
  encoding of an input as an assignment of the range's variables and a proof that every input
  of the need is in the range (`inRange`). The record prints the range, not a description;
* `allowed`, the names of the assumptions that the evidence may carry. The default is none;
* `evidence`, the claims at hand, an inventory when the issuer supplied one, and whether one
  is required.

What a candidate no longer chooses: the subject of its claim. The subject is computed
(`Candidate.subject`): the site with the text of the function that the printer gives for the
candidate's own lowering. The subject is the generated artifact. A claim with the id of the
candidate about other code is not read, and a change of the printer's output changes the
subject.

The order of the steps is that of the earlier path. A candidate is excluded when it does not
fit, when it requires a capability the environment lacks, when its site is not available or is
not the one code is printed for, when its lowering is refused, or when the adapter reports
something unmet for the requirement on its claim followed by the need's profile. Two
candidates may name one claim id: the key of a claim is its id with its subject.

## Theorems, for every request and every list of candidates

For an outcome with code (`run req cs = .planned plan code rec`):

* `run_planned_candidate`: there is a candidate of the list with no reason, whose realization
  is the plan's and whose printed lowering is the code, and for which the adapter reports
  nothing unmet;
* `run_code`: the function meets the need's guarantee against the model;
* `run_admissible`: the candidate fits, the environment has its capabilities and its site;
* `run_evidence`: a claim at hand has the candidate's claim id, is about the printed code,
  reaches the level, and states a range that contains the encoding of every input of the need;
* `run_supporting`: every claim that supports the requirement reaches the level, whatever is
  allowed, and carries only allowed assumptions;
* `run_no_refutation`: no refutation applies to the requirement;
* `run_inventory`: when an inventory is required, one was supplied and it states the number of
  claims at hand that the requirement reads.

For every outcome: `run_perm` (the order of the candidates does not matter),
`run_missing_inventory` (a required and absent inventory gives no code), `run_no_admissible`
(no code when every candidate has a reason), `run_entries` (the record holds every candidate
with its reasons), `assurance_reason` (a reason from the evidence is the model's), and the two
statements on ties.

## Limits

The need's inputs are proved to be inside the range asked, and a satisfied requirement has a
claim whose stated range contains the range asked. That the range a claim states is one on
which the realization's guarantee holds is what the claim says; nothing here establishes it.
The claim id still says, by convention only, which guarantee and which model a claim is
about. Whoever issues a claim with a candidate's id about a candidate's code makes that
candidate admissible. The capabilities and the costs are stated by the candidate.
-/

namespace Evidentc.Realization.Assured

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Pipeline
  (Capability TieRule Provenance CostFact maxError Guarantee.bound FitReason FitDecision pick
   sortNames sortNames_perm eq_of_map_nodup)
open Evidentc.Realization.AssuranceAdapter (Evidence Unmet unmet)

/-- A request: what a use requires, how generated code is called, what the environment has,
what is asked of the evidence, the evidence, and how the admissible candidates are ordered. -/
structure Request (α : Type) where
  /-- The model, for the record. -/
  subject : String
  /-- The name of the generated function. -/
  function : String
  need : Need Site α
  /-- The calling convention of the generated code, for the need's interface. -/
  convention : Convention need.interface
  /-- The targets of the environment. -/
  available : List Site
  /-- The capabilities of the environment. -/
  capabilities : List Capability
  /-- The range asked of the evidence. -/
  range : Assurance.Domain
  /-- An input as an assignment of the variables of the range. -/
  encode : α → String → Int
  /-- Every input of the need is in the range. -/
  inRange : ∀ a, need.space a → range.Holds (encode a)
  /-- The names of the assumptions that the evidence may carry. -/
  allowed : List String := []
  evidence : Evidence
  /-- The objectives, the most important first. -/
  objectives : List Metric
  tie : TieRule

variable {α : Type} {m : α → Nat}

/-- A candidate for a request: the realization, its lowering for the request's convention,
the capabilities it requires, its costs, and whether it fits the need. -/
structure Candidate (m : α → Nat) (req : Request α) where
  realization : Realization Site m req.need.interface
  lowering : Lowering req.convention realization
  requires : List Capability
  costs : List CostFact
  fit : FitDecision req.need realization

variable {req : Request α}

/-- The name of a candidate: that of its realization. -/
def Candidate.name (c : Candidate m req) : String := c.realization.name

/-- The Rust function of a lowering: the checked translation of its frontend model, then the
checked Rust lowering. No claim is read here. -/
def lower {I : Interface α} {conv : Convention I} {r : Realization Site m I}
    (l : Lowering conv r) (name : String) : Except String Rust.U32FnDef :=
  match l.model.toChecked with
  | .ok program => program.toRust? name
  | .error msg => .error msg

/-- The name of a site. -/
def siteName : Site → String
  | .rust => "rust"
  | .wgsl => "wgsl"

/-- The subject of a candidate whose printed function is `code`: its site with that text. -/
def Candidate.subject (c : Candidate m req) (code : String) : String :=
  AssuranceAdapter.subject (siteName c.realization.site) code

/-- The requirement on the claim of a candidate whose printed function is `code`: the claim id
of its realization, about the printed code, at the level the need requires, over the range of
the request, with the assumptions the request allows. -/
def Candidate.requirement (c : Candidate m req) (code : String) :
    Assurance.AllowingRequirement :=
  AssuranceAdapter.requirement c.realization.claim req.need.evidence (c.subject code) req.range
    req.allowed

/-- What is asked of the evidence for a candidate whose printed function is `code`: the
requirement on its claim, then the need's profile. -/
def Candidate.profile (c : Candidate m req) (code : String) : Assurance.AllowingProfile :=
  AssuranceAdapter.profile (c.requirement code) req.need.profile

/-- Why a candidate is excluded. -/
inductive Reason where
  /-- It does not fit the need. -/
  | unfit (why : FitReason)
  /-- It requires a capability that the environment lacks. -/
  | missingCapability (k : Capability)
  /-- Its site is not available, is not the one code is printed for, or its lowering is
  refused. -/
  | refusal (r : Refusal)
  /-- The adapter reports this as unmet. -/
  | assurance (u : Unmet)
  deriving DecidableEq, Repr

/-- Why an outcome has no code. -/
inductive Stop where
  /-- Two candidates have one name. The names of all candidates, in order. -/
  | duplicateNames (names : List String)
  /-- The selection chose no candidate; the selection's decision says why. -/
  | noChoice
  /-- No code could be printed for the chosen candidate. -/
  | notEmitted
  deriving DecidableEq, Repr

/-- What the record holds of one candidate. -/
structure Entry where
  name : String
  site : Site
  claim : String
  guarantee : Guarantee
  /-- The printed function, when the lowering is accepted: with the site, the subject. -/
  code : Option String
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

/-- The reasons to exclude a candidate. One that does not fit has that reason only. One that
fits has every capability it lacks, its site when it is not available, and then: for a site
other than Rust that code is not printed for it; for a refused lowering the refusal; and
otherwise what the adapter reports as unmet for the profile of the candidate. -/
def reasons (req : Request α) (c : Candidate m req) : List Reason :=
  match c.fit with
  | .unfit why _ => [.unfit why]
  | .fits _ =>
    (c.requires.filter fun k => !req.capabilities.contains k).map .missingCapability ++
      ((if req.available.contains c.realization.site then []
        else [.refusal (.siteUnavailable c.realization.site)]) ++
      match c.realization.site with
      | .wgsl => [.refusal (.siteMismatch .wgsl .rust)]
      | .rust =>
        match lower c.lowering req.function with
        | .error msg => [.refusal (.notLowerable msg)]
        | .ok f => (unmet req.evidence (c.profile f.print)).map .assurance)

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

/-- The candidate chosen: the admissible candidate with the name picked. -/
def chosen? (req : Request α) (cs : List (Candidate m req)) : Option (Candidate m req) :=
  (pick req.tie (selection req cs).decision).bind fun n =>
    (admissible req cs).find? fun c => c.name == n

/-- The plan and the printed code of one candidate: its own realization with its own proof of
fit, printed from its own lowering. -/
def emit (req : Request α) (c : Candidate m req) : Option (Plan m req.need × String) :=
  match c.fit with
  | .unfit _ _ => none
  | .fits h =>
    match lower c.lowering req.function with
    | .ok f => some (⟨c.realization, h⟩, f.print)
    | .error _ => none

/-- The entry of a candidate in the record. -/
def entry (req : Request α) (c : Candidate m req) : Entry where
  name := c.name
  site := c.realization.site
  claim := c.realization.claim
  guarantee := c.realization.guarantee
  code := (lower c.lowering req.function).toOption.map (·.print)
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
  match chosen? req cs with
  | none => .refused (record req cs (some (selection req cs)) none (some .noChoice))
  | some c =>
    match emit req c with
    | some (plan, code) =>
      .planned plan code (record req cs (some (selection req cs)) (some c.name) none)
    | none =>
      .refused (record req cs (some (selection req cs)) (some c.name) (some .notEmitted))

/-- The candidates in the order of their names. -/
def sortByName (cs : List (Candidate m req)) : List (Candidate m req) :=
  cs.mergeSort fun a b => decide (a.name ≤ b.name)

/-- **The path.** -/
def run (req : Request α) (cs : List (Candidate m req)) : Outcome m req :=
  if (cs.map (·.name)).Nodup then runSorted req (sortByName cs)
  else
    .refused { entries := [], selection := none, chosen := none,
               stop := some (.duplicateNames (sortNames (cs.map (·.name)))) }

/-! ## Theorems -/

variable {cs cs' : List (Candidate m req)} {plan : Plan m req.need} {code : String}
  {rec : Record}

/-- The function of a lowering computes the frontend model's denotation. -/
theorem lower_eval {I : Interface α} {conv : Convention I} {r : Realization Site m I}
    {l : Lowering conv r} {name : String} {f : Rust.U32FnDef} (h : lower l name = .ok f)
    (x : I.ρ) : f.eval (conv.args x) = some (l.model.denote (conv.args x)) := by
  unfold lower at h
  split at h
  · next program hc => exact Frontend.Model.toRust_eval name hc h (conv.args x) (l.arity x)
  · cases h

/-- What `emit` returns is the candidate's own realization with a proof of fit, and the
printed function of its own lowering. -/
theorem emit_some {c : Candidate m req} (h : emit req c = some (plan, code)) :
    ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef),
      c.fit = .fits hfit ∧ plan = ⟨c.realization, hfit⟩ ∧
      lower c.lowering req.function = .ok f ∧ code = f.print := by
  unfold emit at h
  split at h
  · cases h
  · next hfit hc =>
    split at h
    · next f hf => cases h; exact ⟨hfit, f, hc, rfl, hf, rfl⟩
    · cases h

/-- A candidate without a reason fits, the environment has every capability it requires and
its site, which is Rust, its lowering is accepted, and the adapter reports nothing unmet for
its profile. -/
theorem reasons_nil {c : Candidate m req} (h : reasons req c = []) :
    ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef), c.fit = .fits hfit ∧
      (∀ k ∈ c.requires, k ∈ req.capabilities) ∧
      c.realization.site ∈ req.available ∧ c.realization.site = .rust ∧
      lower c.lowering req.function = .ok f ∧
      unmet req.evidence (c.profile f.print) = [] := by
  unfold reasons at h
  split at h
  · cases h
  · next hfit hc =>
    obtain ⟨hcap, hrest⟩ := List.append_eq_nil_iff.1 h
    obtain ⟨hsite, hlast⟩ := List.append_eq_nil_iff.1 hrest
    have hcap' : ∀ k ∈ c.requires, k ∈ req.capabilities := fun k hk => by
      have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hcap) k hk
      simpa using this
    have hav : c.realization.site ∈ req.available := by
      split at hsite
      · next hav => simpa using hav
      · cases hsite
    split at hlast
    · cases hlast
    · next hs =>
      split at hlast
      · cases hlast
      · next f hf => exact ⟨hfit, f, hc, hcap', hav, hs, hf, List.map_eq_nil_iff.1 hlast⟩

/-- An outcome of `runSorted` with code: the candidate chosen is one of the list, has no
reason, and the plan and the code are those `emit` gives for it. -/
theorem runSorted_planned (h : runSorted req cs = .planned plan code rec) :
    ∃ c ∈ cs, reasons req c = [] ∧ emit req c = some (plan, code) ∧
      (∃ n, pick req.tie (selection req cs).decision = some n) ∧
      rec = record req cs (some (selection req cs)) (some c.name) none := by
  unfold runSorted at h
  split at h
  · cases h
  · next c hc =>
    split at h
    · next p k he =>
      cases h
      unfold chosen? at hc
      obtain ⟨n, hn, hfind⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨hmem, hadm⟩ := List.mem_filter.1 (List.mem_of_find?_eq_some hfind)
      exact ⟨c, hmem, List.isEmpty_iff.1 hadm, he, ⟨n, hn⟩, rfl⟩
    · cases h

/-- The candidates in the order of their names are the candidates. -/
theorem mem_sortByName {c : Candidate m req} : c ∈ sortByName cs ↔ c ∈ cs :=
  (List.mergeSort_perm cs _).mem_iff

/-- An outcome of `run` with code comes from `runSorted` on candidates with distinct names. -/
theorem run_planned (h : run req cs = .planned plan code rec) :
    (cs.map (·.name)).Nodup ∧ runSorted req (sortByName cs) = .planned plan code rec := by
  unfold run at h
  split at h
  · next hn => exact ⟨hn, h⟩
  · cases h

/-- **The chosen candidate is the one printed, and the evidence was asked about it.** For
every outcome with code there is a candidate of the list, with no reason to exclude it, such
that: the plan is that candidate's realization with its proof of fit; the code is the printed
function of that candidate's own lowering; and the adapter reports nothing unmet for the
profile of that candidate and that code. -/
theorem run_planned_candidate (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef),
      reasons req c = [] ∧ rec.chosen = some c.name ∧
      plan = ⟨c.realization, hfit⟩ ∧ lower c.lowering req.function = .ok f ∧ code = f.print ∧
      unmet req.evidence (c.profile code) = [] := by
  obtain ⟨c, hc, hr, he, _, hrec⟩ := runSorted_planned (run_planned h).2
  obtain ⟨hfit, f, _, hplan, hf, hcode⟩ := emit_some he
  obtain ⟨_, f', _, _, _, _, hf', hun⟩ := reasons_nil hr
  rw [hf] at hf'
  cases hf'
  subst hrec hcode
  exact ⟨c, mem_sortByName.1 hc, hfit, f, hr, rfl, hplan, hf, rfl, hun⟩

/-- **The code meets the need (G7).** For every outcome with code, the code is the printed
function `f` of the lowering of a candidate of the list, the plan is that candidate's
realization, and on the arguments, by the request's convention, of every representation of an
input of the need, `f` returns a word whose value, read by the convention and the interface
of the request, relates to the model's value as the need requires. -/
theorem run_code (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef),
      plan = ⟨c.realization, hfit⟩ ∧ lower c.lowering req.function = .ok f ∧ code = f.print ∧
      ∀ x : req.need.interface.ρ, req.need.space (req.need.interface.readIn x) →
        ∃ w, f.eval (req.convention.args x) = some w ∧
          req.need.guarantee.Holds (m (req.need.interface.readIn x))
            (req.need.interface.readOut (req.convention.read w)) := by
  obtain ⟨c, hc, hfit, f, _, _, hplan, hf, hcode, _⟩ := run_planned_candidate h
  exact ⟨c, hc, hfit, f, hplan, hf, hcode, fun x hx =>
    ⟨_, lower_eval hf x, Lowering.meets ⟨c.realization, hfit⟩ c.lowering x hx⟩⟩

/-- **Hard requirements dominate (G7).** For every outcome with code, the plan's realization
is that of a candidate of the list, it fits the need, the environment has every capability the
candidate requires, and its site is available. -/
theorem run_admissible (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧ Fit req.need plan.chosen ∧
      (∀ k ∈ c.requires, k ∈ req.capabilities) ∧ plan.chosen.site ∈ req.available := by
  obtain ⟨c, hc, hfit, f, hr, _, hplan, _, _, _⟩ := run_planned_candidate h
  obtain ⟨_, _, _, hcap, hav, _, _, _⟩ := reasons_nil hr
  subst hplan
  exact ⟨c, hc, rfl, hfit, hcap, hav⟩

/-- The requirement on a candidate's claim is satisfied, in the model's sense, for every
outcome with code. -/
theorem run_satisfied (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      (c.requirement code).toRequirement.SatisfiedAllowing req.allowed req.evidence.claims := by
  obtain ⟨c, hc, hfit, f, _, _, hplan, _, _, hun⟩ := run_planned_candidate h
  subst hplan
  exact ⟨c, hc, rfl,
    AssuranceAdapter.satisfied_of_unmet_nil hun (r := c.requirement code) (List.mem_cons_self ..)⟩

/-- **The evidence is about the printed code, over the inputs of the need (G1, G2).** For
every outcome with code, a claim at hand has the claim id of the plan's realization, is about
the subject computed from the plan's site and the printed code, reaches the level the need
requires, and states a range that contains the encoding of every input of the need. -/
theorem run_evidence (h : run req cs = .planned plan code rec) :
    ∃ claim ∈ req.evidence.claims, claim.id = plan.chosen.claim ∧
      claim.subject = some (AssuranceAdapter.subject (siteName plan.chosen.site) code) ∧
      req.need.evidence ≤ claim.status ∧
      ∃ E, claim.domain = some E ∧ ∀ a, req.need.space a → E.Holds (req.encode a) := by
  obtain ⟨c, _, hplan, hsat⟩ := run_satisfied h
  obtain ⟨claim, hmem, hid, hsub, hlevel, E, hE, hin⟩ :=
    AssuranceAdapter.Satisfied.witness hsat rfl rfl
  rw [hplan]
  exact ⟨claim, hmem, hid, hsub, hlevel, E, hE, fun a ha => hin _ (req.inRange a ha)⟩

/-- **Levels and assumptions (G3, G4).** For every outcome with code, every claim at hand
that supports the requirement on the chosen candidate's claim, in the model's sense, reaches
the level the need requires, whatever the request allows, and carries only assumptions that
the request allows. -/
theorem run_supporting (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      ∀ claim ∈ req.evidence.claims, (c.requirement code).toRequirement.Supports claim →
        req.need.evidence ≤ claim.status ∧ ∀ a ∈ claim.carried, a ∈ req.allowed := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, fun _ hmem hs => AssuranceAdapter.Satisfied.supporting hsat hmem hs⟩

/-- **No refutation applies (G5).** For every outcome with code, when the level required is
not `refuted`, no claim at hand is a refutation that applies, in the model's sense, to the
requirement on the chosen candidate's claim. -/
theorem run_no_refutation (hlevel : req.need.evidence ≠ .refuted)
    (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      ∀ claim ∈ req.evidence.claims, ¬ (c.requirement code).toRequirement.Refutes claim := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, fun _ hmem => AssuranceAdapter.Satisfied.no_refutation hsat hlevel hmem⟩

/-- **A required inventory was used (G6).** For every outcome with code, when the request
requires an inventory, one was supplied, and the number of claims at hand that the requirement
on the chosen candidate's claim reads is the number the inventory states. -/
theorem run_inventory (hreq : req.evidence.inventoryRequired = true)
    (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧ ∃ inv, req.evidence.inventory = some inv ∧
      req.evidence.claims.countP (c.requirement code).toRequirement.reads =
        inv (c.requirement code).claim (c.requirement code).subject := by
  obtain ⟨c, hc, hfit, f, _, _, hplan, _, _, hun⟩ := run_planned_candidate h
  obtain ⟨inv, hi, hall⟩ := AssuranceAdapter.complete_of_unmet_nil hun hreq
  subst hplan
  exact ⟨c, hc, rfl, inv, hi, hall (c.requirement code) (List.mem_cons_self ..)⟩

/-- **A required and absent inventory gives no code (G6).** -/
theorem run_missing_inventory (hi : req.evidence.inventory = none)
    (hreq : req.evidence.inventoryRequired = true) : (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec =>
    obtain ⟨c, _, _, _, _, _, _, _, _, hun⟩ := run_planned_candidate h
    rw [AssuranceAdapter.unmet_of_missing hi hreq] at hun
    cases hun

/-- A fitting candidate at the Rust site with an accepted lowering has, when an inventory is
required and absent, the reason that says so. -/
theorem missing_inventory_mem_reasons {c : Candidate m req} {hfit : Fit req.need c.realization}
    {f : Rust.U32FnDef} (hf : c.fit = .fits hfit) (hs : c.realization.site = .rust)
    (hl : lower c.lowering req.function = .ok f) (hi : req.evidence.inventory = none)
    (hreq : req.evidence.inventoryRequired = true) :
    .assurance .missingInventory ∈ reasons req c := by
  unfold reasons
  split
  · next heq => rw [hf] at heq; cases heq
  · refine List.mem_append_right _ (List.mem_append_right _ ?_)
    split
    · next hw => rw [hs] at hw; cases hw
    · rw [hl]
      simp [AssuranceAdapter.unmet_of_missing hi hreq]

/-- **A reason from the evidence is the model's (G8).** A requirement among the reasons of a
candidate is listed with the value of the model's `Requirement.refusals` for it, on the
claims at hand and under the assumptions the requirement allows. -/
theorem assurance_reason {c : Candidate m req} {r : Assurance.AllowingRequirement}
    {rs : List Assurance.Refusal} {counts : Option (Nat × Nat)}
    (h : .assurance (.requirement r rs counts) ∈ reasons req c) :
    rs = r.toRequirement.refusals r.allowed req.evidence.claims := by
  unfold reasons at h
  split at h
  · simp at h
  · rcases List.mem_append.1 h with h | h
    · simp at h
    · rcases List.mem_append.1 h with h | h
      · split at h <;> simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · obtain ⟨u, hu, heq⟩ := List.mem_map.1 h
            cases heq
            exact (AssuranceAdapter.mem_unmet hu).2

/-- **No admissible candidate, no code (G8).** When every candidate has a reason, the outcome
is a refusal. -/
theorem run_no_admissible (hall : ∀ c ∈ cs, reasons req c ≠ []) : (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec =>
    obtain ⟨c, hc, _, _, hr, _⟩ := run_planned_candidate h
    exact absurd hr (hall c hc)

/-- **The record holds every candidate with its reasons (G8).** When the names are distinct,
the entries are the candidates in the order of their names, each with its reasons. -/
theorem run_entries (hn : (cs.map (·.name)).Nodup) :
    (run req cs).record.entries = (sortByName cs).map (entry req) := by
  simp only [run, runSorted, hn, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

/-- Candidates with distinct names have one order by name, whatever order they are given in. -/
theorem sortByName_perm (hp : cs.Perm cs') (hn : (cs.map (·.name)).Nodup) :
    sortByName cs = sortByName cs' := by
  have hle : ∀ l : List (Candidate m req),
      (sortByName l).Pairwise fun a b => decide (a.name ≤ b.name) = true := fun l =>
    List.pairwise_mergeSort (le := fun a b => decide (a.name ≤ b.name))
      (fun a b c hab hbc => decide_eq_true
        (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases Std.le_total (a := a.name) (b := b.name) with h | h <;> simp [h]) l
  refine List.Perm.eq_of_pairwise (fun a b ha hb hab hba => ?_) (hle cs) (hle cs')
    ((List.mergeSort_perm cs _).trans (hp.trans (List.mergeSort_perm cs' _).symm))
  exact eq_of_map_nodup hn (mem_sortByName.1 ha) (hp.mem_iff.2 (mem_sortByName.1 hb))
    (Std.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba))

/-- **The order of the candidates does not matter (G7, D2).** The outcome, with its plan, its
code and its record, is the same for every permutation of the candidates. -/
theorem run_perm (hp : cs.Perm cs') : run req cs = run req cs' := by
  have hnames := hp.map (fun c : Candidate m req => c.name)
  unfold run
  by_cases hn : (cs.map (·.name)).Nodup
  · have hn' := hnames.nodup_iff.1 hn
    simp only [hn, hn', ↓reduceIte, sortByName_perm hp hn]
  · have hn' : ¬ (cs'.map (·.name)).Nodup := fun h => hn (hnames.nodup_iff.2 h)
    simp only [hn, hn', ↓reduceIte, sortNames_perm hnames]

/-- **Without a tie rule, code is printed only for a decision `chosen` (D1).** -/
theorem run_chosen_of_no_tie_rule (ht : req.tie = .none)
    (h : run req cs = .planned plan code rec) :
    ∃ sel n d, rec.selection = some sel ∧ sel.decision = .chosen n d := by
  obtain ⟨c, _, _, _, ⟨n, hn⟩, hrec⟩ := runSorted_planned (run_planned h).2
  subst hrec
  rw [ht] at hn
  cases hd : (selection req (sortByName cs)).decision with
  | chosen n' d => exact ⟨_, n', d, rfl, hd⟩
  | _ => simp [pick, hd] at hn

/-- **A tie without a tie rule is a refusal (D1).** No code is printed, and the record holds
the selection, whose decision names the tied candidates. -/
theorem run_tie_refused {names : List String} (hn : (cs.map (·.name)).Nodup)
    (ht : req.tie = .none) (hd : (selection req (sortByName cs)).decision = .tie names) :
    run req cs = .refused (record req (sortByName cs)
      (some (selection req (sortByName cs))) none (some .noChoice)) := by
  simp only [run, runSorted, chosen?, hn, hd, ht, pick, ↓reduceIte, Option.bind_none]

/-! ## The record as text -/

namespace Text

open Pipeline.Text (capability status guarantee list fact fitReason exclusion decision tie)

def interval (p : String × Assurance.Interval) : String := s!"{p.1} in [{p.2.lo}, {p.2.hi}]"

def range (d : Assurance.Domain) : String :=
  if d.constraints.isEmpty then "every input" else " and ".intercalate (d.constraints.map interval)

def optionalRange : Option Assurance.Domain → String
  | none => "no stated range"
  | some d => range d

/-- A text on one line: its lines, without their indentation, joined by spaces. -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => l.trimAscii.toString)

def claim (c : Assurance.Claim) : String :=
  s!"{status c.status} over {optionalRange c.domain}" ++
    (if c.assumptions.isEmpty then "" else s!" under {list c.assumptions}")

def modelRefusal : Assurance.Refusal → String
  | .noClaim => "no claim with this id is about this subject"
  | .noCover => "no claim with this id and subject is over a range that covers the range asked"
  | .level actual => s!"a claim that applies is {status actual}"
  | .assumptions notAllowed => s!"a claim carries {list notAllowed}, which is not allowed"

def counts : Option (Nat × Nat) → List String
  | none => []
  | some (atHand, stated) => [s!"inventory: {stated} stated, {atHand} at hand"]

def unmet : Unmet → String
  | .missingInventory => "an inventory of the claims is required and none is supplied"
  | .requirement r reasons k =>
    s!"the claim {r.claim} is required {status r.required}: " ++
      ", ".intercalate (reasons.map modelRefusal ++ counts k)

def refusal : Refusal → String
  | .siteUnavailable s => s!"the target {siteName s} is not available"
  | .unmetAssurance r => s!"the claim {r.claim} is not met"
  | .notLowerable msg => s!"the code generator refuses it: {msg}"
  | .siteMismatch planned requested =>
    s!"its site is {siteName planned} and code is printed for {siteName requested}"

def reason : Reason → String
  | .unfit why => fitReason why
  | .missingCapability k => s!"it requires {capability k}, which the environment lacks"
  | .refusal r => refusal r
  | .assurance u => unmet u

def stop : Stop → String
  | .duplicateNames names => s!"two candidates have one name, among {list names}"
  | .noChoice => "the selection chose no candidate"
  | .notEmitted => "no code could be printed for the chosen candidate"

end Text

open Pipeline.Text (list) in
/-- The claims at hand that the requirement on an entry's claim reads, and the number of
claims with the id about another subject. For the record only: no decision reads it. -/
def Entry.claimsLine (req : Request α) (e : Entry) : String :=
  match e.code with
  | none => s!"    claim {e.claim}: no subject, since no code is printed for it"
  | some code =>
    let r := AssuranceAdapter.requirement e.claim req.need.evidence
      (AssuranceAdapter.subject (siteName e.site) code) req.range req.allowed
    let read := req.evidence.claims.filter r.toRequirement.reads
    let others := (req.evidence.claims.filter fun c => c.id == e.claim).length - read.length
    s!"    claim {e.claim} about this code: {list (read.map Text.claim)}" ++
      (if others == 0 then "" else s!"; {others} with this id about another subject")

open Pipeline.Text (list fact) in
/-- The lines of one candidate. -/
def Entry.lines (req : Request α) (e : Entry) : List String :=
  [s!"- {e.name}: {Pipeline.Text.guarantee e.guarantee}; site {siteName e.site}; code: " ++
      s!"{(e.code.map Text.oneLine).getD "none"}",
   e.claimsLine req,
   s!"    facts: {list (e.facts.map fact)}",
   if e.reasons.isEmpty then "    admissible"
   else s!"    excluded: {"; ".intercalate (e.reasons.map Text.reason)}"]

open Pipeline.Text (capability status guarantee list exclusion decision tie) in
/-- The record as text, with the request it answers. The same request and record give the
same text. -/
def render (req : Request α) (r : Record) : String :=
  let chosenEntry := r.chosen.bind fun n => r.entries.find? fun e => e.name == n
  "\n".intercalate <|
    [s!"request: {req.subject} as the Rust function {req.function}",
     s!"need: {guarantee req.need.guarantee} on its inputs, which are within " ++
       s!"{Text.range req.range} (proved)",
     s!"evidence required: {status req.need.evidence} over {Text.range req.range}, about the " ++
       s!"printed code; assumptions allowed: {list req.allowed}; inventory: " ++
       (match req.evidence.inventory, req.evidence.inventoryRequired with
        | some _, true => "required and supplied"
        | some _, false => "supplied"
        | none, true => "required and not supplied"
        | none, false => "not required, not supplied") ++
       s!"; further requirements: " ++
       s!"{list (req.need.profile.map fun q => s!"{q.claim} {status q.required}")}",
     s!"environment: targets {list (req.available.map siteName)}; capabilities " ++
       s!"{list (req.capabilities.map capability)}",
     s!"objectives: {list (req.objectives.map (·.name))}; tie rule: {tie req.tie}",
     "candidates, in the order of their names:"] ++
    r.entries.flatMap (Entry.lines req) ++
    (match r.selection with
     | none => []
     | some sel =>
       sel.excluded.map (fun x =>
         s!"comparison: {x.1} left out: {"; ".intercalate (x.2.map exclusion)}") ++
       sel.comparison.map (fun st =>
         s!"comparison: {st.metric.name}: best {st.best}, kept {list st.kept}") ++
       [s!"selection: {decision sel.decision}"]) ++
    (match r.stop with
     | none => []
     | some st => [s!"refused: {Text.stop st}"]) ++
    (match chosenEntry, r.stop with
     | some e, none =>
       [s!"chosen: {e.name}",
        s!"guarantee of the code: {guarantee req.need.guarantee} on the inputs of the need, " ++
          "read by the interface and the convention of the request; nothing is stated for " ++
          "other inputs",
        s!"evidence: {(e.claimsLine req).trimAscii}"]
     | _, _ => ["chosen: none; no code"]) ++
    ["limits: \"best\" is over the candidates listed and the facts supplied only; a claim is " ++
       "read by its id and the printed code, and what it says of the guarantee is the " ++
       "issuer's statement; capabilities and costs are stated by the candidates"]

/-- The text of an outcome's record. -/
def Outcome.text (o : Outcome m req) : String := render req o.record

end Evidentc.Realization.Assured

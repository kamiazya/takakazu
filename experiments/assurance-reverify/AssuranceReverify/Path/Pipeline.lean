import AssuranceReverify.Path.Plan
import AssuranceReverify.Path.Select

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

namespace AssuranceReverify.Path.Pipeline

open Evidentc AssuranceReverify.Computation Evident.Verification
open AssuranceReverify.Computation.Quality (Metric)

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
  /-- The claims at hand: the evidence supplied with the request. -/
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

/-! ## Theorems -/

variable {cs cs' : List (Candidate m req)} {plan : Plan m req.need} {code : String}
  {rec : Record}

/-- What `emit` returns is the candidate's own realization with a proof of fit, and the
printed function of its own lowering. -/
theorem emit_ok {c : Candidate m req} (h : emit req c = .ok (plan, code)) :
    ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef),
      c.fit = .fits hfit ∧ plan = ⟨c.realization, hfit⟩ ∧
      Plan.toRust? req.claims req.available ⟨c.realization, hfit⟩ c.lowering req.function =
        .ok f ∧ code = f.print := by
  unfold emit at h
  split at h
  · cases h
  · next hfit hc =>
    split at h
    · next f hf => cases h; exact ⟨hfit, f, hc, rfl, hf, rfl⟩
    · cases h

/-- `Plan.check` refuses with a reason. -/
theorem check_error_ne_nil {need : Need Site α} {claims : List Assurance.Claim}
    {available : List Site} {p : Plan m need} {rs : List Refusal}
    (h : Plan.check claims available p = .error rs) : rs ≠ [] := by
  intro hnil
  subst hnil
  unfold Plan.check at h
  dsimp only at h
  split at h
  · cases h
  · next hx => injection h with h'; exact hx h'

/-- A candidate without a reason fits, the environment has every capability it requires, and
the plan built from it passes `Plan.check`. -/
theorem reasons_nil {c : Candidate m req} (h : reasons req c = []) :
    ∃ hfit : Fit req.need c.realization, c.fit = .fits hfit ∧
      (∀ k ∈ c.requires, k ∈ req.capabilities) ∧
      Plan.check req.claims req.available ⟨c.realization, hfit⟩ = .ok () := by
  unfold reasons at h
  split at h
  · cases h
  · next hfit hc =>
    obtain ⟨hcap, hcheck⟩ := List.append_eq_nil_iff.1 h
    refine ⟨hfit, hc, fun k hk => ?_, ?_⟩
    · have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 hcap) k hk
      simpa using this
    · split at hcheck
      · assumption
      · next rs hrs => exact absurd (List.map_eq_nil_iff.1 hcheck) (check_error_ne_nil hrs)

/-- An outcome of `runSorted` with code: the candidate chosen is one of the list, has no
reason, and the plan and the code are those `emit` gives for it. -/
theorem runSorted_planned (h : runSorted req cs = .planned plan code rec) :
    ∃ c ∈ cs, reasons req c = [] ∧ emit req c = .ok (plan, code) ∧
      (∃ n, pick req.tie (selection req cs).decision = some n) ∧
      rec = record req cs (some (selection req cs)) (some c.name) none := by
  unfold runSorted at h
  split at h
  · split at h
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

/-- **The chosen candidate is the one printed, and the code meets the need (H2).** For every
outcome with code there is a candidate of the list such that: the plan is that candidate's
realization with its proof of fit; the code is the printed Rust function that `Plan.toRust?`
returns for that plan and that candidate's own lowering; and on the arguments, by the
request's convention, of every representation of an input of the need, that function returns
a word whose value, read by the convention and the interface of the request, relates to the
model's value as the need requires. -/
theorem run_code (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (f : Rust.U32FnDef),
      plan = ⟨c.realization, hfit⟩ ∧
      Plan.toRust? req.claims req.available ⟨c.realization, hfit⟩ c.lowering req.function =
        .ok f ∧
      code = f.print ∧
      ∀ x : req.need.interface.ρ, req.need.space (req.need.interface.readIn x) →
        ∃ w, f.eval (req.convention.args x) = some w ∧
          req.need.guarantee.Holds (m (req.need.interface.readIn x))
            (req.need.interface.readOut (req.convention.read w)) := by
  obtain ⟨c, hc, _, he, _, _⟩ := runSorted_planned (run_planned h).2
  obtain ⟨hfit, f, _, hplan, hf, hcode⟩ := emit_ok he
  exact ⟨c, mem_sortByName.1 hc, hfit, f, hplan, hf, hcode, fun x hx =>
    Plan.toRust?_meets (p := ⟨c.realization, hfit⟩) c.lowering req.function hf x hx⟩

/-- **Hard requirements dominate (H3).** For every outcome with code, the plan's realization
is that of a candidate of the list, it fits the need, the environment has every capability the
candidate requires, its site is available, and the claims meet the plan's requirements, by the
verdict of `Assurance.check`. -/
theorem run_admissible (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧ Fit req.need plan.chosen ∧
      (∀ k ∈ c.requires, k ∈ req.capabilities) ∧
      plan.chosen.site ∈ req.available ∧
      Assurance.check req.claims (Plan.requirements plan) = .met := by
  obtain ⟨c, hc, hr, he, _, _⟩ := runSorted_planned (run_planned h).2
  obtain ⟨hfit, f, _, hplan, hf, _⟩ := emit_ok he
  obtain ⟨_, _, hcap, _⟩ := reasons_nil hr
  subst hplan
  have hcheck := Plan.check_ok_iff.1 (Plan.toRust?_checked hf)
  exact ⟨c, mem_sortByName.1 hc, rfl, hfit, hcap, hcheck.1, hcheck.2⟩

/-- Two elements of a list whose images are pairwise distinct are equal when their images
are. -/
theorem eq_of_map_nodup {β γ : Type} {f : β → γ} :
    ∀ {l : List β} {a b : β}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, hn, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (by rw [hab]; exact List.mem_map_of_mem hb') hn.1
    · exact absurd (by rw [← hab]; exact List.mem_map_of_mem ha') hn.1
    · exact eq_of_map_nodup hn.2 ha' hb' hab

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

/-- Names have one order, whatever order they are given in. -/
theorem sortNames_perm {l l' : List String} (hp : l.Perm l') : sortNames l = sortNames l' := by
  have hle : ∀ l : List String, (sortNames l).Pairwise fun a b => decide (a ≤ b) = true :=
    fun l => List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true
        (Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by rcases Std.le_total (a := a) (b := b) with h | h <;> simp [h]) l
  exact List.Perm.eq_of_pairwise
    (fun a b _ _ hab hba => Std.le_antisymm (of_decide_eq_true hab) (of_decide_eq_true hba))
    (hle l) (hle l')
    ((List.mergeSort_perm l _).trans (hp.trans (List.mergeSort_perm l' _).symm))

/-- **The order of the candidates does not matter (H4).** The outcome, with its plan, its
code and its record, is the same for every permutation of the candidates. -/
theorem run_perm (hp : cs.Perm cs') : run req cs = run req cs' := by
  have hnames := hp.map (fun c : Candidate m req => c.name)
  unfold run
  by_cases hn : (cs.map (·.name)).Nodup
  · have hn' := hnames.nodup_iff.1 hn
    simp only [hn, hn', ↓reduceIte, sortByName_perm hp hn]
  · have hn' : ¬ (cs'.map (·.name)).Nodup := fun h => hn (hnames.nodup_iff.2 h)
    simp only [hn, hn', ↓reduceIte, sortNames_perm hnames]

/-- **Without a tie rule, code is printed only for a decision `chosen` (H5).** -/
theorem run_chosen_of_no_tie_rule (ht : req.tie = .none)
    (h : run req cs = .planned plan code rec) :
    ∃ sel n d, rec.selection = some sel ∧ sel.decision = .chosen n d := by
  obtain ⟨c, _, _, _, ⟨n, hn⟩, hrec⟩ := runSorted_planned (run_planned h).2
  subst hrec
  rw [ht] at hn
  cases hd : (selection req (sortByName cs)).decision with
  | chosen n' d => exact ⟨_, n', d, rfl, hd⟩
  | _ => simp [pick, hd] at hn

/-- **A tie without a tie rule is a refusal (H5).** No code is printed, and the record holds
the selection, whose decision names the tied candidates. -/
theorem run_tie_refused {names : List String} (hn : (cs.map (·.name)).Nodup)
    (hc : ((sortByName cs).map (·.realization.claim)).Nodup) (ht : req.tie = .none)
    (hd : (selection req (sortByName cs)).decision = .tie names) :
    run req cs = .refused (record req (sortByName cs)
      (some (selection req (sortByName cs))) none (some .noChoice)) := by
  simp only [run, runSorted, chosen?, hn, hc, hd, ht, pick, ↓reduceIte, Option.bind_none]

/-- **A missing capability is a reason (H8).** A candidate that fits and requires a capability
the environment lacks has that capability among its reasons. -/
theorem missingCapability_mem_reasons {c : Candidate m req} {k : Capability}
    {hfit : Fit req.need c.realization} (hf : c.fit = .fits hfit) (hk : k ∈ c.requires)
    (hno : k ∉ req.capabilities) : .missingCapability k ∈ reasons req c := by
  unfold reasons
  split
  · next heq => rw [hf] at heq; cases heq
  · exact List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hk, by simpa using hno⟩))

/-- A plan from which Rust is printed is sited in Rust. -/
theorem site_of_toRust? {need : Need Site α} {conv : Convention need.interface}
    {claims : List Assurance.Claim} {available : List Site} {p : Plan m need}
    {l : Lowering conv p.chosen} {name : String} {f : Rust.U32FnDef}
    (h : Plan.toRust? claims available p l name = .ok f) : p.chosen.site = .rust := by
  unfold Plan.toRust? at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- **An absent target is a refusal (H8).** An outcome has code only when the Rust target is
among the available ones. -/
theorem run_planned_of_rust (h : run req cs = .planned plan code rec) :
    Backend.Target.rust ∈ req.available := by
  obtain ⟨c, _, _, he, _, _⟩ := runSorted_planned (run_planned h).2
  obtain ⟨hfit, f, _, _, hf, _⟩ := emit_ok he
  have hs := (Plan.check_ok_iff.1 (Plan.toRust?_checked hf)).1
  rw [site_of_toRust? hf] at hs
  exact hs

/-- A chosen candidate has no reason, so it lacks no capability: a candidate with a reason is
not the one an outcome with code was built from. -/
theorem run_chosen_no_reason (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, reasons req c = [] ∧ rec.chosen = some c.name := by
  obtain ⟨c, hc, hr, _, _, hrec⟩ := runSorted_planned (run_planned h).2
  subst hrec
  exact ⟨c, mem_sortByName.1 hc, hr, rfl⟩

/-- **The record holds every candidate with its reasons.** When the names and the claim ids
are distinct, the entries are the candidates in the order of their names, each with its
reasons. -/
theorem run_entries (hn : (cs.map (·.name)).Nodup)
    (hc : ((sortByName cs).map (·.realization.claim)).Nodup) :
    (run req cs).record.entries = (sortByName cs).map (entry req) := by
  simp only [run, runSorted, hn, hc, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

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

end AssuranceReverify.Path.Pipeline

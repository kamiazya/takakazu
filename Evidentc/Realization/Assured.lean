import Evidentc.Backend.Adapter
import Evidentc.Realization.AssuranceAdapter
import Evidentc.Realization.Pipeline

/-!
# The path from a request to code, on the assurance model and the compiler's own vocabulary

`run request candidates` is the path of `Evidentc.Realization.Pipeline` with what a request and
a candidate used to state replaced by what the compiler computes or owns.

**The evidence.** The question "do the claims at hand support this candidate?" is put to the
assurance model with a subject, a range, the allowed assumptions and, when there is one, an
inventory, through `Evidentc.Realization.AssuranceAdapter`. This module decides none of it.
A request states the range asked of the evidence as data of the model (`Assurance.Domain`),
with an encoding of an input and a proof that every input of the need is in the range. The
subject of a candidate's claim is computed (`Candidate.subject`): the site with the text that
the generator prints for the candidate's own lowering. The subject is the generated artifact:
a claim with the id of the candidate about other code is not read, and a change of the
printer's output changes the subject.

**The convention.** `Calling` is the compiler's enumeration of the supported pairs of a
calling convention and a reading. A request names one. It has no field for an interface, a
reading or a convention: the interface of the need and the convention of every lowering are
computed from the name (`Request.need`, `Calling.convention`).

**The environment.** A request names a code generator of the compiler (`Backend.Adapter`: a
backend with its capability table, its lowering and the proof of the lowering) and the target
assumptions that the environment grants. A candidate states no capability. The operations it
needs are those of its lowered program (`Backend.Program.ops`); whether the environment has
them is decided by the generator's `legalize`, and its diagnostics are the reasons. The IR
distinguishes each operation of `Backend.Op` (division apart from remainder, a shift by a
constant apart from a shift by an expression, `select` and `loop`). It does not distinguish a
word width: every value is 32 bits.

**The costs.** A `StaticCost` is computed from the lowered program (`staticCosts`); a
candidate states none. A `RunCost` is a cost that needs a run; it has a `MeasurementRecord`
with an id, an environment, a method and a unit. The two are different types. An objective is
the accuracy, a static cost, or a run cost in a stated environment, by a stated method, in a
stated unit. A run cost is a value for such an objective only when its record names the same
three and none is empty (`RunCost.metric?`); otherwise the candidate has no value, and the
comparison of `select` is undetermined. Costs measured in different environments are
therefore never compared.

## Theorems, for every request and every list of candidates

For an outcome with code (`run req cs = .planned plan code rec`):

* `run_planned_candidate`: a candidate of the list has no reason, its realization is the
  plan's, the code is the generator's print of the lowering of its own program, and the adapter
  reports nothing unmet for it;
* `run_code`: the generated function is the generator's lowering of that program and meets the
  need's guarantee against the model;
* `run_admissible`: the candidate fits, and its site is the generator's target;
* `run_operations`: `legalize` accepted the program, and the backend declares none of its
  operations unsupported;
* `run_evidence`, `run_supporting`, `run_no_refutation`, `run_inventory`: what the evidence
  says, as the assurance model reads it.

For every outcome: `run_perm`, `run_missing_inventory`, `run_no_admissible`, `run_entries`,
`entry_generated` (the operations and the static costs of an entry are those of the
candidate's program), `unsupported_mem_reasons`, `assurance_reason`, and the two statements on
ties.

## Limits

The need's inputs are proved to be inside the range asked, and a satisfied requirement has a
claim whose stated range contains the range asked. That the range a claim states is one on
which the realization's guarantee holds is what the claim says; nothing here establishes it.
The claim id says, by convention only, which guarantee and which model a claim is about.
The target assumptions of the generator are granted by the request, not checked. A
measurement record is referred to, not read: nothing here shows that it exists or says what
the cost says. A static cost is a count of operations, not a time.
-/

namespace Evidentc.Realization.Assured

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric)
open Evidentc.Realization.Pipeline
  (TieRule maxError Guarantee.bound FitReason FitDecision pick sortNames sortNames_perm
   eq_of_map_nodup)
open Evidentc.Realization.AssuranceAdapter (Evidence Unmet unmet)

/-! ## The convention -/

/-- The supported pairs of a calling convention and a reading, by name. The index is the type
of the model's inputs. -/
inductive Calling : Type → Type where
  /-- One `u32` argument and a `u32` result, each read as its number. -/
  | word : Calling Nat
  /-- Two `u32` arguments and a `u32` result, each read as its number. -/
  | pair : Calling (Nat × Nat)

/-- The interface of a pair: the representations and their readings. -/
def Calling.interface {α : Type} : Calling α → Interface α
  | .word => wordInterface
  | .pair =>
    { ρ := BitVec 32 × BitVec 32, σ := BitVec 32, readIn := fun x => (x.1.toNat, x.2.toNat),
      readOut := BitVec.toNat }

/-- The calling convention of a pair. -/
def Calling.convention {α : Type} : (k : Calling α) → Convention k.interface
  | .word => wordConvention
  | .pair => { args := fun x => [x.1, x.2], read := fun w => w }

def Calling.name {α : Type} : Calling α → String
  | .word => "word"
  | .pair => "pair"

/-! ## The costs -/

/-- A cost that is computed from a lowered program. -/
inductive StaticKind where
  /-- The operations of the program, other than its names and bindings. -/
  | operations
  /-- The divisions and remainders. -/
  | divisions
  /-- The selections and loops. -/
  | branches
  deriving DecidableEq, Repr

def StaticKind.name : StaticKind → String
  | .operations => "operations"
  | .divisions => "divisions"
  | .branches => "branches"

/-- A static cost: a count computed from a lowered program. It is not a time. -/
structure StaticCost where
  kind : StaticKind
  value : Nat
  deriving DecidableEq, Repr

/-- The static costs of a program, from its operations (`Backend.Program.ops`). -/
def staticCosts (p : Ir.Program) : List StaticCost :=
  let ops := Backend.Program.ops p
  [⟨.operations, ops.countP fun o => o != .names && o != .bindings⟩,
   ⟨.divisions, ops.countP fun o => o == .div || o == .rem⟩,
   ⟨.branches, ops.countP fun o => o == .select || o == .loop⟩]

/-- A reference to the record of a measurement. -/
structure MeasurementRecord where
  id : String
  environment : String
  method : String
  unit : String
  deriving DecidableEq, Repr

/-- A cost that needs a run, with the record of the measurement it rests on. -/
structure RunCost where
  name : String
  value : Nat
  record : MeasurementRecord
  deriving DecidableEq, Repr

/-- A run cost as an objective: the cost, in an environment, by a method, in a unit. Less is
better. -/
structure RunObjective where
  name : String
  environment : String
  method : String
  unit : String
  deriving DecidableEq, Repr

/-- What the admissible candidates are ordered by. -/
inductive Objective where
  /-- The bound of the error that the guarantee states. -/
  | accuracy
  | static (kind : StaticKind)
  | run (objective : RunObjective)
  deriving DecidableEq, Repr

/-- The metric of a run cost in a context: its name with the unit, the method and the
environment. -/
def runMetric (name environment method unit : String) : Metric :=
  { name := s!"{name} in {unit}, by {method}, in {environment}", lowerIsBetter := true }

def StaticKind.metric (k : StaticKind) : Metric := { name := k.name, lowerIsBetter := true }

def Objective.metric : Objective → Metric
  | .accuracy => maxError
  | .static k => k.metric
  | .run o => runMetric o.name o.environment o.method o.unit

/-- The metric that a run cost is a value for: none when its record leaves the environment,
the method or the unit empty. -/
def RunCost.metric? (c : RunCost) : Option Metric :=
  if c.record.environment.isEmpty || c.record.method.isEmpty || c.record.unit.isEmpty then none
  else some (runMetric c.name c.record.environment c.record.method c.record.unit)

/-! ## Requests and candidates -/

/-- A request: the model's use, the environment, what is asked of the evidence, the evidence,
and how the admissible candidates are ordered. -/
structure Request (α : Type) where
  /-- The model, for the record. -/
  subject : String
  /-- The name of the generated function. -/
  function : String
  /-- The supported pair of a calling convention and a reading that the use selects. -/
  calling : Calling α
  /-- The inputs that the use supplies. -/
  space : α → Prop
  /-- The guarantee that the use requires on them. -/
  guarantee : Guarantee
  /-- The status required of the evidence for the chosen realization. -/
  level : Assurance.Status
  /-- The further assurance that the use requires, whichever realization is chosen. -/
  profile : Assurance.Profile := []
  /-- The code generator of the environment. -/
  generator : Backend.Adapter
  /-- The target assumptions that the environment grants. -/
  granted : List String
  /-- The range asked of the evidence. -/
  range : Assurance.Domain
  /-- An input as an assignment of the variables of the range. -/
  encode : α → String → Int
  /-- Every input of the use is in the range. -/
  inRange : ∀ a, space a → range.Holds (encode a)
  /-- The names of the assumptions that the evidence may carry. -/
  allowed : List String := []
  evidence : Evidence
  /-- The objectives, the most important first. -/
  objectives : List Objective
  tie : TieRule

variable {α : Type} {m : α → Nat}

/-- The need of a request. Its interface is that of the pair the request selects, and its
only site is the target of the generator. -/
@[reducible] def Request.need (req : Request α) : Need Site α where
  interface := req.calling.interface
  space := req.space
  guarantee := req.guarantee
  sites := fun s => s == req.generator.backend.target
  evidence := req.level
  profile := req.profile

/-- A candidate for a request: the realization, its lowering for the convention the request
selects, the run costs that were measured for it, and whether it fits the need. -/
structure Candidate (m : α → Nat) (req : Request α) where
  realization : Realization Site m req.need.interface
  lowering : Lowering req.calling.convention realization
  measured : List RunCost := []
  fit : FitDecision req.need realization

variable {req : Request α}

/-- The name of a candidate: that of its realization. -/
def Candidate.name (c : Candidate m req) : String := c.realization.name

/-- The name of a site. -/
def siteName : Site → String
  | .rust => "rust"
  | .wgsl => "wgsl"

/-- The subject of a candidate for which the generator prints `code`: its site with that
text. -/
def Candidate.subject (c : Candidate m req) (code : String) : String :=
  AssuranceAdapter.subject (siteName c.realization.site) code

/-- The requirement on the claim of a candidate for which the generator prints `code`: the
claim id of its realization, about the printed code, at the level the request requires, over
the range of the request, with the assumptions the request allows. -/
def Candidate.requirement (c : Candidate m req) (code : String) :
    Assurance.AllowingRequirement :=
  AssuranceAdapter.requirement c.realization.claim req.level (c.subject code) req.range
    req.allowed

/-- What is asked of the evidence for a candidate: the requirement on its claim, then the
profile of the request. -/
def Candidate.profile (c : Candidate m req) (code : String) : Assurance.AllowingProfile :=
  AssuranceAdapter.profile (c.requirement code) req.profile

/-- Why a candidate is excluded. -/
inductive Reason where
  /-- It does not fit the need. -/
  | unfit (why : FitReason)
  /-- The frontend refuses its model, with the message. -/
  | notLowerable (msg : String)
  /-- A diagnostic of the generator's `legalize` for its program. -/
  | generator (d : Backend.Diagnostic)
  /-- The adapter of the assurance model reports this as unmet. -/
  | assurance (u : Unmet)
  deriving DecidableEq, Repr

/-- Why an outcome has no code. -/
inductive Stop where
  /-- Two candidates have one name. The names of all candidates, in order. -/
  | duplicateNames (names : List String)
  /-- The selection chose no candidate; the selection's decision says why. -/
  | noChoice
  /-- No code could be generated for the chosen candidate. -/
  | notEmitted
  deriving DecidableEq, Repr

/-- What the record holds of one candidate. -/
structure Entry where
  name : String
  site : Site
  claim : String
  guarantee : Guarantee
  /-- The text the generator prints for it, when it does: with the site, the subject. -/
  code : Option String
  /-- The operations of its program. -/
  ops : List Backend.Op
  /-- The static costs of its program. -/
  static : List StaticCost
  measured : List RunCost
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

/-- The program of a candidate and what the generator makes of it: the checked translation of
the frontend model of its lowering, then the generator's `emit`, which asks `legalize`. No
claim is read here, and nothing but the candidate's lowering and the request decides the
result. -/
def generated (req : Request α) (c : Candidate m req) :
    Except (List Reason) (Ir.Program × req.generator.Ast) :=
  match c.lowering.model.toChecked with
  | .error msg => .error [.notLowerable msg]
  | .ok p =>
    match req.generator.emit req.granted [] req.function p with
    | .error ds => .error (ds.map .generator)
    | .ok f => .ok (p, f)

/-- The reasons to exclude a candidate. One that does not fit has that reason only. One that
fits has the refusal of the frontend or the diagnostics of the generator; and when code is
generated, what the adapter of the assurance model reports as unmet for it. -/
def reasons (req : Request α) (c : Candidate m req) : List Reason :=
  match c.fit with
  | .unfit why _ => [.unfit why]
  | .fits _ =>
    match generated req c with
    | .error rs => rs
    | .ok (_, f) => (unmet req.evidence (c.profile (req.generator.print f))).map .assurance

/-- The candidates without a reason to exclude them. -/
def admissible (req : Request α) (cs : List (Candidate m req)) : List (Candidate m req) :=
  cs.filter fun c => (reasons req c).isEmpty

/-- The static costs of a candidate: those of its program, when it has one. -/
def Candidate.static (c : Candidate m req) : List StaticCost :=
  match c.lowering.model.toChecked with
  | .ok p => staticCosts p
  | .error _ => []

/-- The facts of a candidate as the comparison reads them: the accuracy, from the guarantee of
its realization; the static costs of its program; and each run cost under the metric of its
record. -/
def Candidate.facts (c : Candidate m req) : Quality.Facts where
  name := c.name
  values :=
    (maxError, Guarantee.bound c.realization.guarantee) ::
      (c.static.map fun s => (s.kind.metric, s.value)) ++
      c.measured.filterMap fun r => r.metric?.map fun k => (k, r.value)
  claims := []

/-- The quality requirement of the comparison: the objectives of the request, and nothing
else. The hard requirements were applied in the step before. -/
def quality (req : Request α) : Quality.Requirement where
  subject := req.subject
  hard := []
  objectives := req.objectives.map (·.metric)
  guarantees := []

/-- The comparison of the admissible candidates. -/
def selection (req : Request α) (cs : List (Candidate m req)) : Quality.Record :=
  select (quality req) ((admissible req cs).map (·.facts))

/-- The candidate chosen: the admissible candidate with the name picked. -/
def chosen? (req : Request α) (cs : List (Candidate m req)) : Option (Candidate m req) :=
  (pick req.tie (selection req cs).decision).bind fun n =>
    (admissible req cs).find? fun c => c.name == n

/-- The plan and the printed code of one candidate: its own realization with its own proof of
fit, and the generator's print of what it generates from the candidate's own lowering. It
takes the request and the candidate, and nothing else. -/
def emit (req : Request α) (c : Candidate m req) : Option (Plan m req.need × String) :=
  match c.fit with
  | .unfit _ _ => none
  | .fits h =>
    match generated req c with
    | .ok (_, f) => some (⟨c.realization, h⟩, req.generator.print f)
    | .error _ => none

/-- The entry of a candidate in the record. -/
def entry (req : Request α) (c : Candidate m req) : Entry where
  name := c.name
  site := c.realization.site
  claim := c.realization.claim
  guarantee := c.realization.guarantee
  code := (generated req c).toOption.map fun g => req.generator.print g.2
  ops :=
    match c.lowering.model.toChecked with
    | .ok p => Backend.Program.ops p
    | .error _ => []
  static := c.static
  measured := c.measured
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

/-- What `generated` returns: the checked program of the candidate's own lowering, and what
the generator's `emit` makes of it. -/
theorem generated_ok {c : Candidate m req} {p : Ir.Program} {f : req.generator.Ast}
    (h : generated req c = .ok (p, f)) :
    c.lowering.model.toChecked = .ok p ∧
      req.generator.emit req.granted [] req.function p = .ok f := by
  unfold generated at h
  split at h
  · cases h
  · next p' hp =>
    split at h
    · cases h
    · next f' hf => cases h; exact ⟨hp, hf⟩

/-- A refusal of `generated` has a reason. -/
theorem generated_error_ne_nil {c : Candidate m req} {rs : List Reason}
    (h : generated req c = .error rs) : rs ≠ [] := by
  unfold generated at h
  split at h
  · cases h; simp
  · split at h
    · next ds hds =>
      cases h
      exact fun hnil => Backend.legalize_error_ne_nil (Backend.Adapter.emit_error.1 hds)
        (List.map_eq_nil_iff.1 hnil)
    · cases h

/-- What `emit` returns is the candidate's own realization with a proof of fit, and the
generator's print of what it generates from the candidate's own lowering. -/
theorem emit_some {c : Candidate m req} (h : emit req c = some (plan, code)) :
    ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.generator.Ast),
      c.fit = .fits hfit ∧ plan = ⟨c.realization, hfit⟩ ∧
      generated req c = .ok (p, f) ∧ code = req.generator.print f := by
  unfold emit at h
  split at h
  · cases h
  · next hfit hc =>
    split at h
    · next p f hg => cases h; exact ⟨hfit, p, f, hc, rfl, hg, rfl⟩
    · cases h

/-- A candidate without a reason fits, code is generated for it, and the adapter reports
nothing unmet for its profile. -/
theorem reasons_nil {c : Candidate m req} (h : reasons req c = []) :
    ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.generator.Ast),
      c.fit = .fits hfit ∧ generated req c = .ok (p, f) ∧
      unmet req.evidence (c.profile (req.generator.print f)) = [] := by
  unfold reasons at h
  split at h
  · cases h
  · next hfit hc =>
    split at h
    · next rs hrs => exact absurd h (generated_error_ne_nil hrs)
    · next p f hg => exact ⟨hfit, p, f, hc, hg, List.map_eq_nil_iff.1 h⟩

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
that: the plan is that candidate's realization with its proof of fit; the code is the
generator's print of what it generates from that candidate's own lowering; and the adapter of
the assurance model reports nothing unmet for the profile of that candidate and that code. -/
theorem run_planned_candidate (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.generator.Ast),
      reasons req c = [] ∧ rec.chosen = some c.name ∧
      plan = ⟨c.realization, hfit⟩ ∧ generated req c = .ok (p, f) ∧
      code = req.generator.print f ∧ unmet req.evidence (c.profile code) = [] := by
  obtain ⟨c, hc, hr, he, _, hrec⟩ := runSorted_planned (run_planned h).2
  obtain ⟨hfit, p, f, _, hplan, hg, hcode⟩ := emit_some he
  obtain ⟨_, p', f', _, hg', hun⟩ := reasons_nil hr
  rw [hg] at hg'
  cases hg'
  subst hrec hcode
  exact ⟨c, mem_sortByName.1 hc, hfit, p, f, hr, rfl, hplan, hg, rfl, hun⟩

/-- **The code meets the need (G7, P4).** For every outcome with code there are a candidate of
the list and its checked program `p` such that: the plan is that candidate's realization; the
code is the generator's print of its lowering of `p` under the request's function name; and on
the arguments, by the convention the request selects, of every representation of an input of
the use, that function returns a word whose value, read by the same pair, relates to the
model's value as the request requires. -/
theorem run_code (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (p : Ir.Program),
      plan = ⟨c.realization, hfit⟩ ∧ c.lowering.model.toChecked = .ok p ∧
      code = req.generator.print (req.generator.lower req.function p) ∧
      ∀ x : req.calling.interface.ρ, req.space (req.calling.interface.readIn x) →
        ∃ w, req.generator.eval (req.generator.lower req.function p)
            (req.calling.convention.args x) = some w ∧
          req.guarantee.Holds (m (req.calling.interface.readIn x))
            (req.calling.interface.readOut (req.calling.convention.read w)) := by
  obtain ⟨c, hc, hfit, p, f, _, _, hplan, hg, hcode, _⟩ := run_planned_candidate h
  obtain ⟨hp, hf⟩ := generated_ok hg
  obtain ⟨hlower, _⟩ := Backend.Adapter.emit_eq_lower hf
  subst hlower
  exact ⟨c, hc, hfit, p, hplan, hp, hcode, fun x hx =>
    ⟨c.lowering.model.denote (req.calling.convention.args x),
      (Backend.Adapter.emit_eval hf _).trans
        (Frontend.Model.toProgram_eval (Frontend.Model.toChecked_toProgram hp) _
          (c.lowering.arity x)),
      Lowering.meets ⟨c.realization, hfit⟩ c.lowering x hx⟩⟩

/-- **Hard requirements dominate (G7).** For every outcome with code, the plan's realization
is that of a candidate of the list, it fits the need, and its site is the target of the
generator. -/
theorem run_admissible (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧ Fit req.need plan.chosen ∧
      plan.chosen.site = req.generator.backend.target := by
  obtain ⟨c, hc, hfit, _, _, _, _, hplan, _, _, _⟩ := run_planned_candidate h
  subst hplan
  exact ⟨c, hc, rfl, hfit, by simpa using hfit.site⟩

/-- **The environment has every operation the code needs (P2).** For every outcome with code,
the generator's `legalize` accepted the checked program of the chosen candidate's lowering,
under the assumptions granted, and the backend declares no operation of that program
unsupported. The operations are computed from the program; the candidate states none. -/
theorem run_operations (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ p : Ir.Program, plan.chosen = c.realization ∧
      c.lowering.model.toChecked = .ok p ∧
      (∃ q, Backend.legalize req.generator.backend req.granted [] p = .ok q) ∧
      ∀ op ∈ Backend.Program.ops p, (req.generator.backend.support op).level ≠ .unsupported := by
  obtain ⟨c, hc, hfit, p, f, _, _, hplan, hg, _, _⟩ := run_planned_candidate h
  obtain ⟨hp, hf⟩ := generated_ok hg
  subst hplan
  unfold Backend.Adapter.emit at hf
  split at hf
  · next q hq =>
    refine ⟨c, hc, p, rfl, hp, ⟨q, hq⟩, fun op hop hun => ?_⟩
    have hd := (Backend.legalize_ok hq).2.2
    simp only [Backend.diagnostics, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hd
    have := hd.1.2 op hop
    simp [Backend.opDiagnostics, hun] at this
  · cases hf

/-- **A missing operation is a reason (P2).** A fitting candidate whose checked program uses
an operation has, when the backend of the generator is a backend without that operation, the
generator's diagnostic `unsupported` for it among its reasons. -/
theorem unsupported_mem_reasons {c : Candidate m req} {hfit : Fit req.need c.realization}
    {p : Ir.Program} {b : Backend.Backend} {op : Backend.Op} (hf : c.fit = .fits hfit)
    (hp : c.lowering.model.toChecked = .ok p) (hop : op ∈ Backend.Program.ops p)
    (hb : req.generator.backend = b.without op) :
    .generator (.unsupported b.target op) ∈ reasons req c := by
  obtain ⟨ds, hds, hmem⟩ := Backend.legalize_without_rejects b op req.granted [] p hop
  rw [← hb] at hds
  have hemit := (Backend.Adapter.emit_error (name := req.function)).2 hds
  unfold reasons
  split
  · next heq => rw [hf] at heq; cases heq
  · simp only [generated, hp, hemit]
    exact List.mem_map_of_mem hmem

/-- **The operations and the static costs of an entry are computed (P2, P3).** For a candidate
with a checked program, the entry of the record holds the operations of that program and the
static costs of that program, and the run costs are those measured for the candidate. -/
theorem entry_generated {c : Candidate m req} {p : Ir.Program}
    (hp : c.lowering.model.toChecked = .ok p) :
    (entry req c).ops = Backend.Program.ops p ∧ (entry req c).static = staticCosts p ∧
      (entry req c).measured = c.measured := by
  simp [entry, Candidate.static, hp]

/-- The requirement on a candidate's claim is satisfied, in the model's sense, for every
outcome with code. -/
theorem run_satisfied (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      (c.requirement code).toRequirement.SatisfiedAllowing req.allowed req.evidence.claims := by
  obtain ⟨c, hc, hfit, _, _, _, _, hplan, _, _, hun⟩ := run_planned_candidate h
  subst hplan
  exact ⟨c, hc, rfl,
    AssuranceAdapter.satisfied_of_unmet_nil hun (r := c.requirement code) (List.mem_cons_self ..)⟩

/-- **The evidence is about the printed code, over the inputs of the use (G1, G2).** For
every outcome with code, a claim at hand has the claim id of the plan's realization, is about
the subject computed from the plan's site and the printed code, reaches the level the request
requires, and states a range that contains the encoding of every input of the use. -/
theorem run_evidence (h : run req cs = .planned plan code rec) :
    ∃ claim ∈ req.evidence.claims, claim.id = plan.chosen.claim ∧
      claim.subject = some (AssuranceAdapter.subject (siteName plan.chosen.site) code) ∧
      req.level ≤ claim.status ∧
      ∃ E, claim.domain = some E ∧ ∀ a, req.space a → E.Holds (req.encode a) := by
  obtain ⟨c, _, hplan, hsat⟩ := run_satisfied h
  obtain ⟨claim, hmem, hid, hsub, hlevel, E, hE, hin⟩ :=
    AssuranceAdapter.Satisfied.witness hsat rfl rfl
  rw [hplan]
  exact ⟨claim, hmem, hid, hsub, hlevel, E, hE, fun a ha => hin _ (req.inRange a ha)⟩

/-- **Levels and assumptions (G3, G4).** For every outcome with code, every claim at hand
that supports the requirement on the chosen candidate's claim, in the model's sense, reaches
the level the request requires, whatever the request allows, and carries only assumptions
that the request allows. -/
theorem run_supporting (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      ∀ claim ∈ req.evidence.claims, (c.requirement code).toRequirement.Supports claim →
        req.level ≤ claim.status ∧ ∀ a ∈ claim.carried, a ∈ req.allowed := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, fun _ hmem hs => AssuranceAdapter.Satisfied.supporting hsat hmem hs⟩

/-- **No refutation applies (G5).** For every outcome with code, when the level required is
not `refuted`, no claim at hand is a refutation that applies, in the model's sense, to the
requirement on the chosen candidate's claim. -/
theorem run_no_refutation (hlevel : req.level ≠ .refuted)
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
  obtain ⟨c, hc, hfit, _, _, _, _, hplan, _, _, hun⟩ := run_planned_candidate h
  obtain ⟨inv, hi, hall⟩ := AssuranceAdapter.complete_of_unmet_nil hun hreq
  subst hplan
  exact ⟨c, hc, rfl, inv, hi, hall (c.requirement code) (List.mem_cons_self ..)⟩

/-- **A required and absent inventory gives no code (G6).** -/
theorem run_missing_inventory (hi : req.evidence.inventory = none)
    (hreq : req.evidence.inventoryRequired = true) : (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec =>
    obtain ⟨c, _, _, _, _, _, _, _, _, _, hun⟩ := run_planned_candidate h
    rw [AssuranceAdapter.unmet_of_missing hi hreq] at hun
    cases hun

/-- A fitting candidate for which code is generated has, when an inventory is required and
absent, the reason that says so. -/
theorem missing_inventory_mem_reasons {c : Candidate m req} {hfit : Fit req.need c.realization}
    {p : Ir.Program} {f : req.generator.Ast} (hf : c.fit = .fits hfit)
    (hg : generated req c = .ok (p, f)) (hi : req.evidence.inventory = none)
    (hreq : req.evidence.inventoryRequired = true) :
    .assurance .missingInventory ∈ reasons req c := by
  unfold reasons
  split
  · next heq => rw [hf] at heq; cases heq
  · rw [hg]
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
  · split at h
    · next rs' hg =>
      unfold generated at hg
      split at hg
      · cases hg; simp at h
      · split at hg
        · cases hg; simp at h
        · cases hg
    · obtain ⟨u, hu, heq⟩ := List.mem_map.1 h
      cases heq
      exact (AssuranceAdapter.mem_unmet hu).2

/-- **No admissible candidate, no code (G8).** When every candidate has a reason, the outcome
is a refusal. -/
theorem run_no_admissible (hall : ∀ c ∈ cs, reasons req c ≠ []) : (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec =>
    obtain ⟨c, hc, _, _, _, hr, _⟩ := run_planned_candidate h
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

open Pipeline.Text (status guarantee list fitReason exclusion decision tie)

def interval (p : String × Assurance.Interval) : String := s!"{p.1} in [{p.2.lo}, {p.2.hi}]"

def range (d : Assurance.Domain) : String :=
  if d.constraints.isEmpty then "every input" else " and ".intercalate (d.constraints.map interval)

def optionalRange : Option Assurance.Domain → String
  | none => "no stated range"
  | some d => range d

/-- A text on one line: its lines, without their indentation, joined by spaces. -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map fun l => l.trimAscii.toString)

/-- The name of an operation: the last part of its constructor's name. -/
def op (o : Backend.Op) : String := ((reprStr o).splitOn ".").getLastD ""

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

def diagnostic : Backend.Diagnostic → String
  | .unsupported t o => s!"unsupported: {siteName t}, {op o}"
  | .missingAssumption o a => s!"{op o} relies on the assumption {a}, which is not granted"
  | d => s!"the generator reports {reprStr d}"

def reason : Reason → String
  | .unfit why => fitReason why
  | .notLowerable msg => s!"the frontend refuses its model: {msg}"
  | .generator d => diagnostic d
  | .assurance u => unmet u

def stop : Stop → String
  | .duplicateNames names => s!"two candidates have one name, among {list names}"
  | .noChoice => "the selection chose no candidate"
  | .notEmitted => "no code could be generated for the chosen candidate"

def staticCost (s : StaticCost) : String := s!"{s.kind.name} = {s.value}"

/-- A run cost with its record. Nothing here calls it measured: the record is what says so. -/
def runCost (c : RunCost) : String :=
  s!"{c.name} = {c.value} {c.record.unit}, by {c.record.method}, in {c.record.environment}, " ++
    s!"record {c.record.id}" ++
    (if c.metric?.isNone then
      " (no value for any objective: its record leaves the environment, the method or the " ++
        "unit empty)"
     else "")

end Text

open Pipeline.Text (list) in
/-- The claims at hand that the requirement on an entry's claim reads, and the number of
claims with the id about another subject. For the record only: no decision reads it. -/
def Entry.claimsLine (req : Request α) (e : Entry) : String :=
  match e.code with
  | none => s!"    claim {e.claim}: no subject, since no code is generated for it"
  | some code =>
    let r := AssuranceAdapter.requirement e.claim req.level
      (AssuranceAdapter.subject (siteName e.site) code) req.range req.allowed
    let read := req.evidence.claims.filter r.toRequirement.reads
    let others := (req.evidence.claims.filter fun c => c.id == e.claim).length - read.length
    s!"    claim {e.claim} about this code: {list (read.map Text.claim)}" ++
      (if others == 0 then "" else s!"; {others} with this id about another subject")

open Pipeline.Text (list) in
/-- The lines of one candidate. -/
def Entry.lines (req : Request α) (e : Entry) : List String :=
  [s!"- {e.name}: {Pipeline.Text.guarantee e.guarantee}; site {siteName e.site}; code: " ++
      s!"{(e.code.map Text.oneLine).getD "none"}",
   e.claimsLine req,
   s!"    operations of its program: {list (e.ops.map Text.op)}",
   s!"    accuracy, from the guarantee of the realization: maxError = " ++
      s!"{Guarantee.bound e.guarantee}",
   s!"    static costs, computed from the lowered program: {list (e.static.map Text.staticCost)}",
   s!"    run costs, as their records state: {list (e.measured.map Text.runCost)}",
   if e.reasons.isEmpty then "    admissible"
   else s!"    excluded: {"; ".intercalate (e.reasons.map Text.reason).eraseDups}"]

open Pipeline.Text (status guarantee list exclusion decision tie) in
/-- The record as text, with the request it answers. The same request and record give the
same text. -/
def render (req : Request α) (r : Record) : String :=
  let chosenEntry := r.chosen.bind fun n => r.entries.find? fun e => e.name == n
  let backend := req.generator.backend
  "\n".intercalate <|
    [s!"request: {req.subject} as the function {req.function}, called and read as " ++
       s!"{req.calling.name}",
     s!"need: {guarantee req.guarantee} on its inputs, which are within " ++
       s!"{Text.range req.range} (proved)",
     s!"evidence required: {status req.level} over {Text.range req.range}, about the " ++
       s!"printed code; assumptions allowed: {list req.allowed}; inventory: " ++
       (match req.evidence.inventory, req.evidence.inventoryRequired with
        | some _, true => "required and supplied"
        | some _, false => "supplied"
        | none, true => "required and not supplied"
        | none, false => "not required, not supplied") ++
       s!"; further requirements: " ++
       s!"{list (req.profile.map fun q => s!"{q.claim} {status q.required}")}",
     s!"generator: {siteName backend.target}, {backend.toolchain}; operations it does not " ++
       s!"support: " ++
       s!"{list ((Backend.allOps.filter fun o => (backend.support o).level == .unsupported).map
          Text.op)}" ++
       s!"; target assumptions granted, not checked: {list req.granted}",
     s!"objectives: {list (req.objectives.map (·.metric.name))}; tie rule: {tie req.tie}",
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
        s!"guarantee of the code: {guarantee req.guarantee} on the inputs of the need, " ++
          s!"called and read as {req.calling.name}; nothing is stated for other inputs",
        s!"evidence: {(e.claimsLine req).trimAscii}"]
     | _, _ => ["chosen: none; no code"]) ++
    ["limits: \"best\" is over the candidates listed only; a claim is read by its id and the " ++
       "printed code, and what it says of the guarantee is the issuer's statement; a static " ++
       "cost is a count, not a time; a measurement record is referred to, not read"]

/-- The text of an outcome's record. -/
def Outcome.text (o : Outcome m req) : String := render req o.record

end Evidentc.Realization.Assured

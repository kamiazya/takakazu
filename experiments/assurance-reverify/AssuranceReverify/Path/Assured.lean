import Evidentc.Backend.Adapter
import AssuranceReverify.Path.AssuranceAdapter
import AssuranceReverify.Path.Pipeline

/-!
# The path from a request to code, on the assurance model and the compiler's own vocabulary

Copied from `Evidentc/Realization/Assured.lean` at `d2e097d` and connected to the assurance
model of `main` at `e4d2205`. The changes from the copy: the namespaces; `run_supporting`
replaced by `run_serving` (its statement is false on `main`); `run_wellRanged` added; the text
of the reason `illFormedRange`, which the snapshot's model did not have.

`run request candidates` is the path of `AssuranceReverify.Path.Pipeline` with what a request and
a candidate used to state replaced by what the compiler computes or owns.

**The evidence.** The question "do the claims at hand support this candidate?" is put to the
assurance model with a subject, a range, the allowed assumptions and, when there is one, an
inventory, through `AssuranceReverify.Path.AssuranceAdapter`. This module decides none of it.
A request states one interval for each argument word of the calling convention (`bounds`),
with a proof that the arguments passed for every input of the use are inside them
(`inBounds`). It writes no encoding of an input and no variable name: the range asked of a
candidate's claim puts each bound on the parameter of the candidate's own lowered program at
its position (`Candidate.range`). The level a request asks is `proven`, `tested` or `assumed`
(`AssuranceAdapter.Asked`); it cannot ask for `unknown` or `refuted`. The subject of a
candidate's claim is computed (`Candidate.subject`): the site with the text that the
generator prints for the candidate's own lowering. The subject is the generated artifact: a
claim with the id of the candidate about other code is not read, and a change of the printer's
output changes the subject.

**The convention.** `Calling` is the compiler's enumeration of the supported pairs of a
calling convention and a reading. A request names one. It has no field for an interface, a
reading or a convention: the interface of the need and the convention of every lowering are
computed from the name (`Request.need`, `Calling.convention`).

**The environment.** A request names a code generator from the compiler's enumeration
(`Generator`), at most one operation that the environment lacks, and the target assumptions
that the environment grants. The adapter it runs on (`Request.adapter`: the backend with its
capability table, the lowering, the printer and the proof of the lowering) is computed from
those; a request has no field for an adapter, a printer or a capability table. Each generator
has its own target assumptions (`Generator.assumptions`). A candidate states no capability.
The operations it needs are those of its lowered program (`Backend.Program.ops`); whether the
environment has them is decided by the generator's `legalize`, and its diagnostics are the
reasons. The name of the function is a string of the request and is printed as written; code
is generated only under a name that passes `Target.validName`, the rule that the IR applies to
every name it prints, and any other name is a reason to exclude (`Reason.functionName`). The
IR
distinguishes each operation of `Backend.Op` (division apart from remainder, a shift by a
constant apart from a shift by an expression, `select` and `loop`). It does not distinguish a
word width: every value is 32 bits.

**The costs.** A `StaticCost` is computed from the lowered program (`staticCosts`); a
candidate states none. A `RunCost` is a cost that needs a run; it has a `MeasurementRecord`
with an id, an environment, a method and a unit. The two are different types. An objective is
the accuracy, a static cost, or a run cost in a stated environment, by a stated method, in a
stated unit. A run cost is a value for such an objective only when its name and the
environment, the method and the unit of its record equal the objective's, as a structure, and
none is empty (`RunCost.key?`); otherwise the candidate has no value, and the comparison of
`select` is undetermined. The formatted name of an objective is for the record of the
comparison only. A request with two run objectives of one formatted name, or with a run
objective that has the formatted name of the accuracy or of a static cost, is refused before
any comparison (`ambiguous`). The values compared for one run objective therefore come from
records that name one environment, one method and one unit (`run_values_same_key`).

## Theorems, for every request and every list of candidates

For an outcome with code (`run req cs = .planned plan code rec`):

* `run_planned_candidate`: a candidate of the list has no reason, its realization is the
  plan's, the code is the generator's print of the lowering of its own program, and the adapter
  reports nothing unmet for it;
* `run_code`: the generated function is the generator's lowering of that program and meets the
  need's guarantee against the model;
* `run_admissible`: the candidate fits, and its site is the generator's target;
* `run_function_valid`: the name of the function is one that the printers may emit;
* `run_operations`: `legalize` accepted the program, and the backend declares none of its
  operations unsupported;
* `run_evidence`: a claim at hand is about the printed code, reaches the level, and states a
  range that contains, under the parameter names of the printed code, the arguments passed for
  every input of the use; on those same arguments the printed function meets the need;
* `run_level`, `run_serving`, `run_wellRanged`, `run_no_refutation`, `run_inventory`: what the evidence says,
  as the assurance model reads it. `run_no_refutation` has no condition on the level, and
  `run_further_no_refutation` is the same statement for the further requirements.

For every outcome: `run_perm`, `run_missing_inventory`, `run_no_admissible`, `run_entries`,
`entry_generated` (the operations and the static costs of an entry are those of the
candidate's program), `unsupported_mem_reasons`, `assurance_reason`, `run_values_same_key`,
`run_ambiguous`, and the two statements on ties.

## Limits

The arguments of the use are proved to be inside the bounds, and a satisfied requirement has a
claim whose stated range contains the range asked. That the range a claim states is one on
which the realization's guarantee holds is what the claim says; nothing here establishes it.
It is also the issuer's reading that a variable of that range is the parameter of that name in
the printed code, with its unsigned value: the path asks under those names and cannot check
how the issuer read them. The claim id says, by convention only, which guarantee and which
model a claim is about. The target assumptions of the generator are granted by the request,
not checked. The identity of a measurement is its name, environment, method and unit, compared
as written: variance, classes of comparable environments and an exhaustive run against a
sample are not stated. A
measurement record is referred to, not read: nothing here shows that it exists or says what
the cost says. A static cost is a count of operations, not a time.
-/

namespace AssuranceReverify.Path.Assured

open Evidentc AssuranceReverify.Computation Evident.Verification
open AssuranceReverify.Computation.Quality (Metric)
open AssuranceReverify.Path.Pipeline
  (TieRule maxError Guarantee.bound FitReason FitDecision pick sortNames sortNames_perm
   eq_of_map_nodup)
open AssuranceReverify.Path.AssuranceAdapter (Evidence Unmet unmet Asked Further)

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

/-! ## The generator -/

/-- The code generators of the compiler, by name. A request names one and cannot write one:
the adapter of a generator, with its capability table, its printer and the proof of its
lowering, and its target assumptions are functions of the name. A constructor added here does
not compile until `Generator.adapter` (whose field `sound` is the proof), `Generator.assumptions`
and the two theorems below cover it. Only Rust is enumerated: only Rust was evaluated. -/
inductive Generator where
  /-- The Rust adapter of the shared lowering. -/
  | rust
  deriving DecidableEq, Repr

/-- The adapter of a generator. -/
def Generator.adapter : Generator → Backend.Adapter
  | .rust => Backend.rustAdapter

/-- The target assumptions of a generator: what its capabilities rely on. -/
def Generator.assumptions : Generator → List String
  | .rust => Backend.rustAssumptions

/-- The capability table of every generator passes the declaration check. -/
theorem Generator.consistent (g : Generator) :
    g.adapter.backend.declarationDiagnostics = [] := by
  cases g
  exact Backend.rustBackend_consistent

/-- The assumptions of a generator hold every assumption that a capability of its backend
names. -/
theorem Generator.assumptions_cover (g : Generator) (op : Backend.Op) :
    ∀ a ∈ (g.adapter.backend.support op).assumptions, a ∈ g.assumptions := by
  cases g
  cases op <;> exact fun _ h => h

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
better. This structure is the key by which a run cost is a value for an objective
(`RunCost.key?`). What else would make two measurements comparable or not (the variance, a
class of comparable environments, an exhaustive run against a sample) is not stated: each
would be a field here. -/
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
environment. It is a text for the comparison's record and is not injective: no decision on
whether a cost is a value for an objective reads it (`RunCost.key?`). -/
def runMetric (name environment method unit : String) : Metric :=
  { name := s!"{name} in {unit}, by {method}, in {environment}", lowerIsBetter := true }

def StaticKind.metric (k : StaticKind) : Metric := { name := k.name, lowerIsBetter := true }

def RunObjective.metric (o : RunObjective) : Metric :=
  runMetric o.name o.environment o.method o.unit

def Objective.metric : Objective → Metric
  | .accuracy => maxError
  | .static k => k.metric
  | .run o => o.metric

/-- The objective that a run cost is a value for, as a structure: none when its record leaves
the environment, the method or the unit empty. -/
def RunCost.key? (c : RunCost) : Option RunObjective :=
  if c.record.environment.isEmpty || c.record.method.isEmpty || c.record.unit.isEmpty then none
  else some ⟨c.name, c.record.environment, c.record.method, c.record.unit⟩

/-- The metrics that every candidate has a value for: the accuracy and the static costs. -/
def fixedMetrics : List Metric :=
  [maxError, StaticKind.operations.metric, StaticKind.divisions.metric,
   StaticKind.branches.metric]

/-! ## Requests and candidates -/

/-- The argument words are inside the bounds: there is one bound for each word, and the
unsigned number of each word is in its bound. -/
def Within : List Assurance.Interval → List (BitVec 32) → Prop
  | [], [] => True
  | b :: bs, w :: ws => b.Mem (w.toNat : Int) ∧ Within bs ws
  | _, _ => False

/-- A request: the model's use, the environment, what is asked of the evidence, the evidence,
and how the admissible candidates are ordered. -/
structure Request (α : Type) where
  /-- The model, for the record. -/
  subject : String
  /-- The name of the generated function. It is printed as written, so code is generated only
  when it is a name that the printers may emit (`Target.validName`). -/
  function : String
  /-- The supported pair of a calling convention and a reading that the use selects. -/
  calling : Calling α
  /-- The inputs that the use supplies. -/
  space : α → Prop
  /-- The guarantee that the use requires on them. -/
  guarantee : Guarantee
  /-- The level required of the evidence for the chosen realization. -/
  level : Asked
  /-- The further assurance that the use requires, whichever realization is chosen. -/
  profile : List Further := []
  /-- The code generator of the environment, by name. -/
  generator : Generator
  /-- An operation that the environment lacks, if any. -/
  lacking : Option Backend.Op := none
  /-- The target assumptions that the environment grants. -/
  granted : List String
  /-- One interval for each argument word of the calling convention. -/
  bounds : List Assurance.Interval
  /-- For every input of the use, the arguments that the calling convention passes are inside
  the bounds, each read as its unsigned number. -/
  inBounds : ∀ x : calling.interface.ρ, space (calling.interface.readIn x) →
    Within bounds (calling.convention.args x)
  /-- The names of the assumptions that the evidence may carry. -/
  allowed : List String := []
  evidence : Evidence
  /-- The objectives, the most important first. -/
  objectives : List Objective
  tie : TieRule

variable {α : Type} {m : α → Nat}

/-- The adapter that a request runs on: that of the generator it names, on the backend without
the operation it says the environment lacks. A request can only remove an operation; the
lowering, the printer and the proof are the generator's. -/
def Request.adapter (req : Request α) : Backend.Adapter :=
  match req.lacking with
  | none => req.generator.adapter
  | some op =>
    { req.generator.adapter with backend := req.generator.adapter.backend.without op }

/-- The target of a request's adapter is that of the generator it names. -/
theorem Request.adapter_target (req : Request α) :
    req.adapter.backend.target = req.generator.adapter.backend.target := by
  unfold Request.adapter
  split <;> rfl

/-- The need of a request. Its interface is that of the pair the request selects, and its
only site is the target of the generator. -/
@[reducible] def Request.need (req : Request α) : Need Site α where
  interface := req.calling.interface
  space := req.space
  guarantee := req.guarantee
  sites := fun s => s == req.adapter.backend.target
  evidence := req.level.status
  profile := req.profile.map (·.toRequirement)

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

/-- The arguments of a call as an assignment of the parameter names: the unsigned number of
the argument passed for the parameter, and `0` for any other name. -/
def assignment (params : List String) (ws : List (BitVec 32)) : String → Int :=
  fun v =>
    match (params.zip ws).lookup v with
    | some w => (w.toNat : Int)
    | none => 0

/-- The range asked of the claim of a candidate: the bounds of the request, each on the
parameter of the candidate's own lowered program at its position. The request writes no name;
the names are those of the code that is printed. -/
def Candidate.range (c : Candidate m req) : Assurance.Domain :=
  ⟨c.lowering.model.params.zip req.bounds⟩

/-- The requirement on the claim of a candidate for which the generator prints `code`: the
claim id of its realization, about the printed code, at the level the request requires, over
the range of the candidate, with the assumptions the request allows. -/
def Candidate.requirement (c : Candidate m req) (code : String) :
    Assurance.AllowingRequirement :=
  AssuranceAdapter.requirement c.realization.claim req.level (c.subject code) c.range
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
  /-- The name of the function of the request is not one that the printers may emit. -/
  | functionName (name : String)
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
  /-- Two run objectives, or a run objective and the accuracy or a static cost, have one
  formatted name: the comparison could not tell them apart. -/
  | ambiguousObjectives
  deriving DecidableEq, Repr

/-- What the record holds of one candidate. -/
structure Entry where
  name : String
  site : Site
  claim : String
  guarantee : Guarantee
  /-- The range asked of its claim. -/
  range : Assurance.Domain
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
the frontend model of its lowering, then the generator's `emit`, which asks `legalize`, and
only under a function name that the printers may emit (`Target.validName`, the rule that the
IR applies to every name it prints). No claim is read here, and nothing but the candidate's
lowering and the request decides the result. -/
def generated (req : Request α) (c : Candidate m req) :
    Except (List Reason) (Ir.Program × req.adapter.Ast) :=
  match c.lowering.model.toChecked with
  | .error msg => .error [.notLowerable msg]
  | .ok p =>
    match req.adapter.emit req.granted [] req.function p with
    | .error ds => .error (ds.map .generator)
    | .ok f =>
      if Target.validName req.function then .ok (p, f)
      else .error [.functionName req.function]

/-- The reasons to exclude a candidate. One that does not fit has that reason only. One that
fits has the refusal of the frontend or the diagnostics of the generator; and when code is
generated, what the adapter of the assurance model reports as unmet for it. -/
def reasons (req : Request α) (c : Candidate m req) : List Reason :=
  match c.fit with
  | .unfit why _ => [.unfit why]
  | .fits _ =>
    match generated req c with
    | .error rs => rs
    | .ok (_, f) => (unmet req.evidence (c.profile (req.adapter.print f))).map .assurance

/-- The candidates without a reason to exclude them. -/
def admissible (req : Request α) (cs : List (Candidate m req)) : List (Candidate m req) :=
  cs.filter fun c => (reasons req c).isEmpty

/-- The static costs of a candidate: those of its program, when it has one. -/
def Candidate.static (c : Candidate m req) : List StaticCost :=
  match c.lowering.model.toChecked with
  | .ok p => staticCosts p
  | .error _ => []

/-- The run objectives of a request. -/
def runObjectives (req : Request α) : List RunObjective :=
  req.objectives.filterMap fun
    | .run o => some o
    | _ => none

/-- Whether the objectives of a request cannot be told apart by their metrics: a run objective
has the formatted name of the accuracy or of a static cost, or two different run objectives
have one formatted name. -/
def ambiguous (req : Request α) : Bool :=
  (runObjectives req).any fun o =>
    fixedMetrics.contains o.metric ||
      (runObjectives req).any fun o' => o' != o && o'.metric == o.metric

/-- The facts of a candidate as the comparison reads them: the accuracy, from the guarantee of
its realization; the static costs of its program; and each run cost whose record is, as a
structure, a run objective of the request (`RunCost.key?`), under the metric of that
objective. A run cost for any other condition is not a value for anything. -/
def Candidate.facts (c : Candidate m req) : Quality.Facts where
  name := c.name
  values :=
    (maxError, Guarantee.bound c.realization.guarantee) ::
      (c.static.map fun s => (s.kind.metric, s.value)) ++
      c.measured.filterMap fun r => r.key?.bind fun o =>
        if o ∈ runObjectives req then some (o.metric, r.value) else none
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
    | .ok (_, f) => some (⟨c.realization, h⟩, req.adapter.print f)
    | .error _ => none

/-- The entry of a candidate in the record. -/
def entry (req : Request α) (c : Candidate m req) : Entry where
  name := c.name
  site := c.realization.site
  claim := c.realization.claim
  guarantee := c.realization.guarantee
  range := c.range
  code := (generated req c).toOption.map fun g => req.adapter.print g.2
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
  if (cs.map (·.name)).Nodup then
    if ambiguous req then
      .refused (record req (sortByName cs) none none (some .ambiguousObjectives))
    else runSorted req (sortByName cs)
  else
    .refused { entries := [], selection := none, chosen := none,
               stop := some (.duplicateNames (sortNames (cs.map (·.name)))) }

/-! ## Theorems -/

variable {cs cs' : List (Candidate m req)} {plan : Plan m req.need} {code : String}
  {rec : Record}

/-- What `generated` returns: the checked program of the candidate's own lowering, and what
the generator's `emit` makes of it, under a function name that the printers may emit. -/
theorem generated_ok {c : Candidate m req} {p : Ir.Program} {f : req.adapter.Ast}
    (h : generated req c = .ok (p, f)) :
    c.lowering.model.toChecked = .ok p ∧
      req.adapter.emit req.granted [] req.function p = .ok f ∧
      Target.validName req.function = true := by
  unfold generated at h
  split at h
  · cases h
  · next p' hp =>
    split at h
    · cases h
    · next f' hf =>
      split at h
      · next hv => cases h; exact ⟨hp, hf, hv⟩
      · cases h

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
    · split at h
      · cases h
      · cases h; simp

/-- What `emit` returns is the candidate's own realization with a proof of fit, and the
generator's print of what it generates from the candidate's own lowering. -/
theorem emit_some {c : Candidate m req} (h : emit req c = some (plan, code)) :
    ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.adapter.Ast),
      c.fit = .fits hfit ∧ plan = ⟨c.realization, hfit⟩ ∧
      generated req c = .ok (p, f) ∧ code = req.adapter.print f := by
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
    ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.adapter.Ast),
      c.fit = .fits hfit ∧ generated req c = .ok (p, f) ∧
      unmet req.evidence (c.profile (req.adapter.print f)) = [] := by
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

/-- An outcome of `run` with code comes from `runSorted` on candidates with distinct names,
for a request whose objectives are not ambiguous. -/
theorem run_planned (h : run req cs = .planned plan code rec) :
    (cs.map (·.name)).Nodup ∧ ambiguous req = false ∧
      runSorted req (sortByName cs) = .planned plan code rec := by
  unfold run at h
  split at h
  · next hn =>
    split at h
    · cases h
    · next ha => exact ⟨hn, by simpa using ha, h⟩
  · cases h

/-- **The chosen candidate is the one printed, and the evidence was asked about it.** For
every outcome with code there is a candidate of the list, with no reason to exclude it, such
that: the plan is that candidate's realization with its proof of fit; the code is the
generator's print of what it generates from that candidate's own lowering; and the adapter of
the assurance model reports nothing unmet for the profile of that candidate and that code. -/
theorem run_planned_candidate (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ (hfit : Fit req.need c.realization) (p : Ir.Program) (f : req.adapter.Ast),
      reasons req c = [] ∧ rec.chosen = some c.name ∧
      plan = ⟨c.realization, hfit⟩ ∧ generated req c = .ok (p, f) ∧
      code = req.adapter.print f ∧ unmet req.evidence (c.profile code) = [] := by
  obtain ⟨c, hc, hr, he, _, hrec⟩ := runSorted_planned (run_planned h).2.2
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
      code = req.adapter.print (req.adapter.lower req.function p) ∧
      ∀ x : req.calling.interface.ρ, req.space (req.calling.interface.readIn x) →
        ∃ w, req.adapter.eval (req.adapter.lower req.function p)
            (req.calling.convention.args x) = some w ∧
          req.guarantee.Holds (m (req.calling.interface.readIn x))
            (req.calling.interface.readOut (req.calling.convention.read w)) := by
  obtain ⟨c, hc, hfit, p, f, _, _, hplan, hg, hcode, _⟩ := run_planned_candidate h
  obtain ⟨hp, hf, _⟩ := generated_ok hg
  obtain ⟨hlower, _⟩ := Backend.Adapter.emit_eq_lower hf
  subst hlower
  exact ⟨c, hc, hfit, p, hplan, hp, hcode, fun x hx =>
    ⟨c.lowering.model.denote (req.calling.convention.args x),
      (Backend.Adapter.emit_eval hf _).trans
        (Frontend.Model.toProgram_eval (Frontend.Model.toChecked_toProgram hp) _
          (c.lowering.arity x)),
      Lowering.meets ⟨c.realization, hfit⟩ c.lowering x hx⟩⟩

/-- **The name of the printed function is one that the printers may emit (P4).** For every
outcome with code, the function name of the request passes `Target.validName`. Nothing is
proved here about the printed text itself: that a valid name leaves its meaning unchanged
rests on the printer. -/
theorem run_function_valid (h : run req cs = .planned plan code rec) :
    Target.validName req.function = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hg, _⟩ := run_planned_candidate h
  exact (generated_ok hg).2.2

/-- **A request with another function name gets no code (P4).** -/
theorem run_invalid_function (hv : Target.validName req.function = false) :
    (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec => rw [run_function_valid h] at hv; cases hv

/-- **Hard requirements dominate (G7).** For every outcome with code, the plan's realization
is that of a candidate of the list, it fits the need, and its site is the target of the
generator. -/
theorem run_admissible (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧ Fit req.need plan.chosen ∧
      plan.chosen.site = req.adapter.backend.target := by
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
      (∃ q, Backend.legalize req.adapter.backend req.granted [] p = .ok q) ∧
      ∀ op ∈ Backend.Program.ops p, (req.adapter.backend.support op).level ≠ .unsupported := by
  obtain ⟨c, hc, hfit, p, f, _, _, hplan, hg, _, _⟩ := run_planned_candidate h
  obtain ⟨hp, hf, _⟩ := generated_ok hg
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
an operation has, when the request says the environment lacks that operation, the generator's
diagnostic `unsupported` for it among its reasons. -/
theorem unsupported_mem_reasons {c : Candidate m req} {hfit : Fit req.need c.realization}
    {p : Ir.Program} {op : Backend.Op} (hf : c.fit = .fits hfit)
    (hp : c.lowering.model.toChecked = .ok p) (hop : op ∈ Backend.Program.ops p)
    (hl : req.lacking = some op) :
    .generator (.unsupported req.generator.adapter.backend.target op) ∈ reasons req c := by
  obtain ⟨ds, hds, hmem⟩ :=
    Backend.legalize_without_rejects req.generator.adapter.backend op req.granted [] p hop
  have hb : req.adapter.backend = req.generator.adapter.backend.without op := by
    unfold Request.adapter
    rw [hl]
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

/-- The parameter names of a model with a checked program are distinct, and they are the
parameter names of the program. -/
theorem checked_params {md : Frontend.Model} {p : Ir.Program} (h : md.toChecked = .ok p) :
    md.params.Nodup ∧ p.params = md.params := by
  have h := Frontend.Model.toChecked_toProgram h
  unfold Frontend.Model.toProgram at h
  split at h
  · next hn =>
    split at h
    · cases h; exact ⟨hn, rfl⟩
    · cases h
  · cases h

/-- Arguments inside the bounds are, as an assignment of distinct parameter names, in the
range that puts each bound on the parameter at its position. -/
theorem assignment_holds :
    ∀ {params : List String} {bounds : List Assurance.Interval} {ws : List (BitVec 32)},
      params.Nodup → Within bounds ws →
      (Assurance.Domain.mk (params.zip bounds)).Holds (assignment params ws)
  | [], _, _, _, _ => fun p hp => by simp at hp
  | _ :: _, [], _, _, _ => fun p hp => by simp at hp
  | _ :: _, _ :: _, [], _, h => h.elim
  | n :: ns, b :: bs, w :: ws, hn, h => fun p hp => by
    rw [List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simpa [assignment, List.lookup] using h.1
    · have hne : (p.1 == n) = false := by
        have hmem : p.1 ∈ ns := (List.of_mem_zip (a := p.1) (b := p.2) hp).1
        exact beq_false_of_ne fun heq => hn.1 (heq ▸ hmem)
      have := assignment_holds hn.2 h.2 p hp
      simpa [assignment, List.lookup, hne] using this

/-- **The evidence is about the printed code, over the arguments of the use, and that code
meets the need (G1, G2, G7).** For every outcome with code there are a candidate of the list
and its checked program `p` such that: the plan's realization is the candidate's; the code is
the generator's print of its lowering of `p`; a claim at hand has the candidate's claim id, is
about the subject computed from the candidate's site and that code, and reaches the level the
request requires; and for every representation of an input of the use, the arguments that the
calling convention passes are, under the parameter names of `p`, in the range that the claim
states, and on those same arguments the printed function returns a word whose value relates to
the model's value as the request requires. The request writes neither the names nor the
assignment: both are computed from the calling convention and the candidate's program. -/
theorem run_evidence (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, ∃ p : Ir.Program, plan.chosen = c.realization ∧
      c.lowering.model.toChecked = .ok p ∧ p.params = c.lowering.model.params ∧
      code = req.adapter.print (req.adapter.lower req.function p) ∧
      ∃ claim ∈ req.evidence.claims, claim.id = c.realization.claim ∧
        claim.subject = some (c.subject code) ∧ req.level.status ≤ claim.status ∧
        ∃ E, claim.domain = some E ∧
          ∀ x : req.calling.interface.ρ, req.space (req.calling.interface.readIn x) →
            E.Holds (assignment p.params (req.calling.convention.args x)) ∧
            ∃ w, req.adapter.eval (req.adapter.lower req.function p)
                (req.calling.convention.args x) = some w ∧
              req.guarantee.Holds (m (req.calling.interface.readIn x))
                (req.calling.interface.readOut (req.calling.convention.read w)) := by
  obtain ⟨c, hc, hfit, p, f, _, _, hplan, hg, hcode, hun⟩ := run_planned_candidate h
  obtain ⟨hp, hf, _⟩ := generated_ok hg
  obtain ⟨hlower, _⟩ := Backend.Adapter.emit_eq_lower hf
  have hsat := AssuranceAdapter.satisfied_of_unmet_nil hun (r := c.requirement code)
    (List.mem_cons_self ..)
  obtain ⟨claim, hmem, hid, hsub, hlevel, E, hE, hin⟩ :=
    AssuranceAdapter.Satisfied.witness hsat rfl rfl
  obtain ⟨hnodup, hparams⟩ := checked_params hp
  subst hlower hplan
  refine ⟨c, hc, p, rfl, hp, hparams, hcode, claim, hmem, hid, hsub, hlevel, E, hE,
    fun x hx => ⟨?_, c.lowering.model.denote (req.calling.convention.args x), ?_, ?_⟩⟩
  · rw [hparams]
    exact hin _ (assignment_holds hnodup (req.inBounds x hx))
  · exact (Backend.Adapter.emit_eval hf _).trans
      (Frontend.Model.toProgram_eval (Frontend.Model.toChecked_toProgram hp) _
        (c.lowering.arity x))
  · exact Lowering.meets ⟨c.realization, hfit⟩ c.lowering x hx

/-- **The level of the evidence is one that can be asked (G5).** For every outcome with code,
the claim of `run_evidence` is neither `unknown` nor `refuted`: no request can ask for those,
so no claim at one of them reaches the level. -/
theorem run_level (h : run req cs = .planned plan code rec) :
    ∃ claim ∈ req.evidence.claims, claim.id = plan.chosen.claim ∧
      claim.subject = some (AssuranceAdapter.subject (siteName plan.chosen.site) code) ∧
      req.level.status ≤ claim.status ∧ claim.status ≠ .unknown ∧
      claim.status ≠ .refuted := by
  obtain ⟨c, _, _, hplan, _, _, _, claim, hmem, hid, hsub, hlevel, _⟩ := run_evidence h
  rw [hplan]
  exact ⟨claim, hmem, hid, hsub, hlevel,
    fun hu => Asked.not_le_unknown req.level (by rw [← hu]; exact hlevel),
    fun hr => Asked.not_le_refuted req.level (by rw [← hr]; exact hlevel)⟩

/-- **Levels and assumptions, over the witness's range (G3, G4).** For every outcome with code,
some claim at hand supports the requirement on the chosen candidate's claim, and it and every
claim at hand that the requirement reads over the same range reach the level the request
requires, whatever the request allows, and carry only assumptions that the request allows.

On the snapshot `1cf179a` this was `run_supporting`: every supporting claim, over any covering
range. That statement is false on the model of `main` (the same-range reading of the model;
scenario F and `Cases.formA_differs`), and this is what is proved instead. -/
theorem run_serving (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      ∃ w ∈ req.evidence.claims, (c.requirement code).toRequirement.Supports w ∧
        (req.level.status ≤ w.status ∧ ∀ a ∈ w.carried, a ∈ req.allowed) ∧
        ∀ d ∈ req.evidence.claims, (c.requirement code).toRequirement.Reads d →
          d.sameRange w = true →
          req.level.status ≤ d.status ∧ ∀ a ∈ d.carried, a ∈ req.allowed := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, AssuranceAdapter.Satisfied.serving hsat⟩

/-- **The ranges compared are well-formed.** For every outcome with code, the range asked of the
chosen candidate's claim and the range of every claim at hand that its requirement reads are
well-formed (`Assurance.Requirement.WellRanged`, new on `main`). -/
theorem run_wellRanged (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      (c.requirement code).toRequirement.WellRanged req.evidence.claims := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, AssuranceAdapter.Satisfied.wellRanged hsat⟩

/-- **No refutation applies (G5).** For every outcome with code, no claim at hand is a
refutation that applies, in the model's sense, to the requirement on the chosen candidate's
claim. There is no condition on the level: a request cannot ask for `refuted`. -/
theorem run_no_refutation (h : run req cs = .planned plan code rec) :
    ∃ c ∈ cs, plan.chosen = c.realization ∧
      ∀ claim ∈ req.evidence.claims, ¬ (c.requirement code).toRequirement.Refutes claim := by
  obtain ⟨c, hc, hplan, hsat⟩ := run_satisfied h
  exact ⟨c, hc, hplan, fun _ hmem =>
    AssuranceAdapter.Satisfied.no_refutation hsat (Asked.status_ne_refuted req.level) hmem⟩

/-- **No refutation applies to a further requirement (G5).** For every outcome with code, no
claim at hand is a refutation that applies, in the model's sense, to a further requirement of
the request: a further requirement cannot ask for `refuted` either. -/
theorem run_further_no_refutation (h : run req cs = .planned plan code rec) :
    ∀ f ∈ req.profile, ∀ claim ∈ req.evidence.claims, ¬ f.toRequirement.Refutes claim := by
  obtain ⟨c, _, _, _, _, _, _, _, _, _, hun⟩ := run_planned_candidate h
  intro f hf claim hmem
  have hsat := AssuranceAdapter.satisfied_of_unmet_nil hun
    (r := { toRequirement := f.toRequirement })
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
  exact AssuranceAdapter.Satisfied.no_refutation hsat (Asked.status_ne_refuted f.required) hmem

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
    {p : Ir.Program} {f : req.adapter.Ast} (hf : c.fit = .fits hfit)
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
        · split at hg
          · cases hg
          · cases hg; simp at h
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
  · split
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
  obtain ⟨c, _, _, _, ⟨n, hn⟩, hrec⟩ := runSorted_planned (run_planned h).2.2
  subst hrec
  rw [ht] at hn
  cases hd : (selection req (sortByName cs)).decision with
  | chosen n' d => exact ⟨_, n', d, rfl, hd⟩
  | _ => simp [pick, hd] at hn

/-- **A tie without a tie rule is a refusal (D1).** No code is printed, and the record holds
the selection, whose decision names the tied candidates. -/
theorem run_tie_refused {names : List String} (hn : (cs.map (·.name)).Nodup)
    (ha : ambiguous req = false) (ht : req.tie = .none)
    (hd : (selection req (sortByName cs)).decision = .tie names) :
    run req cs = .refused (record req (sortByName cs)
      (some (selection req (sortByName cs))) none (some .noChoice)) := by
  simp only [run, runSorted, chosen?, hn, ha, hd, ht, pick, ↓reduceIte, Option.bind_none,
    Bool.false_eq_true]

/-! ## The identity of a measurement -/

/-- A run objective is one of the run objectives exactly when it is an objective. -/
theorem mem_runObjectives {o : RunObjective} :
    o ∈ runObjectives req ↔ .run o ∈ req.objectives := by
  simp only [runObjectives, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

/-- The record of a run cost with a key names the environment, the method and the unit of the
key, and none is empty. -/
theorem RunCost.key?_some {r : RunCost} {o : RunObjective} (h : r.key? = some o) :
    o = ⟨r.name, r.record.environment, r.record.method, r.record.unit⟩ := by
  unfold RunCost.key? at h
  split at h
  · cases h
  · cases h; rfl

/-- Without ambiguity, a run objective has the metric of no fixed cost, and of no other run
objective. -/
theorem ambiguous_false (ha : ambiguous req = false) {o : RunObjective}
    (ho : o ∈ runObjectives req) :
    o.metric ∉ fixedMetrics ∧
      ∀ o' ∈ runObjectives req, o'.metric = o.metric → o' = o := by
  have h := List.any_eq_false.1 ha o ho
  simp only [Bool.or_eq_true, not_or, List.contains_iff_mem, List.any_eq_true, not_exists,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and] at h
  exact ⟨h.1, fun o' ho' heq => Classical.byContradiction fun hne => h.2 o' ho' hne heq⟩

/-- **A value for a run objective is a run cost under that objective, as a structure (P3).**
For a request whose objectives are not ambiguous, the value that the comparison reads for a
run objective of the request is the value of a run cost of the candidate whose key is that
objective. -/
theorem Candidate.run_value {c : Candidate m req} {o : RunObjective} {v : Nat}
    (ha : ambiguous req = false) (ho : .run o ∈ req.objectives)
    (hv : c.facts.value? o.metric = some v) :
    ∃ r ∈ c.measured, r.key? = some o ∧ r.value = v := by
  obtain ⟨hfixed, hothers⟩ := ambiguous_false ha (mem_runObjectives.2 ho)
  unfold Quality.Facts.value? at hv
  obtain ⟨kv, hfind, rfl⟩ := Option.map_eq_some_iff.1 hv
  have hk : kv.1 = o.metric := by simpa using List.find?_some hfind
  have hmem := List.mem_of_find?_eq_some hfind
  simp only [Candidate.facts, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_filterMap] at hmem
  rcases hmem with (rfl | ⟨s, _, rfl⟩) | ⟨r, hr, hkv⟩
  · exact absurd (hk ▸ by simp [fixedMetrics]) hfixed
  · refine absurd (hk ▸ ?_) hfixed
    cases s.kind <;> simp [fixedMetrics]
  · obtain ⟨o', hkey, hif⟩ := Option.bind_eq_some_iff.1 hkv
    split at hif
    · next ho' =>
      cases hif
      exact ⟨r, hr, by rw [hkey, hothers o' ho' hk], rfl⟩
    · cases hif

/-- **Values that are compared were measured under one condition (P3).** For a request whose
objectives are not ambiguous, and so for every outcome with code (`run_planned`), the values
that the comparison reads for one run objective, for any two candidates, are the values of run
costs whose key is that objective: their records name the same environment, the same method
and the same unit. -/
theorem run_values_same_key {c c' : Candidate m req} {o : RunObjective} {v v' : Nat}
    (ha : ambiguous req = false) (ho : .run o ∈ req.objectives)
    (hv : c.facts.value? o.metric = some v) (hv' : c'.facts.value? o.metric = some v') :
    ∃ r ∈ c.measured, ∃ r' ∈ c'.measured, r.value = v ∧ r'.value = v' ∧
      r.key? = some o ∧ r'.key? = some o ∧ r.name = r'.name ∧
      r.record.environment = r'.record.environment ∧ r.record.method = r'.record.method ∧
      r.record.unit = r'.record.unit := by
  obtain ⟨r, hr, hkey, hval⟩ := Candidate.run_value ha ho hv
  obtain ⟨r', hr', hkey', hval'⟩ := Candidate.run_value ha ho hv'
  have h := (RunCost.key?_some hkey).symm.trans (RunCost.key?_some hkey')
  simp only [RunObjective.mk.injEq] at h
  exact ⟨r, hr, r', hr', hval, hval', hkey, hkey', h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Ambiguous objectives give no code (P3).** -/
theorem run_ambiguous (ha : ambiguous req = true) : (run req cs).code? = none := by
  cases h : run req cs with
  | refused _ => rfl
  | planned plan code rec => rw [(run_planned h).2.1] at ha; cases ha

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
  -- Added on `main` (#799); the snapshot had no such reason.
  | .illFormedRange => "a range that the requirement compares is not well-formed"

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
  | .functionName _ =>
    "the name of the function of the request is not a name that the printers may emit"
  | .assurance u => unmet u

def stop : Stop → String
  | .duplicateNames names => s!"two candidates have one name, among {list names}"
  | .noChoice => "the selection chose no candidate"
  | .notEmitted => "no code could be generated for the chosen candidate"
  | .ambiguousObjectives =>
    "two objectives, or an objective and a computed cost, have one name in the comparison"

def staticCost (s : StaticCost) : String := s!"{s.kind.name} = {s.value}"

/-- A run cost with its record. Nothing here calls it measured: the record is what says so. -/
def runCost (c : RunCost) : String :=
  s!"{c.name} = {c.value} {c.record.unit}, by {c.record.method}, in {c.record.environment}, " ++
    s!"record {c.record.id}" ++
    (if c.key?.isNone then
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
      (AssuranceAdapter.subject (siteName e.site) code) e.range req.allowed
    let read := req.evidence.claims.filter r.toRequirement.reads
    let others := (req.evidence.claims.filter fun c => c.id == e.claim).length - read.length
    s!"    claim {e.claim} about this code, asked over {Text.range e.range}: " ++
      s!"{list (read.map Text.claim)}" ++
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
  let backend := req.adapter.backend
  let bounds := ", ".intercalate (req.bounds.map fun b => s!"[{b.lo}, {b.hi}]")
  "\n".intercalate <|
    [s!"request: {req.subject} as the function {req.function}, called and read as " ++
       s!"{req.calling.name}",
     s!"need: {guarantee req.guarantee} on its inputs, whose arguments as called are within " ++
       s!"{bounds} (proved)",
     s!"evidence required: {status req.level.status} over those bounds on the parameters of " ++
       s!"the printed code, about the printed code; assumptions allowed: {list req.allowed}; " ++
       s!"inventory: " ++
       (match req.evidence.inventory, req.evidence.inventoryRequired with
        | some _, true => "required and supplied"
        | some _, false => "supplied"
        | none, true => "required and not supplied"
        | none, false => "not required, not supplied") ++
       s!"; further requirements: " ++
       s!"{list (req.profile.map fun q => s!"{q.claim} {status q.required.status}")}",
     s!"generator: {siteName backend.target}, of the compiler, {backend.toolchain}; its " ++
       s!"target assumptions: {list req.generator.assumptions}; operations it does not " ++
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

end AssuranceReverify.Path.Assured

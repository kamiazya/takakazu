import AssuranceReverify.Path.Examples
import AssuranceReverify.Path.Pipeline

/-!
# Scenarios of the path: one model, several requests

The model is `Examples.scale`, with the realizations `direct`, `split` and `fixed` of
`AssuranceReverify.Path.Examples`, all at the Rust site (`fixedRust` is `fixed` with the same
implementation and proof at that site). Only the request changes from one scenario to the
next. Each scenario pins the printed Rust and the text of the record.

The costs are counts of division and remainder operations read from the expression of each
implementation. They are not measurements, and no scenario claims a speed.
-/

namespace AssuranceReverify.Path.Scenarios

open Evidentc AssuranceReverify.Computation Evident.Verification
open AssuranceReverify.Path.Examples AssuranceReverify.Path.Pipeline
open AssuranceReverify.Computation.Quality (Metric)

/-- `fixed` at the Rust site. -/
def fixedRust : Realization Site scale wordInterface := { fixed with site := .rust }

def fixedRustLowering : Lowering wordConvention fixedRust where
  model := fixedModel
  arity := fun _ => rfl
  agrees := fixedModel.denote_eq

/-- A count of division and remainder operations, read from the expression. -/
def divisions : Metric := { name := "divisions", lowerIsBetter := true }

def counted (n : Nat) : CostFact :=
  { metric := divisions, value := n, provenance := .derived "the expression" }

/-- A need for the plain interface on Rust, with proven evidence. -/
def need (space : Nat → Prop) (guarantee : Guarantee) : Need Site Nat where
  interface := wordInterface
  space := space
  guarantee := guarantee
  sites := fun s => s == .rust
  evidence := .proven
  profile := []

def allCapabilities : List Capability := [.multiply, .divide, .shift]

/-- What changes from one scenario to the next. -/
structure Setting where
  space : Nat → Prop
  /-- The description of `space`. -/
  scope : String
  guarantee : Guarantee
  objectives : List Metric
  capabilities : List Capability := allCapabilities
  claims : List Assurance.Claim := Examples.claims
  tie : TieRule := .none

/-- The request of a setting: `scale`, the plain interface and convention, the Rust target. -/
def Setting.request (s : Setting) : Request Nat where
  subject := "scale x = 7 * x / 10"
  function := "scale"
  need := need s.space s.guarantee
  scope := s.scope
  convention := wordConvention
  available := [.rust]
  capabilities := s.capabilities
  claims := s.claims
  objectives := s.objectives
  tie := s.tie

def full : Nat → Prop := fun a => a < 2 ^ 32
def small : Nat → Prop := fun a => a < 65536

def fullText : String := "x < 2^32"
def smallText : String := "x < 65536"

/-! ## Fit of each realization, for each kind of need -/

theorem direct_not_full (g : Guarantee) : ¬ Fit (need full g) direct := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

theorem fixed_not_exact (space : Nat → Prop) : ¬ Fit (need space .exact) fixedRust := fun h =>
  have : (Guarantee.within 2).implies .exact = true := h.guarantee
  absurd this (by decide)

theorem direct_small (g : Guarantee) : Fit (need small g) direct where
  covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega
  guarantee := by cases g <;> rfl
  site := rfl

theorem split_full (g : Guarantee) : Fit (need full g) split where
  covers := fun _ h => h
  guarantee := by cases g <;> rfl
  site := rfl

theorem split_small (g : Guarantee) : Fit (need small g) split where
  covers := fun a (h : a < 65536) => show a < 2 ^ 32 by omega
  guarantee := by cases g <;> rfl
  site := rfl

theorem fixed_small_within : Fit (need small (.within 2)) fixedRust where
  covers := fun _ h => h
  guarantee := rfl
  site := rfl

/-! ## The candidates of a setting -/

def directCandidate (s : Setting) (fit : FitDecision s.request.need direct) :
    Candidate scale s.request where
  realization := direct
  lowering := directLowering
  domain := "7 * x < 2^32"
  requires := [.multiply, .divide]
  costs := [counted 1]
  fit := fit

def splitCandidate (s : Setting) (fit : FitDecision s.request.need split) :
    Candidate scale s.request where
  realization := split
  lowering := splitLowering
  domain := "x < 2^32"
  requires := [.multiply, .divide]
  costs := [counted 3]
  fit := fit

def fixedCandidate (s : Setting) (fit : FitDecision s.request.need fixedRust) :
    Candidate scale s.request where
  realization := fixedRust
  lowering := fixedRustLowering
  domain := "x < 65536"
  requires := [.multiply, .shift]
  costs := [counted 0]
  fit := fit

/-- The three candidates, with the fit of each for the setting's need. -/
def candidates (s : Setting) (d : FitDecision s.request.need direct)
    (sp : FitDecision s.request.need split) (f : FitDecision s.request.need fixedRust) :
    List (Candidate scale s.request) :=
  [directCandidate s d, splitCandidate s sp, fixedCandidate s f]

/-- The candidates for an exact need on every word. -/
def fullExact (s : Setting) (hs : s.space = full := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.unfit .domain (by unfold Setting.request; rw [hs]; exact direct_not_full _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_full _))
    (.unfit .guarantee (by unfold Setting.request; rw [hg]; exact fixed_not_exact _))

/-- The candidates for an exact need on the inputs below `65536`. -/
def smallExact (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.fits (by unfold Setting.request; rw [hs]; exact direct_small _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_small _))
    (.unfit .guarantee (by unfold Setting.request; rw [hg]; exact fixed_not_exact _))

/-- The candidates for a need within `2` on the inputs below `65536`. -/
def smallWithin (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .within 2 := by rfl) : List (Candidate scale s.request) :=
  candidates s
    (.fits (by unfold Setting.request; rw [hs]; exact direct_small _))
    (.fits (by unfold Setting.request; rw [hs]; exact split_small _))
    (.fits (by unfold Setting.request; rw [hs, hg]; exact fixed_small_within))

/-! ## Scenarios -/

/-- The code of a run, or a line that says there is none. -/
def codeOf {req : Request Nat} (o : Outcome scale req) : String := o.code?.getD "no code"

/-- The code of a run and the text of its record. -/
def shown {req : Request Nat} (o : Outcome scale req) : String :=
  codeOf o ++ "\n\n" ++ o.text

/-- A. Exactness on every word. -/
def A : Setting :=
  { space := full, scope := fullText, guarantee := .exact, objectives := [maxError, divisions] }

/-- B. Within `2` below `65536`, fewest divisions first. -/
def B : Setting :=
  { space := small, scope := smallText, guarantee := .within 2,
    objectives := [divisions, maxError] }

/-- C0. Within `2` below `65536`, accuracy first: the reference for C1. -/
def C0 : Setting := { B with objectives := [maxError, divisions] }

/-- C1. As C0, in an environment without divide. -/
def C1 : Setting := { C0 with capabilities := [.multiply, .shift] }

/-- C2. As B, in an environment without shift. -/
def C2 : Setting := { B with capabilities := [.multiply, .divide] }

/-- The claims with that of `direct` recorded as tested. -/
def directTested : List Assurance.Claim :=
  [{ proven "scale.direct.realizes" with status := .tested }, proven "scale.split.realizes",
    proven "scale.fixed.realizes"]

/-- D. Exactness below `65536`, fewest divisions first, with the claim of `direct` tested. -/
def D : Setting :=
  { space := small, scope := smallText, guarantee := .exact,
    objectives := [divisions, maxError], claims := directTested }

/-- E. As A, in an environment without divide. -/
def E : Setting := { A with capabilities := [.multiply, .shift] }

/-- N1. Exactness below `65536`, fewest divisions first. -/
def N1 : Setting := { D with claims := Examples.claims }

/-- N3. Exactness below `65536`, accuracy as the only objective, no tie rule. -/
def N3 : Setting := { N1 with objectives := [maxError] }

/-- N3 with the tie rule "least name". -/
def N3Named : Setting := { N3 with tie := .leastName }

/-- The scenarios with their candidates, by label: the code and the text of the record. -/
def outputs : List (String × String × String) :=
  [("A", codeOf (run A.request (fullExact A)), (run A.request (fullExact A)).text),
   ("B", codeOf (run B.request (smallWithin B)), (run B.request (smallWithin B)).text),
   ("C0", codeOf (run C0.request (smallWithin C0)), (run C0.request (smallWithin C0)).text),
   ("C1", codeOf (run C1.request (smallWithin C1)), (run C1.request (smallWithin C1)).text),
   ("C2", codeOf (run C2.request (smallWithin C2)), (run C2.request (smallWithin C2)).text),
   ("D", codeOf (run D.request (smallExact D)), (run D.request (smallExact D)).text),
   ("E", codeOf (run E.request (fullExact E)), (run E.request (fullExact E)).text),
   ("N1", codeOf (run N1.request (smallExact N1)), (run N1.request (smallExact N1)).text),
   ("N3", codeOf (run N3.request (smallExact N3)), (run N3.request (smallExact N3)).text),
   ("N3Named", codeOf (run N3Named.request (smallExact N3Named)),
     (run N3Named.request (smallExact N3Named)).text)]

/-- The code and the record of the scenario with the label. -/
def output (label : String) : String :=
  match outputs.find? (·.1 == label) with
  | some (_, code, text) => code ++ "\n\n" ++ text
  | none => "no such scenario"

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 2^32 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on x < 2^32, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "A")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: divisions: best 0, kept fixed
selection: fixed, decided by divisions
chosen: fixed
guarantee of the code: within 2 on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.fixed.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "B")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "C0")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: it requires divide, which the environment lacks
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    excluded: it requires divide, which the environment lacks
selection: fixed, the only admissible candidate
chosen: fixed
guarantee of the code: within 2 on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.fixed.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "C1")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: it requires shift, which the environment lacks
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "C2")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found tested
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven and the claims at hand do not meet it
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "D")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 2^32 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    excluded: it requires divide, which the environment lacks
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "E")

/-! ## Controls -/

-- N1. Fewest divisions first, exactness required: not `fixed`.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: exact on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "N1")

-- N3. A tie without a tie rule prints no code and names the tied candidates.
/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
selection: a tie between direct, split
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "N3")

-- H5. The same tie with the rule "least name".
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError; tie rule: the least name
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
selection: a tie between direct, split
chosen: direct
guarantee of the code: exact on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (output "N3Named")

-- N3, by evaluation: the run has no code.
#guard (run N3.request (smallExact N3)).code? == none

-- N2. The order of the candidates does not change the outcome: `run_perm`, for every list.
-- Here, on the reversed list of each scenario.
example : run A.request (fullExact A).reverse = run A.request (fullExact A) :=
  run_perm (List.reverse_perm _)
#guard (run A.request (fullExact A).reverse).text == (run A.request (fullExact A)).text
#guard (run B.request (smallWithin B).reverse).text == (run B.request (smallWithin B)).text
#guard codeOf (run B.request (smallWithin B).reverse) == codeOf (run B.request (smallWithin B))
#guard (run N3.request (smallExact N3).reverse).text == (run N3.request (smallExact N3)).text

/-- `direct` under another name and the claim id of `split`. -/
def impostor : Realization Site scale wordInterface :=
  { direct with name := "impostor", claim := "scale.split.realizes" }

def impostorLowering : Lowering wordConvention impostor where
  model := directModel
  arity := fun _ => rfl
  agrees := directModel.denote_eq

theorem impostor_not_full (g : Guarantee) : ¬ Fit (need full g) impostor := fun h =>
  have : 7 * 613566757 < 2 ^ 32 := h.covers 613566757 (show 613566757 < 2 ^ 32 by decide)
  absurd this (by decide)

theorem impostor_small (g : Guarantee) : Fit (need small g) impostor where
  covers := fun a (h : a < 65536) => show 7 * a < 2 ^ 32 by omega
  guarantee := by cases g <;> rfl
  site := rfl

def impostorCandidate (s : Setting) (fit : FitDecision s.request.need impostor) :
    Candidate scale s.request where
  realization := impostor
  lowering := impostorLowering
  domain := "7 * x < 2^32"
  requires := [.multiply, .divide]
  costs := [counted 1]
  fit := fit

-- N4. A candidate with the claim id of another: refused for the shared claim id.
/--
info: request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 2^32 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- impostor: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
refused: two candidates have one claim id: scale.split.realizes
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (run A.request
  (impostorCandidate A (.unfit .domain (impostor_not_full _)) :: fullExact A)).text

/-- Only the claim of `split` is at hand. -/
def onlySplitClaim : Setting := { N1 with claims := [proven "scale.split.realizes"] }

-- H6, the gap that remains. Without `split` in the list, the candidate that carries the claim
-- id of `split` is accepted on the claim of `split`, and its code, that of `direct`, is
-- printed. Nothing here establishes that a claim id belongs to a realization.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
selection: impostor, the only admissible candidate
chosen: impostor
guarantee of the code: exact on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (shown (run onlySplitClaim.request
  [impostorCandidate onlySplitClaim (.fits (impostor_small _))]))

-- H6 (c). The accuracy is not a number a candidate supplies: `fixed` with a cost that states
-- `maxError = 0` has two values for it, and the comparison leaves it out.
/--
info: request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression), maxError = 0 (assumed)
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: fixed left out: it has two values for maxError
selection: split, the only admissible candidate
chosen: split
guarantee of the code: within 2 on x < 65536, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes, required proven, found proven
assumptions: none
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (run C0.request
  [{ fixedCandidate C0 (.fits fixed_small_within) with
       costs := [counted 0, { metric := maxError, value := 0, provenance := .assumed }] },
   splitCandidate C0 (.fits (split_small _))]).text

/-- A cost that was not measured. -/
def latency : Metric := { name := "latency", lowerIsBetter := true }

/-- N7. As B, with a first objective that no candidate has a value for. -/
def N7 : Setting := { B with objectives := [latency, divisions, maxError] }

-- N7. An unknown cost used as an objective: undetermined, and no code.
/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: latency, divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression), latency unknown
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression), latency unknown
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression), latency unknown
    admissible
selection: undetermined: latency is needed to compare direct, fixed, split, and one of them has no value for it
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (shown (run N7.request ((smallWithin N7).map fun c =>
  { c with costs := c.costs ++ [{ metric := latency, value := 0, provenance := .unknown }] })))

/-- A metric with the name of `divisions` and the other direction. -/
def divisionsMore : Metric := { name := "divisions", lowerIsBetter := false }

/-- As B, with the objective `divisions` read in the other direction. -/
def otherDirection : Setting := { B with objectives := [divisionsMore] }

-- Two metrics with one name and opposite directions are two metrics. The candidates have no
-- value for the one the request names, so the result is undetermined: it is not read as
-- "most divisions first", and the record does not show that the names agree.
/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on x < 65536 (inputs as stated); evidence required: proven; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions; tie rule: none
candidates, in the order of their names:
- direct: exact on 7 * x < 2^32 (domain as stated); site rust
    claim scale.direct.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2 on x < 65536 (domain as stated); site rust
    claim scale.fixed.realizes: found proven
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact on x < 2^32 (domain as stated); site rust
    claim scale.split.realizes: found proven
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
selection: undetermined: divisions is needed to compare direct, fixed, split, and one of them has no value for it
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; the descriptions of inputs and domains are stated and not checked; a claim is found by its id
-/
#guard_msgs in
#eval IO.println (shown (run otherDirection.request (smallWithin otherDirection)))

-- N8. A lowering of another candidate is not accepted.
/--
error: Type mismatch
  directLowering
has type
  Lowering wordConvention direct
but is expected to have type
  Lowering A.request.convention split
-/
#guard_msgs in
example : Candidate scale A.request where
  realization := split
  lowering := directLowering
  domain := "x < 2^32"
  requires := []
  costs := []
  fit := .fits (split_full _)

/-- A convention other than the request's: the word passed twice. -/
def twiceConvention : Convention wordInterface where
  args := fun x => [x, x]
  read := fun w => w

-- H7. A lowering for a convention other than the request's is not accepted.
/--
error: Type mismatch
  l
has type
  Lowering twiceConvention split
but is expected to have type
  Lowering A.request.convention split
-/
#guard_msgs in
example (l : Lowering twiceConvention split) : Candidate scale A.request where
  realization := split
  lowering := l
  domain := "x < 2^32"
  requires := []
  costs := []
  fit := .fits (split_full _)

end AssuranceReverify.Path.Scenarios

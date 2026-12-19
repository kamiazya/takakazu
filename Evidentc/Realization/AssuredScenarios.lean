import Evidentc.Realization.Assured
import Evidentc.Realization.Scenarios

/-!
# Scenarios of the path on the assurance model with subjects and ranges

The model is `Examples.scale`, with the realizations `direct`, `split` and `fixed` at the Rust
site, as in `Evidentc.Realization.Scenarios`. The request and the evidence change from one
scenario to the next; the candidates do not. Each scenario pins the printed Rust and the text
of the record.

The claims write their subjects as literal text: the site, and the text of the function. No
claim here is built from the output of the path.

The outcomes of the scenarios are evaluated, and pinned by `#guard_msgs` and `#guard`. They
are not checked by the kernel: `run` orders the candidates with `List.mergeSort`, which the
kernel does not reduce. The statements for every request are the theorems of
`Evidentc.Realization.Assured`.
-/

namespace Evidentc.Realization.AssuredScenarios

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.Assured
open Evidentc.Realization.Pipeline (Capability TieRule CostFact maxError FitDecision)
open Evidentc.Realization.Scenarios
  (fixedRust fixedRustLowering divisions counted need allCapabilities full small direct_not_full
   fixed_not_exact direct_small split_full split_small fixed_small_within impostor
   impostorLowering impostor_small)
open Evidentc.Realization.AssuranceAdapter (Evidence)
open Evident.Computation.Quality (Metric)

/-! ## Ranges and evidence -/

/-- The range `x` in `[lo, hi]`. -/
def xRange (lo hi : Int) : Assurance.Domain := ⟨[("x", ⟨lo, hi⟩)]⟩

def fullRange : Assurance.Domain := xRange 0 4294967295
def smallRange : Assurance.Domain := xRange 0 65535

/-- An input as an assignment of the variables of a range: the number, for every variable. -/
def encode (a : Nat) : String → Int := fun _ => a

theorem full_inRange (a : Nat) (h : full a) : fullRange.Holds (encode a) := by
  intro p hp
  simp only [fullRange, xRange, List.mem_singleton] at hp
  subst hp
  have : a < 2 ^ 32 := h
  exact ⟨by simp [encode], by simp only [encode]; omega⟩

theorem small_inRange (a : Nat) (h : small a) : smallRange.Holds (encode a) := by
  intro p hp
  simp only [smallRange, xRange, List.mem_singleton] at hp
  subst hp
  have : a < 65536 := h
  exact ⟨by simp [encode], by simp only [encode]; omega⟩

/-- The text of each function, written out. -/
def directCode : String := "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"

def splitCode : String :=
  "pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32).wrapping_add(" ++
    "(x % 10u32).wrapping_mul(7u32) / 10u32)\n}"

def fixedCode : String := "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(45875u32) >> 16u32\n}"

/-- A proven claim with the id, about the Rust function with the text `code`, over `x` in
`[lo, hi]`, with no assumption. -/
def claimAbout (id code : String) (lo hi : Int) : Assurance.Claim :=
  { id, status := .proven, evidence := "", scope := "", premises := [], assumptions := [],
    subject := some ("rust: " ++ code), domain := some (xRange lo hi) }

def directClaim : Assurance.Claim := claimAbout "scale.direct.realizes" directCode 0 613566756
def splitClaim : Assurance.Claim := claimAbout "scale.split.realizes" splitCode 0 4294967295
def fixedClaim : Assurance.Claim := claimAbout "scale.fixed.realizes" fixedCode 0 65535

/-- The baseline evidence. -/
def baseline : List Assurance.Claim := [directClaim, splitClaim, fixedClaim]

/-- The baseline with other claims in the place of that of `direct`. -/
def withDirect (ds : List Assurance.Claim) : List Assurance.Claim := ds ++ [splitClaim, fixedClaim]

/-! ## Settings and candidates -/

/-- What changes from one scenario to the next. -/
structure Setting where
  space : Nat → Prop
  range : Assurance.Domain
  inRange : ∀ a, space a → range.Holds (encode a)
  guarantee : Guarantee
  objectives : List Metric
  capabilities : List Capability := allCapabilities
  claims : List Assurance.Claim := baseline
  allowed : List String := []
  inventory : Option Assurance.ClaimInventory := none
  inventoryRequired : Bool := false
  tie : TieRule := .none

/-- The request of a setting: `scale`, the plain interface and convention, the Rust target. -/
def Setting.request (s : Setting) : Request Nat where
  subject := "scale x = 7 * x / 10"
  function := "scale"
  need := need s.space s.guarantee
  convention := wordConvention
  available := [.rust]
  capabilities := s.capabilities
  range := s.range
  encode := encode
  inRange := s.inRange
  allowed := s.allowed
  evidence :=
    { claims := s.claims, inventory := s.inventory, inventoryRequired := s.inventoryRequired }
  objectives := s.objectives
  tie := s.tie

def directCandidate (s : Setting) (fit : FitDecision s.request.need direct) :
    Candidate scale s.request where
  realization := direct
  lowering := directLowering
  requires := [.multiply, .divide]
  costs := [counted 1]
  fit := fit

def splitCandidate (s : Setting) (fit : FitDecision s.request.need split) :
    Candidate scale s.request where
  realization := split
  lowering := splitLowering
  requires := [.multiply, .divide]
  costs := [counted 3]
  fit := fit

def fixedCandidate (s : Setting) (fit : FitDecision s.request.need fixedRust) :
    Candidate scale s.request where
  realization := fixedRust
  lowering := fixedRustLowering
  requires := [.multiply, .shift]
  costs := [counted 0]
  fit := fit

def impostorCandidate (s : Setting) (fit : FitDecision s.request.need impostor) :
    Candidate scale s.request where
  realization := impostor
  lowering := impostorLowering
  requires := [.multiply, .divide]
  costs := [counted 1]
  fit := fit

/-- The candidates for an exact need on every word. -/
def fullExact (s : Setting) (hs : s.space = full := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.unfit .domain (by
      show ¬ Fit (need s.space s.guarantee) _; rw [hs]; exact direct_not_full _)),
   splitCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs]; exact split_full _)),
   fixedCandidate s (.unfit .guarantee (by
      show ¬ Fit (need s.space s.guarantee) _; rw [hg]; exact fixed_not_exact _))]

/-- The candidates for an exact need on the inputs below `65536`. -/
def smallExact (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs]; exact direct_small _)),
   splitCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs]; exact split_small _)),
   fixedCandidate s (.unfit .guarantee (by
      show ¬ Fit (need s.space s.guarantee) _; rw [hg]; exact fixed_not_exact _))]

/-- The candidates for a need within `2` on the inputs below `65536`. -/
def smallWithin (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .within 2 := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs]; exact direct_small _)),
   splitCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs]; exact split_small _)),
   fixedCandidate s (.fits (by
      show Fit (need s.space s.guarantee) _; rw [hs, hg]; exact fixed_small_within))]

/-! ## The scenarios -/

/-- S1-A. Exactness on every word. -/
def S1A : Setting :=
  { space := full, range := fullRange, inRange := full_inRange, guarantee := .exact,
    objectives := [maxError, divisions] }

/-- S1-B. Within `2` below `65536`, fewest divisions first. -/
def S1B : Setting :=
  { space := small, range := smallRange, inRange := small_inRange, guarantee := .within 2,
    objectives := [divisions, maxError] }

/-- S1-E. As S1-A, in an environment without divide. -/
def S1E : Setting := { S1A with capabilities := [.multiply, .shift] }

/-- R. Within `2` below `65536`, accuracy first: the reference of S2 to S8. -/
def R : Setting := { S1B with objectives := [maxError, divisions] }

/-- S2. The claim of `direct` is about the code of `split`. -/
def S2 : Setting :=
  { R with claims := withDirect [claimAbout "scale.direct.realizes" splitCode 0 613566756] }

/-- S3 (a). The claim of `direct` is over `[0, 1000]`. -/
def S3a : Setting :=
  { R with claims := withDirect [claimAbout "scale.direct.realizes" directCode 0 1000] }

/-- S3 (b). Two claims of `direct` that cover the range only together. -/
def S3b : Setting :=
  { R with claims := withDirect [claimAbout "scale.direct.realizes" directCode 0 1000,
      claimAbout "scale.direct.realizes" directCode 1001 65535] }

/-- The claim of `direct` under the assumption `no-overflow`. -/
def directAssuming : Assurance.Claim := { directClaim with assumptions := ["no-overflow"] }

/-- S4 (a). The claim of `direct` names an assumption; nothing is allowed. -/
def S4a : Setting := { R with claims := withDirect [directAssuming] }

/-- S4 (b). As S4 (a), and the request allows the assumption. -/
def S4b : Setting := { S4a with allowed := ["no-overflow"] }

/-- S5. The claim of `direct` is tested under an allowed assumption. -/
def S5 : Setting :=
  { R with claims := withDirect [{ directAssuming with status := .tested }],
           allowed := ["no-overflow"] }

/-- A refuted claim with the id and the subject of `direct`. -/
def directRefuted (lo hi : Int) : Assurance.Claim :=
  { claimAbout "scale.direct.realizes" directCode lo hi with status := .refuted }

/-- S6 (a). A refutation over the range asked, beside the proof. -/
def S6a : Setting := { R with claims := withDirect [directClaim, directRefuted 0 65535] }

/-- S6 (b). A refutation over a range disjoint from the range asked. -/
def S6b : Setting := { R with claims := withDirect [directClaim, directRefuted 70000 80000] }

/-- S7 (a). An inventory is required and none is supplied. -/
def S7a : Setting := { R with inventoryRequired := true }

/-- S7 (b). An inventory that states one record for every key. -/
def S7b : Setting := { S7a with inventory := some fun _ _ => 1 }

/-- S7 (c). An inventory that states two records for the claim of `direct`; one is at hand. -/
def S7c : Setting :=
  { S7a with inventory := some fun id _ => if id == "scale.direct.realizes" then 2 else 1 }

/-- S8. Every candidate has another defect of its evidence. -/
def S8 : Setting :=
  { R with claims :=
      [claimAbout "scale.direct.realizes" directCode 0 1000,
       { splitClaim with assumptions := ["no-overflow"] },
       fixedClaim,
       { claimAbout "scale.fixed.realizes" fixedCode 0 65535 with status := .refuted }] }

/-- C1. Exactness below `65536`, fewest divisions first. -/
def C1 : Setting :=
  { space := small, range := smallRange, inRange := small_inRange, guarantee := .exact,
    objectives := [divisions, maxError] }

/-- C1 (iii). As C1, with a claim that has the id of `split` and is about the code of
`direct`. -/
def C1iii : Setting :=
  { C1 with claims := baseline ++ [claimAbout "scale.split.realizes" directCode 0 65535] }

/-- C6. Exactness below `65536`, accuracy as the only objective, no tie rule. -/
def C6 : Setting := { C1 with objectives := [maxError] }

/-- F. Two claims of `direct` with one key: proven over the range asked, tested over a wider
one. -/
def F : Setting :=
  { R with claims := withDirect [claimAbout "scale.direct.realizes" directCode 0 65535,
      { directClaim with status := .tested }] }

/-- The code of a run, or a line that says there is none. -/
def codeOf {req : Request Nat} (o : Outcome scale req) : String := o.code?.getD "no code"

/-- The label, the code and the text of the record of a run. -/
def labelled {req : Request Nat} (label : String) (o : Outcome scale req) :
    String × String × String :=
  (label, codeOf o, o.text)

/-- The scenarios with their candidates, by label: the code and the text of the record. -/
def outputs : List (String × String × String) :=
  [labelled "S1-A" (run S1A.request (fullExact S1A)),
   labelled "S1-B" (run S1B.request (smallWithin S1B)),
   labelled "S1-E" (run S1E.request (fullExact S1E)),
   labelled "R" (run R.request (smallWithin R)),
   labelled "S2" (run S2.request (smallWithin S2)),
   labelled "S3a" (run S3a.request (smallWithin S3a)),
   labelled "S3b" (run S3b.request (smallWithin S3b)),
   labelled "S4a" (run S4a.request (smallWithin S4a)),
   labelled "S4b" (run S4b.request (smallWithin S4b)),
   labelled "S5" (run S5.request (smallWithin S5)),
   labelled "S6a" (run S6a.request (smallWithin S6a)),
   labelled "S6b" (run S6b.request (smallWithin S6b)),
   labelled "S7a" (run S7a.request (smallWithin S7a)),
   labelled "S7b" (run S7b.request (smallWithin S7b)),
   labelled "S7c" (run S7c.request (smallWithin S7c)),
   labelled "S8" (run S8.request (smallWithin S8)),
   labelled "C1i" (run C1.request
     [impostorCandidate C1 (.fits (impostor_small _)), splitCandidate C1 (.fits (split_small _))]),
   labelled "C1ii" (run C1.request [impostorCandidate C1 (.fits (impostor_small _))]),
   labelled "C1iii" (run C1iii.request [impostorCandidate C1iii (.fits (impostor_small _))]),
   labelled "C6" (run C6.request (smallExact C6)),
   labelled "F" (run F.request (smallWithin F))]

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
need: exact on its inputs, which are within x in [0, 4294967295] (proved)
evidence required: proven over x in [0, 4294967295], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S1-A")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: divisions: best 0, kept fixed
selection: fixed, decided by divisions
chosen: fixed
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.fixed.realizes about this code: proven over x in [0, 65535]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S1-B")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on its inputs, which are within x in [0, 4294967295] (proved)
evidence required: proven over x in [0, 4294967295], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: its domain does not cover the inputs of the need
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    excluded: it requires divide, which the environment lacks
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S1-E")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "R")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: none; 1 with this id about another subject
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: no claim with this id is about this subject
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S2")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S3a")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000], proven over x in [1001, 65535]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S3b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: a claim carries no-overflow, which is not allowed
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S4a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: no-overflow; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S4b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: no-overflow; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: tested over x in [0, 613566756] under no-overflow
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is tested
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S5")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [0, 65535]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is refuted
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S6a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [70000, 80000]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [70000, 80000]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S6b")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: an inventory of the claims is required and none is supplied
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: an inventory of the claims is required and none is supplied
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    excluded: an inventory of the claims is required and none is supplied
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S7a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S7b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: inventory: 2 stated, 1 at hand
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S7c")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535], refuted over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: the claim scale.fixed.realizes is required proven: a claim that applies is refuted
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295] under no-overflow
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    excluded: the claim scale.split.realizes is required proven: a claim carries no-overflow, which is not allowed
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "S8")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: none; 1 with this id about another subject
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.split.realizes is required proven: no claim with this id is about this subject
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "C1i")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: none; 1 with this id about another subject
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.split.realizes is required proven: no claim with this id is about this subject
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "C1ii")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: proven over x in [0, 65535]; 1 with this id about another subject
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
selection: impostor, the only admissible candidate
chosen: impostor
guarantee of the code: exact on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 65535]; 1 with this id about another subject
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "C1iii")

/--
info: no code

request: scale x = 7 * x / 10 as the Rust function scale
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept direct, split
selection: a tie between direct, split
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "C6")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the Rust function scale
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
environment: targets rust; capabilities multiply, divide, shift
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 65535], tested over x in [0, 613566756]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 1 (derived from the expression)
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is tested
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    facts: maxError = 2 (derived from the guarantee of the realization), divisions = 0 (derived from the expression)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    facts: maxError = 0 (derived from the guarantee of the realization), divisions = 3 (derived from the expression)
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, read by the interface and the convention of the request; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed and the facts supplied only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; capabilities and costs are stated by the candidates
-/
#guard_msgs in
#eval IO.println (output "F")

-- No code where the amendment expects none.
#guard (run S1E.request (fullExact S1E)).code? == none
#guard (run S7a.request (smallWithin S7a)).code? == none
#guard (run S8.request (smallWithin S8)).code? == none
#guard (run C1.request [impostorCandidate C1 (.fits (impostor_small _))]).code? == none
#guard (run C6.request (smallExact C6)).code? == none

-- C5. The order of the candidates does not change the outcome: `run_perm`, for every list.
-- Here, on the reversed list of R, of S8 and of C6.
example : run R.request (smallWithin R).reverse = run R.request (smallWithin R) :=
  run_perm (List.reverse_perm _)
#guard (run R.request (smallWithin R).reverse).text == (run R.request (smallWithin R)).text
#guard codeOf (run R.request (smallWithin R).reverse) == codeOf (run R.request (smallWithin R))
#guard (run S8.request (smallWithin S8).reverse).text == (run S8.request (smallWithin S8)).text
#guard (run C6.request (smallExact C6).reverse).text == (run C6.request (smallExact C6)).text

end Evidentc.Realization.AssuredScenarios

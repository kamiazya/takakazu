import Evidentc.Realization.Assured
import Evidentc.Realization.Scenarios

/-!
# Scenarios of the path on the assurance model with subjects and ranges

The model is `Examples.scale`, with the realizations `direct`, `split` and `fixed` at the Rust
site, as in `Evidentc.Realization.Scenarios`. The request and the evidence change from one
scenario to the next; the candidates do not. Each scenario pins the printed Rust and the text
of the record. The generator is the Rust adapter of the compiler, or that adapter on the Rust
backend without one operation.

The claims write their subjects as literal text: the site, and the text of the function. No
claim here is built from the output of the path.

The run costs of the controls on costs are fixtures written for those controls. They are not
measurements of anything, and the ids of their records say so.

The outcomes of the scenarios are evaluated, and pinned by `#guard_msgs` and `#guard`. They
are not checked by the kernel: `run` orders the candidates with `List.mergeSort`, which the
kernel does not reduce. The statements for every request are the theorems of
`Evidentc.Realization.Assured`.
-/

namespace Evidentc.Realization.AssuredScenarios

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.Assured
open Evidentc.Realization.Pipeline (TieRule FitDecision)
open Evidentc.Realization.Scenarios
  (fixedRust fixedRustLowering need full small direct_not_full
   fixed_not_exact direct_small split_full split_small fixed_small_within impostor
   impostorLowering impostor_small)
open Evidentc.Realization.AssuranceAdapter (Evidence)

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

/-- The Rust adapter of the compiler on the Rust backend without one operation. -/
def rustWithout (op : Backend.Op) : Backend.Adapter :=
  { Backend.rustAdapter with backend := Backend.rustBackend.without op }

/-- The generator of an environment: the Rust adapter, with or without one operation. -/
def generator : Option Backend.Op → Backend.Adapter
  | none => Backend.rustAdapter
  | some op => rustWithout op

theorem generator_target (missing : Option Backend.Op) :
    (generator missing).backend.target = .rust := by
  cases missing <;> rfl

/-- What changes from one scenario to the next. -/
structure Setting where
  space : Nat → Prop
  range : Assurance.Domain
  inRange : ∀ a, space a → range.Holds (encode a)
  guarantee : Guarantee
  objectives : List Objective
  /-- The operation that the environment lacks, if any. -/
  missing : Option Backend.Op := none
  claims : List Assurance.Claim := baseline
  allowed : List String := []
  inventory : Option Assurance.ClaimInventory := none
  inventoryRequired : Bool := false
  /-- The run costs of each candidate, by its name. -/
  measured : String → List RunCost := fun _ => []
  tie : TieRule := .none

/-- The request of a setting: `scale`, called and read as `word`, on the Rust generator. -/
def Setting.request (s : Setting) : Request Nat where
  subject := "scale x = 7 * x / 10"
  function := "scale"
  calling := .word
  space := s.space
  guarantee := s.guarantee
  level := .proven
  generator := generator s.missing
  granted := Backend.rustAssumptions
  range := s.range
  encode := encode
  inRange := s.inRange
  allowed := s.allowed
  evidence :=
    { claims := s.claims, inventory := s.inventory, inventoryRequired := s.inventoryRequired }
  objectives := s.objectives
  tie := s.tie

/-- The fit for the need of a setting's request is the fit for the plain need on Rust. -/
theorem fit_iff (s : Setting) (r : Realization Site scale wordInterface) :
    Fit s.request.need r ↔ Fit (need s.space s.guarantee) r :=
  ⟨fun h => ⟨h.covers, h.guarantee, by
      have := h.site
      simp only [Setting.request, generator_target] at this
      exact this⟩,
   fun h => ⟨h.covers, h.guarantee, by
      show (r.site == (generator s.missing).backend.target) = true
      rw [generator_target]
      exact h.site⟩⟩

def directCandidate (s : Setting) (fit : FitDecision s.request.need direct) :
    Candidate scale s.request where
  realization := direct
  lowering := directLowering
  measured := s.measured "direct"
  fit := fit

def splitCandidate (s : Setting) (fit : FitDecision s.request.need split) :
    Candidate scale s.request where
  realization := split
  lowering := splitLowering
  measured := s.measured "split"
  fit := fit

def fixedCandidate (s : Setting) (fit : FitDecision s.request.need fixedRust) :
    Candidate scale s.request where
  realization := fixedRust
  lowering := fixedRustLowering
  measured := s.measured "fixed"
  fit := fit

def impostorCandidate (s : Setting) (fit : FitDecision s.request.need impostor) :
    Candidate scale s.request where
  realization := impostor
  lowering := impostorLowering
  measured := s.measured "impostor"
  fit := fit

/-- The candidates for an exact need on every word. -/
def fullExact (s : Setting) (hs : s.space = full := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.unfit .domain (by rw [fit_iff, hs]; exact direct_not_full _)),
   splitCandidate s (.fits (by rw [fit_iff, hs]; exact split_full _)),
   fixedCandidate s (.unfit .guarantee (by rw [fit_iff, hg]; exact fixed_not_exact _))]

/-- The candidates for an exact need on the inputs below `65536`. -/
def smallExact (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .exact := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.fits (by rw [fit_iff, hs]; exact direct_small _)),
   splitCandidate s (.fits (by rw [fit_iff, hs]; exact split_small _)),
   fixedCandidate s (.unfit .guarantee (by rw [fit_iff, hg]; exact fixed_not_exact _))]

/-- The candidates for a need within `2` on the inputs below `65536`. -/
def smallWithin (s : Setting) (hs : s.space = small := by rfl)
    (hg : s.guarantee = .within 2 := by rfl) : List (Candidate scale s.request) :=
  [directCandidate s (.fits (by rw [fit_iff, hs]; exact direct_small _)),
   splitCandidate s (.fits (by rw [fit_iff, hs]; exact split_small _)),
   fixedCandidate s (.fits (by rw [fit_iff, hs, hg]; exact fixed_small_within))]

/-! ## The scenarios -/

/-- S1-A. Exactness on every word. -/
def S1A : Setting :=
  { space := full, range := fullRange, inRange := full_inRange, guarantee := .exact,
    objectives := [.accuracy, .static .divisions] }

/-- S1-B. Within `2` below `65536`, fewest divisions first. -/
def S1B : Setting :=
  { space := small, range := smallRange, inRange := small_inRange, guarantee := .within 2,
    objectives := [.static .divisions, .accuracy] }

/-- S1-E, C3 (b). As S1-A, on the generator without `div`. -/
def S1E : Setting := { S1A with missing := some .div }

/-- C3 (c). As S1-B, on the generator without `shr`. -/
def C3c : Setting := { S1B with missing := some .shr }

/-- R. Within `2` below `65536`, accuracy first: the reference of S2 to S8. -/
def R : Setting := { S1B with objectives := [.accuracy, .static .divisions] }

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
    objectives := [.static .divisions, .accuracy] }

/-- C1 (iii). As C1, with a claim that has the id of `split` and is about the code of
`direct`. -/
def C1iii : Setting :=
  { C1 with claims := baseline ++ [claimAbout "scale.split.realizes" directCode 0 65535] }

/-- C6. Exactness below `65536`, accuracy as the only objective, no tie rule. -/
def C6 : Setting := { C1 with objectives := [.accuracy] }

/-- F. Two claims of `direct` with one key: proven over the range asked, tested over a wider
one. -/
def F : Setting :=
  { R with claims := withDirect [claimAbout "scale.direct.realizes" directCode 0 65535,
      { directClaim with status := .tested }] }

/-! ### Fixtures for the controls on costs

The numbers are written for the controls. They are not measurements of anything. -/

/-- The record of a fixture. Its id says what it is. -/
def fixtureRecord (who environment unit : String) : MeasurementRecord :=
  { id := s!"\"fixture, not a measurement ({who})\"", environment, method := "fixture-method",
    unit }

/-- A fixture latency. -/
def fixtureLatency (who : String) (value : Nat) (environment : String := "fixture-env-1")
    (unit : String := "ns") : RunCost :=
  { name := "latency", value, record := fixtureRecord who environment unit }

/-- Latency in nanoseconds, by the fixture method, in the first fixture environment. -/
def latency : Objective :=
  .run { name := "latency", environment := "fixture-env-1", method := "fixture-method",
         unit := "ns" }

/-- C4 (c1). On R with the latency first; every candidate has one in the same environment. -/
def C4c1 : Setting :=
  { R with objectives := [latency, .accuracy, .static .divisions],
           measured := fun who =>
             if who == "direct" then [fixtureLatency who 9]
             else if who == "fixed" then [fixtureLatency who 5]
             else [fixtureLatency who 14] }

/-- C4 (c2). As c1, with the record of `split` in another environment. -/
def C4c2 : Setting :=
  { C4c1 with measured := fun who =>
      if who == "split" then [fixtureLatency who 14 "fixture-env-2"] else C4c1.measured who }

/-- C4 (c3). As c1, with an empty unit in the record of `fixed`. -/
def C4c3 : Setting :=
  { C4c1 with measured := fun who =>
      if who == "fixed" then [fixtureLatency who 5 "fixture-env-1" ""] else C4c1.measured who }

/-- C4 (c4). As c1, and no candidate has a run cost. -/
def C4c4 : Setting := { C4c1 with measured := fun _ => [] }

/-- C4 (c5). As c1, with the objectives of R: the run costs decide nothing. -/
def C4c5 : Setting := { C4c1 with objectives := R.objectives }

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
     [impostorCandidate C1 (.fits ((fit_iff C1 _).2 (impostor_small _))),
      splitCandidate C1 (.fits ((fit_iff C1 _).2 (split_small _)))]),
   labelled "C1ii" (run C1.request
     [impostorCandidate C1 (.fits ((fit_iff C1 _).2 (impostor_small _)))]),
   labelled "C1iii" (run C1iii.request
     [impostorCandidate C1iii (.fits ((fit_iff C1iii _).2 (impostor_small _)))]),
   labelled "C3c" (run C3c.request (smallWithin C3c)),
   labelled "C4c1" (run C4c1.request (smallWithin C4c1)),
   labelled "C4c2" (run C4c2.request (smallWithin C4c2)),
   labelled "C4c3" (run C4c3.request (smallWithin C4c3)),
   labelled "C4c4" (run C4c4.request (smallWithin C4c4)),
   labelled "C4c5" (run C4c5.request (smallWithin C4c5)),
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

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 4294967295] (proved)
evidence required: proven over x in [0, 4294967295], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: its domain does not cover the inputs of the need
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S1-A")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: divisions: best 0, kept fixed
selection: fixed, decided by divisions
chosen: fixed
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.fixed.realizes about this code: proven over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S1-B")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 4294967295] (proved)
evidence required: proven over x in [0, 4294967295], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: div; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: none
    claim scale.direct.realizes: no subject, since no code is generated for it
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: its domain does not cover the inputs of the need
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: none
    claim scale.split.realizes: no subject, since no code is generated for it
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    excluded: unsupported: rust, div
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S1-E")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "R")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: none; 1 with this id about another subject
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: no claim with this id is about this subject
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S2")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S3a")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000], proven over x in [1001, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S3b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: a claim carries no-overflow, which is not allowed
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S4a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: no-overflow; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756] under no-overflow
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S4b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: no-overflow; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: tested over x in [0, 613566756] under no-overflow
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is tested
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S5")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [0, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is refuted
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S6a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [70000, 80000]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756], refuted over x in [70000, 80000]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S6b")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: an inventory of the claims is required and none is supplied
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: an inventory of the claims is required and none is supplied
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    excluded: an inventory of the claims is required and none is supplied
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S7a")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S7b")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: required and supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: inventory: 2 stated, 1 at hand
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S7c")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 1000]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: no claim with this id and subject is over a range that covers the range asked
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535], refuted over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.fixed.realizes is required proven: a claim that applies is refuted
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295] under no-overflow
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.split.realizes is required proven: a claim carries no-overflow, which is not allowed
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "S8")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: none; 1 with this id about another subject
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.split.realizes is required proven: no claim with this id is about this subject
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C1i")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: none; 1 with this id about another subject
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.split.realizes is required proven: no claim with this id is about this subject
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C1ii")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- impostor: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.split.realizes about this code: proven over x in [0, 65535]; 1 with this id about another subject
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
selection: impostor, the only admissible candidate
chosen: impostor
guarantee of the code: exact on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 65535]; 1 with this id about another subject
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C1iii")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: shr; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: divisions, maxError; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: none
    claim scale.fixed.realizes: no subject, since no code is generated for it
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: unsupported: rust, shr
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C3c")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: latency in ns, by fixture-method, in fixture-env-1, maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: latency = 9 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (direct)"
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: latency = 5 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (fixed)"
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: latency = 14 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (split)"
    admissible
comparison: latency in ns, by fixture-method, in fixture-env-1: best 5, kept fixed
selection: fixed, decided by latency in ns, by fixture-method, in fixture-env-1
chosen: fixed
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.fixed.realizes about this code: proven over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C4c1")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: latency in ns, by fixture-method, in fixture-env-1, maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: latency = 9 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (direct)"
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: latency = 5 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (fixed)"
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: latency = 14 ns, by fixture-method, in fixture-env-2, record "fixture, not a measurement (split)"
    admissible
selection: undetermined: latency in ns, by fixture-method, in fixture-env-1 is needed to compare direct, fixed, split, and one of them has no value for it
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C4c2")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: latency in ns, by fixture-method, in fixture-env-1, maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: latency = 9 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (direct)"
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: latency = 5 , by fixture-method, in fixture-env-1, record "fixture, not a measurement (fixed)" (no value for any objective: its record leaves the environment, the method or the unit empty)
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: latency = 14 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (split)"
    admissible
selection: undetermined: latency in ns, by fixture-method, in fixture-env-1 is needed to compare direct, fixed, split, and one of them has no value for it
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C4c3")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: latency in ns, by fixture-method, in fixture-env-1, maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
selection: undetermined: latency in ns, by fixture-method, in fixture-env-1 is needed to compare direct, fixed, split, and one of them has no value for it
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C4c4")

/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: latency = 9 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (direct)"
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: latency = 5 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (fixed)"
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: latency = 14 ns, by fixture-method, in fixture-env-1, record "fixture, not a measurement (split)"
    admissible
comparison: maxError: best 0, kept direct, split
comparison: divisions: best 1, kept direct
selection: direct, decided by divisions
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: proven over x in [0, 613566756]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C4c5")

/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept direct, split
selection: a tie between direct, split
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "C6")

/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 65535], tested over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required proven: a claim that applies is tested
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
comparison: maxError: best 0, kept split
selection: split, decided by maxError
chosen: split
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (output "F")

-- No code where the amendments expect none.
#guard (run S1E.request (fullExact S1E)).code? == none
#guard (run S7a.request (smallWithin S7a)).code? == none
#guard (run S8.request (smallWithin S8)).code? == none
#guard (run C1.request
  [impostorCandidate C1 (.fits ((fit_iff C1 _).2 (impostor_small _)))]).code? == none
#guard (run C6.request (smallExact C6)).code? == none
#guard (run C4c2.request (smallWithin C4c2)).code? == none
#guard (run C4c3.request (smallWithin C4c3)).code? == none
#guard (run C4c4.request (smallWithin C4c4)).code? == none

-- C5. The order of the candidates does not change the outcome: `run_perm`, for every list.
-- Here, on the reversed list of R, of S8 and of C6.
example : run R.request (smallWithin R).reverse = run R.request (smallWithin R) :=
  run_perm (List.reverse_perm _)
#guard (run R.request (smallWithin R).reverse).text == (run R.request (smallWithin R)).text
#guard codeOf (run R.request (smallWithin R).reverse) == codeOf (run R.request (smallWithin R))
#guard (run S8.request (smallWithin S8).reverse).text == (run S8.request (smallWithin S8)).text
#guard (run C6.request (smallExact C6).reverse).text == (run C6.request (smallExact C6)).text

/-! ## The inputs of Amendment 3

Each is an input that the independent review found the path to accept. They are pinned here
as accepted, before the repair. -/

/-- The run on a request, with its code, as text. -/
def shown {req : Request Nat} (o : Outcome scale req) : String := codeOf o ++ "\n\n" ++ o.text

/-- The identity function under the name `scale`. -/
def identityCode : String := "pub fn scale(x: u32) -> u32 {\n    x\n}"

/-- H1. As S1-A, with a generator that the request supplies: the Rust adapter with a printer
that prints the identity function for every program. The only claim is about that text. -/
def H1 : Request Nat :=
  { S1A.request with
    generator := { Backend.rustAdapter with print := fun _ => identityCode }
    evidence := { claims := [claimAbout "scale.split.realizes" identityCode 0 4294967295] } }

def H1candidates : List (Candidate scale H1) :=
  [{ realization := split, lowering := splitLowering,
     fit := .fits ⟨(split_full _).covers, (split_full _).guarantee, rfl⟩ }]

/-- L1 to L3. As R, at the level `level`, with one claim of `direct` about its code over the
range asked, at that level. -/
def levelRequest (level : Assurance.Status) (allowed : List String := []) : Request Nat :=
  { R.request with
    level := level
    allowed := allowed
    evidence :=
      { claims := [{ claimAbout "scale.direct.realizes" directCode 0 65535 with
                     status := level }] } }

def levelCandidates (level : Assurance.Status) (allowed : List String := []) :
    List (Candidate scale (levelRequest level allowed)) :=
  [{ realization := direct, lowering := directLowering,
     fit := .fits ⟨(direct_small (.within 2)).covers, (direct_small (.within 2)).guarantee, rfl⟩ }]

/-- E1. As S1-A, with the range `x` in `[0, 0]`, an encoding that sends every input to `0`,
and a claim of `split` over that one point. -/
def E1 : Request Nat :=
  { S1A.request with
    range := xRange 0 0
    encode := fun _ _ => 0
    inRange := fun _ _ p hp => by
      simp only [xRange, List.mem_singleton] at hp
      subst hp
      exact ⟨by decide, by decide⟩
    evidence := { claims := [claimAbout "scale.split.realizes" splitCode 0 0] } }

def E1candidates : List (Candidate scale E1) :=
  [{ realization := direct, lowering := directLowering,
     fit := .unfit .domain fun h => direct_not_full _ ⟨h.covers, h.guarantee, h.site⟩ },
   { realization := split, lowering := splitLowering,
     fit := .fits ⟨(split_full _).covers, (split_full _).guarantee, rfl⟩ },
   { realization := fixedRust, lowering := fixedRustLowering,
     fit := .unfit .guarantee fun h => fixed_not_exact _ ⟨h.covers, h.guarantee, h.site⟩ }]

/-- C4 (c6). As C4 (c1), with an objective in the environment `b` by the method `m, in a`,
and every record in the environment `a, in b` by the method `m`. The two are different
conditions with one formatted name. -/
def C4c6 : Setting :=
  { R with
    objectives :=
      [.run { name := "latency", environment := "b", method := "m, in a", unit := "ns" },
       .accuracy, .static .divisions]
    measured := fun who =>
      [{ name := "latency"
         value := if who == "direct" then 9 else if who == "fixed" then 5 else 14
         record := { id := s!"\"fixture, not a measurement ({who})\"", environment := "a, in b",
                     method := "m", unit := "ns" } }] }

-- H1: accepted before the repair of Amendment 3. The printed function is the identity, and the
-- record calls it exact.
/--
info: pub fn scale(x: u32) -> u32 {
    x
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 4294967295] (proved)
evidence required: proven over x in [0, 4294967295], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { x }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 4294967295]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run H1 H1candidates))

-- L1: accepted before the repair of Amendment 3. The level asked is `refuted`, and a refuted
-- claim meets it.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: refuted over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: refuted over x in [0, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
selection: direct, the only admissible candidate
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: refuted over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run _ (levelCandidates .refuted)))

-- L2: accepted before the repair of Amendment 3. The level asked is `unknown`, and an unknown
-- claim meets it.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: unknown over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: unknown over x in [0, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
selection: direct, the only admissible candidate
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: unknown over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run _ (levelCandidates .unknown)))

-- L3 (a): the same before and after the repair of Amendment 3. The level asked is `assumed`,
-- nothing is allowed, and the assumed claim is refused.
/--
info: no code

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: assumed over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: assumed over x in [0, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: the claim scale.direct.realizes is required assumed: a claim carries scale.direct.realizes, which is not allowed
selection: no candidate is admissible
refused: the selection chose no candidate
chosen: none; no code
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run _ (levelCandidates .assumed)))

-- L3 (b): the same before and after the repair of Amendment 3. The request allows the name
-- of the assumed claim, and the claim is admitted.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(7u32) / 10u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: assumed over x in [0, 65535], about the printed code; assumptions allowed: scale.direct.realizes; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: assumed over x in [0, 65535]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    admissible
selection: direct, the only admissible candidate
chosen: direct
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.direct.realizes about this code: assumed over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run _ (levelCandidates .assumed ["scale.direct.realizes"])))

-- E1: accepted before the repair of Amendment 3. The inputs are every word, and the record says
-- they are within `x in [0, 0]` (proved).
/--
info: pub fn scale(x: u32) -> u32 {
    (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: exact on its inputs, which are within x in [0, 0] (proved)
evidence required: proven over x in [0, 0], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: none
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: none
    excluded: its domain does not cover the inputs of the need
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: none
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: none
    excluded: its guarantee does not give the guarantee required
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 0]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: none
    admissible
selection: split, the only admissible candidate
chosen: split
guarantee of the code: exact on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.split.realizes about this code: proven over x in [0, 0]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run E1 E1candidates))

-- C4 (c6): accepted before the repair of Amendment 3. The run costs of another condition decide
-- the selection.
/--
info: pub fn scale(x: u32) -> u32 {
    x.wrapping_mul(45875u32) >> 16u32
}

request: scale x = 7 * x / 10 as the function scale, called and read as word
need: within 2 on its inputs, which are within x in [0, 65535] (proved)
evidence required: proven over x in [0, 65535], about the printed code; assumptions allowed: none; inventory: not required, not supplied; further requirements: none
generator: rust, rustc 1.97.1, edition 2021, -Dwarnings; operations it does not support: none; target assumptions granted, not checked: rust_semantics_faithful, rust_printer_faithful
objectives: latency in ns, by m, in a, in b, maxError, divisions; tie rule: none
candidates, in the order of their names:
- direct: exact; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(7u32) / 10u32 }
    claim scale.direct.realizes about this code: proven over x in [0, 613566756]
    operations of its program: names, bindings, div, mul
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 2, divisions = 1, branches = 0
    run costs, as their records state: latency = 9 ns, by m, in a, in b, record "fixture, not a measurement (direct)"
    admissible
- fixed: within 2; site rust; code: pub fn scale(x: u32) -> u32 { x.wrapping_mul(45875u32) >> 16u32 }
    claim scale.fixed.realizes about this code: proven over x in [0, 65535]
    operations of its program: names, bindings, shr, mul
    accuracy, from the guarantee of the realization: maxError = 2
    static costs, computed from the lowered program: operations = 2, divisions = 0, branches = 0
    run costs, as their records state: latency = 5 ns, by m, in a, in b, record "fixture, not a measurement (fixed)"
    admissible
- split: exact; site rust; code: pub fn scale(x: u32) -> u32 { (x / 10u32).wrapping_mul(7u32).wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32) }
    claim scale.split.realizes about this code: proven over x in [0, 4294967295]
    operations of its program: names, bindings, add, mul, div, div, mul, rem
    accuracy, from the guarantee of the realization: maxError = 0
    static costs, computed from the lowered program: operations = 6, divisions = 3, branches = 0
    run costs, as their records state: latency = 14 ns, by m, in a, in b, record "fixture, not a measurement (split)"
    admissible
comparison: latency in ns, by m, in a, in b: best 5, kept fixed
selection: fixed, decided by latency in ns, by m, in a, in b
chosen: fixed
guarantee of the code: within 2 on the inputs of the need, called and read as word; nothing is stated for other inputs
evidence: claim scale.fixed.realizes about this code: proven over x in [0, 65535]
limits: "best" is over the candidates listed only; a claim is read by its id and the printed code, and what it says of the guarantee is the issuer's statement; a static cost is a count, not a time; a measurement record is referred to, not read
-/
#guard_msgs in
#eval IO.println (shown (run C4c6.request (smallWithin C4c6)))

-- The code of each, as a value. H1, L1, L2, E1 and C4 (c6):
-- accepted before the repair of Amendment 3.
#guard (run H1 H1candidates).code? == some identityCode
#guard (run _ (levelCandidates .refuted)).code? == some directCode
#guard (run _ (levelCandidates .unknown)).code? == some directCode
#guard (run _ (levelCandidates .assumed)).code? == none
#guard (run _ (levelCandidates .assumed ["scale.direct.realizes"])).code? == some directCode
#guard (run E1 E1candidates).code? == some splitCode
#guard (run C4c6.request (smallWithin C4c6)).code? == some fixedCode

/-! ## What cannot be written -/

/-- `direct` fits the need of R. -/
def directFits : FitDecision R.request.need direct :=
  .fits ((fit_iff R _).2 (direct_small _))

-- C2. A request states no convention: there is no such field.
/--
error: `convention` is not a field of structure `Request`
-/
#guard_msgs in
example : Request Nat := { R.request with convention := wordConvention }

-- C2. A request states no interface either.
/--
error: `interface` is not a field of structure `Request`
-/
#guard_msgs in
example : Request Nat := { R.request with interface := wordInterface }

-- C2. A candidate's lowering is one of its own realization for the convention the request
-- selects: the lowering of another realization is not accepted.
/--
error: Type mismatch
  splitLowering
has type
  Lowering wordConvention split
but is expected to have type
  Lowering R.request.calling.convention direct
-/
#guard_msgs in
example : Candidate scale R.request :=
  { realization := direct, lowering := splitLowering, fit := directFits }

-- C3 (a). A candidate states no capability: there is no such field.
/--
error: `requires` is not a field of structure `Candidate`
-/
#guard_msgs in
example : Candidate scale R.request := { directCandidate R directFits with requires := [] }

-- C4 (a). A run cost without a measurement record is not written.
/--
error: Fields missing: `record`

Hint: Add missing fields:
  ,̲ ̲r̲e̲c̲o̲r̲d̲ ̲:̲=̲ ̲_̲
-/
#guard_msgs in
example : RunCost := { name := "latency", value := 5 }

-- C4 (b). A static cost is not a run cost.
/--
error: Type mismatch
  staticCosts p
has type
  List StaticCost
but is expected to have type
  List RunCost
-/
#guard_msgs in
example (p : Ir.Program) : List RunCost := staticCosts p

-- C4 (b). A candidate states no static cost: there is no such field.
/--
error: `static` is not a field of structure `Candidate`
-/
#guard_msgs in
example : Candidate scale R.request := { directCandidate R directFits with static := [] }

end Evidentc.Realization.AssuredScenarios

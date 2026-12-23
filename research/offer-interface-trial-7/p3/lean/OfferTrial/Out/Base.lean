import OfferTrial.T7Grid
import OfferTrial.T7ChainDefs

/-!
# Trial 7 at F (`49b2f42`): what every output mutant uses (B4)

`p3/OUTPUT-MUTANTS.md`. The derived copies that call no wrapper (`profileOf`, the collect chain
with `candidateId` as a parameter, the proof-free generation `generateOut`), the identity
control's functions `Grid.Params.Fout`, `Grid.Params.withAsks`, and the printing loop. Its
imports are the grid and the chain's definitions only: no wrapper and no lemma. Each row's
functions are in `Out/<row>.lean`, which imports this module and its own row's wrapper only.
The derived copies are **not byte copies**; each `-- derived` line says what differs from F.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- `Offer.feasibleProfile` (Feasible.lean:182-184) with the asks `A` in place of `Offer.asks`
(A5, A6, A7, H3, O8′). -/
def profileOf
    (A : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
        List Assurance.Requirement)
    (o : Offer m need conv) (e : o.Member) (input : GenerationInput m need conv) (code : Code) :
    Assurance.Profile :=
  A o e input.request input.range.bounds code ++ input.request.further.map (·.requirement)

end

/-! ## The collect chain with `candidateId` as a parameter (H2) -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The type of `Offer.candidateId`. -/
abbrev IdFn (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) : Type :=
  Offer m need conv → CandidateId

-- derived H2 Evidentc/Realization/Collect.lean Offer.withId
-- differs from F (Collect.lean:79-81): name; the parameter `cid`; `·.candidateId` → `cid ·`.
def withIdVia (cid : IdFn m need conv) (offers : List (Offer m need conv)) (id : CandidateId) :
    List (Offer m need conv) :=
  offers.filter (cid · == id)

-- derived H2 Evidentc/Realization/Collect.lean Offer.classify
-- differs from F (Collect.lean:89-93): name; the parameter `cid`; `Offer.withId offers id` →
-- `withIdVia cid offers id`.
def classifyVia (cid : IdFn m need conv) (offers : List (Offer m need conv)) (id : CandidateId) :
    Except Collision (Offer m need conv) :=
  match withIdVia cid offers id with
  | [o] => .ok o
  | os => .error ⟨id, sortLabels (os.map (·.label))⟩

-- derived H2 Evidentc/Realization/Collect.lean Offer.outcomes
-- differs from F (Collect.lean:100-102): name; the parameter `cid`; `Offer.candidateId` → `cid`;
-- `Offer.classify offers` → `classifyVia cid offers`.
def outcomesVia (cid : IdFn m need conv) (offers : List (Offer m need conv)) :
    List (Except Collision (Offer m need conv)) :=
  (firstKeys (offers.map cid)).map (classifyVia cid offers)

-- derived H2 Evidentc/Realization/Collect.lean Offer.collect
-- differs from F (Collect.lean:106-110): name; the parameter `cid`; `Offer.outcomes offers` →
-- `outcomesVia cid offers`.
def collectVia (cid : IdFn m need conv) (offers : List (Offer m need conv)) :
    Except (List Collision) (List (Offer m need conv)) :=
  match errorsOf (outcomesVia cid offers) with
  | [] => .ok offers
  | cs => .error cs

end

/-! ## The generation without its proof -/

-- derived B4 Evidentc/Realization/Generate.lean Offer.generate
-- differs from F (Generate.lean:447-464, `generateFrom` and `generate` together): name; the
-- parameter `fp`; the result is wrapped in `some`; `Offer.selectFeasible input os` →
-- `selectFeasibleVia fp input os`; `Offer.checkedCode input s (check_of_selected hs)` → the code
-- of the `.ok` branch of the same `Plan.check` (`Offer.checkedCode`, Generate.lean:433-439, returns
-- exactly that code), and the `.error` branch, which F excludes by its proof, returns `none`
-- (the output is not produced); `Offer.recordOf input s` → `recordOfVia fp input s`.
def generateOut (fp : ProfileFn scale needSmall wordConvention)
    (input : GenerationInput scale needSmall wordConvention) :
    Option (Except Offer.GenerationRefusal (Offer.Generated scale needSmall wordConvention)) :=
  match input.profile with
  | _ :: _ => some (.error .profileUnsupported)
  | [] =>
    match Collected.of input.offers with
    | .error cs => some (.error (.collisions (sortCollisions cs)))
    | .ok os =>
      match selectFeasibleVia fp input os with
      | .error r =>
        some (.error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason))
      | .ok s =>
        match Plan.check input.request input.claims input.available s.chosen.plan
            s.chosen.offer.lowering input.range.bounds input.name with
        | .ok code => some (.ok ⟨s.chosen, code, recordOfVia fp input s code⟩)
        | .error _ => none

namespace Grid

/-- F's functions with the proof-free generation and the copied collect: the identity control. -/
def Params.Fout : Params :=
  { Params.F with generate := generateOut Offer.feasibleProfile, collect := collectVia Offer.candidateId }

/-- The asks `A` in the asks field and in the generation (A5, A6, A7, H3, O8′). -/
def Params.withAsks
    (A : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
        List Assurance.Requirement) : Params :=
  { Params.F with asks := A, generate := generateOut (profileOf A) }

end Grid

namespace Grid

/-- Print the grid of CELLS.tsv with the functions `P` into OUT.jsonl (`mains/out/<row>.lean`). -/
def printCells (row : String) (P : Params) (args : List String) : IO UInt32 := do
  match args with
  | [cells, out] =>
    let lines := (← IO.FS.lines cells).filter (· ≠ "")
    IO.FS.withFile out .write fun h => do
      for l in lines do
        h.putStrLn (cell P l)
    IO.println s!"T7OutPrint {row}: {lines.size} cells"
    return 0
  | _ =>
    IO.eprintln s!"usage: lake env lean --run mains/out/{row}.lean CELLS.tsv OUT.jsonl"
    return 2

end Grid

end Evidentc.Realization.Trial7

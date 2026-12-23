import OfferTrial.T7Grid
import OfferTrial.T7ChainDefs

/-!
# Trial 7 at F (`49b2f42`): the outputs of the output mutants (B4)

`p3/OUTPUT-MUTANTS.md`. Each output mutant's grid is printed by the grid's own printer
(`Grid.cell`) with a `Grid.Params` whose fields are the mutant's wrappers (`T7Wrappers.lean`) and
the derived copies of `T7ChainDefs.lean` and of this file, so that no mutated library is built for
B4. `Grid.Params.Fout` is F's functions with the proof-free generation of this file; the identity
control of `OUTPUT-MUTANTS.md` requires its grid to equal the reference byte for byte.

The derived copies below are **not byte copies**; each is preceded by a line
`-- derived <rows> <file> <declaration of F>` and a line listing what differs from F's text, and
the independent review checks them by hand.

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

open private survivors decideSurvivors from Evidentc.Realization.Select

/-! ## Derived copies for the outputs -/

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

-- derived H3 Evidentc/Realization/Offer.lean Offer.asks
-- differs from F (Offer.lean:457-459): name; line 459 `o.entryRequirement e req b code` →
-- `entryH3 o e req b code`.
def asksH3 (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [o.linkRequirement req b code, entryH3 o e req b code]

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

-- derived A9 Evidentc/Realization/Offer.lean CandidateId.encode
-- differs from F (Offer.lean:321-322): name; `siteCode c.site` → `siteCodeA9 c.site`.
def encodeA9 (c : CandidateId) : List Nat :=
  siteCodeA9 c.site :: Encoding.model c.impl.model

section
variable {K : Type}

-- derived A11 Evidentc/Realization/Select.lean applyTie
-- differs from F (Select.lean:750-753): name; `o.least names` → `leastA11 o names`.
def applyTieA11 (o : KeyOrder K) : TieRule → Decision K → Decision K
  | .leastName, .tie names =>
    ((leastA11 o names).map fun n => Decision.tieBroken n names).getD (.tie names)
  | _, d => d

-- derived A11 Evidentc/Realization/Select.lean selectSorted
-- differs from F (Select.lean:771-778): name; not private; `applyTie o` → `applyTieA11 o`.
def selectSortedA11 (o : KeyOrder K) (q : Quality.Requirement) (cs : List (Facts K)) :
    Record K where
  profile := none
  considered := cs.map (·.key)
  excluded := (cs.map fun c => (c.key, exclusions q c)).filter fun e => !e.2.isEmpty
  comparison := (decideSurvivors q.objectives (survivors q cs)).1
  decision := applyTieA11 o q.tie (decideSurvivors q.objectives (survivors q cs)).2

-- derived A11 Evidentc/Realization/Select.lean select
-- differs from F (Select.lean:784-791): name; not private; `selectSorted o` →
-- `selectSortedA11 o`.
def selectA11 [DecidableEq K] (o : KeyOrder K) (q : Quality.Requirement)
    (cs : List (Facts K)) : Record K :=
  if (cs.map (·.key)).Nodup then selectSortedA11 o q (sortByKey o cs)
  else
    { profile := none, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateKeys (repeated (sortKeys o (cs.map (·.key)))) }

-- derived A11 Evidentc/Realization/Select.lean selectWith
-- differs from F (Select.lean:801-810): name; `select o` → `selectA11 o`.
def selectWithA11 [DecidableEq K] (o : KeyOrder K) (p : Assurance.Profile)
    (q : Quality.Requirement) (cs : List (Candidate K)) : Record K :=
  if (cs.map (·.key)).Nodup ∧ ¬ (cs.map (·.subject)).Nodup then
    { profile := some p, considered := sortKeys o (cs.map (·.key)), excluded := [],
      comparison := [],
      decision := .duplicateSubjects
        (repeated (sortNames (cs.map (·.subject)))) }
  else { selectA11 o q (cs.map (Candidate.facts p)) with profile := some p }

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

/-! ## The functions of each output mutant -/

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

/-- The functions of each output mutant of section 5.1 (rows A1 to A12, H1 to H3, O6, O7, O8′),
and of the identity control `F`. -/
def paramsOf : String → Option Params
  | "F" => some Params.Fout
  | "A1" => some { Params.F with decideFit := decideFitA1 }
  | "A2" => some { Params.F with decideFit := decideFitA2 }
  | "H1" => some { Params.F with decideFit := decideFitH1 }
  | "A3" => some { Params.F with coverCheck := coverCheckA3 }
  | "A4" => some { Params.F with plan := planA4 }
  | "A5" => some (Params.withAsks asksA5)
  | "A6" => some (Params.withAsks (asksVia linkA6))
  | "A7" => some (Params.withAsks (asksVia linkA7))
  | "H3" => some (Params.withAsks asksH3)
  | "O8′" => some (Params.withAsks asksO8)
  | "A8" => some { Params.F with values := valuesA8 }
  | "A9" => some { Params.F with le := fun a b => natListLe (encodeA9 a) (encodeA9 b) }
  | "A10" => some { Params.F with le := fun a b => natListLe (encodeA10 a) (encodeA10 b) }
  | "H2" => some { Params.F with candidateId := candidateIdH2, collect := collectVia candidateIdH2,
      generate := fun _ => none }
  | "A11" => some { Params.F with selectWith := selectWithA11 CandidateId.order }
  | "A12" => some { Params.F with selectWith := selectWithA12 CandidateId.order }
  | "O6" => some { Params.F with generate := generateOut feasibleProfileO6 }
  | "O7" => some { Params.F with generate := generateOut feasibleProfileO7 }
  | _ => none

end Grid

end Evidentc.Realization.Trial7

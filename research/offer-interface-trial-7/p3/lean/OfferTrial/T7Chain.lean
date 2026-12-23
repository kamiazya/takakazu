import OfferTrial.T7Stmt
import OfferTrial.T7Wrappers
import Evidentc.Realization.Generate
import Evidentc.Realization.GenerateExamples

/-!
# Trial 7 at F (`49b2f42`): the B-own rows through the selection and the generation

The choice of p3/CHOICES.md, item 2 (proposal (a), copy the chain). O6, O7 and O8′ change
`Offer.feasibleProfile` (O8′ through `Offer.entryRequirement` and `Offer.asks`). Each function of
F that reaches `feasibleProfile` on the way to `Offer.selectFeasible` and `Offer.generate` is
copied here once, with the profile as its parameter `fp`; the chain with `fp :=
Offer.feasibleProfile` is F's (`IS_SF`, `IS_GOS`), and with a row's profile it is what the
mutated library computes.

The copies are **not byte copies**, so `tools/identity.py` does not check them. Each one is
preceded by a line `-- derived <rows> <file> <declaration of F>` and a line listing what differs
from F's text; the independent review checks them by hand against F.

`Offer.generateFrom` carries a proof (F's private `check_of_selected`). The copy takes that proof
as its parameter `hchk : CheckOf fp`, re-proved here for F's profile (`check_of_selectedF`) and for
O7 (`check_of_selectedO7`). For O8′ it is not re-proved: see `p3/CHOICES.md`, item 2.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (TieRule)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- The type of `Offer.feasibleProfile`. -/
abbrev ProfileFn (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) : Type :=
  (o : Offer m need conv) → o.Member → GenerationInput m need conv → Code → Assurance.Profile

/-! ## The profile of O8′ -/

-- derived O8′ Evidentc/Realization/Offer.lean Offer.asks
-- differs from F (Offer.lean:457-459): name; line 459 `o.entryRequirement e req b code` →
-- `entryO8 o e req b code`.
def asksO8 (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  [o.linkRequirement req b code, entryO8 o e req b code]

-- derived O8′ Evidentc/Realization/Feasible.lean Offer.feasibleProfile
-- differs from F (Feasible.lean:182-184): name; line 184 `o.asks e` → `asksO8 o e`.
def feasibleProfileO8 (o : Offer m need conv) (e : o.Member)
    (input : GenerationInput m need conv) (code : Code) : Assurance.Profile :=
  asksO8 o e input.request input.range.bounds code ++ input.request.further.map (·.requirement)

/-! ## The chain to `Offer.selectFeasible` -/

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasible?
-- differs from F (Feasible.lean:191-208): name; the parameter `fp`; line 204
-- `o.feasibleProfile ⟨e.1, e.2.1⟩ input code` → `fp o ⟨e.1, e.2.1⟩ input code`.
def feasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (o : Offer m need conv) : Except DropReason (FeasibleOffer m need conv) :=
  if o.reservedEntry then .error (.reservedClaim codeLinkClaim) else
  if input.available.contains o.site then
    match o.fitting with
    | [] => .error o.fitDrop
    | [e] =>
      match e.1.proof with
      | none => .error .noProof
      | some ⟨pf⟩ =>
        match o.code? input.name with
        | .error r => .error (.notGenerated r)
        | .ok code =>
          match Assurance.check input.claims (fp o ⟨e.1, e.2.1⟩ input code) with
          | .met => .ok ⟨o, e, pf, code⟩
          | .unmet failing => .error (.unmetAssurance failing)
    | fs => .error (.ambiguous fs.length)
  else .error (.siteUnavailable o.site)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleOffers
-- differs from F (Feasible.lean:211-212): name; `fp`; `o.feasible? input` → `feasibleVia fp input o`.
def feasibleOffersVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (FeasibleOffer m need conv) :=
  input.offers.filterMap fun o => (feasibleVia fp input o).toOption

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.droppedRaw
-- differs from F (Feasible.lean:215-219): name; `fp`; `o.feasible? input` → `feasibleVia fp input o`.
def droppedRawVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  input.offers.filterMap fun o =>
    match feasibleVia fp input o with
    | .error r => some (o.candidateId, r)
    | .ok _ => none

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.dropped
-- differs from F (Feasible.lean:227-228): name; `fp`; `Offer.droppedRaw input` →
-- `droppedRawVia fp input`.
def droppedVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (CandidateId × DropReason) :=
  sortDrops (droppedRawVia fp input)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleCandidates
-- differs from F (Feasible.lean:231-233): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def feasibleCandidatesVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    List (Selection.Candidate CandidateId) :=
  (feasibleOffersVia fp input).map (·.candidate input.claims)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.feasibleRecord
-- differs from F (Feasible.lean:242-245): name; `fp`; `Offer.feasibleCandidates input` →
-- `feasibleCandidatesVia fp input`.
def feasibleRecordVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Selection.Record CandidateId :=
  match input.profile with
  | [] => selectWith CandidateId.order [] input.quality (feasibleCandidatesVia fp input)
  | p => unrunRecord p

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.findFeasible
-- differs from F (Feasible.lean:275-277): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def findFeasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (k : CandidateId) : Option (FeasibleOffer m need conv) :=
  (feasibleOffersVia fp input).find? (·.offer.candidateId == k)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.missingObjective
-- differs from F (Feasible.lean:293-294): name; `fp`; `Offer.feasibleOffers input` →
-- `feasibleOffersVia fp input`.
def missingObjectiveVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Option Quality.Metric :=
  input.quality.objectives.find? fun mt => (feasibleOffersVia fp input).any fun f => !f.hasValue mt

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean selectAmong
-- differs from F (Feasible.lean:297-309): name, not private; `fp`; `Offer.feasibleRecord input`
-- → `feasibleRecordVia fp input`; `Offer.findFeasible input k` → `findFeasibleVia fp input k`
-- (twice); `Offer.dropped input` → `droppedVia fp input` (five times).
def selectAmongVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Except Offer.Refused (Offer.Selected m need conv) :=
  let r := feasibleRecordVia fp input
  match r.decision with
  | .chosen k _ =>
    match findFeasibleVia fp input k with
    | some f => .ok ⟨f, r, droppedVia fp input, none⟩
    | none => .error ⟨r, droppedVia fp input, .notChosen⟩
  | .tieBroken k _ =>
    match findFeasibleVia fp input k with
    | some f => .ok ⟨f, r, droppedVia fp input, some input.quality.tie⟩
    | none => .error ⟨r, droppedVia fp input, .notChosen⟩
  | _ => .error ⟨r, droppedVia fp input, .notChosen⟩

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean selectChecked
-- differs from F (Feasible.lean:313-321): name, not private; `fp`; `Offer.missingObjective input`
-- → `missingObjectiveVia fp input`; `Offer.dropped input` → `droppedVia fp input` (three times);
-- `selectAmong input` → `selectAmongVia fp input`.
def selectCheckedVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv) :
    Except Offer.Refused (Offer.Selected m need conv) :=
  match input.profile, Offer.reservedClaims input, missingObjectiveVia fp input with
  | _ :: _, _, _ =>
    .error ⟨unrunRecord input.profile, droppedVia fp input, .profileUnsupported⟩
  | [], k :: _, _ => .error ⟨unrunRecord input.profile, droppedVia fp input, .reservedClaim k⟩
  | [], [], some mt =>
    .error ⟨unrunRecord input.profile, droppedVia fp input, .missingObjective mt⟩
  | [], [], none => selectAmongVia fp input

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean Offer.selectFeasible
-- differs from F (Feasible.lean:326-328): name; `fp`; `selectChecked` → `selectCheckedVia fp`.
def selectFeasibleVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (c : Collected input.offers) : Except Offer.Refused (Offer.Selected m need conv) :=
  selectCheckedVia fp (input.withOffers c.offers)

-- derived O6 O7 O8′ Evidentc/Realization/Feasible.lean FeasibleOffer.Valid
-- differs from F (Feasible.lean:337-341): name; `fp`; line 341 `f.offer.feasibleProfile f.member
-- input f.code` → `fp f.offer f.member input f.code`.
def ValidVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (f : FeasibleOffer m need conv) : Prop :=
  f.offer.site ∈ input.available ∧ f.offer.fitting = [f.entry] ∧
    f.entry.1.proof = some ⟨f.proof⟩ ∧ f.offer.code? input.name = .ok f.code ∧
    Assurance.check input.claims (fp f.offer f.member input f.code) = .met

/-! ## Lemmas of the chain (re-proved; their proofs follow F's) -/

/-- Follows `Offer.feasible?_ok` (Feasible.lean:344-366). -/
theorem feasibleVia_ok {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (h : feasibleVia fp input o = .ok f) : f.offer = o ∧ ValidVia fp input f := by
  unfold feasibleVia at h
  split at h
  · cases h
  · split at h
    · next hav =>
      split at h
      · cases h
      · next e he =>
        split at h
        · cases h
        · next pf hp =>
          split at h
          · cases h
          · next code hcode =>
            split at h
            · next hmet =>
              cases h
              exact ⟨rfl, List.contains_iff_mem.1 hav, he, hp, hcode, hmet⟩
            · cases h
      · cases h
    · cases h

/-- Follows the first direction of `Offer.mem_feasibleOffers` (Feasible.lean:395-409). -/
theorem feasibleVia_of_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {f : FeasibleOffer m need conv} (h : f ∈ feasibleOffersVia fp input) :
    feasibleVia fp input f.offer = .ok f := by
  simp only [feasibleOffersVia, List.mem_filterMap] at h
  obtain ⟨o, -, hf⟩ := h
  cases hr : feasibleVia fp input o with
  | error r => rw [hr] at hf; cases hf
  | ok f' =>
    rw [hr] at hf
    cases hf
    obtain ⟨rfl, -⟩ := feasibleVia_ok hr
    exact hr

/-- Follows `Offer.findFeasible_some` (Feasible.lean:587-592). -/
theorem findFeasibleVia_some {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {k : CandidateId} {f : FeasibleOffer m need conv} (h : findFeasibleVia fp input k = some f) :
    f ∈ feasibleOffersVia fp input := by
  unfold findFeasibleVia at h
  exact List.mem_of_find?_eq_some h

/-- The offer that `selectAmongVia` returns is feasible (the first conjunct of F's private
`selectAmong_ok`, Feasible.lean:651-690). -/
theorem selectAmongVia_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {s : Offer.Selected m need conv} (h : selectAmongVia fp input = .ok s) :
    s.chosen ∈ feasibleOffersVia fp input := by
  unfold selectAmongVia at h
  simp only at h
  split at h
  · split at h
    · next f hf => cases h; exact findFeasibleVia_some hf
    · cases h
  · split at h
    · next f hf => cases h; exact findFeasibleVia_some hf
    · cases h
  · cases h

/-- Follows F's private `selectChecked_ok` (Feasible.lean:966-973). -/
theorem selectFeasibleVia_mem {fp : ProfileFn m need conv} {input : GenerationInput m need conv}
    {c : Collected input.offers} {s : Offer.Selected m need conv}
    (h : selectFeasibleVia fp input c = .ok s) :
    s.chosen ∈ feasibleOffersVia fp (input.withOffers c.offers) := by
  unfold selectFeasibleVia selectCheckedVia at h
  cases hp : (input.withOffers c.offers).profile <;>
    cases hr : Offer.reservedClaims (input.withOffers c.offers) <;>
    cases hm : missingObjectiveVia fp (input.withOffers c.offers) <;> simp only [hp, hr, hm] at h <;>
    first | cases h | exact selectAmongVia_mem h

/-- One offer, feasible: the feasible offers are it alone. -/
theorem feasibleOffersVia_single {fp : ProfileFn m need conv}
    {input : GenerationInput m need conv} {o : Offer m need conv} {f : FeasibleOffer m need conv}
    (ho : input.offers = [o]) (hf : feasibleVia fp input o = .ok f) :
    feasibleOffersVia fp input = [f] := by
  unfold feasibleOffersVia
  rw [ho]
  simp [hf, Except.toOption]

/-- **One feasible offer is selected**, by `selectWith_chosen_of_only` (no evaluation of the
sorting of the keys). Follows F's private `selectChecked_eq` and `selectAmong_of_chosen`
(Feasible.lean:899-911, 975-978). -/
theorem selectFeasibleVia_single {fp : ProfileFn m need conv}
    {input : GenerationInput m need conv} (c : Collected input.offers)
    {f : FeasibleOffer m need conv} (hp : input.profile = [])
    (hr : Offer.reservedClaims input = [])
    (hfo : feasibleOffersVia fp (input.withOffers c.offers) = [f])
    (hm : missingObjectiveVia fp (input.withOffers c.offers) = none)
    (he : exclusions input.quality ((f.candidate input.claims).facts []) = []) :
    selectFeasibleVia fp input c = .ok ⟨f, feasibleRecordVia fp (input.withOffers c.offers),
      droppedVia fp (input.withOffers c.offers), none⟩ := by
  have hrec : feasibleRecordVia fp (input.withOffers c.offers) =
      selectWith CandidateId.order [] input.quality [f.candidate input.claims] := by
    unfold feasibleRecordVia feasibleCandidatesVia
    rw [show (input.withOffers c.offers).profile = [] from hp, hfo]
    all_goals rfl
  have hdec : (feasibleRecordVia fp (input.withOffers c.offers)).decision =
      .chosen (f.candidate input.claims).key none := by
    rw [hrec]
    exact selectWith_chosen_of_only (List.nodup_singleton _) (List.nodup_singleton _)
      (List.mem_singleton_self _) he fun c' hc' hne => absurd (List.mem_singleton.1 hc') hne
  have hfind : findFeasibleVia fp (input.withOffers c.offers) (f.candidate input.claims).key =
      some f := by
    unfold findFeasibleVia
    rw [hfo]
    simp [FeasibleOffer.candidate]
  unfold selectFeasibleVia selectCheckedVia
  rw [show (input.withOffers c.offers).profile = [] from hp,
    show Offer.reservedClaims (input.withOffers c.offers) = [] from hr, hm]
  unfold selectAmongVia
  simp only
  rw [hdec]
  simp only [hfind]

/-! ## The chain to `Offer.generate` -/

/-- The proof that `Offer.generateFrom` needs (F's private `check_of_selected`,
Generate.lean:424-430), for the profile `fp`. -/
abbrev CheckOf (fp : ProfileFn m need conv) : Prop :=
  ∀ {input : GenerationInput m need conv} {c : Collected input.offers}
    {s : Offer.Selected m need conv}, selectFeasibleVia fp input c = .ok s →
    Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
      input.range.bounds input.name = .ok s.chosen.code

/-- `CheckOf fp` from the check of a valid offer. -/
theorem check_of_selectedVia {fp : ProfileFn m need conv}
    (hv : ∀ {i : GenerationInput m need conv} {f : FeasibleOffer m need conv}, ValidVia fp i f →
      Plan.check i.request i.claims i.available f.plan f.offer.lowering i.range.bounds i.name =
        .ok f.code) :
    CheckOf fp := by
  intro input c s hs
  exact hv (feasibleVia_ok (feasibleVia_of_mem (selectFeasibleVia_mem hs))).2

/-- For F's profile: from `FeasibleOffer.check_of_valid` (`ValidVia Offer.feasibleProfile` is
`FeasibleOffer.Valid` by definition). -/
theorem check_of_selectedF : CheckOf (@Offer.feasibleProfile α m need conv) :=
  check_of_selectedVia fun {i f} h => (FeasibleOffer.check_of_valid (show f.Valid i from h)).1

/-- For O7's profile: follows the first conjunct of `FeasibleOffer.check_of_valid`
(Feasible.lean:422-434), with the positions of O7's order (the further requirements, then the
asks). -/
theorem check_of_validO7 {input : GenerationInput m need conv} {f : FeasibleOffer m need conv}
    (h : ValidVia feasibleProfileO7 input f) :
    Plan.check input.request input.claims input.available f.plan f.offer.lowering
      input.range.bounds input.name = .ok f.code := by
  obtain ⟨hav, -, -, hcode, hmet⟩ := h
  have hall := Assurance.check_met_iff.1 hmet
  refine Plan.check_ok_iff.2 ⟨hcode, hav, Assurance.check_met_iff.2 fun r hr => hall r ?_⟩
  simp only [Plan.requirements, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · exact List.mem_append_left _ hr

theorem check_of_selectedO7 : CheckOf (@feasibleProfileO7 α m need conv) :=
  check_of_selectedVia check_of_validO7

-- derived O7 Evidentc/Realization/Generate.lean Offer.recordOf
-- differs from F (Generate.lean:410-420): name; `fp`; line 414
-- `s.chosen.offer.feasibleProfile s.chosen.member input code` →
-- `fp s.chosen.offer s.chosen.member input code`.
def recordOfVia (fp : ProfileFn m need conv) (input : GenerationInput m need conv)
    (s : Offer.Selected m need conv) (code : Code) : Offer.GenerationRecord where
  chosen := s.chosen.offer.candidateId
  claim := s.chosen.entry.1.claim
  support := (fp s.chosen.offer s.chosen.member input code).map
    fun r => (r, supportingClaims input.claims r)
  dropped := Offer.reportDrops s.dropped
  selection := Offer.report s.record
  tieRule := s.tieRule
  path := Offer.GenerationPath.at s.chosen.offer.site
  merged := [s.chosen.offer.label]

-- derived O7 Evidentc/Realization/Generate.lean Offer.generateFrom
-- differs from F (Generate.lean:447-456): name; the parameters `fp` and `hchk`;
-- `Offer.selectFeasible (input) os` → `selectFeasibleVia fp input os`;
-- `check_of_selected hs` → `hchk hs` (twice); `Offer.recordOf input s` → `recordOfVia fp input s`.
def generateFromVia (fp : ProfileFn m need conv) (hchk : CheckOf fp)
    (input : GenerationInput m need conv) (_hp : input.profile = []) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match Collected.of input.offers with
  | .error cs => .error (.collisions (sortCollisions cs))
  | .ok os =>
    match hs : selectFeasibleVia fp input os with
    | .error r =>
      .error (.selection (Offer.report r.record) (Offer.reportDrops r.dropped) r.reason)
    | .ok s => .ok ⟨s.chosen, Offer.checkedCode input s (hchk hs),
        recordOfVia fp input s (Offer.checkedCode input s (hchk hs))⟩

-- derived O7 Evidentc/Realization/Generate.lean Offer.generate
-- differs from F (Generate.lean:460-464): name; the parameters `fp` and `hchk`;
-- `Offer.generateFrom input hp` → `generateFromVia fp hchk input hp`.
def generateVia (fp : ProfileFn m need conv) (hchk : CheckOf fp)
    (input : GenerationInput m need conv) :
    Except Offer.GenerationRefusal (Offer.Generated m need conv) :=
  match hp : input.profile with
  | [] => generateFromVia fp hchk input hp
  | _ :: _ => .error .profileUnsupported

/-- Follows `Offer.generate_of_profile_nil` (Generate.lean:492-497). -/
theorem generateVia_of_profile_nil {fp : ProfileFn m need conv} {hchk : CheckOf fp}
    {input : GenerationInput m need conv} (hp : input.profile = []) :
    generateVia fp hchk input = generateFromVia fp hchk input hp := by
  unfold generateVia
  split
  · rfl
  · next h => rw [hp] at h; cases h

/-- Follows `Offer.generate_eq_ok` (Generate.lean:1030-1045). -/
theorem generateVia_eq_ok {fp : ProfileFn m need conv} {hchk : CheckOf fp}
    {input : GenerationInput m need conv} {os : Collected input.offers}
    {s : Offer.Selected m need conv}
    (hp : input.profile = []) (hos : Collected.of input.offers = .ok os)
    (hs : selectFeasibleVia fp input os = .ok s) :
    generateVia fp hchk input =
      .ok ⟨s.chosen, s.chosen.code, recordOfVia fp input s s.chosen.code⟩ := by
  rw [generateVia_of_profile_nil hp]
  unfold generateFromVia
  rw [hos]
  simp only
  split
  · next r hr => rw [hs] at hr; cases hr
  · next s' hs' =>
    rw [hs] at hs'
    cases hs'
    rw [Offer.checkedCode_eq]

end

/-! ## The statements -/

/-- `Offer.selectFeasible_ok` (Feasible.lean:1023-1037), with the chain of the profile `fp`. -/
def StmtSF (fp : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, ProfileFn m need conv) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {input : GenerationInput m need conv} {c : Collected input.offers}
    {s : Offer.Selected m need conv},
    selectFeasibleVia fp input c = .ok s →
    s.chosen ∈ feasibleOffersVia fp (input.withOffers c.offers) ∧ s.chosen.offer ∈ c.offers ∧
      s.record = feasibleRecordVia fp (input.withOffers c.offers) ∧
      s.dropped = droppedVia fp (input.withOffers c.offers) ∧
      ((∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d ∧ s.tieRule = none) ∨
        (∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
          s.tieRule = some .leastName)) ∧
      s.chosen.offer.fitting = [s.chosen.entry] ∧
      Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
        input.range.bounds input.name = .ok s.chosen.code ∧
      (s.chosen.offer.linkRequirement input.request input.range.bounds s.chosen.code).Satisfied
        input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims

/-- `Offer.generate_own_support` (Generate.lean:1244-1258), with the generation `gen`. -/
def StmtGOS (gen : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface},
    GenerationInput m need conv → Except Offer.GenerationRefusal (Offer.Generated m need conv)) :
    Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {input : GenerationInput m need conv} {g : Offer.Generated m need conv},
    gen input = .ok g →
    ∃ rest, g.record.support =
      (g.chosen.offer.linkRequirement input.request input.range.bounds g.code,
          supportingClaims input.claims
            (g.chosen.offer.linkRequirement input.request input.range.bounds g.code)) ::
        (g.chosen.offer.entryRequirement g.chosen.member input.request input.range.bounds g.code,
          supportingClaims input.claims (g.chosen.offer.entryRequirement g.chosen.member
            input.request input.range.bounds g.code)) :: rest ∧
      (∀ k ∈ supportingClaims input.claims
          (g.chosen.offer.linkRequirement input.request input.range.bounds g.code),
        k.id = codeLinkClaim ∧ k.subject = some (subject g.chosen.offer.site g.code.print)) ∧
      ∀ k ∈ supportingClaims input.claims (g.chosen.offer.entryRequirement g.chosen.member
          input.request input.range.bounds g.code),
        k.id = g.record.claim ∧ k.subject = some (subject g.chosen.offer.site g.code.print)

/-- **The chain with F's profile is F's** (a check by definitional unfolding, not by `Expr.eqv`:
the statement names the copies, not F's functions). -/
theorem IS_SF : StmtSF Offer.feasibleProfile := by
  intro α m need conv input c s h
  exact Offer.selectFeasible_ok (show Offer.selectFeasible input c = .ok s from h)

theorem IS_GOS : StmtGOS (generateVia Offer.feasibleProfile check_of_selectedF) := by
  intro α m need conv input g h
  exact Offer.generate_own_support (show Offer.generate input = .ok g from h)

/-! ## Literal inputs -/

/-- The code of `direct` in Rust under `"scale"` (the error branch does not occur). -/
def directCode : Code :=
  match (directAt .rust).code? "scale" with
  | .ok c => c
  | .error _ => codeW

theorem collectDirect : Offer.collect [directAt .rust] = .ok [directAt .rust] :=
  Offer.collect_ok_iff.2 ⟨rfl, List.nodup_singleton _⟩

def collectedDirect : Collected [directAt .rust] := ⟨[directAt .rust], collectDirect⟩

/-- O6: `direct` in Rust, no claim at hand, `askProven` (nothing further). -/
def inputO6 : GenerationInput scale needSmall wordConvention :=
  FeasibleExamples.input [directAt .rust] []

/-- O7 (section 5.4.1, lines 482-484: "a non-empty list of further requirements, each satisfied
by the claims"): one further requirement, `further-sat`, proven, with no subject and no range. -/
def furtherSat : Further :=
  { requirement := { claim := "further-sat", required := .proven }, level := .proven }

def askFurther : Request := { evidence := .proven, further := [furtherSat] }

/-- The claim that satisfies `furtherSat`: its id, proven, with no subject, range or assumption. -/
def furtherClaim : Assurance.Claim :=
  { id := "further-sat", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [] }

/-- O7: `direct` in Rust, the claims of `FeasibleExamples.directClaims` (its claim and the code
link, about its Rust text) and `furtherClaim`, and the request `askFurther`. -/
def inputO7 : GenerationInput scale needSmall wordConvention :=
  { FeasibleExamples.input [directAt .rust] (FeasibleExamples.directClaims ++ [furtherClaim]) with
    request := askFurther }

/-- O8′ (section 5.4.1, line 494: "built from a WGSL offer"): `fixedAt` (GenerateExamples), with
the code link about its WGSL text, and the entry's claim `fixed` about the same text at Rust
(what O8′'s entry requirement asks). -/
def claimsO8 : List Assurance.Claim :=
  [provenAbout "fixed" .rust fixedWgsl 0 65535, provenAbout codeLinkClaim .wgsl fixedWgsl 0 65535]

def inputO8 : GenerationInput scale needApprox wordConvention :=
  { approxInput leastFirst with claims := claimsO8 }

def fixedFitting : fixedAt.Fitting := ⟨fixedEntry, List.mem_singleton_self _, ⟨_, rfl⟩⟩

/-- The code of `fixed` in WGSL under `"scale"` (the error branch does not occur). -/
def fixedCode : Code :=
  match fixedAt.code? "scale" with
  | .ok c => c
  | .error _ => codeW

theorem collectFixed : Offer.collect [fixedAt] = .ok [fixedAt] :=
  Offer.collect_ok_iff.2 ⟨rfl, List.nodup_singleton _⟩

def collectedFixed : Collected [fixedAt] := ⟨[fixedAt], collectFixed⟩

/-! ## The negations -/

/-- O6, `selectFeasible_ok`: with no claim, `direct` is feasible for O6's profile and selected,
and its code link is not satisfied. -/
theorem N_O6_SF : ¬ StmtSF feasibleProfileO6 := fun h => by
  have hf : feasibleVia feasibleProfileO6 (inputO6.withOffers collectedDirect.offers)
      (directAt .rust) = .ok ⟨directAt .rust, rustFitting, direct.realizes, directCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedDirect (input := inputO6) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hl := (h hs).2.2.2.2.2.2.2.1
  unfold Assurance.Requirement.Satisfied Assurance.Requirement.SatisfiedWith at hl
  obtain ⟨⟨_, hc, _⟩, -⟩ := hl
  exact absurd hc (by simp [inputO6, FeasibleExamples.input])

/-- O8′, `selectFeasible_ok`: `fixed` in WGSL is feasible for O8′'s profile with the entry's
claim about its text at Rust, and its plan does not pass `Plan.check`, which asks that claim
about its text at WGSL. -/
theorem N_O8_SF : ¬ StmtSF feasibleProfileO8 := fun h => by
  have hf : feasibleVia feasibleProfileO8 (inputO8.withOffers collectedFixed.offers) fixedAt =
      .ok ⟨fixedAt, fixedFitting, fixed.realizes, fixedCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedFixed (input := inputO8) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hall := Assurance.check_met_iff.1 (Plan.check_ok_iff.1 (h hs).2.2.2.2.2.2.1).2.2
  exact absurd ((Assurance.Requirement.holds_iff _ _).2 (hall _ (List.mem_cons_self ..)))
    (by decide)

/-- O7, `generate_own_support`: with one satisfied further requirement, the generation succeeds
and its support begins with the further requirement, not with the code link. -/
theorem N_O7_GOS : ¬ StmtGOS (generateVia feasibleProfileO7 check_of_selectedO7) := fun h => by
  have hf : feasibleVia feasibleProfileO7 (inputO7.withOffers collectedDirect.offers)
      (directAt .rust) = .ok ⟨directAt .rust, rustFitting, direct.realizes, directCode⟩ := rfl
  have hfo := feasibleOffersVia_single rfl hf
  have hs := selectFeasibleVia_single collectedDirect (input := inputO7) rfl (by decide) hfo
    (by unfold missingObjectiveVia; rw [hfo]; rfl) rfl
  have hg := generateVia_eq_ok (hchk := check_of_selectedO7) rfl (Collected.of_ok collectDirect) hs
  obtain ⟨rest, hsup, -, -⟩ := h hg
  have hh := congrArg
    (fun l : List (Assurance.Requirement × List Assurance.Claim) => l.head?.map (·.1.claim)) hsup
  exact absurd hh (by decide)

end Evidentc.Realization.Trial7

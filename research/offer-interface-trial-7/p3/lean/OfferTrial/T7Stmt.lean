import Evidentc.Realization.FeasibleExamples
import Evidentc.Realization.Generate
import Evidentc.Realization.GenerateExamples

/-!
# Trial 7 at F (`49b2f42`): the statements, IS's inputs and the literal inputs

PREREGISTRATION.md, sections 5.1 and 5.4.1. The statements `Stmt*`, one for each listed theorem
a negation is written against, parameterized by the functions of that theorem's statement whose
value a mutant changes; `IS_*`, each statement at F's own functions, which IS
(`mains/T7Meta.lean rows`) compares with the type of the listed theorem; and the literal inputs
of the negations, all built from F's examples. It holds no proof of an outcome row, so the
readiness check of section 7.2 may elaborate it.

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evident.Computation.Quality (Metric TieRule)
open Evidentc.Realization.Selection (KeyOrder Facts Candidate Record Decision)
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.GenerateExamples

/-! ## The statements (section 5.1, column "Theorem(s) named"; section 5.4.1)

Each binder list repeats that of the listed theorem at F, in its order and with its binder
kinds; IS checks it (`IS_*` below). -/

/-- `decideFit_unknown` (`Range.lean`:223). -/
def StmtDU (F : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface},
    Cover need c → (s : Site) → FitDecision need c s) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface} {s : Site},
    c.accuracy.implies need.accuracy = true → need.sites s = true →
      F (.unknown : Cover need c) s = .unknown .domain

/-- `decideFit_fits_iff` (`Range.lean`:199). -/
def StmtDF (F : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface},
    Cover need c → (s : Site) → FitDecision need c s) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface}
    {cv : Cover need c} {s : Site},
    (∃ h, F cv s = .fits h) ↔
      (∃ hc, cv = .covered hc) ∧ c.accuracy.implies need.accuracy = true ∧
        need.sites s = true

/-- `coverCheck_covered` (`Range.lean`:150). -/
def StmtCC (F : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {c : Contract m need.interface},
    RangeForm need conv → DomainForm conv c → Cover need c) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {c : Contract m need.interface} {f : RangeForm need conv} {d : DomainForm conv c},
    intervalsSub f.intervals d.intervals = true → ∃ hc, F f d = .covered hc

/-- `Offer.plan?_some_iff` (`Offer.lean`:489). -/
def StmtPS (P : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, (o : Offer m need conv) → o.Member → Option (Plan m need)) :
    Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {o : Offer m need conv} {e : o.Member},
    (∃ p, P o e = some p) ↔ (∃ h, e.1.fit = .fits h) ∧ e.1.proof.isSome

/-- `Offer.asks_link` (`Offer.lean`:509): the code link `L` and the asks `A`. -/
def StmtAL
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (A : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
        List Assurance.Requirement) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv) (code : Code),
    L o req b code ∈ A o e req b code ∧
      (L o req b code).claim = codeLinkClaim ∧
      (L o req b code).subject = some (subject o.site code.print) ∧
      (L o req b code).required = req.evidence.toStatus ∧
      (L o req b code).domain = some (o.lowering.range b.intervals)

/-- `Offer.asks_eq` (`Offer.lean`:520): the code link `L` and the asks `A`. -/
def StmtAE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (A : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
        List Assurance.Requirement) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) (e : o.Member)
    (h : Fit need e.1.contract o.site) (pf : e.1.contract.Holds o.impl.impl) (req : Request)
    (b : Bounds need conv) (code : Code),
    A o e req b code =
      [L o req b code, (o.planOf e h pf).claimRequirement req o.lowering b code]

/-- `Offer.values_entry` (`Offer.lean`:529). Both functions of its statement that A8 changes are
parameters, as for `StmtAL`: the values `V` and the error bound `EB` (A8 changes `errorBound`,
which `values` calls). -/
def StmtVE (V : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, (o : Offer m need conv) → o.Fitting →
      List (Quality.Metric × Nat)) (EB : Accuracy → Nat) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) (e : o.Fitting),
    V o e = [(errorMetric, EB e.1.contract.accuracy)] ∧
      ∀ x v, e.1.contract.accuracy.Holds x v →
        v ≤ x + EB e.1.contract.accuracy ∧
          x ≤ v + EB e.1.contract.accuracy

/-- `KeyOrder.least_eq_some_iff` (`Select.lean`:631). -/
def StmtLS (L : ∀ {K : Type}, KeyOrder K → List K → Option K) : Prop :=
  ∀ {K : Type} {o : KeyOrder K} {l : List K} {n : K},
    L o l = some n ↔ n ∈ l ∧ ∀ m ∈ l, o.le n m = true

/-- `selectWith_duplicateKeys_iff` (`Select.lean`:1809). -/
def StmtDK (S : ∀ {K : Type} [DecidableEq K], KeyOrder K → Assurance.Profile →
    Quality.Requirement → List (Candidate K) → Record K) : Prop :=
  ∀ {K : Type} {o : KeyOrder K} [DecidableEq K] {q : Quality.Requirement}
    {p : Assurance.Profile} {ks : List (Candidate K)} {ns : List K},
    (S o p q ks).decision = .duplicateKeys ns ↔
      ¬ (ks.map (·.key)).Nodup ∧ ns = repeated (sortKeys o (ks.map (·.key)))

/-- `FeasibleOffer.check_of_valid` (`Feasible.lean`:422): the validity `V`. -/
def StmtCV (V : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, GenerationInput m need conv →
      FeasibleOffer m need conv → Prop) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {input : GenerationInput m need conv} {f : FeasibleOffer m need conv}, V input f →
    Plan.check input.request input.claims input.available f.plan f.offer.lowering
        input.range.bounds input.name = .ok f.code ∧
      (f.offer.linkRequirement input.request input.range.bounds f.code).Satisfied input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims

/-- `Offer.selectFeasible_ok` (`Feasible.lean`:1023-1037). The functions of its statement that O6
and O8′ change (through `Offer.feasibleProfile`) are parameters: the selection `sel`, the
feasible offers `fo`, the record `rec` and the drops `dr`. -/
def StmtSF
    (sel : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
      (input : GenerationInput m need conv), Collected input.offers →
        Except Offer.Refused (Offer.Selected m need conv))
    (fo : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      GenerationInput m need conv → List (FeasibleOffer m need conv))
    (rec : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      GenerationInput m need conv → Selection.Record CandidateId)
    (dr : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      GenerationInput m need conv → List (CandidateId × DropReason)) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {input : GenerationInput m need conv} {c : Collected input.offers}
    {s : Offer.Selected m need conv},
    sel input c = .ok s →
    s.chosen ∈ fo (input.withOffers c.offers) ∧ s.chosen.offer ∈ c.offers ∧
      s.record = rec (input.withOffers c.offers) ∧
      s.dropped = dr (input.withOffers c.offers) ∧
      ((∃ d, s.record.decision = .chosen s.chosen.offer.candidateId d ∧ s.tieRule = none) ∨
        (∃ ks, s.record.decision = .tieBroken s.chosen.offer.candidateId ks ∧
          s.tieRule = some .leastName)) ∧
      s.chosen.offer.fitting = [s.chosen.entry] ∧
      Plan.check input.request input.claims input.available s.chosen.plan s.chosen.offer.lowering
        input.range.bounds input.name = .ok s.chosen.code ∧
      (s.chosen.offer.linkRequirement input.request input.range.bounds s.chosen.code).Satisfied
        input.claims ∧
      ∀ r ∈ input.request.further, r.requirement.Satisfied input.claims

/-- `Offer.generate_own_support` (`Generate.lean`:1244-1258). O7 changes `Offer.feasibleProfile`,
which only the generation `gen` reads here, so `gen` is the parameter. -/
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

/-! ## The statements at F's own functions (compared by IS with the listed theorems) -/

def IS_DU : Prop := StmtDU decideFit
def IS_DF : Prop := StmtDF decideFit
def IS_CC : Prop := StmtCC coverCheck
def IS_PS : Prop := StmtPS Offer.plan?
def IS_AL : Prop := StmtAL Offer.linkRequirement Offer.asks
def IS_AE : Prop := StmtAE Offer.linkRequirement Offer.asks
def IS_VE : Prop := StmtVE Offer.values errorBound
def IS_LS : Prop := StmtLS Selection.KeyOrder.least
def IS_DK : Prop := StmtDK selectWith
def IS_CV : Prop := StmtCV FeasibleOffer.Valid
def IS_SI : Prop := Function.Injective siteCode
def IS_EI : Prop := Function.Injective CandidateId.encode
def IS_SF : Prop :=
  StmtSF Offer.selectFeasible Offer.feasibleOffers Offer.feasibleRecord Offer.dropped
def IS_GOS : Prop := StmtGOS Offer.generate

/-! ## The literal inputs (sections 5.1 and 5.4.1; all fixtures are F's examples) -/

/-- The cover of `smallRange` by `directDomain`. -/
theorem covSmall : ∀ a, needSmall.space a → direct.contract.domain a :=
  smallRange.covers directDomain (by decide)

/-- The one code of A5 to A7: a WGSL function `f` with no parameter that returns `0`. -/
def codeW : Code := .wgsl { name := "f", params := [], body := [], result := .lit 0 }

/-- A request at the level `tested`, with nothing further (A7). -/
def askTested : Request := { evidence := .tested, further := [] }

/-- The entry of `directTestedAt`, as a fitting entry (A8). -/
def testedFitting : directTestedAt.Fitting :=
  ⟨directTested, List.mem_singleton_self _, directRust_fits⟩

/-- The entry of `direct` in Rust, as a fitting entry (O6). -/
def rustFitting : (directAt .rust).Fitting :=
  ⟨directEntry .rust, List.mem_singleton_self _, directRust_fits⟩

/-- One candidate with the key `[0]`, listed twice in A12. -/
def dupCand : Candidate (List Nat) := { key := [0], subject := "a", values := [], claims := [] }

/-! ## The literal inputs of the B-own chain rows (`T7ChainDefs.lean`, `Neg/O6_SF.lean`, `Neg/O8_SF.lean`, `Neg/O7_GOS.lean`; section 5.4.1) -/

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

end Evidentc.Realization.Trial7

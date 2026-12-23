import OfferTrial.T7Stmt

/-!
# Trial 7 at F (`49b2f42`): the `specDef`s, the selectivity definitions, `StmtEq` and their literals

PREREGISTRATION.md, section 6.2 B5 (line 589), section 6.1 condition 5 (line 541) and section 6.4
(line 618). Each `*Spec` definition is written from the statements of `spec/SPEC.md` (`98e5ea9`,
SHA-256 `9fc5358e…4536`), cited by B-number, using F's types and none of the functions of
section 2 (it may use other functions of F, such as `RangeForm.covers`, `Offer.planOf` and
`Plan.claimRequirement`). Where the words of `SPEC.md` describe F's code exactly, the definition
has the same shape as F's; independence is then nominal (section 4.2).

Branches that no `Spec-T` reads are written as stated *fillers* and marked so: `SPEC.md` leaves
them "not stated" or a "reading", and section 6 has no rule for them, so their values are not
claims (p3/README.md, "Open").

This file holds definitions, propositions and literal inputs only. It imports no wrapper and
proves no outcome row, so readiness (section 7.2) may elaborate it. The theorems (`Spec-T`,
selectivity, "value differs", the `StmtEq` negations) are in `SpecT/`, `Sel/` and `Eq/`, one row per module.

The statements without a `specDef` (`StmtAL`, `StmtVE`, `StmtLS`, `StmtDK`, `StmtCV`, `StmtSF`,
`StmtGOS`, and the injectivity rows of A9 and A10) are open: README, "Open".

Nothing in this file had been elaborated when it was written (P3 elaborates nothing).
-/

-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxRecDepth 8192
-- TODO-P1c: set to 4 times the largest calibrated need, rounded up (DECISIONS.md item 6).
set_option maxHeartbeats 400000

namespace Evidentc.Realization.Trial7

open Evidentc Evident.Computation Evident.Verification
open Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples

section
variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-! ## `specDef`s -/

/-- The cover from the interval forms. B6, B7: `covered` when the range's intervals are a
sub-domain of the domain's (the sub-domain test is `intervalsSub`, the relation the statement of
`coverCheck_covered` names; B20 leaves lists of different lengths open). Otherwise `unknown`:
B8 states `notCovered` only under a necessary condition; the sufficiency B8a is a reading and is
not implemented (filler, read by no `Spec-T`). -/
def coverCheckSpec {c : Contract m need.interface} (f : RangeForm need conv)
    (d : DomainForm conv c) : Cover need c :=
  match h : intervalsSub f.intervals d.intervals with
  | true => .covered (f.covers d h)
  | false => .unknown

/-- The fit decision. B10: `fits` exactly when the cover is `covered`, the accuracy implies the
need's and the site is admitted. B11: an `unknown` cover with the accuracy and site holding gives
`unknown .domain`. Fillers (no `Spec-T` reads which non-`fits` value they give): a `notCovered`
cover gives `unfit .domain` (B13, a reading); the reasons `.accuracy` and `.site` are the
preregistration's names (B17: not stated); the accuracy is tested before the site (B18: not
stated). -/
def decideFitSpec {c : Contract m need.interface} (cv : Cover need c) (s : Site) :
    FitDecision need c s :=
  if ha : c.accuracy.implies need.accuracy = true then
    if hs : need.sites s = true then
      match cv with
      | .covered h => .fits ⟨h, ha, hs⟩
      | .notCovered h => .unfit .domain fun f => h f.covers
      | .unknown => .unknown .domain
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

/-- The plan of an entry. B21: a plan exactly when the proof is there and the decision is
`fits`; B24: built from the fit proof. The plan is the offer's implementation with the entry's
contract at the offer's site (`Offer.planOf`, not a function of section 2). -/
def planSpec (o : Offer m need conv) (e : o.Member) : Option (Plan m need) :=
  match e.1.fit, e.1.proof with
  | .fits h, some ⟨pf⟩ => some (o.planOf e h pf)
  | _, _ => none

open Classical in
/-- The asks of an entry, given the code link `L`, whose claim id, subject and range are not
stated (B28), so it is a parameter. B26: the link is always asked; B29: the other requirement is
the plan's claim requirement for the entry. Filler: with no fit or no holding contract, nothing
besides the link (B37: not stated). -/
noncomputable def asksSpec
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  L o req b code ::
    (if hp : Fit need e.1.contract o.site ∧ e.1.contract.Holds o.impl.impl then
      [(o.planOf e hp.1 hp.2).claimRequirement req o.lowering b code]
    else [])

/-! ## Selectivity definitions: each differs from its `specDef` in a branch its statement does
not constrain -/

/-- `decideFitSpec` with a `notCovered` cover giving `unknown .domain`. -/
def decideFitSel {c : Contract m need.interface} (cv : Cover need c) (s : Site) :
    FitDecision need c s :=
  if ha : c.accuracy.implies need.accuracy = true then
    if hs : need.sites s = true then
      match cv with
      | .covered h => .fits ⟨h, ha, hs⟩
      | .notCovered _ => .unknown .domain
      | .unknown => .unknown .domain
    else .unfit .site fun f => hs f.site
  else .unfit .accuracy fun f => ha f.accuracy

open Classical in
/-- `coverCheckSpec`, except that a failed interval test gives `covered` whenever the domain does
cover the range (decided classically). -/
noncomputable def coverCheckSel {c : Contract m need.interface} (f : RangeForm need conv)
    (d : DomainForm conv c) : Cover need c :=
  if h : intervalsSub f.intervals d.intervals = true then .covered (f.covers d h)
  else if hc : ∀ a, need.space a → c.domain a then .covered hc else .unknown

/-- `planSpec` with the plan's claim id replaced by `"sel"`. -/
def planSel (o : Offer m need conv) (e : o.Member) : Option (Plan m need) :=
  match e.1.fit, e.1.proof with
  | .fits h, some ⟨pf⟩ => some { o.planOf e h pf with claim := "sel" }
  | _, _ => none

open Classical in
/-- `asksSpec` with the link asked twice when there is no fit or no holding contract. -/
noncomputable def asksSel
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv)
    (code : Code) : List Assurance.Requirement :=
  L o req b code ::
    (if hp : Fit need e.1.contract o.site ∧ e.1.contract.Holds o.impl.impl then
      [(o.planOf e hp.1 hp.2).claimRequirement req o.lowering b code]
    else [L o req b code])

end

/-! ## Literal inputs of the "value differs" theorems -/

/-- A refuted cover: the word `613566757` is in `needFull`'s range and outside `direct`'s domain
(F's `RangeExamples.full_refuted` uses the same witness). -/
def cvRefuted : Cover needFull direct.contract :=
  Cover.refute (need := needFull) (c := direct.contract) (a := 613566757)
    (show 613566757 < 2 ^ 32 by decide) (show ¬ 7 * 613566757 < 2 ^ 32 by decide)

/-- A domain form for `split` that is sound but narrower than its domain: only the word `0`. -/
def narrowDomain : DomainForm wordConvention split.contract where
  intervals := [⟨0, 0⟩]
  sound := fun x _ => show x.toNat < 2 ^ 32 from x.isLt

/-! ## The negative control of selectivity (section 6.4): "the definition equals the
specification" is false for each selectivity definition -/

def StmtEqFit (F : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {c : Contract m need.interface}, Cover need c → (s : Site) → FitDecision need c s) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {c : Contract m need.interface}
    (cv : Cover need c) (s : Site), F cv s = decideFitSpec cv s

def StmtEqCover (F : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface} {c : Contract m need.interface},
    RangeForm need conv → DomainForm conv c → Cover need c) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    {c : Contract m need.interface} (f : RangeForm need conv) (d : DomainForm conv c),
    F f d = coverCheckSpec f d

def StmtEqPlan (P : ∀ {α : Type} {m : α → Nat} {need : Need Site α}
    {conv : Convention need.interface}, (o : Offer m need conv) → o.Member → Option (Plan m need)) :
    Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) (e : o.Member), P o e = planSpec o e

def StmtEqAsks
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement)
    (A : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      (o : Offer m need conv) → o.Member → Request → Bounds need conv → Code →
        List Assurance.Requirement) : Prop :=
  ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
    (o : Offer m need conv) (e : o.Member) (req : Request) (b : Bounds need conv) (code : Code),
    A o e req b code = asksSpec L o e req b code

end Evidentc.Realization.Trial7

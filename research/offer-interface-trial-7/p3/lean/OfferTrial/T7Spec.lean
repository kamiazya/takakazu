import OfferTrial.T7Stmt

/-!
# Trial 7 at F (`49b2f42`): `specDef`, `Spec-T`, selectivity and `StmtEq`

PREREGISTRATION.md, section 6.2 B5 (line 589), section 6.1 condition 5 (line 541) and section 6.4
(line 618). Each `*Spec` definition is written from the statements of `spec/SPEC.md` (`98e5ea9`,
SHA-256 `9fc5358e…4536`), cited by B-number, using F's types and none of the functions of
section 2 (it may use other functions of F, such as `RangeForm.covers`, `Offer.planOf` and
`Plan.claimRequirement`). Where the words of `SPEC.md` describe F's code exactly, the definition
has the same shape as F's; independence is then nominal (section 4.2).

Branches that no `Spec-T` reads are written as stated *fillers* and marked so: `SPEC.md` leaves
them "not stated" or a "reading", and section 6 has no rule for them, so their values are not
claims (p3/README.md, "Open"). `Spec_*` are checked by SC (`mains/T7Meta.lean spec`).

The rows of `Stmt*` not covered here (`StmtAL`, `StmtVE`, `StmtLS`, `StmtDK`, `StmtCV`, and the
injectivity rows of A9 and A10) are open: README, "Open", item 2.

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

/-! ## Soundness rows `Spec-T` (B5) -/

theorem Spec_DU : StmtDU decideFitSpec := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSpec
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

theorem Spec_DF : StmtDF decideFitSpec := by
  intro α m need c cv s
  try dsimp only
  unfold decideFitSpec
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

theorem Spec_CC : StmtCC coverCheckSpec := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSpec
  split
  · rfl
  · next h' => rw [h] at h'; cases h'

theorem Spec_PS : StmtPS planSpec := by
  intro α m need conv o e
  try dsimp only
  constructor
  · rintro ⟨p, hq⟩
    unfold planSpec at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨o.planOf e h pf, ?_⟩
    unfold planSpec
    rw [hf, hpr]

/-- For every code link `L` (B28 leaves its content open). -/
theorem Spec_AE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement) :
    StmtAE L (asksSpec L) := by
  intro α m need conv o e h pf req b code
  try dsimp only
  unfold asksSpec
  rw [dif_pos (And.intro h pf)]

/-! ## Selectivity theorems (condition 5): the property holds for a definition whose value
differs from the `specDef` -/

theorem Sel_DU : StmtDU decideFitSel := by
  intro α m need c s ha hs
  try dsimp only
  unfold decideFitSel
  rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hs)]

theorem Sel_DF : StmtDF decideFitSel := by
  intro α m need c cv s
  try dsimp only
  unfold decideFitSel
  split
  · next ha =>
    split
    · next hs =>
      cases cv with
      | covered h =>
        exact ⟨fun _ => ⟨⟨h, rfl⟩, ha, hs⟩, fun _ => ⟨⟨h, ha, hs⟩, rfl⟩⟩
      | notCovered h =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
      | unknown =>
        refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨⟨_, he⟩, _⟩ => ?_⟩ <;> cases he
    · next hs =>
      refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, _, h⟩ => absurd h hs⟩
      cases he
  · next ha =>
    refine ⟨fun ⟨_, he⟩ => ?_, fun ⟨_, h, _⟩ => absurd h ha⟩
    cases he

theorem Sel_CC : StmtCC coverCheckSel := by
  intro α m need conv c f d h
  try dsimp only
  refine ⟨f.covers d h, ?_⟩
  unfold coverCheckSel
  rw [dif_pos h]

theorem Sel_PS : StmtPS planSel := by
  intro α m need conv o e
  try dsimp only
  constructor
  · rintro ⟨p, hq⟩
    unfold planSel at hq
    rcases hf : e.1.fit with h | ⟨why, h⟩ | why <;> rcases hpr : e.1.proof with _ | ⟨pf⟩ <;>
      simp only [hf, hpr] at hq <;> first | exact ⟨⟨h, rfl⟩, rfl⟩ | cases hq
  · rintro ⟨⟨h, hf⟩, hs⟩
    obtain ⟨⟨pf⟩, hpr⟩ := Option.isSome_iff_exists.1 hs
    refine ⟨{ o.planOf e h pf with claim := "sel" }, ?_⟩
    unfold planSel
    rw [hf, hpr]

theorem Sel_AE
    (L : ∀ {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface},
      Offer m need conv → Request → Bounds need conv → Code → Assurance.Requirement) :
    StmtAE L (asksSel L) := by
  intro α m need conv o e h pf req b code
  try dsimp only
  unfold asksSel
  rw [dif_pos (And.intro h pf)]

/-! ## The "value differs" theorems, on literal inputs -/

/-- A refuted cover: the word `613566757` is in `needFull`'s range and outside `direct`'s domain
(F's `RangeExamples.full_refuted` uses the same witness). -/
def cvRefuted : Cover needFull direct.contract :=
  Cover.refute (need := needFull) (c := direct.contract) (a := 613566757)
    (show 613566757 < 2 ^ 32 by decide) (show ¬ 7 * 613566757 < 2 ^ 32 by decide)

/-- A domain form for `split` that is sound but narrower than its domain: only the word `0`. -/
def narrowDomain : DomainForm wordConvention split.contract where
  intervals := [⟨0, 0⟩]
  sound := fun x _ => show x.toNat < 2 ^ 32 from x.isLt

theorem Sel_DF_differs : decideFitSel cvRefuted .rust ≠ decideFitSpec cvRefuted .rust :=
  fun e => by
    have h1 : decideFitSel cvRefuted .rust = .unknown .domain := rfl
    obtain ⟨_, h2⟩ : ∃ h, decideFitSpec cvRefuted .rust = .unfit .domain h := ⟨_, rfl⟩
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem Sel_CC_differs : coverCheckSel smallRange narrowDomain ≠ coverCheckSpec smallRange narrowDomain :=
  fun e => by
    have hn : ¬ intervalsSub smallRange.intervals narrowDomain.intervals = true := by decide
    have hc : ∀ a, needSmall.space a → split.contract.domain a :=
      fun a (h : a < 65536) => show a < 2 ^ 32 by omega
    have h1 : coverCheckSel smallRange narrowDomain = .covered hc := by
      unfold coverCheckSel
      rw [dif_neg hn, dif_pos hc]
    have h2 : coverCheckSpec smallRange narrowDomain = .unknown := rfl
    exact absurd (h1.symm.trans (e.trans h2)) (fun e' => by cases e')

theorem Sel_PS_differs : planSel (directAt .rust) (directMember .rust) ≠
    planSpec (directAt .rust) (directMember .rust) := fun e =>
  absurd (congrArg (Option.map Plan.claim) e) (by decide)

theorem Sel_AE_differs :
    asksSel Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW ≠
      asksSpec Offer.linkRequirement (directAt .wgsl) (directMember .wgsl) askProven boundsSmall
        codeW := by
  have hn : ¬ (Fit needSmall (directMember .wgsl).1.contract (directAt .wgsl).site ∧
      (directMember .wgsl).1.contract.Holds (directAt .wgsl).impl.impl) :=
    fun hp => absurd hp.1.site (by decide)
  unfold asksSel asksSpec
  simp only [dif_neg hn]
  intro e
  exact absurd (congrArg List.length e) (by decide)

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

theorem NStmtEq_Fit : ¬ StmtEqFit decideFitSel := fun h => Sel_DF_differs (h cvRefuted .rust)

theorem NStmtEq_Cover : ¬ StmtEqCover coverCheckSel := fun h =>
  Sel_CC_differs (h smallRange narrowDomain)

theorem NStmtEq_Plan : ¬ StmtEqPlan planSel := fun h =>
  Sel_PS_differs (h (directAt .rust) (directMember .rust))

theorem NStmtEq_Asks : ¬ StmtEqAsks Offer.linkRequirement (asksSel Offer.linkRequirement) :=
  fun h => Sel_AE_differs (h (directAt .wgsl) (directMember .wgsl) askProven boundsSmall codeW)

end Evidentc.Realization.Trial7

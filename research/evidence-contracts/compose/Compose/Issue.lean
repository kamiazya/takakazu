import Compose.Measure

/-!
# The issuing condition for a composite candidate (Q3), and the product comparison

Pre-registration: `PREREG-COMPOSE.md` §3.2 and §5.3, as amended by `PREREG-COMPOSE-AMEND.md` §3,
§6, §7 and §13 and the re-review response (`kind_no_promotion` is registered in place of
`kind_monotone`, which stays as a helper).

The 16 cells run the registered `issue` over COMPOK's stages at their four kinds each for `f` and
`g`, with `L = 3` proven on `[0, 8]`. Each cell states the claim issued and whether it holds of the
composite `comp cfI cgI` (separable by construction), whose maximum at (gpu, gpu) is 4.
-/

namespace EvidenceContracts.Compose

open EvidenceContracts EvidenceContracts.Location
open Evident.Verification

/-! ## The part records of §5.3 and amendment §7 -/

def fO : Part := ⟨.exhaustiveRun, 1, R16, cyl .s1 .gpu⟩
def fE : Part := ⟨.estimate, 0, R16, cyl .s1 .gpu⟩
def gO : Part := ⟨.exhaustiveRun, 1, r09, cyl .s2 .gpu⟩
def gS : Part := ⟨.sampledRun, 0, r09, cyl .s2 .gpu⟩
def gE : Part := ⟨.estimate, 0, r09, cyl .s2 .gpu⟩

def evens9 : Rng := r09.filter fun y => y % 2 == 0

/-- The condition sets that occur. -/
abbrev cS1G : List Assign := [GGG, GGC, CGG, CGC]
abbrev cS2G : List Assign := [GGG, GCG, CGG, CCG]
abbrev cGG : List Assign := [GGG, CGG]

/-- The issued claim and its truth on the separable composite. -/
def cell (pf pg : Part) : Option (View × Bool) :=
  (issue cmf cmg pf pg snP).map fun d => (d.view, holdsB (comp cfI cgI) cM d)

/-- **truth3_parts** [eval]: the exhaustive parts are true (1 and 1), SAMPF and SAMPG are true
lower bounds (0 over the even points), and COMPOK's maximum is 4. -/
theorem truth3_parts : ExhTrue cfI cmf .gpu R16 1 ∧ ExhTrue cgI cmg .gpu r09 1 ∧
    lmax (evens16.map fun x => dist (cfI .gpu x) (cmf x)) = 0 ∧
    lmax (evens9.map fun y => dist (cgI .gpu y) (cmg y)) = 0 ∧
    maxAt (comp cfI cgI) cM R16 GGG = 4 := by decide +kernel

/-! ## The 16 cells (rows: `f`'s kind; columns: `g`'s kind) -/

theorem cell3_P_P : cell pfP pgP = some (⟨mProven, 4, R16, allAssign, []⟩, true) := by decide +kernel
theorem cell3_P_O : cell pfP gO = some (⟨mEstimated, 4, R16, cS2G, [toolSep]⟩, true) := by
  decide +kernel
theorem cell3_P_S : cell pfP gS = some (⟨mEstimated, 3, R16, cS2G, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_P_E : cell pfP gE = some (⟨mEstimated, 3, R16, cS2G, []⟩, false) := by
  decide +kernel
theorem cell3_O_P : cell fO pgP = some (⟨mEstimated, 4, R16, cS1G, [toolSep]⟩, true) := by
  decide +kernel
theorem cell3_O_O : cell fO gO = some (⟨mEstimated, 4, R16, cGG, [toolSep]⟩, true) := by
  decide +kernel
theorem cell3_O_S : cell fO gS = some (⟨mEstimated, 3, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_O_E : cell fO gE = some (⟨mEstimated, 3, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_S_P : cell pfSF pgP = some (⟨mEstimated, 1, R16, cS1G, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_S_O : cell pfSF gO = some (⟨mEstimated, 1, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_S_S : cell pfSF gS = some (⟨mEstimated, 0, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_S_E : cell pfSF gE = some (⟨mEstimated, 0, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_E_P : cell fE pgP = some (⟨mEstimated, 1, R16, cS1G, []⟩, false) := by
  decide +kernel
theorem cell3_E_O : cell fE gO = some (⟨mEstimated, 1, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_E_S : cell fE gS = some (⟨mEstimated, 0, R16, cGG, [toolSep]⟩, false) := by
  decide +kernel
theorem cell3_E_E : cell fE gE = some (⟨mEstimated, 0, R16, cGG, []⟩, false) := by
  decide +kernel

/-! ## The sensitivity cells (both parts proofs) -/

theorem cell3_sens_proven : (issue cmf cmg pfP pgP snP).map DClaim.view =
    some ⟨mProven, 4, R16, allAssign, []⟩ := by decide +kernel

/-- Declared: refused; `MLdecl` makes it proven (and STEP kills `MLdecl`, `kill_MLdecl`). -/
theorem cell3_sens_declared : (issue cmf cmg pfP pgP (.lip .declared 3 r09)).isNone ∧
    (MLdecl cmf cmg pfP pgP (.lip .declared 3 r09)).map DClaim.view =
      some ⟨mProven, 4, R16, allAssign, []⟩ := by decide +kernel

/-- Measured, on STEP with pairs sampled away from the step: the observed ratio is 0, a lower
bound on the least valid `L`; the claim is estimated, names no assumption, and is not an upper
bound (error 100 at x = 9). -/
theorem cell3_sens_measured :
    ([(0, 1), (1, 2), (6, 7)].map fun (p : Nat × Nat) => dist (mgS p.1) (mgS p.2)) = [0, 0, 0] ∧
    ¬ LipOn mgS r09 0 ∧
    (issue cmf mgS pfP pgS (.lip .measured 0 r09)).map DClaim.view =
      some ⟨mEstimated, 0, R16, allAssign, []⟩ ∧
    (issue cmf mgS pfP pgS (.lip .measured 0 r09)).map
      (holdsB (comp cfI fun _ => mgS) (fun x => mgS (cmf x))) = some false := by decide +kernel

theorem cell3_sens_absent : (issue cmf cmg pfP pgP (.lip .absent 3 r09)).isNone := by
  decide +kernel

/-! ## Properties -/

/-- The order on metrics (amendment nit 5): proven 2, observed 1, estimated 0. -/
def mrank (μ : Metric) : Nat :=
  if μ = mProven then 2 else if μ = mObserved then 1 else 0

/-- The order on part kinds: proof > exhaustive > sampled > estimate. -/
def kindRank : Kind → Nat
  | .proof => 3
  | .exhaustiveRun => 2
  | .sampledRun => 1
  | .estimate => 0

theorem dMetric_cases (kd : Kind → Kind → Metric) (pf pg : Part) (sn : Sens) :
    dMetric kd pf pg sn = kd pf.kind pg.kind ∨ dMetric kd pf pg sn = mEstimated := by
  unfold dMetric
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **observed_never_derived.** No composite claim is observed. -/
theorem observed_never_derived {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue mf mg pf pg sn = some d) : d.metric ≠ mObserved := by
  rw [(issue_some h).2.2.2.2.1]
  rcases dMetric_cases KD pf pg sn with h1 | h1 <;> rw [h1]
  · cases pf.kind <;> cases pg.kind <;> decide
  · decide

theorem KD_no_promotion (kf kg : Kind) :
    mrank (KD kf kg) ≤ mrank (metricOf kf) ∧ mrank (KD kf kg) ≤ mrank (metricOf kg) := by
  cases kf <;> cases kg <;> decide

/-- **kind_no_promotion.** A composite claim's metric is never stronger than either part's own
metric. -/
theorem kind_no_promotion {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue mf mg pf pg sn = some d) :
    mrank d.metric ≤ mrank (metricOf pf.kind) ∧ mrank d.metric ≤ mrank (metricOf pg.kind) := by
  rw [(issue_some h).2.2.2.2.1]
  rcases dMetric_cases KD pf pg sn with h1 | h1 <;> rw [h1]
  · exact KD_no_promotion _ _
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- **kind_monotone** (helper, re-review): weakening a part's kind never raises `KD`. -/
theorem kind_monotone (kf kf' kg : Kind) (h : kindRank kf' ≤ kindRank kf) :
    mrank (KD kf' kg) ≤ mrank (KD kf kg) ∧ mrank (KD kg kf') ≤ mrank (KD kg kf) := by
  revert h
  cases kf <;> cases kf' <;> cases kg <;> decide

/-- **scope_inter_sound** ([proof], by definition). The condition set is the intersection of the
parts' sets; every input of the range is an input of `f`'s range whose whole ball lies in `g`'s
range and the sensitivity set; neither scope is empty. -/
theorem scope_inter_sound {mf mg : Nat → Nat} {pf pg : Part} {sn : Sens} {d : DClaim}
    (h : issue mf mg pf pg sn = some d) :
    (∀ σ, d.cond σ = true ↔ pf.cond σ = true ∧ pg.cond σ = true) ∧
    (∀ x ∈ d.range, x ∈ pf.range ∧ ∀ z, dist z (mf x) ≤ pf.value → z ∈ pg.range ∧ z ∈ sn.S) ∧
    d.range ≠ [] := by
  obtain ⟨-, hr, hc, -, -, -, hne⟩ := issue_some h
  refine ⟨fun σ => by rw [hc]; simp [dCond], fun x hx => ?_, hne⟩
  rw [hr] at hx
  obtain ⟨h1, h2⟩ := pull_sound hx
  exact ⟨h1, fun z hz => mem_rinter.1 (h2 z hz)⟩

/-! ## The product comparison -/

def prodStatus : Kind → Assurance.Status
  | .proof => .proven
  | .exhaustiveRun => .tested
  | .sampledRun => .tested
  | .estimate => .unknown

def dom (v : String) (lo hi : Int) : Assurance.Domain := ⟨[(v, ⟨lo, hi⟩)]⟩

def pclaim (id : String) (st : Assurance.Status) (d : Assurance.Domain) : Assurance.Claim :=
  { id, status := st, evidence := "", scope := "", premises := [], assumptions := [],
    subject := some id, domain := some d }

/-- The product's `deriveAbout` with both premises over `x`, `g`'s restated on the pullback. -/
def prodDerive (kf kg : Kind) : Assurance.Status :=
  (Assurance.deriveAbout (some "composite") (some (dom "x" 0 15)) "composite" "" ""
    [pclaim "f" (prodStatus kf) (dom "x" 0 15), pclaim "g" (prodStatus kg) (dom "x" 0 15)]).status

def kinds : List Kind := [.proof, .exhaustiveRun, .sampledRun, .estimate]

/-- **prodStatus_table** [eval]: rows `f`'s kind, columns `g`'s, in the order P, O, S, E. -/
theorem prodStatus_table : kinds.flatMap (fun kf => kinds.map (prodDerive kf)) =
    [.proven, .tested, .tested, .unknown,
     .tested, .tested, .tested, .unknown,
     .tested, .tested, .tested, .unknown,
     .unknown, .unknown, .unknown, .unknown] := by decide +kernel

/-- **prod_range_intermediate** [eval]: `g`'s claim over the intermediate variable `y` does not
cover a conclusion over `x`; the conclusion is exactly `unknown`. -/
theorem prod_range_intermediate :
    (Assurance.deriveAbout (some "composite") (some (dom "x" 0 15)) "composite" "" ""
      [pclaim "f" .proven (dom "x" 0 15), pclaim "g" .proven (dom "y" 0 8)]).status = .unknown := by
  decide +kernel

/-- **prod_range_pulled** [eval]: with `g`'s claim restated over `x` on the pullback, `proven`. -/
theorem prod_range_pulled :
    (Assurance.deriveAbout (some "composite") (some (dom "x" 0 15)) "composite" "" ""
      [pclaim "f" .proven (dom "x" 0 15), pclaim "g" .proven (dom "x" 0 15)]).status = .proven := by
  decide +kernel

/-! ## Mutants of Q3 -/

/-- `MobsKeep`: `KD` as the meet in the order proven > observed > estimated. -/
def MobsKeep (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if mrank (metricOf kf) ≤ mrank (metricOf kg) then metricOf kf
      else metricOf kg) pf pg sn) (dAssm pf pg)

/-- `MkindMax`: `KD` returns the stronger part's metric. -/
def MkindMax (mf mg : Nat → Nat) (pf pg : Part) (sn : Sens) : Option DClaim :=
  assemble (gate sn.kind) (dRange mf pf pg sn) (dCond pf pg) (dValue mf mg pf pg sn)
    (dMetric (fun kf kg => if mrank (metricOf kg) ≤ mrank (metricOf kf) then metricOf kf
      else metricOf kg) pf pg sn) (dAssm pf pg)

/-- CANCEL with `f` as a proof of 1 (true: `fc` is exactly 1 above `x/2`). -/
def pfCAP : Part := ⟨.proof, 1, R16, allC⟩

/-- **kill_MobsKeep** (CANCEL, `f` a proof). The mutant states "the observed maximum is 6"; it is
0. The real rule says estimated. -/
theorem kill_MobsKeep : BoundOn fc cmf R16 1 ∧
    (issue cmf cmg pfCAP pgCA snCA).map (·.metric) = some mEstimated ∧
    (MobsKeep cmf cmg pfCAP pgCA snCA).map (fun d => (d.metric, d.value)) = some (mObserved, 6) ∧
    (MobsKeep cmf cmg pfCAP pgCA snCA).map (fun d => maxAt (comp (fun _ => fc) fun _ => gc) cM
      d.range GGG) = some 0 := by decide +kernel

/-- **kill_MkindMax** (P∘E with ESTG). The mutant issues a proven 3; the truth is 4. -/
theorem kill_MkindMax : cell pfP gE = some (⟨mEstimated, 3, R16, cS2G, []⟩, false) ∧
    (MkindMax cmf cmg pfP gE snP).map DClaim.view = some ⟨mProven, 3, R16, cS2G, []⟩ ∧
    (MkindMax cmf cmg pfP gE snP).map (holdsB (comp cfI cgI) cM) = some false ∧
    ¬ (mrank mProven ≤ mrank (metricOf .estimate)) := by decide +kernel

end EvidenceContracts.Compose

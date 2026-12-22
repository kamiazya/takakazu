import S2Set.ErrorDef

/-!
# Controls (PREREG-S2SET §5 and the amendment's §9) and mutants (§6)

Every selection-level prediction is an exact exclusion list (re-review R3). The product's
`exclusions` reports the hard exclusions (`missing`, `violates`) when there are any, and the
assurance exclusion only otherwise, so an exact list says which step decided.

KENV-S2 is a product limit: an observed value whose claim names an environment is excluded by
the assurance step even when the use allows the environment. Every relational run record names
its environment, so no relational run value is selected (`N9_kenv`, on the fixtures).

The uses of N1, N2 and N8 allow `env:a` and `env:b` (re-review R1), and each states that the
inherited `envSub` row passes, so only the deployment row decides.
-/

namespace EvidenceContracts.S2Set

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples EvidenceContracts

theorem rtied_one {S : RContract scale W → Prop} {e : REvidG S} {h : RHandle W}
    {c : Convention W} (hh : e.contract.handle = h) (hc : e.contract.conv = c) :
    ∀ e' ∈ [e], e'.contract.handle = h ∧ e'.contract.conv = c := by
  intro e' he'
  rw [List.mem_singleton.1 he']
  exact ⟨hh, hc⟩

/-! ## Asks -/

/-- `[0, 65535]`, allowing `env:a` and `env:b`, deployed on `d`. -/
def askAB (d : Option String) : RSelAsk Nat :=
  { toSelAsk := ⟨needSmall, wordConvention, boundsSmall, ["x"], ["env:a", "env:b"]⟩,
    deployEnv := d }

/-- `[0, 65535]`, no environment allowed, no deployment. -/
def askSmall : RSelAsk Nat :=
  { toSelAsk := ⟨needSmall, wordConvention, boundsSmall, ["x"], []⟩, deployEnv := none }

/-! ## Candidates over `bothRel` -/

def vDown : RValued scale W := ⟨"down", bothRel, wordConvention, [downRun], rtied_one rfl rfl⟩
def vUp : RValued scale W := ⟨"up", bothRel, wordConvention, [upRun], rtied_one rfl rfl⟩
def vP1 : RValued scale W := ⟨"proof1", bothRel, wordConvention, [bothProof1], rtied_one rfl rfl⟩
def vEst : RValued scale W := ⟨"est", bothRel, wordConvention, [bothEst], rtied_one rfl rfl⟩

def vN8 : RValued scale W where
  name := "twoOnA"
  handle := bothRel
  conv := wordConvention
  evidence := [downRunA, upRunA]
  tied := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩

def cDownA : RForAsk scale (askAB (some "env:a")) := ⟨vDown, rfl⟩
def cDownB : RForAsk scale (askAB (some "env:b")) := ⟨vDown, rfl⟩
def cUpB : RForAsk scale (askAB (some "env:b")) := ⟨vUp, rfl⟩
def cN8 : RForAsk scale (askAB (some "env:a")) := ⟨vN8, rfl⟩
def cP1 : RForAsk scale askSmall := ⟨vP1, rfl⟩
def cEst : RForAsk scale askSmall := ⟨vEst, rfl⟩

/-- The assurance requirement that a `bothRel` run record's claim fails (KENV-S2). -/
def testedReq (id : String) : Assurance.Requirement :=
  { claim := id, required := .tested, subject := some "scale.both",
    domain := some (rangeOf ["x"] [⟨0, 65535⟩]) }

/-! ## Negative controls -/

/-- **N1.** The env:a floor record under a proven bound 0: served (its observed value is 0), and
excluded as missing a proven value. -/
theorem N1_proven :
    vDown.values (askAB (some "env:a")).use = [(maxErrorObserved, 0)] ∧
    envSub downRun.contract.env (askAB (some "env:a")).allowed = true ∧
    selectForR (askAB (some "env:a")) (bound maxErrorProven' 0) cDownA =
      [.missing maxErrorProven'] := by
  decide +kernel

/-- **N2.** The same record for an env:b deployment: the `envSub` row passes, the deployment row
refuses it, so no value, and the selection reports the observed value missing. -/
theorem N2_crossEnv :
    vDown.values (askAB (some "env:b")).use = [] ∧
    envSub downRun.contract.env (askAB (some "env:b")).allowed = true ∧
    selectForR (askAB (some "env:b")) (bound maxErrorObserved 0) cDownB =
      [.missing maxErrorObserved] := by
  decide +kernel

/-- **N2s [eval of a design argument].** Today's `usable`, on the record's pick, serves it to a
use that allows `[env:a, env:b]`: the row is a subset check and cannot say "deployed on env:b". -/
theorem N2s_today :
    downRun.contract.env = ["env:a"] ∧
    usable (useOf 0 65535 ["env:a", "env:b"]) (REvidG.atPick downRun (by decide)) = true := by
  decide +kernel

/-- **N3.** Proof-kind exact evidence over `emptyRel` is unbuildable. -/
theorem N3_unbuildable :
    ¬ (cEmpty .exact).Nonempty ∧
    ∀ e : REvid scale W, e.contract = cEmpty .exact → e.kind ≠ .proof := by
  have h1 : ¬ (cEmpty .exact).Nonempty := fun h => by
    obtain ⟨_, hy⟩ := h (0 : BitVec 32) within_zero
    exact hy
  refine ⟨h1, fun e hc hk => h1 ?_⟩
  have := (e.sound hk).2
  rw [hc] at this
  exact this

/-- **N4.** Proof-kind exact evidence over `bothRel` is unbuildable; `within 1` is built. -/
theorem N4_unbuildable :
    ¬ (cBoth .exact).Holds ∧
    (∀ e : REvid scale W, e.contract = cBoth .exact → e.kind ≠ .proof) ∧
    bothProof1.kind = .proof ∧ bothProof1.contract = cBoth (.within 1) := by
  refine ⟨cBoth_exact_not_holds [], fun e hc hk => cBoth_exact_not_holds [] ?_, rfl, rfl⟩
  have := (e.sound hk).1
  rw [hc] at this
  exact this

/-- **N5.** An estimate of tolerance 0 is excluded under an observed and under a proven bound. -/
theorem N5_estimate :
    vEst.values askSmall.use = [(maxErrorEstimated, 0)] ∧
    selectForR askSmall (bound maxErrorObserved 0) cEst = [.missing maxErrorObserved] ∧
    selectForR askSmall (bound maxErrorProven' 0) cEst = [.missing maxErrorProven'] := by
  decide +kernel

/-- **N8, today's aggregation.** S2's `valueFor` (the minimum) over the two env:a records gives
an observed 0, while env:a can return the ceiling result: Q2 = no for today's `valueFor`. -/
theorem N8_today_min :
    valueFor maxErrorObserved
        [REvidG.atPick downRunA (by decide), REvidG.atPick upRunA (by decide)] =
      [(maxErrorObserved, 0)] := by
  decide +kernel

/-- **N8, the registered fix.** The maximum over the served env:a records is 1, so the selection
reports a violation of the bound 0 (a hard exclusion). Both records pass the `envSub` row. -/
theorem N8_max :
    vN8.values (askAB (some "env:a")).use = [(maxErrorObserved, 1)] ∧
    envSub downRunA.contract.env (askAB (some "env:a")).allowed = true ∧
    envSub upRunA.contract.env (askAB (some "env:a")).allowed = true ∧
    selectForR (askAB (some "env:a")) (bound maxErrorObserved 0) cN8 =
      [.violates { metric := maxErrorObserved, limit := 0 } 1] := by
  decide +kernel

/-- **N9 (on the fixtures).** Every relational run value whose hard bound passes is excluded by
the assurance step (KENV-S2, a product limit), with the exact list. -/
theorem N9_kenv :
    selectForR (askAB (some "env:a")) (bound maxErrorObserved 0) cDownA =
      [.unmetAssurance [testedReq "scale.both.down"]] ∧
    selectForR (askAB (some "env:b")) (bound maxErrorObserved 1) cUpB =
      [.unmetAssurance [testedReq "scale.both.up"]] ∧
    selectForR (askAB (some "env:a")) (bound maxErrorObserved 1) cN8 =
      [.unmetAssurance [testedReq "scale.both.downA", testedReq "scale.both.upA"]] := by
  decide +kernel

/-! ## P1: a positive control for H1 -/

/-- At `x = 1` the ceiling result 1 is neither exact nor within 0 of `scale 1 = 0`. -/
theorem ceil_err_one :
    ¬ Accuracy.exact.Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat ∧
    ¬ (Accuracy.within 0).Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat := by
  constructor <;> (simp only [Accuracy.Holds]; decide)

theorem P1_values : (maxErrorProven', 1) ∈ cP1.candidate.values := by decide +kernel

theorem P1_selected : selectForR askSmall (bound maxErrorProven' 1) cP1 = [] := by decide +kernel

/-- `RForAsk.proven_sound` at `x = 1` for the ceiling result 1, where `scale 1 = 0`: the bound is
used on an input with two allowed results, and the error there is exactly 1. -/
theorem P1_ceil_at_1 :
    (Accuracy.within 1).Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat ∧
    ¬ Accuracy.exact.Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat ∧
    vP1.handle.allowed (1 : BitVec 32) (1 : BitVec 32) :=
  ⟨RForAsk.proven_sound cP1 P1_values (1 : BitVec 32)
      (show (1 : BitVec 32).toNat < 65536 by decide) (1 : BitVec 32) (.inr (by decide)),
    ceil_err_one.1, .inr (by decide)⟩

/-! ## Mutants -/

variable {α : Type} {m : α → Nat} {I : Interface α} {S : RContract m I → Prop}

/-- M1: some allowed result, instead of every one. -/
def RContract.HoldsSome (c : RContract m I) : Prop :=
  c.errorDef = .model ∧
    ∀ x, Within c.range (c.conv.args x) → ∃ y, c.handle.allowed x y ∧
      c.accuracy.Holds (m (I.readIn x)) (I.readOut y)

def soundM1 (c : RContract m I) : Prop := c.HoldsSome ∧ c.Nonempty

/-- M2: `sound` without `Nonempty`. -/
def soundM2 (c : RContract m I) : Prop := c.Holds

/-- M3: an exhaustive run gives a proven value. -/
def metricOfM3 : Kind → Quality.Metric
  | .exhaustiveRun => maxErrorProven'
  | k => metricOf k

/-- M6: an estimate gives an observed value. -/
def metricOfM6 : Kind → Quality.Metric
  | .estimate => maxErrorObserved
  | k => metricOf k

/-- M4: the run row is today's `envSub` alone (no deployment row). -/
def usableRM4 (u : RUse I) (e : REvidG S) : Bool :=
  decide (e.contract.errorDef = u.errorDef) && decide (e.contract.params = u.params) &&
    intervalsSub u.range e.contract.range && envSub e.contract.env u.env

/-- M5: the deployment row also for a function target. -/
def usableRM5 (u : RUse I) (e : REvidG S) : Bool :=
  usableRM4 u e &&
    (decide (e.kind = .proof) || decide (e.kind = .estimate) || envMatch e.runEnv u.deployEnv)

/-- M7: no error-definition row. -/
def usableRM7 (u : RUse I) (e : REvidG S) : Bool :=
  decide (e.contract.params = u.params) && intervalsSub u.range e.contract.range &&
    envSub e.contract.env u.env && deployRow u e

def bothExactM1 : REvidG (soundM1 (m := scale) (I := W)) :=
  rproofE (cBoth .exact) "scale.both.exactM1" rwfW
    ⟨⟨rfl, fun (x : BitVec 32) _ => ⟨floorW x, floor_allowed x, floorW_toNat x⟩⟩,
      fun (x : BitVec 32) _ => ⟨floorW x, floor_allowed x⟩⟩

def vM1 : RValuedG (soundM1 (m := scale) (I := W)) :=
  ⟨"bothM1", bothRel, wordConvention, [bothExactM1], rtied_one rfl rfl⟩

def cM1 : RForAskG (m := scale) askSmall soundM1 := ⟨vM1, rfl⟩

def emptyM2 : REvidG (soundM2 (m := scale) (I := W)) :=
  rproofE (cEmpty .exact) "scale.empty.exactM2" rwfW ⟨rfl, fun _ _ _ hy => hy.elim⟩

def vM2 : RValuedG (soundM2 (m := scale) (I := W)) :=
  ⟨"emptyM2", emptyRel, wordConvention, [emptyM2], rtied_one rfl rfl⟩

def cM2 : RForAskG (m := scale) askSmall soundM2 := ⟨vM2, rfl⟩

/-- **M1 killed by N4.** Under `HoldsSome`, exact evidence over `bothRel` is built and selected
under a proven bound 0, while the ceiling result at `x = 1` has error 1; under the real form it
is unbuildable. -/
theorem M1_unsound :
    vM1.values askSmall.use = [(maxErrorProven', 0)] ∧
    selectForR askSmall (bound maxErrorProven' 0) cM1 = [] ∧
    bothRel.allowed (1 : BitVec 32) (1 : BitVec 32) ∧
    ¬ (Accuracy.within 0).Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat ∧
    ¬ (cBoth .exact).Holds :=
  ⟨by decide +kernel, by decide +kernel, .inr (by decide), ceil_err_one.2,
    cBoth_exact_not_holds []⟩

/-- **M2 killed by N3.** Without `Nonempty`, exact evidence over `emptyRel` gives a proven 0 and
is selected, while an input of the need has no allowed result (the conclusion of
`RForAsk.nonempty` fails there); under the real form it is unbuildable. -/
theorem M2_vacuous :
    vM2.values askSmall.use = [(maxErrorProven', 0)] ∧
    selectForR askSmall (bound maxErrorProven' 0) cM2 = [] ∧
    (∃ x : BitVec 32, needSmall.space x.toNat ∧ ¬ ∃ y, emptyRel.allowed x y) ∧
    ¬ (cEmpty .exact).Nonempty :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨0, show (0 : BitVec 32).toNat < 65536 by decide, fun ⟨_, hy⟩ => hy⟩, N3_unbuildable.1⟩

/-- **M3 killed by N1.** With runs mapped to the proven metric, the env:a floor record gives a
proven 0, which passes the hard step (the exact list is KENV-S2's assurance exclusion, not a
hard one), while the ceiling result at `x = 1` has error 1; the real form reports the proven
value missing. -/
theorem M3_unsound :
    vDown.valuesWith usableR metricOfM3 true (askAB (some "env:a")).use =
      [(maxErrorProven', 0)] ∧
    selectWith (askAB (some "env:a")) usableR metricOfM3 true (bound maxErrorProven' 0) cDownA =
      [.unmetAssurance [testedReq "scale.both.down"]] ∧
    selectForR (askAB (some "env:a")) (bound maxErrorProven' 0) cDownA =
      [.missing maxErrorProven'] ∧
    vDown.handle.allowed (1 : BitVec 32) (1 : BitVec 32) ∧
    ¬ (Accuracy.within 0).Holds (scale (1 : BitVec 32).toNat) (1 : BitVec 32).toNat :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, .inr (by decide), ceil_err_one.2⟩

/-- **M4 killed by N2 (on values).** With `envSub` alone, the env:a value is served to the env:b
deployment; the real form serves nothing. -/
theorem M4_crossEnv :
    vDown.valuesWith usableRM4 metricOf true (askAB (some "env:b")).use =
      [(maxErrorObserved, 0)] ∧
    vDown.values (askAB (some "env:b")).use = [] ∧
    selectWith (askAB (some "env:b")) usableRM4 metricOf true (bound maxErrorObserved 0) cDownB =
      [.unmetAssurance [testedReq "scale.both.down"]] ∧
    selectForR (askAB (some "env:b")) (bound maxErrorObserved 0) cDownB =
      [.missing maxErrorObserved] := by
  decide +kernel

/-- **M5 killed by N6.** With the deployment row for function targets too, the lifted `envV2`
loses its observed value, so the lift is not conservative; the real form keeps S2's value. -/
theorem M5_not_conservative :
    (Valued2.toR envV2).valuesWith usableRM5 metricOf true (Use.toR (useOf 0 65535 [envFloat32]))
      = [] ∧
    (Valued2.toR envV2).values (Use.toR (useOf 0 65535 [envFloat32])) = [(maxErrorObserved, 1)] ∧
    envV2.values (useOf 0 65535 [envFloat32]) = [(maxErrorObserved, 1)] := by
  decide +kernel

/-- **M6 killed by N5.** With estimates as observed values, the estimate of tolerance 0 is
selected under an observed bound 0; the real form reports the observed value missing. -/
theorem M6_estimate :
    vEst.valuesWith usableR metricOfM6 true askSmall.use = [(maxErrorObserved, 0)] ∧
    selectWith askSmall usableR metricOfM6 true (bound maxErrorObserved 0) cEst = [] ∧
    selectForR askSmall (bound maxErrorObserved 0) cEst = [.missing maxErrorObserved] := by
  decide +kernel

/-- **M7 killed by N7.** Without the error-definition row, the ULP-defined run is served to a
use of the model's definition; the real form serves nothing. -/
theorem M7_ulp_served :
    usableRM7 (Use.toR (useOf 0 65535)) (Evid.toR ulpRunE) = true ∧
    (Valued2.toR ulpV2).valuesWith usableRM7 metricOf true (Use.toR (useOf 0 65535)) =
      [(maxErrorObserved, 1)] ∧
    (Valued2.toR ulpV2).values (Use.toR (useOf 0 65535)) = [] := by
  decide +kernel

/-- **M9 killed by N8 (on values and on selection).** Keeping the minimum for a relational
target gives an observed 0, which passes the hard step; the real form gives 1 and a violation. -/
theorem M9_min :
    vN8.valuesWith usableR metricOf false (askAB (some "env:a")).use = [(maxErrorObserved, 0)] ∧
    selectWith (askAB (some "env:a")) usableR metricOf false (bound maxErrorObserved 0) cN8 =
      [.unmetAssurance [testedReq "scale.both.downA", testedReq "scale.both.upA"]] ∧
    vN8.values (askAB (some "env:a")).use = [(maxErrorObserved, 1)] ∧
    selectForR (askAB (some "env:a")) (bound maxErrorObserved 0) cN8 =
      [.violates { metric := maxErrorObserved, limit := 0 } 1] := by
  decide +kernel

end EvidenceContracts.S2Set

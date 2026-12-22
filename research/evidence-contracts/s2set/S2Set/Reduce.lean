import S2Set.Sound

/-!
# Reduction to S2 (Q4)

A function target is lifted to its graph (`RHandle.ofFun`). Every run record of the lift has
`pick := run` and `runEnv := none`; a lifted use has `deployEnv := none`. The theorems below are
equalities against S2's own definitions for every `Valued2`, `Use`, `SelAsk` and `ForAsk`, and
for every deployment environment (`*_deploy`). The fixture checks `ofFun_E6`, `ofFun_K8_ask` and
`ofFun_KENV` are a second, concrete check by the kernel.
-/

namespace EvidenceContracts.S2Set

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples EvidenceContracts

variable {α : Type} {m : α → Nat} {I : Interface α}

/-! ## Lifts -/

def EContract.toR (c : EContract m I) : RContract m I :=
  ⟨RHandle.ofFun c.handle, c.conv, c.convName, c.errorDef, c.accuracy, c.params, c.range, c.env⟩

theorem ofFun_holds_iff (c : EContract m I) : (EContract.toR c).Holds ↔ c.Holds := by
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun x hx => h x hx _ rfl⟩
  · rintro ⟨hd, h⟩
    refine ⟨hd, fun x hx y hy => ?_⟩
    have hy' : y = c.handle.run x := hy
    subst hy'
    exact h x hx

theorem ofFun_nonempty (c : EContract m I) : (EContract.toR c).Nonempty :=
  fun x _ => ⟨c.handle.run x, rfl⟩

def Evid.toR (e : Evid m I) : REvid m I where
  contract := EContract.toR e.contract
  kind := e.kind
  claim := e.claim
  wf := ⟨e.wf.len, e.wf.nodup, e.wf.arity⟩
  subject_eq := e.subject_eq
  domain_eq := e.domain_eq
  env_eq := e.env_eq
  proven_kind := e.proven_kind
  estimate_unknown := e.estimate_unknown
  sound := fun h => ⟨(ofFun_holds_iff _).2 (e.sound h), ofFun_nonempty _⟩
  runEnv := none
  runEnv_mem := fun _ h => nomatch h
  rel_run_env := fun h => nomatch h
  pick := e.contract.handle.run
  pick_allowed := fun _ _ _ _ => rfl

def Valued2.toR (v : Valued2 m I) : RValued m I where
  name := v.name
  handle := RHandle.ofFun v.handle
  conv := v.conv
  evidence := v.evidence.map Evid.toR
  tied := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨hh, hc⟩ := v.tied e' he'
    refine ⟨?_, hc⟩
    show RHandle.ofFun e'.contract.handle = RHandle.ofFun v.handle
    rw [hh]

def Use.toR (u : Use I) : RUse I := { toUse := u, deployEnv := none }

def SelAsk.toR (a : SelAsk α) : RSelAsk α := { toSelAsk := a, deployEnv := none }

def ForAsk.toR {a : SelAsk α} (c : ForAsk m a) : RForAsk m (SelAsk.toR a) := ⟨Valued2.toR c.v, c.conv_eq⟩

/-- The lift for the ask deployed on `d`. -/
def ForAsk.toRAt {a : SelAsk α} (c : ForAsk m a) (d : Option String) :
    RForAsk m { SelAsk.toR a with deployEnv := d } :=
  ⟨Valued2.toR c.v, c.conv_eq⟩

/-! ## The equalities -/

theorem ofFun_usable_deploy (u : Use I) (d : Option String) (e : Evid m I) :
    usableR { Use.toR u with deployEnv := d } (Evid.toR e) = usable u e := by
  simp only [usableR, usable, deployRow, Evid.toR, EContract.toR, RHandle.ofFun, Use.toR,
    Option.isSome_some, Bool.or_true, Bool.true_or, Bool.and_true]
  rfl

theorem ofFun_usable (u : Use I) (e : Evid m I) : usableR (Use.toR u) (Evid.toR e) = usable u e :=
  ofFun_usable_deploy u none e

theorem ofFun_served_deploy (v : Valued2 m I) (u : Use I) (d : Option String) :
    (Valued2.toR v).served { Use.toR u with deployEnv := d } = (v.served u).map Evid.toR := by
  show (v.evidence.map Evid.toR).filter (usableR { Use.toR u with deployEnv := d }) =
    (v.evidence.filter (usable u)).map Evid.toR
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun e _ => ofFun_usable_deploy u d e

theorem ofFun_served (v : Valued2 m I) (u : Use I) :
    (Valued2.toR v).served (Use.toR u) = (v.served u).map Evid.toR :=
  ofFun_served_deploy v u none

theorem map_toR_tolerance (μ : Quality.Metric) : ∀ es : List (Evid m I),
    ((es.map Evid.toR).filter fun e => decide (metricOf e.kind = μ)).map rtolerance =
      (es.filter fun e => decide (metricOf e.kind = μ)).map tolerance
  | [] => rfl
  | e :: es => by
    have ih := map_toR_tolerance μ es
    by_cases h : metricOf e.kind = μ
    · have h' : metricOf (Evid.toR e).kind = μ := h
      simp only [List.map_cons, List.filter_cons, h, h', decide_true, ↓reduceIte, ih]
      rfl
    · have h' : ¬ metricOf (Evid.toR e).kind = μ := h
      simp only [List.map_cons, List.filter_cons, h, h', decide_false, Bool.false_eq_true,
        ↓reduceIte, ih]

theorem ofFun_rvalueFor (μ : Quality.Metric) (es : List (Evid m I)) :
    rvalueForG metricOf min μ (es.map Evid.toR) = valueFor μ es := by
  unfold rvalueForG valueFor
  rw [map_toR_tolerance]
  generalize (es.filter fun e => decide (metricOf e.kind = μ)).map tolerance = l
  cases l <;> rfl

theorem ofFun_values_deploy (v : Valued2 m I) (u : Use I) (d : Option String) :
    (Valued2.toR v).values { Use.toR u with deployEnv := d } = v.values u := by
  have hs := ofFun_served_deploy v u d
  have ha : obsAgg true (Valued2.toR v).handle.det = min := rfl
  unfold RValuedG.values RValuedG.valuesWith
  rw [ha]
  change rvalueForG metricOf min maxErrorProven' ((Valued2.toR v).served _) ++
      rvalueForG metricOf min maxErrorObserved ((Valued2.toR v).served _) ++
      rvalueForG metricOf min maxErrorEstimated ((Valued2.toR v).served _) = _
  rw [hs, ofFun_rvalueFor, ofFun_rvalueFor, ofFun_rvalueFor]
  rfl

theorem ofFun_values (v : Valued2 m I) (u : Use I) :
    (Valued2.toR v).values (Use.toR u) = v.values u :=
  ofFun_values_deploy v u none

theorem ofFun_candidate_deploy (v : Valued2 m I) (u : Use I) (d : Option String)
    (h : v.conv = u.conv) :
    (Valued2.toR v).toCandidate { Use.toR u with deployEnv := d } h = v.toCandidate u h := by
  unfold RValuedG.toCandidate Valued2.toCandidate
  rw [ofFun_values_deploy]
  have hc : (Valued2.toR v).evidence.map (·.claim) = claimsOf v.evidence := by
    show (v.evidence.map Evid.toR).map (·.claim) = v.evidence.map (·.claim)
    rw [List.map_map]
    rfl
  rw [hc]
  rfl

theorem ofFun_candidate (v : Valued2 m I) (u : Use I) (h : v.conv = u.conv) :
    (Valued2.toR v).toCandidate (Use.toR u) h = v.toCandidate u h :=
  ofFun_candidate_deploy v u none h

theorem ofFun_profile_deploy (v : Valued2 m I) (u : Use I) (d : Option String) :
    (Valued2.toR v).profile { Use.toR u with deployEnv := d } = v.profile u := by
  have hs := ofFun_served_deploy v u d
  unfold RValuedG.profile RValuedG.profileWith Valued2.profile
  change List.map _ (List.filter _ ((Valued2.toR v).served _)) = _
  rw [hs, List.filter_map, List.map_map]
  rfl

theorem ofFun_profile (v : Valued2 m I) (u : Use I) :
    (Valued2.toR v).profile (Use.toR u) = v.profile u :=
  ofFun_profile_deploy v u none

theorem ofFun_selectFor_deploy (a : SelAsk α) (q : Quality.Requirement) (c : ForAsk m a)
    (d : Option String) :
    selectForR { SelAsk.toR a with deployEnv := d } q (ForAsk.toRAt c d) = selectFor a q c := by
  have h1 : (ForAsk.toRAt c d).candidate = c.candidate :=
    ofFun_candidate_deploy c.v a.use d c.conv_eq
  have h2 : (ForAsk.toRAt c d).profile = c.profile := ofFun_profile_deploy c.v a.use d
  unfold selectForR selectFor
  rw [h1, h2]

theorem ofFun_selectFor (a : SelAsk α) (q : Quality.Requirement) (c : ForAsk m a) :
    selectForR (SelAsk.toR a) q (ForAsk.toR c) = selectFor a q c :=
  ofFun_selectFor_deploy a q c none

/-- `ForAsk.proven_sound`, recovered from `RForAsk.proven_sound` through the lift. -/
theorem ofFun_proven_sound {a : SelAsk α} (c : ForAsk m a) {n : Nat}
    (hp : (maxErrorProven', n) ∈ c.candidate.values) (x : a.need.interface.ρ)
    (hx : a.need.space (a.need.interface.readIn x)) :
    (Accuracy.within n).Holds (m (a.need.interface.readIn x))
      (a.need.interface.readOut (c.v.handle.run x)) := by
  have h1 : (ForAsk.toR c).candidate = c.candidate :=
    ofFun_candidate_deploy c.v a.use none c.conv_eq
  have hp' : (maxErrorProven', n) ∈ (ForAsk.toR c).candidate.values := by rw [h1]; exact hp
  exact RForAsk.proven_sound (ForAsk.toR c) hp' x hx _ rfl

/-! ## N6: the lifted fixtures give S2's results (kernel evaluation) -/

theorem ofFun_E6 :
    ((Valued2.toR fixedV2).toCandidate (Use.toR (useOf 0 65535)) rfl).values =
      [(maxErrorProven', 2), (maxErrorObserved, 1), (maxErrorEstimated, 1)] ∧
    ((Valued2.toR fixedV2).toCandidate (Use.toR (useOf 0 maxW)) rfl).values = [] := by
  decide +kernel

theorem ofFun_K8_ask :
    selectForR (SelAsk.toR askFull) (bound maxErrorProven' 0)
        (ForAsk.toR (m := scale) ⟨directV2, rfl⟩) = [.missing maxErrorProven'] ∧
    selectForR (SelAsk.toR askDirect) (bound maxErrorProven' 0)
        (ForAsk.toR (m := scale) ⟨directV2, rfl⟩) = [] := by
  decide +kernel

/-- The assurance requirement that `envE`'s claim fails (KENV-S2). -/
def kenvReq : Assurance.Requirement :=
  { claim := idF, required := .tested, subject := some fixedSubject,
    domain := some (rangeOf ["x"] [⟨0, 65535⟩]) }

/-- KENV-S2 lifted: the same value, and the same exclusion list as S2's (stated exactly). -/
theorem ofFun_KENV :
    ((Valued2.toR envV2).toCandidate (Use.toR (useOf 0 65535 [envFloat32])) rfl).values =
      [(maxErrorObserved, 1)] ∧
    exclusions (bound maxErrorObserved 1)
        (((Valued2.toR envV2).toCandidate (Use.toR (useOf 0 65535 [envFloat32])) rfl).facts
          ((Valued2.toR envV2).profile (Use.toR (useOf 0 65535 [envFloat32])))) =
      [.unmetAssurance [kenvReq]] ∧
    exclusions (bound maxErrorObserved 1)
        ((envV2.toCandidate (useOf 0 65535 [envFloat32]) rfl).facts
          (envV2.profile (useOf 0 65535 [envFloat32]))) =
      [.unmetAssurance [kenvReq]] := by
  decide +kernel

end EvidenceContracts.S2Set

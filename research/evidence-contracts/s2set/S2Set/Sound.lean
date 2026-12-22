import S2Set.Core

/-!
# Soundness over the relation (Q1), observed and estimated values (Q2, Q3)

Q1: a proven value bounds the error of every allowed result of every input of the use and of the
need (`RValued.proven_sound`, `RForAsk.proven_sound`), and every such input has an allowed result
(`RForAsk.nonempty`). Q2: a served run value of a relational target is from the deployment's
environment (`served_run_env`); a run record is a fact about its pick, not about the relation
(`runFact_not_holds`). Q3: carried over from S2's `kind_of_metric` (`metricOf` is unchanged).

The fixtures of PREREG-S2SET §8 are at the end: `bothRel` rounds `7·x/10` either way.
-/

namespace EvidenceContracts.S2Set

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples EvidenceContracts

variable {α : Type} {m : α → Nat} {I : Interface α} {S : RContract m I → Prop}

/-! ## Membership of a value -/

theorem foldl_sel_mem {agg : Nat → Nat → Nat} (hagg : ∀ a b, agg a b = a ∨ agg a b = b) :
    ∀ (ns : List Nat) (n : Nat), ns.foldl agg n ∈ n :: ns
  | [], n => List.mem_singleton.2 rfl
  | k :: ks, n => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (foldl_sel_mem hagg ks (agg n k)) with h | h
    · rw [h]
      rcases hagg n k with h' | h'
      · rw [h']; exact List.mem_cons_self ..
      · rw [h']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem min_sel (a b : Nat) : min a b = a ∨ min a b = b := by
  by_cases h : a ≤ b
  · exact .inl (Nat.min_eq_left h)
  · exact .inr (Nat.min_eq_right (by omega))

theorem max_sel (a b : Nat) : max a b = a ∨ max a b = b := by
  by_cases h : a ≤ b
  · exact .inr (Nat.max_eq_right h)
  · exact .inl (Nat.max_eq_left (by omega))

theorem obsAgg_sel (relMax : Bool) (det : Option (I.ρ → I.σ)) (a b : Nat) :
    obsAgg relMax det a b = a ∨ obsAgg relMax det a b = b := by
  unfold obsAgg
  split
  · exact max_sel a b
  · exact min_sel a b

theorem rvalueForG_mem {metric : Kind → Quality.Metric} {agg : Nat → Nat → Nat}
    (hagg : ∀ a b, agg a b = a ∨ agg a b = b) {μ : Quality.Metric} {es : List (REvidG S)}
    {p : Quality.Metric × Nat} (h : p ∈ rvalueForG metric agg μ es) :
    p.1 = μ ∧ ∃ e ∈ es, metric e.kind = μ ∧ p.2 = rtolerance e := by
  unfold rvalueForG at h
  split at h
  · simp at h
  · next n ns heq =>
    rw [List.mem_singleton] at h
    subst h
    refine ⟨rfl, ?_⟩
    have hm := foldl_sel_mem hagg ns n
    rw [← heq] at hm
    obtain ⟨e, he, hte⟩ := List.mem_map.1 hm
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    exact ⟨e, he1, of_decide_eq_true he2, hte.symm⟩

/-- Every value under any row, metric map and aggregation comes from served evidence. -/
theorem valuesWith_mem {us : RUse I → REvidG S → Bool} {metric : Kind → Quality.Metric}
    {relMax : Bool} {v : RValuedG S} {u : RUse I} {p : Quality.Metric × Nat}
    (hp : p ∈ v.valuesWith us metric relMax u) :
    ∃ e ∈ v.evidence, us u e = true ∧ metric e.kind = p.1 ∧ p.2 = rtolerance e := by
  simp only [RValuedG.valuesWith, List.mem_append] at hp
  have key : ∀ agg : Nat → Nat → Nat, (∀ a b, agg a b = a ∨ agg a b = b) → ∀ μ,
      p ∈ rvalueForG metric agg μ (v.servedWith us u) →
      ∃ e ∈ v.evidence, us u e = true ∧ metric e.kind = p.1 ∧ p.2 = rtolerance e := by
    intro agg hagg μ hμ
    obtain ⟨h1, e, he, hk, ht⟩ := rvalueForG_mem hagg hμ
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    exact ⟨e, he1, he2, h1 ▸ hk, ht⟩
  rcases hp with (h1 | h1) | h1
  · exact key _ min_sel _ h1
  · exact key _ (obsAgg_sel relMax v.handle.det) _ h1
  · exact key _ min_sel _ h1

/-! ## Q1: soundness over the relation -/

theorem RContract.holds_all {c : RContract m I} (h : c.Holds) {x : I.ρ}
    (hx : Within c.range (c.conv.args x)) {y : I.σ} (hy : c.handle.allowed x y) :
    c.accuracy.Holds (m (I.readIn x)) (I.readOut y) :=
  h.2 x hx y hy

/-- **S2-1 over `usableR`.** -/
theorem RValued.tie {v : RValued m I} {u : RUse I} {h : v.conv = u.conv}
    {p : Quality.Metric × Nat} (hp : p ∈ (v.toCandidate u h).values) :
    ∃ e ∈ v.evidence, usableR u e = true ∧ metricOf e.kind = p.1 ∧ p.2 = rtolerance e :=
  valuesWith_mem hp

/-- The range of a served record covers the use's range. -/
theorem within_of_usable {v : RValuedG S} {u : RUse I} {e : REvidG S} (he : e ∈ v.evidence)
    (hu : usableR u e = true) (h : v.conv = u.conv) {x : I.ρ}
    (hx : Within u.range (u.conv.args x)) : Within e.contract.range (e.contract.conv.args x) := by
  simp only [usableR, Bool.and_eq_true] at hu
  rw [(v.tied e he).2, h]
  exact intervalsSub_sound hu.1.1.2 hx

/-- **S2-2 over the relation.** A proven value bounds the error of every allowed result of every
input of the use's range. -/
theorem RValued.proven_sound {v : RValued m I} {u : RUse I} {h : v.conv = u.conv} {n : Nat}
    (hp : (maxErrorProven', n) ∈ (v.toCandidate u h).values) (x : I.ρ)
    (hx : Within u.range (u.conv.args x)) (y : I.σ) (hy : v.handle.allowed x y) :
    (Accuracy.within n).Holds (m (I.readIn x)) (I.readOut y) := by
  obtain ⟨e, he, hu, hk, ht⟩ := RValued.tie hp
  have hs := (e.sound (kind_of_metric hk)).1
  have hy' : e.contract.handle.allowed x y := by rw [(v.tied e he).1]; exact hy
  have := hs.2 x (within_of_usable he hu h hx) y hy'
  have ht' : n = rtolerance e := ht
  rw [ht']
  exact holds_errorBound this

/-- A proven value implies an allowed result for every input of the use's range. -/
theorem RValued.nonempty {v : RValued m I} {u : RUse I} {h : v.conv = u.conv} {n : Nat}
    (hp : (maxErrorProven', n) ∈ (v.toCandidate u h).values) (x : I.ρ)
    (hx : Within u.range (u.conv.args x)) : ∃ y, v.handle.allowed x y := by
  obtain ⟨e, he, hu, hk, -⟩ := RValued.tie hp
  obtain ⟨y, hy⟩ := (e.sound (kind_of_metric hk)).2 x (within_of_usable he hu h hx)
  exact ⟨y, by rw [← (v.tied e he).1]; exact hy⟩

/-- **The six ties and the deployment row, at selection.** -/
theorem RForAsk.tie {a : RSelAsk α} (c : RForAsk m a) {p : Quality.Metric × Nat}
    (hp : p ∈ c.candidate.values) :
    ∃ e ∈ c.v.evidence, e.contract.handle = c.v.handle ∧ e.contract.conv = a.conv ∧
      e.contract.errorDef = .model ∧ e.contract.params = a.params ∧
      intervalsSub a.bounds.intervals e.contract.range = true ∧
      envSub e.contract.env a.allowed = true ∧ deployRow a.use e = true ∧
      metricOf e.kind = p.1 ∧ p.2 = rtolerance e := by
  obtain ⟨e, he, hu, hk, ht⟩ := RValued.tie (u := a.use) (h := c.conv_eq) hp
  obtain ⟨hh, hc⟩ := c.v.tied e he
  simp only [usableR, Bool.and_eq_true, decide_eq_true_eq] at hu
  exact ⟨e, he, hh, hc.trans c.conv_eq, hu.1.1.1.1, hu.1.1.1.2, hu.1.1.2, hu.1.2, hu.2, hk, ht⟩

/-- **S2-2 against the need, over the relation.** -/
theorem RForAsk.proven_sound {a : RSelAsk α} (c : RForAsk m a) {n : Nat}
    (hp : (maxErrorProven', n) ∈ c.candidate.values) (x : a.need.interface.ρ)
    (hx : a.need.space (a.need.interface.readIn x)) (y : a.need.interface.σ)
    (hy : c.v.handle.allowed x y) :
    (Accuracy.within n).Holds (m (a.need.interface.readIn x)) (a.need.interface.readOut y) :=
  RValued.proven_sound (u := a.use) (h := c.conv_eq) hp x (a.bounds.inside x hx) y hy

/-- A proven value implies an allowed result for every input of the need. -/
theorem RForAsk.nonempty {a : RSelAsk α} (c : RForAsk m a) {n : Nat}
    (hp : (maxErrorProven', n) ∈ c.candidate.values) (x : a.need.interface.ρ)
    (hx : a.need.space (a.need.interface.readIn x)) : ∃ y, c.v.handle.allowed x y :=
  RValued.nonempty (u := a.use) (h := c.conv_eq) hp x (a.bounds.inside x hx)

/-! ## Q2, Q3 -/

/-- `kind_of_metric`, over `REvidG` (carried over: `metricOf` is unchanged). -/
theorem run_metric_ne_proven (e : REvidG S) (h : metricOf e.kind = maxErrorProven') :
    e.kind = .proof :=
  kind_of_metric h

/-- A served run record of a relational target ran on the deployment's environment. -/
theorem served_run_env {v : RValuedG S} {u : RUse I} {e : REvidG S}
    (hd : v.handle.det = none) (he : e ∈ v.served u) (hk : e.kind ≠ .proof)
    (hk' : e.kind ≠ .estimate) : ∃ r, e.runEnv = some r ∧ u.deployEnv = some r := by
  obtain ⟨hm, hu⟩ := List.mem_filter.1 he
  have hdet : e.contract.handle.det = none := by rw [(v.tied e hm).1]; exact hd
  have hrow : deployRow u e = true := by
    simp only [usableR, Bool.and_eq_true] at hu
    exact hu.2
  unfold deployRow at hrow
  rw [hdet, decide_eq_false hk, decide_eq_false hk'] at hrow
  simp only [Bool.false_or, Option.isSome_none] at hrow
  revert hrow
  cases e.runEnv with
  | none => intro h; exact absurd h (by simp [envMatch])
  | some r =>
    cases u.deployEnv with
    | none => intro h; exact absurd h (by simp [envMatch])
    | some d =>
      intro h
      have hrd : r = d := by simpa [envMatch] using h
      exact ⟨r, rfl, by rw [hrd]⟩

/-- Q3, carried over: an estimate's metric is neither of the others, so a proven or observed
value comes from evidence that is not an estimate. -/
theorem estimate_neither {v : RValued m I} {u : RUse I} {h : v.conv = u.conv}
    {p : Quality.Metric × Nat} (hp : p ∈ (v.toCandidate u h).values)
    (hμ : p.1 = maxErrorProven' ∨ p.1 = maxErrorObserved) :
    metricOf .estimate = maxErrorEstimated ∧
      ∃ e ∈ v.evidence, usableR u e = true ∧ e.kind ≠ .estimate ∧ metricOf e.kind = p.1 ∧
        p.2 = rtolerance e := by
  obtain ⟨e, he, hu, hk, ht⟩ := RValued.tie hp
  refine ⟨rfl, e, he, hu, fun hke => ?_, hk, ht⟩
  rw [hke] at hk
  rcases hμ with h' | h' <;> rw [h'] at hk <;> exact absurd hk (by decide)

/-! ## Fixtures (PREREG-S2SET §8) -/

/-- The floor result, `scale`. -/
def floorW (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (scale x.toNat)

/-- The ceiling result, `⌈7·x/10⌉`. -/
def ceilW (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 ((7 * x.toNat + 9) / 10)

theorem floorW_toNat (x : BitVec 32) : (floorW x).toNat = scale x.toNat := by
  have := x.isLt
  unfold floorW scale
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ceilW_toNat (x : BitVec 32) : (ceilW x).toNat = (7 * x.toNat + 9) / 10 := by
  have := x.isLt
  unfold ceilW
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `7·x/10` rounded either way, with no function. -/
def bothRel : RHandle W where
  subject := "scale.both"
  allowed := fun (x y : BitVec 32) => y.toNat = scale x.toNat ∨ y.toNat = (7 * x.toNat + 9) / 10
  det := none
  det_spec := fun _ h => nomatch h

/-- No allowed result at all. -/
def emptyRel : RHandle W where
  subject := "scale.empty"
  allowed := fun _ _ => False
  det := none
  det_spec := fun _ h => nomatch h

/-- A contract over `lo..hi` of the one argument `x`, under the word convention. -/
def rct (h : RHandle W) (acc : Accuracy) (lo hi : Int) (env : List String := [])
    (ed : ErrorDef := .model) : RContract scale W :=
  ⟨h, wordConvention, "word", ed, acc, ["x"], [⟨lo, hi⟩], env⟩

theorem rwfW {h : RHandle W} {acc : Accuracy} {lo hi : Int} {env : List String} {ed : ErrorDef} :
    (rct h acc lo hi env ed).WF :=
  ⟨rfl, by simp [rct], fun _ => rfl⟩

def cBoth (acc : Accuracy) (env : List String := []) : RContract scale W :=
  rct bothRel acc 0 65535 env

def cEmpty (acc : Accuracy) : RContract scale W := rct emptyRel acc 0 65535

def rclaimOf (c : RContract scale W) (id : String) (st : Assurance.Status) : Assurance.Claim :=
  { id, status := st, evidence := "", scope := "", premises := [], assumptions := c.env,
    subject := some c.handle.subject, domain := some (rangeOf c.params c.range) }

/-- An exhaustive-run record on the environment `r` that observed `pick`. -/
def rrunE {S : RContract scale W → Prop} (c : RContract scale W) (id : String) (hwf : c.WF)
    (r : String) (hr : r ∈ c.env) (pick : BitVec 32 → BitVec 32)
    (hp : ∀ x, Within c.range (c.conv.args x) → c.handle.allowed x (pick x)) : REvidG S where
  contract := c
  kind := .exhaustiveRun
  claim := rclaimOf c id .tested
  wf := hwf
  subject_eq := rfl
  domain_eq := rfl
  env_eq := rfl
  proven_kind := fun h => nomatch h
  estimate_unknown := fun h => nomatch h
  sound := fun h => nomatch h
  runEnv := some r
  runEnv_mem := fun _ h => by cases h; exact hr
  rel_run_env := fun _ _ _ => rfl
  pick := pick
  pick_allowed := fun _ _ => hp

/-- A proof record: it needs `S` of its contract. -/
def rproofE {S : RContract scale W → Prop} (c : RContract scale W) (id : String) (hwf : c.WF)
    (hs : S c) : REvidG S where
  contract := c
  kind := .proof
  claim := rclaimOf c id .proven
  wf := hwf
  subject_eq := rfl
  domain_eq := rfl
  env_eq := rfl
  proven_kind := fun _ => rfl
  estimate_unknown := fun h => nomatch h
  sound := fun _ => hs
  runEnv := none
  runEnv_mem := fun _ h => nomatch h
  rel_run_env := fun _ h _ => absurd rfl h
  pick := fun (x : BitVec 32) => x
  pick_allowed := fun h _ => absurd rfl h

/-- An estimate (status `unknown`). -/
def restimateE {S : RContract scale W → Prop} (c : RContract scale W) (id : String)
    (hwf : c.WF) : REvidG S where
  contract := c
  kind := .estimate
  claim := rclaimOf c id .unknown
  wf := hwf
  subject_eq := rfl
  domain_eq := rfl
  env_eq := rfl
  proven_kind := fun h => nomatch h
  estimate_unknown := fun _ => rfl
  sound := fun h => nomatch h
  runEnv := none
  runEnv_mem := fun _ h => nomatch h
  rel_run_env := fun _ _ h => absurd rfl h
  pick := fun (x : BitVec 32) => x
  pick_allowed := fun _ h => absurd rfl h

theorem floor_allowed (x : BitVec 32) : bothRel.allowed x (floorW x) := .inl (floorW_toNat x)

theorem ceil_allowed (x : BitVec 32) : bothRel.allowed x (ceilW x) := .inr (ceilW_toNat x)

/-- env:a, floor, recorded exact. -/
def downRun : REvid scale W :=
  rrunE (cBoth .exact ["env:a"]) "scale.both.down" rwfW "env:a" (by simp [cBoth, rct]) floorW
    fun x _ => floor_allowed x

/-- env:b, ceiling, recorded within 1. -/
def upRun : REvid scale W :=
  rrunE (cBoth (.within 1) ["env:b"]) "scale.both.up" rwfW "env:b" (by simp [cBoth, rct]) ceilW
    fun x _ => ceil_allowed x

/-- env:a, floor, recorded exact (N8). -/
def downRunA : REvid scale W :=
  rrunE (cBoth .exact ["env:a"]) "scale.both.downA" rwfW "env:a" (by simp [cBoth, rct]) floorW
    fun x _ => floor_allowed x

/-- env:a, ceiling, recorded within 1 (N8). -/
def upRunA : REvid scale W :=
  rrunE (cBoth (.within 1) ["env:a"]) "scale.both.upA" rwfW "env:a" (by simp [cBoth, rct]) ceilW
    fun x _ => ceil_allowed x

/-- What `bothRel` with `within 1` states, and its non-emptiness. -/
theorem both1_sound : (cBoth (.within 1)).Sound := by
  refine ⟨⟨rfl, fun (x : BitVec 32) _ (y : BitVec 32) hy => ?_⟩, fun (x : BitVec 32) _ =>
    ⟨floorW x, floor_allowed x⟩⟩
  have hy' : y.toNat = scale x.toNat ∨ y.toNat = (7 * x.toNat + 9) / 10 := hy
  show y.toNat ≤ scale x.toNat + 1 ∧ scale x.toNat ≤ y.toNat + 1
  unfold scale at hy' ⊢
  omega

/-- Proof-kind `within 1` over `bothRel` (P1, N4). -/
def bothProof1 : REvid scale W :=
  rproofE (cBoth (.within 1)) "scale.both.proof" rwfW both1_sound

/-- An estimate of tolerance 0 (N5). -/
def bothEst : REvid scale W := restimateE (cBoth .exact) "scale.both.estimate" rwfW

theorem within_one : Within [⟨0, 65535⟩] (wordConvention.args (1 : BitVec 32)) :=
  within_word 1 ⟨by decide, by decide⟩

theorem within_zero : Within [⟨0, 65535⟩] (wordConvention.args (0 : BitVec 32)) :=
  within_word 0 ⟨by decide, by decide⟩

/-- Exact over `bothRel` is false: at `x = 1` the ceiling result is 1 and `scale 1 = 0`. -/
theorem cBoth_exact_not_holds (env : List String) : ¬ (cBoth .exact env).Holds := by
  intro h
  have := h.2 (1 : BitVec 32) within_one (1 : BitVec 32) (.inr (by decide))
  exact absurd (show (1 : BitVec 32).toNat = scale (1 : BitVec 32).toNat from this) (by decide)

/-- The floor record is true of its pick (proved symbolically), and its contract is false of the
relation. -/
theorem runFact_not_holds : downRun.RunFact ∧ ¬ downRun.contract.Holds :=
  ⟨fun (x : BitVec 32) _ => floorW_toNat x, cBoth_exact_not_holds _⟩

/-- The ceiling records are true of their picks. -/
theorem runFact_up : upRun.RunFact ∧ upRunA.RunFact := by
  have h : ∀ x : BitVec 32, (Accuracy.within 1).Holds (scale x.toNat) (ceilW x).toNat := by
    intro x
    show (ceilW x).toNat ≤ scale x.toNat + 1 ∧ scale x.toNat ≤ (ceilW x).toNat + 1
    rw [ceilW_toNat]
    unfold scale
    omega
  exact ⟨fun x _ => h x, fun x _ => h x⟩

theorem runFact_downA : downRunA.RunFact := fun (x : BitVec 32) _ => floorW_toNat x

end EvidenceContracts.S2Set

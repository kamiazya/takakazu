import EvidenceContracts.Controls
import RealizationEvidence.Small

/-!
# S2 redesigned: every error value is a piece of evidence whose tolerance is the value

A `Valued2` is one implementation (`handle`, `conv`) and a list of evidence tied to it (`tied`,
a proof, functions included). Its subject is the handle's, not a field. A selection's use
(`Use`) names its convention, error definition, range and allowed names; a value reaches the
selection only from evidence whose contract covers the use (`usable`), and the convention is a
proof argument of `toCandidate`. The metric follows the evidence kind: a proof gives
`maxErrorProven'`, an exhaustive run `maxErrorObserved`, a sampled run or an estimate
`maxErrorEstimated` (a sampled maximum is a lower bound on the true maximum, never an upper one).
-/

namespace EvidenceContracts

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples

variable {α : Type} {m : α → Nat} {I : Interface α}

structure Valued2 (m : α → Nat) (I : Interface α) where
  name : String
  handle : Handle I
  conv : Convention I
  evidence : List (Evid m I)
  tied : ∀ e ∈ evidence, e.contract.handle = handle ∧ e.contract.conv = conv

/-- The subject of a valued candidate is its implementation's. -/
def Valued2.subject (v : Valued2 m I) : String := v.handle.subject

structure Use (I : Interface α) where
  conv : Convention I
  errorDef : ErrorDef
  params : List String
  range : List Assurance.Interval
  env : List String

def usable (u : Use I) (e : Evid m I) : Bool :=
  decide (e.contract.errorDef = u.errorDef) && decide (e.contract.params = u.params) &&
    intervalsSub u.range e.contract.range && envSub e.contract.env u.env

def Valued2.served (v : Valued2 m I) (u : Use I) : List (Evid m I) := v.evidence.filter (usable u)

def metricOf : Kind → Quality.Metric
  | .proof => maxErrorProven'
  | .exhaustiveRun => maxErrorObserved
  | .sampledRun => maxErrorEstimated
  | .estimate => maxErrorEstimated

def tolerance (e : Evid m I) : Nat := errorBound e.contract.accuracy

/-- One entry for the metric: the least tolerance of the evidence of that metric. -/
def valueFor (μ : Quality.Metric) (es : List (Evid m I)) : List (Quality.Metric × Nat) :=
  match (es.filter fun e => decide (metricOf e.kind = μ)).map tolerance with
  | [] => []
  | n :: ns => [(μ, ns.foldl min n)]

def Valued2.values (v : Valued2 m I) (u : Use I) : List (Quality.Metric × Nat) :=
  valueFor maxErrorProven' (v.served u) ++ valueFor maxErrorObserved (v.served u) ++
    valueFor maxErrorEstimated (v.served u)

/-- The candidate for a use under the same convention. Every claim of the evidence is passed, so
that refutations and weaker records reach the product's check. -/
def Valued2.toCandidate (v : Valued2 m I) (u : Use I) (_ : v.conv = u.conv) :
    Selection.Candidate :=
  { name := v.name, subject := v.subject, values := v.values u, claims := claimsOf v.evidence }

/-- The mutant of K6-S2: no convention proof. -/
def Valued2.toCandidateM (v : Valued2 m I) (u : Use I) : Selection.Candidate :=
  { name := v.name, subject := v.subject, values := v.values u, claims := claimsOf v.evidence }

/-- What the selection must check: each exhaustive value's claim, at `tested`, over the use's
range. -/
def Valued2.profile (v : Valued2 m I) (u : Use I) : Assurance.Profile :=
  ((v.served u).filter fun e => decide (e.kind = .exhaustiveRun)).map fun e =>
    { claim := e.claim.id, required := .tested, subject := some v.subject,
      domain := some (rangeOf u.params u.range) }

/-! ## The ties, proved -/

theorem foldl_min_mem : ∀ (ns : List Nat) (n : Nat), ns.foldl min n ∈ n :: ns
  | [], n => List.mem_singleton.2 rfl
  | k :: ks, n => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 (foldl_min_mem ks (min n k)) with h | h
    · rw [h]
      by_cases hnk : n ≤ k
      · rw [Nat.min_eq_left hnk]; exact List.mem_cons_self ..
      · rw [Nat.min_eq_right (by omega)]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem valueFor_mem {μ : Quality.Metric} {es : List (Evid m I)} {p : Quality.Metric × Nat}
    (h : p ∈ valueFor μ es) : p.1 = μ ∧ ∃ e ∈ es, metricOf e.kind = μ ∧ p.2 = tolerance e := by
  unfold valueFor at h
  split at h
  · simp at h
  · next n ns heq =>
    rw [List.mem_singleton] at h
    subst h
    refine ⟨rfl, ?_⟩
    have hm := foldl_min_mem ns n
    rw [← heq] at hm
    obtain ⟨e, he, hte⟩ := List.mem_map.1 hm
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    exact ⟨e, he1, of_decide_eq_true he2, hte.symm⟩

/-- **S2-1.** Every value of the candidate comes from evidence of the implementation that covers
the use, under the metric of its kind, with its tolerance. -/
theorem Valued2.tie {v : Valued2 m I} {u : Use I} {h : v.conv = u.conv}
    {p : Quality.Metric × Nat} (hp : p ∈ (v.toCandidate u h).values) :
    ∃ e ∈ v.evidence, usable u e = true ∧ metricOf e.kind = p.1 ∧ p.2 = tolerance e := by
  have hp' : p ∈ v.values u := hp
  simp only [Valued2.values, List.mem_append] at hp'
  have key : ∀ μ, p ∈ valueFor μ (v.served u) →
      ∃ e ∈ v.evidence, usable u e = true ∧ metricOf e.kind = p.1 ∧ p.2 = tolerance e := by
    intro μ hμ
    obtain ⟨h1, e, he, hk, ht⟩ := valueFor_mem hμ
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    exact ⟨e, he1, he2, h1 ▸ hk, ht⟩
  rcases hp' with (h1 | h1) | h1
  · exact key _ h1
  · exact key _ h1
  · exact key _ h1

theorem holds_errorBound {g : Accuracy} {a b : Nat} (h : g.Holds a b) :
    (Accuracy.within (errorBound g)).Holds a b := by
  cases g with
  | exact =>
    simp only [Accuracy.Holds, errorBound] at h ⊢
    omega
  | within t => exact h

theorem kind_of_metric {k : Kind} (h : metricOf k = maxErrorProven') : k = .proof := by
  cases k
  · rfl
  all_goals exact absurd h (by decide)

/-- **S2-2.** A proven value bounds the error by its value on every input of the **use's**
range, under the use's convention. -/
theorem Valued2.proven_sound {v : Valued2 m I} {u : Use I} {h : v.conv = u.conv} {n : Nat}
    (hp : (maxErrorProven', n) ∈ (v.toCandidate u h).values) (x : I.ρ)
    (hx : Within u.range (u.conv.args x)) :
    (Accuracy.within n).Holds (m (I.readIn x)) (I.readOut (v.handle.run x)) := by
  obtain ⟨e, he, hu, hk, ht⟩ := v.tie hp
  have hkp : e.kind = .proof := kind_of_metric hk
  have hs := e.sound hkp
  obtain ⟨hh, hc⟩ := v.tied e he
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at hu
  have hw : Within e.contract.range (e.contract.conv.args x) := by
    rw [hc, h]; exact intervalsSub_sound hu.1.2 hx
  have := hs.2 x hw
  rw [hh] at this
  have ht' : n = tolerance e := ht
  rw [ht']
  exact holds_errorBound this

/-- **S2-4.** Every value of a valued candidate is about its own implementation. -/
theorem Valued2.about_run (v : Valued2 m I) {e : Evid m I} (he : e ∈ v.evidence) :
    e.contract.handle.run = v.handle.run ∧ v.subject = v.handle.subject :=
  ⟨congrArg Handle.run (v.tied e he).1, rfl⟩

/-! ## Selection for an ask: the use is computed from a need, and the candidate is indexed by it

`toCandidate` returns a product `Selection.Candidate`, which records no use: a candidate built for
one range passes any selection it is handed (`S3_probe_raw`). The selection of this design takes
an ask instead. The use is computed from the ask's need, `Bounds` and allowed names, as the
adapters compute a required contract, and a candidate is typed by the ask it is for. -/

/-- What a selection asks: a need, the use's convention with bounds on it, the parameter names
and the names the use allows. -/
structure SelAsk (α : Type) where
  need : Need Site α
  conv : Convention need.interface
  bounds : Bounds need conv
  params : List String
  allowed : List String := []

/-- The use of an ask: never written by hand. -/
def SelAsk.use (a : SelAsk α) : Use a.need.interface :=
  ⟨a.conv, .model, a.params, a.bounds.intervals, a.allowed⟩

/-- A valued candidate for the ask `a`. The type is indexed by the ask, so a candidate for one
ask is not one for another. -/
structure ForAsk (m : α → Nat) (a : SelAsk α) where
  v : Valued2 m a.need.interface
  conv_eq : v.conv = a.conv

def ForAsk.candidate {a : SelAsk α} (c : ForAsk m a) : Selection.Candidate :=
  c.v.toCandidate a.use c.conv_eq

def ForAsk.profile {a : SelAsk α} (c : ForAsk m a) : Assurance.Profile := c.v.profile a.use

/-- The selection of this design: what the requirement `q` excludes of the candidate for `a`. -/
def selectFor (a : SelAsk α) (q : Quality.Requirement) (c : ForAsk m a) :
    List Selection.Exclusion :=
  exclusions q (c.candidate.facts c.profile)

/-- **The six ties, at selection.** Every value of a candidate for `a` comes from evidence of the
candidate's implementation (handle) and convention, whose error definition is the model's,
whose parameter names are the ask's, whose range covers the ask's bounds, whose environment
names are allowed by the ask, under the metric of its kind, with its tolerance. -/
theorem ForAsk.tie {a : SelAsk α} (c : ForAsk m a) {p : Quality.Metric × Nat}
    (hp : p ∈ c.candidate.values) :
    ∃ e ∈ c.v.evidence, e.contract.handle = c.v.handle ∧ e.contract.conv = a.conv ∧
      e.contract.errorDef = .model ∧ e.contract.params = a.params ∧
      intervalsSub a.bounds.intervals e.contract.range = true ∧
      envSub e.contract.env a.allowed = true ∧ metricOf e.kind = p.1 ∧ p.2 = tolerance e := by
  obtain ⟨e, he, hu, hk, ht⟩ := Valued2.tie (u := a.use) (h := c.conv_eq) hp
  obtain ⟨hh, hc⟩ := c.v.tied e he
  simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at hu
  exact ⟨e, he, hh, hc.trans c.conv_eq, hu.1.1.1, hu.1.1.2, hu.1.2, hu.2, hk, ht⟩

/-- **S2-2 against the need.** A proven value of a candidate for `a` bounds the error by its value
on every input the need supplies. -/
theorem ForAsk.proven_sound {a : SelAsk α} (c : ForAsk m a) {n : Nat}
    (hp : (maxErrorProven', n) ∈ c.candidate.values) (x : a.need.interface.ρ)
    (hx : a.need.space (a.need.interface.readIn x)) :
    (Accuracy.within n).Holds (m (a.need.interface.readIn x))
      (a.need.interface.readOut (c.v.handle.run x)) :=
  Valued2.proven_sound (u := a.use) (h := c.conv_eq) hp x (a.bounds.inside x hx)

/-! ## Fixtures -/

def bound (μ : Quality.Metric) (n : Nat) : Quality.Requirement :=
  { hard := [{ metric := μ, limit := n }], objectives := [μ] }

theorem tied_one {e : Evid scale W} {h : Handle W} {c : Convention W}
    (hh : e.contract.handle = h) (hc : e.contract.conv = c) :
    ∀ e' ∈ [e], e'.contract.handle = h ∧ e'.contract.conv = c := by
  intro e' he'
  rw [List.mem_singleton.1 he']
  exact ⟨hh, hc⟩

def useOf (lo hi : Int) (env : List String := []) : Use W :=
  ⟨wordConvention, .model, ["x"], [⟨lo, hi⟩], env⟩

/-- E6 again: `fixedImpl` with a proof (within 2), an exhaustive run (maximum 1) and an
estimate (1), all on `[0, 65535]`. -/
def fixedEst : Evid scale W := estimateE (ct hFixed (.within 1) 0 65535) "scale.fixed.estimate" wfW
def fixedV2 : Valued2 scale W where
  name := "fixed"
  handle := hFixed
  conv := wordConvention
  evidence := [r4E, r2E, fixedEst]
  tied := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem E6_values :
    (fixedV2.toCandidate (useOf 0 65535) rfl).values =
      [(maxErrorProven', 2), (maxErrorObserved, 1), (maxErrorEstimated, 1)] ∧
    (fixedV2.toCandidate (useOf 0 maxW) rfl).values = [] := by decide +kernel

theorem E6_selection :
    exclusions (bound maxErrorObserved 1)
        ((fixedV2.toCandidate (useOf 0 65535) rfl).facts (fixedV2.profile (useOf 0 65535))) = [] ∧
    exclusions (bound maxErrorProven' 1)
        ((fixedV2.toCandidate (useOf 0 65535) rfl).facts (fixedV2.profile (useOf 0 65535))) =
      [.violates { metric := maxErrorProven', limit := 1 } 2] ∧
    exclusions (bound maxErrorObserved 1)
        ((fixedV2.toCandidate (useOf 0 maxW) rfl).facts (fixedV2.profile (useOf 0 maxW))) =
      [.missing maxErrorObserved] := by decide +kernel

/-! ## K8: the direct / bound-0 regression control -/

/-- The S2 candidate of `research/realization-evidence/` for `direct`: its proven bound 0, with no
range. -/
def directV : Valued :=
  { name := "direct", subject := directSubject, impl := directImpl, proven := [⟨direct, rfl⟩],
    observed := [], estimated := [], claims := [] }

/-- The regression, reproduced: the old design admits `direct` under a proven bound of 0, while
`direct` is wrong at the top word. -/
theorem K8_old : exclusions (bound maxErrorProven' 0) (directV.toCandidate.facts directV.profile) = [] ∧
    (directImpl 4294967295).toNat ≠ scale 4294967295 := by decide +kernel

def directE : Evid scale W :=
  proofE (ct hDirect .exact 0 613566756) idD wfW (direct_holds (Int.le_refl _))
def directV2 : Valued2 scale W := ⟨"direct", hDirect, wordConvention, [directE], tied_one rfl rfl⟩

/-- The redesign: no proven value for a full-word use (the candidate is excluded as missing it),
and value 0 on the honest range. Proof-kind evidence over every word cannot be built. -/
theorem K8_new :
    exclusions (bound maxErrorProven' 0)
        ((directV2.toCandidate (useOf 0 maxW) rfl).facts (directV2.profile (useOf 0 maxW))) =
      [.missing maxErrorProven'] ∧
    exclusions (bound maxErrorProven' 0)
        ((directV2.toCandidate (useOf 0 613566756) rfl).facts
          (directV2.profile (useOf 0 613566756))) = [] := by decide +kernel

theorem K8_unbuildable : ¬ (ct hDirect .exact 0 maxW).Holds := EC7_range.2.2

/-- K8's mutant: `usable` without its range row. -/
def usableM (u : Use I) (e : Evid m I) : Bool :=
  decide (e.contract.errorDef = u.errorDef) && decide (e.contract.params = u.params) &&
    envSub e.contract.env u.env

def Valued2.valuesM (v : Valued2 m I) (u : Use I) : List (Quality.Metric × Nat) :=
  valueFor maxErrorProven' (v.evidence.filter (usableM u)) ++
    valueFor maxErrorObserved (v.evidence.filter (usableM u)) ++
    valueFor maxErrorEstimated (v.evidence.filter (usableM u))

/-- The selection for an ask under the mutant. -/
def selectForM (a : SelAsk α) (q : Quality.Requirement) (c : ForAsk m a) :
    List Selection.Exclusion :=
  exclusions q ({ c.candidate with values := c.v.valuesM a.use }.facts c.profile)

/-- The full-word ask (`needFull`, every word passed) and the honest ask of `direct`. -/
def askFull : SelAsk Nat := ⟨needFull, wordConvention, boundsFull, ["x"], []⟩

def needDirect : Need Site Nat where
  interface := wordInterface
  space := fun a => a ≤ 613566756
  accuracy := .exact
  sites := fun s => s == .rust

def boundsDirect : Bounds needDirect wordConvention where
  intervals := [⟨0, 613566756⟩]
  inside := fun x (h : x.toNat ≤ 613566756) => within_word x ⟨by omega, by omega⟩

def askDirect : SelAsk Nat := ⟨needDirect, wordConvention, boundsDirect, ["x"], []⟩

/-- K8 through the ask: the full-word ask finds no proven value of `direct`, the honest ask
finds 0, and under the mutant without the range row the full-word ask admits `direct` at a
proven bound of 0 again. -/
theorem K8_ask :
    selectFor askFull (bound maxErrorProven' 0) (m := scale) ⟨directV2, rfl⟩ =
      [.missing maxErrorProven'] ∧
    selectFor askDirect (bound maxErrorProven' 0) (m := scale) ⟨directV2, rfl⟩ = [] := by
  decide +kernel

theorem K8_under_mutant :
    selectForM askFull (bound maxErrorProven' 0) (m := scale) ⟨directV2, rfl⟩ = [] ∧
    exclusions (bound maxErrorProven' 0)
      ({ directV2.toCandidate (useOf 0 maxW) rfl with
          values := directV2.valuesM (useOf 0 maxW) }.facts
        (directV2.profile (useOf 0 maxW))) = [] := by decide +kernel

/-- S3, the probe on the product type (limit): a product candidate built for the honest range
records no use, and passes a proven bound of 0 under any profile it is handed. -/
theorem S3_probe_raw :
    exclusions (bound maxErrorProven' 0)
      ((directV2.toCandidate (useOf 0 613566756) rfl).facts []) = [] := by decide +kernel

/-- S3, the probe through the ask: no candidate for the full-word ask, whatever its evidence,
carries a proven value 0 for `directImpl`, which is wrong at the top word. -/
theorem S3_probe_caught (c : ForAsk scale askFull) (hc : c.v.handle.run = directImpl) :
    (maxErrorProven', 0) ∉ c.candidate.values := by
  intro hp
  have h := c.proven_sound hp (4294967295 : BitVec 32) (BitVec.isLt _)
  rw [hc] at h
  have h' : (directImpl 4294967295).toNat ≤ scale 4294967295 + 0 ∧
      scale 4294967295 ≤ (directImpl 4294967295).toNat + 0 := h
  have hne : (directImpl 4294967295).toNat ≠ scale 4294967295 := K8_old.2
  omega

/-- K8f (limit): a fabricated exhaustive record over every word gives an observed 0. -/
def fabE : Evid scale W := runE (ct hDirect .exact 0 maxW) idD wfW
  (ev := "fabricated: no such run was made")
def fabV2 : Valued2 scale W := ⟨"direct", hDirect, wordConvention, [fabE], tied_one rfl rfl⟩
theorem K8f_limit :
    exclusions (bound maxErrorObserved 0)
      ((fabV2.toCandidate (useOf 0 maxW) rfl).facts (fabV2.profile (useOf 0 maxW))) = [] := by
  decide +kernel

/-! ## K9: subject and implementation -/

/-- The old probe: `fixed`'s subject with `splitImpl` and `split`'s bound 0, admitted. -/
def mixedV : Valued :=
  { name := "fixed", subject := fixedSubject, impl := splitImpl, proven := [⟨split, rfl⟩],
    observed := [], estimated := [], claims := [] }
theorem K9_old : exclusions (bound maxErrorProven' 0) (mixedV.toCandidate.facts mixedV.profile) = [] :=
  by decide +kernel

/-- K9a: evidence of `fixedImpl` cannot be listed for a handle with `fixed`'s subject and
another function. -/
theorem K9a (v : Valued2 scale W) (hv : v.handle = hMixed) : r4E ∉ v.evidence := fun hm =>
  fixed_ne_mixed ((v.tied r4E hm).1.trans hv)

/-- K9b (limit): a fresh piece of evidence for that handle carries exactly `fixed`'s product
claim, and its value is admitted. -/
def mixedE : Evid scale W := runE (ct hMixed (.within 2) 0 65535) idF wfW
def mixedV2 : Valued2 scale W := ⟨"mixed", hMixed, wordConvention, [mixedE], tied_one rfl rfl⟩
theorem K9b_limit : mixedE.claim = k1e.claim ∧
    exclusions (bound maxErrorObserved 2)
      ((mixedV2.toCandidate (useOf 0 65535) rfl).facts (mixedV2.profile (useOf 0 65535))) = [] :=
  ⟨rfl, by decide +kernel⟩

/-! ## K6-S2: the use's convention -/

def flipE : Evid scale W :=
  proofE (ct hFixed (.within 2) 4294901760 4294967295 [] flipConvention "flip") idF wfF
    fixedFlip_holds
def fixedFlipV : Valued2 scale W :=
  ⟨"fixedFlip", hFixed, flipConvention, [flipE], tied_one rfl rfl⟩

/-- The real form needs `flipConvention = wordConvention`, which is false; the mutant offers the
proven value 2 to the plain-convention use, where it does not hold (at the top word). -/
theorem K6_S2 : flipConvention ≠ (useOf 4294901760 4294967295).conv ∧
    (maxErrorProven', 2) ∈ (fixedFlipV.toCandidateM (useOf 4294901760 4294967295)).values ∧
    ¬ (∀ x : BitVec 32, Within [⟨4294901760, 4294967295⟩] (wordConvention.args x) →
      (Accuracy.within 2).Holds (scale x.toNat) (fixedImpl x).toNat) :=
  ⟨flip_ne_word, by decide +kernel, fun h => EC7_conv.2.2 ⟨rfl, h⟩⟩

/-! ## KENV-S2 (product limit): an environment-restricted observed value -/

def envE : Evid scale W := runE (ct hFixed (.within 1) 0 65535 [envFloat32]) idF wfW
def envV2 : Valued2 scale W := ⟨"fixedEnv", hFixed, wordConvention, [envE], tied_one rfl rfl⟩
theorem KENV_S2 :
    (envV2.toCandidate (useOf 0 65535 [envFloat32]) rfl).values = [(maxErrorObserved, 1)] ∧
    exclusions (bound maxErrorObserved 1)
      ((envV2.toCandidate (useOf 0 65535 [envFloat32]) rfl).facts
        (envV2.profile (useOf 0 65535 [envFloat32]))) ≠ [] := by decide +kernel

/-! ## KREF-S2: a refutation reaches the observed value's check -/

def refV2 : Valued2 scale W :=
  ⟨"fixedRef", hFixed, wordConvention, [krefE.toD.toEvid, krefR.toD.toEvid], by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩

/-- The mutant: ids specific to the range (B-full's), so the refutation is not read. -/
def refV2M : Valued2 scale W :=
  ⟨"fixedRef", hFixed, wordConvention,
    [krefE.withId (cidFull krefE.contract.key), krefR.withId (cidFull krefR.contract.key)], by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩

theorem KREF_S2 :
    exclusions (bound maxErrorObserved 2)
        ((refV2.toCandidate (useOf 65536 100000) rfl).facts (refV2.profile (useOf 65536 100000)))
      ≠ [] ∧
    exclusions (bound maxErrorObserved 2)
        ((refV2M.toCandidate (useOf 65536 100000) rfl).facts
          (refV2M.profile (useOf 65536 100000))) = [] := by decide +kernel

end EvidenceContracts

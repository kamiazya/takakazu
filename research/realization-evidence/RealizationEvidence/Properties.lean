import RealizationEvidence.Fixtures

/-!
# The registered properties

Each property is proved once on `adopts` (the shared form) and instantiated for B (`Adopted`),
C (`Link`, `Assured`) and D (`AdoptedD`) through the design's own ask. Limits are stated as
counterexamples, checked by the kernel (`decide`).
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

variable {cs : List Assurance.Claim} {a : Ask}

/-! ## P1: a `proven` ask is not adopted on `tested` evidence alone -/

theorem P1 (hl : a.level = .proven) (h : adopts cs [a] = true) :
    ∃ d ∈ cs, a.toReq.toRequirement.Supports d ∧ d.status = .proven := by
  obtain ⟨⟨d, hd, hs, hg, _⟩, _⟩ := adopts_one.1 h
  have h1 : a.level.toStatus ≤ d.status := hg.1
  rw [hl] at h1
  exact ⟨d, hd, hs, proven_le h1⟩

/-- P1 in contrapositive form: claims none of which is proven do not adopt a proven ask. -/
theorem P1' (hl : a.level = .proven)
    (h : ∀ d ∈ cs, a.toReq.toRequirement.Reads d → d.status ≠ .proven) :
    adopts cs [a] = false := by
  cases hb : adopts cs [a]
  · rfl
  · obtain ⟨d, hd, hs, hp⟩ := P1 hl hb
    exact absurd hp (h d hd hs.1)

/-! ## P2: a refutation that applies is never outweighed, at any level -/

theorem P2 {d : Assurance.Claim} (hd : d ∈ cs) (hr : a.toReq.toRequirement.Refutes d) :
    adopts cs [a] = false := by
  cases hb : adopts cs [a]
  · rfl
  · exact absurd ((adopts_one.1 hb).2.1 d hd hr) (level_ne_refuted a.level)

/-! ## P3: removing evidence, with and without an inventory -/

/-- Adoption against an inventory of the claims per id and subject. -/
def adoptsComplete (inv : Assurance.ClaimInventory) (cs : List Assurance.Claim)
    (asks : List Ask) : Bool :=
  (Assurance.checkAllowingComplete inv cs (asks.map Ask.toReq)).isEmpty

/-- With a matching inventory, adoption on a sublist gives adoption on the whole list: deletion
cannot turn a refusal into an adoption. The product's `checkAllowingComplete_of_sublist`. -/
theorem P3 {inv : Assurance.ClaimInventory} {cs cs' : List Assurance.Claim} {asks : List Ask}
    (hsub : cs'.Sublist cs)
    (hinv : ∀ r ∈ asks.map Ask.toReq, cs.countP r.toRequirement.reads = inv r.claim r.subject)
    (h : adoptsComplete inv cs' asks = true) : adoptsComplete inv cs asks = true := by
  unfold adoptsComplete at *
  rw [List.isEmpty_iff] at *
  exact Assurance.checkAllowingComplete_of_sublist hsub hinv h

/-- Without an inventory, deleting a refutation turns a refusal into an adoption at `tested`. -/
theorem P3_limit :
    adopts [cl "k" .refuted "s" 0 9, cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .tested] = false ∧
      adopts [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .tested] = true := by
  decide

/-! ## P4: evidence about another subject is not read -/

theorem P4 (h : ∀ d ∈ cs, d.id = a.claim → d.subject ≠ some a.subject) :
    adopts cs [a] = false := by
  cases hb : adopts cs [a]
  · rfl
  · obtain ⟨⟨d, hd, ⟨⟨hid, hsub⟩, _⟩, _⟩, _⟩ := adopts_one.1 hb
    exact absurd hsub (h d hd hid)

/-- The limit of P4: two different implementations under one subject share their evidence. The
subject is the identity, not the implementation term. -/
theorem P4_limit :
    directB.impl ≠ splitB.impl ∧
      adopts [cl "scale.realizes" .tested "rust: f" 0 maxWord]
        [ask "scale.realizes" "rust: f" 0 maxWord .tested] = true := by
  refine ⟨fun h => ?_, by decide⟩
  have := congrFun h (4294967295 : BitVec 32)
  change directImpl 4294967295 = splitImpl 4294967295 at this
  revert this
  decide

/-! ## P5: other ranges and other environments -/

theorem P5r (h : ∀ d ∈ cs, a.toReq.toRequirement.Reads d →
      ∀ E, d.domain = some E → a.range.sub E = false) :
    adopts cs [a] = false := by
  cases hb : adopts cs [a]
  · rfl
  · exact absurd (adopts_one.1 hb)
      (Assurance.Requirement.not_satisfiedWith_of_no_claim_over (D := a.range) rfl h)

theorem P5e {d : Assurance.Claim} {e : String} (hd : d ∈ cs)
    (hid : a.toReq.toRequirement.Reads d) (he : e ∈ d.carried) (hna : e ∉ a.allowed)
    (hone : ∀ d' ∈ cs, a.toReq.toRequirement.Supports d' → d.sameRange d' = true) :
    adopts cs [a] = false := by
  cases hb : adopts cs [a]
  · rfl
  · exact absurd (adopts_one.1 hb)
      (Assurance.Requirement.not_satisfiedAllowing_of_not_allowed hd hid he hna hone)

/-- The limit of P5e without `hone`: a second claim over another range that names no
environment supports the ask, and the claim that carries the environment is set aside. -/
theorem P5e_limit :
    adopts [cl "k" .tested "s" 0 99 ["env:e"], cl "k" .tested "s" 0 9]
      [ask "k" "s" 0 9 .tested] = true := by
  decide

/-- The limit of environments as names: a claim that names no environment is usable in every
environment. -/
theorem P5e_unnamed :
    adopts [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .tested] = true := by decide

/-! ## P6: an `assumed` claim, as a disallowed assumption -/

theorem P6 {d : Assurance.Claim} (hd : d ∈ cs) (hid : a.toReq.toRequirement.Reads d)
    (has : d.status = .assumed) (hna : d.id ∉ a.allowed)
    (hone : ∀ d' ∈ cs, a.toReq.toRequirement.Supports d' → d.sameRange d' = true) :
    adopts cs [a] = false :=
  P5e hd hid (by simp [Assurance.Claim.carried, has]) hna hone

/-! ## I3: the weaker record over the same range decides -/

theorem I3 :
    adopts [cl "k" .proven "s" 0 9, cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .proven] = false ∧
      adopts [cl "k" .proven "s" 0 9] [ask "k" "s" 0 9 .proven] = true := by
  decide

/-! ## I6: "allowed" is not "holds" -/

/-- An ask is adopted under an allowed environment name of which no record exists. -/
theorem I6 :
    adopts [cl "k" .tested "s" 0 9 ["env:e"]] [ask "k" "s" 0 9 .tested ["env:e"]] = true ∧
      ∀ d ∈ [cl "k" .tested "s" 0 9 ["env:e"]], d.id ≠ "env:e" := by
  refine ⟨by decide, ?_⟩
  intro d hd; simp at hd; subst hd; decide

/-! ## P9: tested adoption never gives the statement, over the design records -/

/-- The tested claim of the false candidate, keyed by its id and subject, over every word. -/
def falseClaims : List Assurance.Claim :=
  [cl falseB.claim .tested falseB.subject 0 maxWord]

/-- The false candidate, adopted at `tested` for every word within 2 in WGSL. -/
def falseAdopted : Adopted (m := scale) falseClaims needFullApprox wordConvention where
  chosen := falseB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  adopted := by decide
  proof := fun h => nomatch h

/-- **P9 (B).** No theorem can turn a tested adoption into the statement. -/
theorem P9B : ¬ ∀ (cs : List Assurance.Claim)
    (x : Adopted (m := scale) cs needFullApprox wordConvention),
      x.level = .tested → x.chosen.Statement :=
  fun h => falseB_not (h _ falseAdopted rfl)

/-- **P9 (D).** The same, for a realization of kind `.evidence`. -/
def falseD : RealizationD .evidence Site scale wordInterface :=
  { name := falseB.name, site := falseB.site, subject := falseB.subject, claim := falseB.claim,
    domain := falseB.domain, accuracy := falseB.accuracy, impl := falseB.impl, warrant := () }

def falseAdoptedD : AdoptedD (m := scale) falseClaims needFullApprox wordConvention where
  kind := .evidence
  chosen := falseD
  covers := fun _ h => h
  accuracy := rfl
  site := rfl
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  adopted := by decide
  kindOk := fun h => nomatch h

theorem P9D : ¬ ∀ (cs : List Assurance.Claim)
    (x : AdoptedD (m := scale) cs needFullApprox wordConvention),
      x.level = .tested →
        Realizes scale BitVec.toNat BitVec.toNat x.chosen.domain x.chosen.accuracy x.chosen.impl :=
  fun h => falseB_not (h _ falseAdoptedD rfl)

/-- **P9 (C).** The false property of `fixedImpl`, as a link and an assured implementation. -/
def fixedImplC : Impl wordInterface := ⟨fixedSubject, .wgsl, fixedImpl⟩

def falseProperty : Property wordInterface :=
  accuracyProperty scale falseB.claim (fun a => a < 2 ^ 32) .exact

def falseLink : Link fixedImplC wordConvention where
  property := falseProperty
  space := fun a => a < 2 ^ 32
  covers := fun _ h => h
  params := ["x"]
  bounds := ⟨[⟨0, 4294967295⟩], fun x _ => within_word x ⟨by omega, by have := x.isLt; omega⟩⟩
  level := .tested
  proof := fun h => nomatch h

def falseAssured : Assured falseClaims fixedImplC wordConvention :=
  ⟨[falseLink], by decide⟩

theorem P9C : ¬ ∀ (cs : List Assurance.Claim) (x : Assured cs fixedImplC wordConvention),
    ∀ l ∈ x.links, l.level = .tested → l.property.holds fixedImplC.run :=
  fun h => falseB_not (h _ falseAssured falseLink (List.mem_singleton_self _) rfl)

/-! ## P5n: the evidence is bound to the need -/

/-- Covering a range computed from bounds on one word implies covering every input the
convention passes. A helper of `no_full_from_tiers`. -/
theorem sub_inputs_of_within {params : List String} {intervals : List Assurance.Interval}
    {lo hi : Int} (h : (rangeOf params intervals).sub (inputs lo hi) = true) {w : BitVec 32}
    (hw : Within intervals [w]) : lo ≤ w.toNat ∧ (w.toNat : Int) ≤ hi := by
  match intervals, hw with
  | [i], ⟨hi', _⟩ =>
    simp only [Assurance.Domain.sub, inputs, List.all_cons, List.all_nil, Bool.and_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, rangeOf] at h
    obtain ⟨p, hp, _, hsub⟩ := h
    have hp2 : p.2 = i := by
      have := List.of_mem_zip hp
      exact List.mem_singleton.1 this.2
    rw [hp2] at hsub
    exact Assurance.Interval.sub_sound hsub hi'

/-- **P5n (B).** The tier evidence of E3 adopts nothing for every word: no `Adopted` exists for
`needFullApprox` under E3's claims, whatever the candidate, the parameter names, the bounds and
the level. -/
theorem no_full_from_tiers (x : Adopted (m := scale) e3Claims needFullApprox wordConvention) :
    False := by
  obtain ⟨d, hd, ⟨_, hcov⟩, hlev, _⟩ := x.evidence
  have hmax := x.inside (4294967295 : BitVec 32)
    (show (4294967295 : BitVec 32).toNat < 2 ^ 32 by decide)
  simp only [e3Claims, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have hc : (rangeOf x.params x.bounds.intervals).sub (inputs 0 65535) = true := hcov
    have := (sub_inputs_of_within hc hmax).2
    simp at this
  · have hc : (rangeOf x.params x.bounds.intervals).sub (inputs 65536 93623) = true := hcov
    have := (sub_inputs_of_within hc hmax).2
    simp at this
  · cases hl : x.level <;> rw [hl] at hlev <;> exact absurd hlev (by decide)

/-! ## P7: the strict realization is the proven special case -/

theorem P7B (r : Realization Site scale wordInterface) (s : String) :
    ofSub (toSub r s) = r ∧ (Fit needFull r ↔ CFit needFull (toCandidate r s)) :=
  ⟨rfl, fit_iff s⟩

theorem P7D (r : Realization Site scale wordInterface) (s : String) : ofD (toD r s) = r := rfl

theorem P7C (r : Realization Site scale wordInterface) (s : String) :
    (propertyOf r).holds (implOf r s).run :=
  propertyOf_holds r s

/-! ## P10: evidence for one contract is reused for a stronger contract under one id -/

/-- `fixed`, within 2, and the false exact statement of `fixedImpl`, under the same claim id and
subject, both adopted at `tested` by one claim. -/
def weakB : CandidateRealization Site scale wordInterface :=
  { fixedB with domain := fun a => a < 2 ^ 32 }

def strongB : CandidateRealization Site scale wordInterface :=
  { weakB with accuracy := .exact }

def p10Claims : List Assurance.Claim := [cl fixedB.claim .tested fixedSubject 0 maxWord]

def p10Weak : Adopted (m := scale) p10Claims needFullApprox wordConvention where
  chosen := weakB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  adopted := by decide
  proof := fun h => nomatch h

def p10Strong : Adopted (m := scale) p10Claims needFullApprox wordConvention where
  chosen := strongB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsFullApprox
  level := .tested
  adopted := by decide
  proof := fun h => nomatch h

theorem P10_limit : p10Weak.chosen.impl = p10Strong.chosen.impl ∧
    p10Weak.chosen.accuracy = .within 2 ∧ p10Strong.chosen.accuracy = .exact ∧
    ¬ p10Strong.chosen.Statement := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have := h.2 (10 : BitVec 32) (show (10 : BitVec 32).toNat < 2 ^ 32 by decide)
  change (fixedImpl (10 : BitVec 32)).toNat = scale (BitVec.toNat (10 : BitVec 32)) at this
  revert this
  decide

/-- The fixing condition: a claim id computed from the contract. -/
def accuracyTag : Accuracy → String
  | .exact => "exact"
  | .within t => "within" ++ toString t

def contractId (model : String) (g : Accuracy) (domainTag : String) : String :=
  model ++ "/" ++ accuracyTag g ++ "/" ++ domainTag

/-- With ids from the contract, the tested evidence of the weaker contract is not read for the
stronger one. -/
theorem P10_fixed :
    adopts [cl (contractId "scale" (.within 2) "word") .tested "s" 0 maxWord]
        [ask (contractId "scale" (.within 2) "word") "s" 0 maxWord .tested] = true ∧
      adopts [cl (contractId "scale" (.within 2) "word") .tested "s" 0 maxWord]
        [ask (contractId "scale" .exact "word") "s" 0 maxWord .tested] = false := by
  decide

/-! ## I7: the allowed names stay in the record -/

theorem I7 (x : Adopted (m := scale) cs needFullApprox wordConvention) :
    ∃ d ∈ cs, x.ask.toReq.toRequirement.Supports d ∧ ∀ n ∈ d.carried, n ∈ x.allowed := by
  obtain ⟨d, hd, hs, _, hc⟩ := x.evidence
  exact ⟨d, hd, hs, hc⟩

end RealizationEvidence

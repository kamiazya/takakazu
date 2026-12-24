import Evidentc.Realization.Generate
import Evidentc.Realization.FeasibleExamples

/-!
# Examples of generation from offers

On the fixtures of `Evidentc.Realization.FeasibleExamples`:

* from `split`, `direct` in WGSL and `direct` in Rust, `direct` in Rust is generated, its code is
  the Rust function that `Plan.toRust?` returns, and the record lists the code link and the
  entry's claim, each with one supporting claim, and the path `collect`, `selectFeasible`,
  `Plan.check`, `Plan.toRust?`;
* a non-empty profile refuses as `profileUnsupported`;
* nothing is merged: two offers with one `CandidateId` refuse as `collisions`, in either order,
  with the labels sorted, also `direct` and `narrowOffer`, whose contracts differ
  (`contracts_differ`), and two copies of one offer;
* the record of a generation lists the one label of the offer returned (`merged`);
* without the code link, the refusal is `selection`, and the subject of the failing requirement
  is the site and the reference `sha256:…` of exactly the code, not the generated text, and the
  digest is the one `sha256sum` gives for exactly the printed text of the function (a file
  with any other text does not match); the message of a printer is a reference;
* in place of the claim of `direct`, a claim about another text, a weaker one, one over a
  narrower range, or the claim beside a weaker record over its range: `direct` is dropped as
  `unmetAssurance` on the requirement `directAsked`, and the generation refuses; `ServesSpec`
  agrees on each (`example`s checked by the kernel);
* a further requirement that no claim meets refuses, and so does one over a range that is not
  well-formed, where `ServesSpec` holds and the check does not (`servesSpec_illFormed`);
* two feasible exact offers under the tie rule `refuse` refuse as `tie`, in either order;
* `fixed` (within `2`) for `needApprox` is generated without a hard bound, and under the bound
  `maxError ≤ 1` is excluded as `violates` and the generation refuses.

Each `#guard` is evaluated by compiled code; it is a test of these inputs, not a theorem.
-/

namespace Evidentc.Realization.GenerateExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
  Evidentc.Realization.RangeExamples Evidentc.Realization.OfferExamples
  Evidentc.Realization.CollectExamples Evidentc.Realization.FeasibleExamples

-- `direct` in Rust is generated, with the record of the support and the path.
#guard match Offer.generate (input [splitRust, directAt .wgsl, directAt .rust] directClaims) with
  | .ok g => g.record.chosen == (directAt .rust).candidateId && g.record.claim == "direct" &&
      g.record.support.map (·.2.length) == [1, 1] &&
      g.record.support.map (·.1.claim) == [codeLinkClaim, "direct"] &&
      g.record.path == Internal.Offer.GenerationPath.at .rust &&
      g.record.dropped.map (reasonName ·.2) == ["unmetAssurance", "unfit"] &&
      g.record.tieRule == none
  | .error _ => false

-- The code is the Rust function that `Plan.toRust?` returns for the plan chosen.
#guard match Offer.generate (input [directAt .rust] directClaims) with
  | .ok g => match g.code, Plan.toRust? askProven directClaims [.rust, .wgsl] g.chosen.plan
      g.chosen.offer.lowering smallRange.bounds "scale" with
    | .rust f, .ok f' => f == f'
    | _, _ => false
  | .error _ => false

-- One `CandidateId`: a collision with both labels, sorted, in either order.
#guard [[directAt .rust, directCopy], [directCopy, directAt .rust]].all fun os =>
  match Offer.generate (input os directClaims) with
  | .error (.collisions cs) => cs == [⟨(directAt .rust).candidateId, ["copy", "direct"]⟩]
  | _ => false

/-- A contract with a narrower domain than `direct`'s, still covering `needSmall`. -/
def narrowContract : Contract scale needSmall.interface :=
  { domain := fun a => a < 65536, accuracy := .exact }

/-- The implementation of `direct`, with another label. -/
def narrowImpl : Implementation needSmall.interface := { direct.impl with label := "narrow-impl" }

theorem narrow_holds : narrowContract.Holds narrowImpl.impl :=
  ⟨fun a (h : a < 65536) => representable a (by omega),
   fun x (h : x.toNat < 65536) => direct_realizes.2 x (show 7 * x.toNat < 2 ^ 32 by omega)⟩

/-- An entry of `narrowImpl` in Rust with the narrow contract and the claim id of `direct`. -/
def narrowEntry : Entry scale needSmall narrowImpl .rust where
  contract := narrowContract
  fit := .fits ⟨fun _ h => h, rfl, rfl⟩
  proof := some ⟨narrow_holds⟩
  claim := "direct"

/-- An offer with the `CandidateId` of `direct` in Rust, the same claim id, fit tag, proof and
accuracy, and another contract and labels. -/
def narrowOffer : Offer scale needSmall wordConvention where
  impl := narrowImpl
  lowering := directLowering
  site := .rust
  entries := [narrowEntry]
  label := "narrow"

/-- The two contracts differ: 100000 is in the domain of `direct` and not in the narrow one. -/
theorem contracts_differ : direct.contract ≠ narrowContract := by
  intro h
  have : direct.contract.domain 100000 = narrowContract.domain 100000 := by rw [h]
  have h1 : direct.contract.domain 100000 := show 7 * 100000 < 2 ^ 32 by decide
  rw [this] at h1
  exact absurd (show (100000 : Nat) < 65536 from h1) (by decide)

-- One `CandidateId` and contracts that differ in their domain: in either order a collision, so
-- that no contract is chosen by the order of the input.
#guard narrowOffer.candidateId == (directAt .rust).candidateId
#guard [[directAt .rust, narrowOffer], [narrowOffer, directAt .rust]].all fun os =>
  match Offer.generate (input os directClaims) with
  | .error (.collisions cs) => cs == [⟨(directAt .rust).candidateId, ["direct", "narrow"]⟩]
  | _ => false

-- Two copies of one offer collide too: they cannot be told apart from different domains.
#guard match Offer.generate (input [directAt .rust, directAt .rust] directClaims) with
  | .error (.collisions cs) => cs == [⟨(directAt .rust).candidateId, ["direct", "direct"]⟩]
  | _ => false

-- One `CandidateId` with different evidence refuses, naming it.
#guard match Offer.generate (input [directAt .rust, directTestedCopy] directClaims) with
  | .error (.collisions cs) => cs.map (·.id) == [(directAt .rust).candidateId]
  | _ => false

/-- The subjects of the failing requirements of the drops. -/
def dropSubjects (dr : List (CandidateId × DropReason)) : List String :=
  dr.flatMap fun e => match e.2 with
    | .unmetAssurance failing => failing.filterMap (·.subject)
    | _ => []

-- Without the code link, the selection refuses, and the subject is a reference.
#guard match
    Offer.generate (input [directAt .rust] [provenAbout "direct" .rust directRust 0 65535]) with
  | .error (.selection _ dr _) =>
      dropSubjects dr == [Offer.subjectRef (subject .rust directRust)] &&
        dropSubjects dr ==
          ["rust: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6"]
  | _ => false

-- The digest is the SHA-256 of exactly the printed text of the function (computed outside Lean:
-- `printf '%s' "$code" | sha256sum` on the bytes of `directRust`); a file matches it only if it
-- holds exactly that text.
#guard Sha256.hex directRust ==
  "c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6"
#guard Offer.subjectRef (subject .wgsl "fn f() {}") == "wgsl: " ++ Offer.textRef "fn f() {}"

-- An offer with the claim id of the code link on an entry is dropped with its id in clear,
-- and `direct` in Rust is generated.
#guard match Offer.generate (input [reservedWgsl, directAt .rust] directClaims) with
  | .ok g => g.chosen.offer.candidateId == (directAt .rust).candidateId &&
      g.record.dropped.map (fun d => (d.1 == reservedWgsl.candidateId, reasonName d.2)) ==
        [(true, "reservedClaim")]
  | .error _ => false

-- A missing objective refuses before the selection: the record reported chose nothing.
#guard match Offer.generate { input [directAt .rust] directClaims with
    quality := { leastFirst with objectives := [{ name := "latency", lowerIsBetter := true }] } }
    with
  | .error (.selection r _ (.missingObjective _)) => r.considered.isEmpty &&
      match r.decision with
      | .refused => true
      | _ => false
  | _ => false

-- The message of a printer that refused is reported by reference.
#guard match Internal.Offer.reportDrop (.notGenerated (.notLowerable "fn f() {}")) with
  | .notGenerated (.notLowerable msg) => msg == Offer.textRef "fn f() {}"
  | _ => false

-- A non-empty profile refuses, whatever the offers.
#guard match Offer.generate { input [directAt .rust] directClaims with
    profile := [{ claim := "direct", required := .proven }] } with
  | .error .profileUnsupported => true
  | _ => false

-- The record lists the one label of the offer returned.
#guard match Offer.generate (input [splitRust, directAt .rust] directClaims) with
  | .ok g => g.record.merged == ["direct"]
  | .error _ => false

-- Collision labels are sorted, whatever the order of the input.
#guard [[directTestedCopy, directAt .rust], [directAt .rust, directTestedCopy]].all fun os =>
  match Offer.generate (input os directClaims) with
  | .error (.collisions cs) => cs.map (·.labels) == [["direct", "tested"]]
  | _ => false

/-! ## The support of the claim of `direct` -/

/-- The requirement checked of the claim of `direct` when `direct` in Rust is generated: about
its Rust text, over the range of `needSmall`. -/
def directAsked : Assurance.Requirement :=
  { claim := "direct", required := .proven,
    subject := some (subject .rust directRust), domain := some (inputs 0 65535) }

/-- The claim of `direct` in `directClaims`. -/
def directClaim : Assurance.Claim := provenAbout "direct" .rust directRust 0 65535

/-- The code link in `directClaims`. -/
def linkClaim : Assurance.Claim := provenAbout codeLinkClaim .rust directRust 0 65535

/-- The claim of `direct`, about the Rust text of `split`. -/
def otherTextClaim : Assurance.Claim :=
  { directClaim with subject := some (subject .rust Examples.splitRust) }

/-- The claim of `direct`, tested only. -/
def weakerClaim : Assurance.Claim := { directClaim with status := .tested }

/-- The claim of `direct`, over the inputs below `11` only. -/
def narrowerClaim : Assurance.Claim := { directClaim with domain := some (inputs 0 10) }

/-- The requirements of the drops that are `unmetAssurance`, for the examples. -/
def dropFailing (dr : List (CandidateId × DropReason)) : List (List Assurance.Requirement) :=
  dr.filterMap fun e => match e.2 with
    | .unmetAssurance failing => some failing
    | _ => none

-- `direct` in Rust is generated, and the last entry of its support is `directAsked`, served by
-- the claim of `direct`.
#guard match Offer.generate (input [directAt .rust] directClaims) with
  | .ok g => (g.record.support.map fun e => (e.1, e.2.map (·.id))).getLast? ==
      some (directAsked, ["direct"])
  | .error _ => false

-- In place of the claim of `direct`, a claim about another text, a weaker one, or one over a
-- narrower range: `direct` is dropped as `unmetAssurance` on `directAsked` (by reference), and
-- the generation refuses with nothing considered. The same with a weaker record beside the
-- claim of `direct` over its range.
#guard [[otherTextClaim, linkClaim], [weakerClaim, linkClaim], [narrowerClaim, linkClaim],
    [directClaim, weakerClaim, linkClaim]].all fun cs =>
  match Offer.generate (input [directAt .rust] cs) with
  | .error (.selection r dr .notChosen) => r.considered.isEmpty &&
      dropFailing dr == [[Offer.reportRequirement directAsked]]
  | _ => false

-- The computed support of `directAsked`: the claim of `direct`, and none of the others.
#guard (supportingClaims directClaims directAsked).map (·.id) == ["direct"]
#guard [otherTextClaim, weakerClaim, narrowerClaim].all fun k =>
  (supportingClaims [k] directAsked).isEmpty
#guard (supportingClaims [directClaim, weakerClaim] directAsked).isEmpty

-- The claim of `direct` meets the specification among `directClaims`.
example : ServesSpec directClaims directAsked directClaim := by
  refine ⟨rfl, rfl, fun x hx => ?_, ⟨rfl, by decide, rfl⟩, fun d hd hid _ _ => ?_⟩
  · intro q hq
    simp only [inputs, List.mem_singleton] at hq
    subst hq
    have := hx _ (List.mem_singleton.2 rfl)
    simp only [Assurance.Interval.Mem] at this ⊢
    omega
  · simp only [directClaims, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨rfl, by decide, rfl⟩
    · exact absurd hid (by decide)

-- Another subject: the claim is about the text of `split`.
example : ¬ ServesSpec [otherTextClaim] directAsked otherTextClaim := fun h => by
  have h2 := h.2.1
  simp [otherTextClaim, directClaim, provenAbout, directAsked, subject, Examples.splitRust,
    directRust, siteName] at h2

-- A weaker level: `tested` does not reach `proven`.
example : ¬ ServesSpec [weakerClaim] directAsked weakerClaim := fun h =>
  nomatch h.2.2.2.1.1

-- Another range: the input `11` is asked for and not claimed.
example : ¬ ServesSpec [narrowerClaim] directAsked narrowerClaim := fun h => by
  have hcov := h.2.2.1 (fun _ => 11) (fun q hq => by
    simp only [inputs, List.mem_singleton] at hq
    subst hq
    simp only [Assurance.Interval.Mem]
    omega)
  have := hcov _ (List.mem_singleton.2 rfl)
  simp only [Assurance.Interval.Mem] at this
  omega

-- A weaker record over the same range defeats the claim of `direct`.
example : ¬ ServesSpec [directClaim, weakerClaim] directAsked directClaim := fun h =>
  nomatch (h.2.2.2.2 weakerClaim (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) rfl rfl
    fun _ => Iff.rfl).1

/-! ## Further requirements -/

/-- A further requirement that no claim of `directClaims` meets: a proven claim `bit-exact`. -/
def bitExact : Further :=
  { requirement := { claim := "bit-exact", required := .proven }, level := .proven }

-- `direct` is dropped on the further requirement, and the generation refuses.
#guard match Offer.generate
    { input [directAt .rust] directClaims with request := { askProven with further := [bitExact] } }
    with
  | .error (.selection r dr .notChosen) => r.considered.isEmpty &&
      dropFailing dr == [[bitExact.requirement]]
  | _ => false

/-- A further requirement over the range `20 ≤ x ≤ 10`, which is not well-formed. -/
def illFormed : Further :=
  { requirement := { claim := "c", required := .proven, domain := some ⟨[("x", ⟨20, 10⟩)]⟩ },
    level := .proven }

/-- A proven claim `c` over `0 ≤ x ≤ 1`. -/
def illFormedClaim : Assurance.Claim :=
  { id := "c", status := .proven, evidence := "", scope := "", premises := [],
    assumptions := [], domain := some ⟨[("x", ⟨0, 1⟩)]⟩ }

/-- **The two judgments differ on a range that is not well-formed.** A requirement over the
empty range `20 ≤ x ≤ 10` and a claim over `0 ≤ x ≤ 1`: by the meaning of a range the claim
covers it (an empty range is inside every range), and `ServesSpec` holds; `Domain.sub` answers
`false`, and `supportingClaims` lists nothing. The library documents this answer as the
conservative one, and refuses such a range (`Requirement.WellRanged`). -/
theorem servesSpec_illFormed :
    ServesSpec [illFormedClaim] illFormed.requirement illFormedClaim ∧
      supportingClaims [illFormedClaim] illFormed.requirement = [] := by
  refine ⟨⟨rfl, rfl, fun x hx => ?_, ⟨rfl, by decide, rfl⟩, ?_⟩, by decide⟩
  · have := hx _ (List.mem_singleton.2 rfl)
    simp only [Assurance.Interval.Mem] at this
    omega
  · intro d hd _ _ _
    rw [List.mem_singleton.1 hd]
    exact ⟨rfl, by decide, rfl⟩

-- As a further requirement, the conservative answer: `direct` is dropped on it, and the
-- generation refuses.
#guard match Offer.generate { input [directAt .rust] (directClaims ++ [illFormedClaim]) with
    request := { askProven with further := [illFormed] } } with
  | .error (.selection r dr .notChosen) => r.considered.isEmpty &&
      dropFailing dr == [[illFormed.requirement]]
  | _ => false

/-! ## Ties -/

/-- The claim of `split` and the code link, about its Rust text. -/
def splitClaims : List Assurance.Claim :=
  [provenAbout "split" .rust Examples.splitRust 0 65535,
    provenAbout codeLinkClaim .rust Examples.splitRust 0 65535]

-- `direct` and `split` are both exact and both feasible. Under the rule `refuse` the tie is
-- refused, in either order, with both keys; under `leastName` (`leastFirst`) `split` (label
-- `zzz`) is generated: the least `CandidateId` in `CandidateId.order`, the labels not read.
#guard [[directAt .rust, splitRust], [splitRust, directAt .rust]].all fun os =>
  match Offer.generate { input os (directClaims ++ splitClaims) with
      quality := { leastFirst with tie := .refuse } } with
  | .error (.selection r [] .notChosen) => r.considered.length == 2 && match r.decision with
    | .tie ks => ks.mergeSort CandidateId.order.le ==
        [(directAt .rust).candidateId, splitRust.candidateId].mergeSort CandidateId.order.le
    | _ => false
  | _ => false
#guard match Offer.generate (input [directAt .rust, splitRust] (directClaims ++ splitClaims)) with
  | .ok g => g.record.tieRule == some .leastName && g.chosen.offer.label == "zzz" &&
      g.chosen.offer.candidateId == splitRust.candidateId
  | .error _ => false

/-! ## A hard bound on the error -/

/-- The range of `needApprox`: the words below `65536`. -/
def approxRange : RangeForm needApprox wordConvention where
  intervals := [⟨0, 65535⟩]
  sound := fun x (h : x.toNat < 65536) => within_word x ⟨by omega, by omega⟩
  represented := fun a (h : a < 65536) => representable a (by omega)
  complete := none

/-- The contract of `fixed` (within `2`) in WGSL, with its fit and its proof. -/
def fixedEntry : Entry scale needApprox fixed.impl .wgsl where
  contract := fixed.contract
  fit := .fits ⟨fun _ h => h, rfl, rfl⟩
  proof := some ⟨fixed.realizes⟩
  claim := "fixed"

/-- `fixed`, offered in WGSL for `needApprox`. -/
def fixedAt : Offer scale needApprox wordConvention where
  impl := fixed.impl
  lowering := fixedLowering
  site := .wgsl
  entries := [fixedEntry]
  label := "fixed"

/-- The input for `needApprox` with `fixedAt`, its claims, and the quality requirement `q`. -/
def approxInput (q : Quality.Requirement) : GenerationInput scale needApprox wordConvention where
  request := askProven
  range := approxRange
  claims := [provenAbout "fixed" .wgsl fixedWgsl 0 65535,
    provenAbout codeLinkClaim .wgsl fixedWgsl 0 65535]
  available := [.rust, .wgsl]
  name := "scale"
  quality := q
  profile := []
  offers := [fixedAt]

-- Without a hard bound `fixed` is generated, with its WGSL text.
#guard match Offer.generate (approxInput leastFirst) with
  | .ok g => g.chosen.offer.label == "fixed" && g.code.print == fixedWgsl
  | .error _ => false

-- Under the bound `maxError ≤ 1` its error bound `2` exceeds the limit: `fixed` is excluded by
-- the selection as `violates`, with its value, and the generation refuses.
#guard match Offer.generate (approxInput { leastFirst with hard := [⟨errorMetric, 1⟩] }) with
  | .error (.selection r [] .notChosen) =>
      r.excluded.map (·.2) == [[.violates ⟨errorMetric, 1⟩ 2]] && match r.decision with
        | .refused => true
        | _ => false
  | _ => false

end Evidentc.Realization.GenerateExamples

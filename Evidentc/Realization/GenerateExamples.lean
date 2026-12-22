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
  digest is the one `sha256sum` gives for the code; the message of a printer is a reference.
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
      g.record.path == Offer.GenerationPath.at .rust &&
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

-- The digest is the SHA-256 of exactly the code text, as `sha256sum` of the written file gives
-- (computed outside Lean: `printf '%s' "$code" | sha256sum` on the bytes of `directRust`).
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
#guard match Offer.reportDrop (.notGenerated (.notLowerable "fn f() {}")) with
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

end Evidentc.Realization.GenerateExamples

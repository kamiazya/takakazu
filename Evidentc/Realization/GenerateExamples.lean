import Evidentc.Realization.Generate
import Evidentc.Realization.FeasibleExamples

/-!
# Examples of generation from offers

On the fixtures of `Evidentc.Realization.FeasibleExamples`:

* from `split`, `direct` in WGSL and `direct` in Rust, `direct` in Rust is generated, its code is
  the Rust function that `Plan.toRust?` returns, and the record lists the code link and the
  entry's claim, each with one supporting claim, and the path `collect`, `selectFeasible`,
  `Plan.check`, `Plan.toRust?`;
* two offers with one `CandidateId` and one summary are merged, and generation goes on;
* two offers with one `CandidateId` and different summaries refuse as `collisions`;
* without the code link, the refusal is `selection`, and the subject of the failing requirement
  is the reference `sha256:…`, not the generated text; so is the message of a printer.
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

-- One `CandidateId` with one summary is merged.
#guard match Offer.generate (input [directAt .rust, directCopy] directClaims) with
  | .ok g => g.chosen.offer.label == "direct"
  | .error _ => false

-- One `CandidateId` with different summaries refuses, naming it.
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
  | .error (.selection _ dr) =>
      dropSubjects dr == [Offer.subjectRef (subject .rust directRust)] &&
        (dropSubjects dr).all (·.startsWith "sha256:")
  | _ => false

-- The message of a printer that refused is reported by reference.
#guard match Offer.reportDrop (.notGenerated (.notLowerable "fn f() {}")) with
  | .notGenerated (.notLowerable msg) => msg == Offer.subjectRef "fn f() {}"
  | _ => false

end Evidentc.Realization.GenerateExamples

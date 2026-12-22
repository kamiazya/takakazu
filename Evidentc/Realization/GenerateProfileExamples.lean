import Evidentc.Realization.GenerateProfile
import Evidentc.Realization.GenerateExamples

/-!
# Examples of generation under a profile of levels (research prototype)

On the fixtures of `Evidentc.Realization.FeasibleExamples`, under the provisional assumption of
`Evidentc.Realization.GenerateProfile`:

* a profile asking `bitexact` proven over `[0, 65535]`, with a claim about the Rust text of
  `direct` over that range: `direct` in Rust is generated, the profile is kept, and the
  requirement is in the support of the profile with its one claim, about that text;
* without that claim, `direct` is dropped by the profile, named, and generation refuses;
* a requirement over `[0, 100]`, narrower than the range `direct` is used over, drops `direct`
  as `profileDomain`, naming the requirement, even with a claim over that narrow range;
* a requirement at level `assumed`, one with the claim id of the code link, one without a
  domain, and one that states a subject are unsupported: the refusal names each;
* with the empty profile the result is that of `Offer.generate`.
-/

namespace Evidentc.Realization.GenerateProfileExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
  Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples

/-- `bitexact`, proven, over `[0, 65535]`. -/
def bitexact : Assurance.Requirement :=
  { claim := "bitexact", required := .proven, domain := some (inputs 0 65535) }

/-- The claims of `direct`, and a `bitexact` claim about its Rust text over `[0, 65535]`. -/
def bitexactClaims : List Assurance.Claim :=
  directClaims ++ [provenAbout "bitexact" .rust directRust 0 65535]

/-- The input with the offers `os`, the claims `cs` and the profile `p`. -/
def profiled (os : List (Offer scale needSmall wordConvention)) (cs : List Assurance.Claim)
    (p : Assurance.Profile) : GenerationInput scale needSmall wordConvention :=
  { input os cs with profile := p }

-- The profile is met: `direct` in Rust, the profile kept, and its support about the code.
#guard match Offer.generateProfiled (profiled [directAt .rust] bitexactClaims [bitexact]) with
  | .ok g => g.generated.chosen.offer.candidateId == (directAt .rust).candidateId &&
      g.profile == [bitexact] && g.code.print == g.generated.code.print &&
      g.profileSupport.map (·.2.length) == [1] &&
      g.profileSupport.map (·.1.subject) == [some (subject .rust directRust)] &&
      g.profileDropped.isEmpty
  | .error _ => false

-- Without the claim, `direct` is dropped by the profile, by its `CandidateId`, and nothing is
-- generated; the profile is kept in the refusal.
#guard match Offer.generateProfiled (profiled [directAt .rust] directClaims [bitexact]) with
  | .error (.refusal p (.selection _ _ _) dr) => p == [bitexact] &&
      dr.map (fun d => (d.1 == (directAt .rust).candidateId, reasonName d.2)) ==
        [(true, "unmetAssurance")]
  | _ => false

/-- `bitexact` over `[0, 100]`, narrower than the range `direct` is used over. -/
def narrowReq : Assurance.Requirement := { bitexact with domain := some (inputs 0 100) }

-- A narrower domain drops the offer, naming the requirement, even with a claim over it.
#guard match Offer.generateProfiled (profiled [directAt .rust]
    (directClaims ++ [provenAbout "bitexact" .rust directRust 0 100]) [narrowReq]) with
  | .error (.refusal _ _ dr) => dr.map (fun d => match d.2 with
      | .profileDomain r => r == narrowReq
      | _ => false) == [true]
  | _ => false

/-- Requirements that are not accepted. -/
def assumedReq : Assurance.Requirement := { bitexact with required := .assumed }
def linkReq : Assurance.Requirement := { bitexact with claim := codeLinkClaim }
def noDomain : Assurance.Requirement := { bitexact with domain := none }
def withSubject : Assurance.Requirement :=
  { bitexact with subject := some (subject .rust directRust) }

-- Each unsupported requirement is named; an accepted one is not.
#guard match Offer.generateProfiled (profiled [directAt .rust] bitexactClaims
    [bitexact, assumedReq, linkReq, noDomain, withSubject]) with
  | .error (.unsupported p rs) =>
      p.length == 5 && rs == [assumedReq, linkReq, noDomain, withSubject]
  | _ => false

-- With the empty profile, the code is that of `Offer.generate`.
#guard match Offer.generateProfiled (profiled [directAt .rust] directClaims []),
    Offer.generate (input [directAt .rust] directClaims) with
  | .ok g, .ok g' => g.code.print == g'.code.print && g.profileSupport.isEmpty
  | _, _ => false

end Evidentc.Realization.GenerateProfileExamples

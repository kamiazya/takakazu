import Evidentc.Realization.Collect
import Evidentc.Realization.OfferExamples

/-!
# Examples of collecting offers and of their candidates

On the fixtures of `Evidentc.Realization.OfferExamples`:

* nothing is merged: two copies of `direct` in Rust with different labels collide, in either
  order, with the labels sorted; so do two exact duplicates, two that differ only in the
  accuracy, and two with one label, one accuracy and different domains;
* `direct` in Rust with its proof and with tested evidence only have one `CandidateId`: a
  collision, with both labels, and no offer is returned;
* `direct` and `split` in Rust are two candidates, returned as given;
* in Rust `direct` is a candidate with the error bound of its one fitting entry; in WGSL, which
  `needSmall` does not admit, it has no fitting entry (`noFit`); with two fitting entries it is
  `ambiguous`; under a name that the printers may not emit, `notGenerated`.
-/

namespace Evidentc.Realization.CollectExamples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Examples
  Evidentc.Realization.OfferExamples

/-- `direct` in Rust under another label. -/
def directCopy : Offer scale needSmall wordConvention := { directAt .rust with label := "copy" }

-- One `CandidateId`: a collision, not a merge, with the labels sorted in either order.
#guard match Offer.collect [directAt .rust, directCopy] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["copy", "direct"]⟩]
  | .ok _ => false
#guard match Offer.collect [directCopy, directAt .rust] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["copy", "direct"]⟩]
  | .ok _ => false

-- An exact duplicate collides too: it cannot be told apart from an offer with another domain.
#guard match Offer.collect [directAt .rust, directAt .rust] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["direct", "direct"]⟩]
  | .ok _ => false

/-- `direct` in Rust with tested evidence only, under another label. -/
def directTestedCopy : Offer scale needSmall wordConvention :=
  { directTestedAt with label := "tested" }

-- One `CandidateId`, different summaries: a collision with both labels, and no offer.
#guard match Offer.collect [directAt .rust, directTestedCopy, splitRust] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["direct", "tested"]⟩]
  | .ok _ => false

/-- `direct` in Rust with one entry of the accuracy `acc`, an unknown fit and no proof. -/
def directWith (acc : Accuracy) (l : String) : Offer scale needSmall wordConvention :=
  { directAt .rust with
    entries := [{ contract := { direct.contract with accuracy := acc }, fit := .unknown .domain,
                  proof := none, claim := "direct" }]
    label := l }

-- The same but for the accuracy: a collision, not a merge.
#guard match Offer.collect [directWith .exact "exact", directWith (.within 2) "within"] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["exact", "within"]⟩]
  | .ok _ => false

/-- `direct` in Rust with one entry of the domain `d`, its accuracy, an unknown fit and no
proof. -/
def directOn (d : Nat → Prop) : Offer scale needSmall wordConvention :=
  { directAt .rust with
    entries := [{ contract := { direct.contract with domain := d }, fit := .unknown .domain,
                  proof := none, claim := "direct" }] }

-- One label and one accuracy, but different domains: a collision, so that the contract used
-- never depends on the order of the input.
#guard match Offer.collect [directOn direct.contract.domain, directOn fun _ => False] with
  | .error cs => cs == [⟨(directAt .rust).candidateId, ["direct", "direct"]⟩]
  | .ok _ => false

-- Two `CandidateId`s: both offers, as given.
#guard match Offer.collect [splitRust, directAt .rust] with
  | .ok os => os.map (·.label) == ["zzz", "direct"]
  | .error _ => false

-- In Rust, `direct` is a candidate with the error bound `0` of its one fitting entry.
#guard match (directAt .rust).toCandidate "scale" [] with
  | .ok c => c.key == (directAt .rust).candidateId && c.values == [(errorMetric, 0)]
  | .error _ => false

-- A name that the printers may not emit: the code is not generated, and there is no candidate.
#guard (directAt .rust).toCandidate "1scale" [] matches .error (.notGenerated (.invalidName _))

-- In WGSL it has no fitting entry.
#guard (directAt .wgsl).toCandidate "scale" [] matches .error .noFit

/-- `direct` in Rust with its entry twice. -/
def directTwice : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [directEntry .rust, directEntry .rust] }

-- Two fitting entries: `ambiguous`, never one of them picked.
#guard directTwice.toCandidate "scale" [] matches .error (.ambiguous 2)

end Evidentc.Realization.CollectExamples

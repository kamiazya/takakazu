import Governance

/-!
# Evidence monotonicity of `assess` (research sketch, #711)

Not part of `governance/`. Checked with `cd governance && lake env lean <this file>`.

`assess` judges one request as complete: it is **not** monotone under deleting request items
(`stale_removal_strengthens`, `opposition_removal_strengthens` below). It is monotone under the
order `Weaker`: fewer meeting valid supports, no less valid opposition, no less staleness.
Evidence monotonicity of the whole evaluator therefore reduces to a property of the collector:
a degradation of the files must produce a request that is `Weaker` than the original one.
-/

namespace Monotone

open Governance Governance.Spec
open Evident.Verification.Assurance (Status)

/-- `q'` carries no more for the requirement `r` than `q`. -/
structure Weaker (q' q : Request) (r : Requirement) : Prop where
  support : ∀ e ∈ q'.evidence, ValidSupport q' r e → Meets r e →
    ∃ e₀ ∈ q.evidence, ValidSupport q r e₀ ∧ Meets r e₀
  opposition : ∀ e ∈ q.evidence, ValidOpposition q r e →
    ∃ e₁ ∈ q'.evidence, ValidOpposition q' r e₁
  stale : ¬ Fresh q r → ¬ Fresh q' r

theorem satisfied_of_weaker {q q' : Request} {r : Requirement} (h : Weaker q' q r)
    (hs : Satisfied q' r) : Satisfied q r := by
  obtain ⟨hf, ⟨e, he, hsup, hm⟩, hno⟩ := hs
  refine ⟨Classical.byContradiction fun hn => h.stale hn hf, h.support e he hsup hm, ?_⟩
  rintro ⟨e₀, he₀, hopp⟩
  exact hno (h.opposition e₀ he₀ hopp)

/-- Per criterion: met under the weaker request implies met under the original one. -/
theorem judge_none_of_weaker {q q' : Request} {r : Requirement} (h : Weaker q' q r)
    (hj : q'.judge r = none) : q.judge r = none :=
  Request.judge_none_iff.mpr (satisfied_of_weaker h (Request.judge_none_iff.mp hj))

/-- The gate: eligible under the weaker request implies eligible under the original one, when
the original is well posed and both ask for the same destination. -/
theorem eligible_of_weaker {q q' : Request} {P : Policy} (hw : WellPosed q P)
    (hd : q'.destination = q.destination) (h : ∀ r, Weaker q' q r)
    (he : q'.outcome P = .eligible) : q.outcome P = .eligible := by
  rw [Request.outcome_eligible_iff] at he ⊢
  obtain ⟨_, d, hsel, hall⟩ := he
  refine ⟨hw, d, ?_, fun r hr => satisfied_of_weaker (h r) (hall r hr)⟩
  simpa [Selects, hd] using hsel

/-! ## Deleting request items is not monotone -/

def req : Requirement :=
  { criterion := ⟨"c"⟩, claim := ⟨"c"⟩, accepts := [.mechanical], meetsWith := [.proven] }

def item (id : String) (dir : Direction) (v : Validation) : EvidenceRef :=
  { id, subject := ⟨"u"⟩, revision := ⟨"r", none⟩, claim := ⟨"c"⟩,
    evidenceClass := .mechanical, direction := dir, status := .proven, scope := "s",
    source := "x", validation := v }

def request (es : List EvidenceRef) : Request :=
  { result := ⟨"u"⟩, revision := ⟨"r", none⟩, destination := .evidentcCore, scope := "s",
    evidenceSnapshot := "x", evidence := es }

/-- Removing an unverified item turns `invalidEvidence` into met. -/
theorem stale_removal_strengthens :
    (request [item "a" .supports .validated, item "b" .supports .unverified]).judge req =
        some .invalidEvidence ∧
      (request [item "a" .supports .validated]).judge req = none := by
  decide

/-- Removing an opposing item turns `conflicting` into met. -/
theorem opposition_removal_strengthens :
    (request [item "a" .supports .validated, item "b" .opposes .validated]).judge req =
        some .conflicting ∧
      (request [item "a" .supports .validated]).judge req = none := by
  decide

end Monotone

#print axioms Monotone.judge_none_of_weaker
#print axioms Monotone.eligible_of_weaker
#print axioms Monotone.stale_removal_strengthens
#print axioms Monotone.opposition_removal_strengthens

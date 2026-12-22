import RealizationEvidence.Properties

/-!
# Negative controls

Each mutant changes the adoption (or a record) in one place. For each, one theorem shows on an
exact witness that the prototype gives the registered answer and the mutant does not, so the
property is falsified for the mutant. The judgements here are deliberately wrong; nothing else
in the package uses them.
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

/-- M1: the level is ignored, every ask checked at `tested`. -/
def adoptsM1 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  adopts cs (asks.map fun a => { a with level := .tested })

theorem M1_caught :
    adopts [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .proven] = false ∧
      adoptsM1 [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .proven] = true := by decide

/-- M2: refuted claims are filtered out before the check. -/
def adoptsM2 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  adopts (cs.filter fun c => decide (c.status ≠ .refuted)) asks

theorem M2_caught :
    adopts [cl "k" .tested "s" 0 9, cl "k" .refuted "s" 0 9] [ask "k" "s" 0 9 .tested] = false ∧
      adoptsM2 [cl "k" .tested "s" 0 9, cl "k" .refuted "s" 0 9]
        [ask "k" "s" 0 9 .tested] = true := by decide

/-- M3: evidence keyed without implementation identity: subjects erased from claims and asks. -/
def adoptsM3 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  (Assurance.checkAllowing (cs.map fun c => { c with subject := none })
    (asks.map fun a => { a.toReq with subject := none })).isEmpty

theorem M3_caught :
    adopts [cl "scale.realizes" .tested "rust: directImpl" 0 maxWord]
        [ask "scale.realizes" "rust: splitImpl" 0 maxWord .tested] = false ∧
      adoptsM3 [cl "scale.realizes" .tested "rust: directImpl" 0 maxWord]
        [ask "scale.realizes" "rust: splitImpl" 0 maxWord .tested] = true := by decide

/-- M4: ranges dropped from claims and asks. -/
def adoptsM4 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  (Assurance.checkAllowing (cs.map fun c => { c with domain := none })
    (asks.map fun a => { a.toReq with domain := none })).isEmpty

theorem M4_caught :
    adopts [c1, c2] [ask fixed.claim fixedSubject 65536 maxWord .tested] = false ∧
      adoptsM4 [c1, c2] [ask fixed.claim fixedSubject 65536 maxWord .tested] = true := by decide

/-- M5: the allowlist bypassed: every name carried by the claims is allowed. -/
def adoptsM5 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  adopts cs (asks.map fun a => { a with allowed := cs.flatMap (·.carried) })

theorem M5_caught :
    adopts [cl "k" .tested "s" 0 9 ["env:e"]] [ask "k" "s" 0 9 .tested] = false ∧
      adoptsM5 [cl "k" .tested "s" 0 9 ["env:e"]] [ask "k" "s" 0 9 .tested] = true := by decide

/-- M6: tested promoted to the statement. Any such promotion is inconsistent. -/
theorem M6_inconsistent (promote : ∀ (cs : List Assurance.Claim)
    (x : Adopted (m := scale) cs needFullApprox wordConvention),
      x.level = .tested → x.chosen.Statement) : False :=
  falseB_not (promote _ falseAdopted rfl)

/-- M7 (B′): an adopted record without the `proof` field; a forged proven claim suffices. -/
structure AdoptedNoProof (cs : List Assurance.Claim) (need : Need Site Nat)
    (conv : Convention need.interface) where
  chosen : CandidateRealization Site scale need.interface
  fit : CFit need chosen
  params : List String
  bounds : Bounds need conv
  level : Level
  allowed : List String := []
  adopted : adopts cs [chosen.ask params bounds.intervals level allowed] = true

def forged : List Assurance.Claim := [cl falseB.claim .proven falseB.subject 0 maxWord]

def M7_record : AdoptedNoProof forged needFullApprox wordConvention where
  chosen := falseB
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  params := ["x"]
  bounds := boundsFullApprox
  level := .proven
  adopted := by decide

theorem M7_caught : (M7_record.level = .proven ∧ ¬ M7_record.chosen.Statement) ∧
    ¬ ∃ x : Adopted (m := scale) forged needFullApprox wordConvention,
      x.chosen = falseB ∧ x.level = .proven :=
  ⟨⟨rfl, falseB_not⟩, fun ⟨x, hc, hl⟩ => falseB_not (hc ▸ x.proof hl)⟩

/-- M8: the complete check with the count ignored. -/
def adoptsCompleteM8 (_inv : Assurance.ClaimInventory) (cs : List Assurance.Claim)
    (asks : List Ask) : Bool :=
  adopts cs asks

def inv2 : Assurance.ClaimInventory := fun id s => if id = "k" ∧ s = some "s" then 2 else 0

theorem M8_caught :
    (adoptsComplete inv2 [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .tested] = false ∧
      adoptsComplete inv2 [cl "k" .refuted "s" 0 9, cl "k" .tested "s" 0 9]
        [ask "k" "s" 0 9 .tested] = false) ∧
    (adoptsCompleteM8 inv2 [cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .tested] = true ∧
      adoptsCompleteM8 inv2 [cl "k" .refuted "s" 0 9, cl "k" .tested "s" 0 9]
        [ask "k" "s" 0 9 .tested] = false) := by decide

/-- M9: the range of the ask written freely, not computed from bounds. -/
structure AdoptedFreeRange (cs : List Assurance.Claim) (need : Need Site Nat) where
  chosen : CandidateRealization Site scale need.interface
  fit : CFit need chosen
  range : Assurance.Domain
  level : Level
  adopted : adopts cs [⟨chosen.claim, chosen.subject, range, level, []⟩] = true

def M9_record : AdoptedFreeRange e3Claims needFullApprox where
  chosen := { fixedB with domain := fun a => a < 2 ^ 32 }
  fit := { covers := fun _ h => h, accuracy := rfl, site := rfl }
  range := inputs 65536 93623
  level := .tested
  adopted := by decide

/-- The mutant builds an adoption for every word from the tier evidence; the prototype cannot
(`no_full_from_tiers`). -/
theorem M9_caught : M9_record.level = .tested ∧
    (Adopted (m := scale) e3Claims needFullApprox wordConvention → False) :=
  ⟨rfl, no_full_from_tiers⟩

/-- M10: weaker records over a range where a proven one exists are dropped before the check. -/
def adoptsM10 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  adopts (cs.filter fun c => !(c.status == .tested && cs.any fun d =>
    d.id == c.id && d.subject == c.subject && d.domain == c.domain && d.status == .proven)) asks

theorem M10_caught :
    adopts [cl "k" .proven "s" 0 9, cl "k" .tested "s" 0 9] [ask "k" "s" 0 9 .proven] = false ∧
      adoptsM10 [cl "k" .proven "s" 0 9, cl "k" .tested "s" 0 9]
        [ask "k" "s" 0 9 .proven] = true := by decide

/-- M11: refusals replaced by one constant reason. -/
def refusalsM11 (cs : List Assurance.Claim) (a : Ask) : List Assurance.Refusal :=
  if a.refusals cs = [] then [] else [.noClaim]

/-- M12: a proven metric value written by hand is admitted by the product selection: not
caught at product level. -/
def maxErrorProven : Quality.Metric := { name := "maxErrorProven", lowerIsBetter := true }

def handWritten : Selection.Candidate :=
  { name := "fixed", subject := fixedSubject, values := [(maxErrorProven, 1)], claims := [] }

def boundProven1 : Quality.Requirement :=
  { hard := [{ metric := maxErrorProven, limit := 1 }], objectives := [maxErrorProven] }

theorem M12_not_caught_by_product : exclusions boundProven1 (handWritten.facts []) = [] := by
  decide

/-- M13 (P7): an embedding that forgets the accuracy. -/
def toCandidateM13 (r : Realization Site scale wordInterface) (s : String) :
    CandidateRealization Site scale wordInterface :=
  { toCandidate r s with accuracy := .within 0 }

theorem M13_caught : (toCandidate split splitSubject).accuracy = split.accuracy ∧
    (toCandidateM13 split splitSubject).accuracy ≠ split.accuracy := by decide

/-- M14 (I6 perturbation): without the allowance the I6 witness is refused. -/
theorem M14_perturbs_I6 :
    adopts [cl "k" .tested "s" 0 9 ["env:e"]] [ask "k" "s" 0 9 .tested ["env:e"]] = true ∧
      adopts [cl "k" .tested "s" 0 9 ["env:e"]] [ask "k" "s" 0 9 .tested] = false := by decide

/-- M15 (I7): a record that forgets its allowed names after adoption would state an
unconditional guarantee: no claim supports the ask with nothing allowed. -/
theorem M15_caught :
    ¬ ∃ d ∈ [cl "k" .tested "s" 0 9 ["env:e"]], ∀ n ∈ d.carried, n ∈ ([] : List String) := by
  rintro ⟨d, hd, h⟩
  simp at hd; subst hd
  exact absurd (h "env:e" (by decide)) (by simp)

/-- M16 (P10): with a hand-written id, the stronger contract reuses the weaker one's evidence;
it is `P10_limit`, and `P10_fixed` removes it. -/
theorem M16_caught : p10Strong.level = .tested ∧ ¬ p10Strong.chosen.Statement ∧
    adopts [cl (contractId "scale" (.within 2) "word") .tested "s" 0 maxWord]
      [ask (contractId "scale" .exact "word") "s" 0 maxWord .tested] = false :=
  ⟨rfl, P10_limit.2.2.2, P10_fixed.2⟩

/-- M17 (P6): an `assumed` claim counted as `tested`. -/
def adoptsM17 (cs : List Assurance.Claim) (asks : List Ask) : Bool :=
  adopts (cs.map fun c => if c.status = .assumed then { c with status := .tested } else c) asks

theorem M17_caught :
    adopts [cl "k" .assumed "s" 0 9] [ask "k" "s" 0 9 .tested] = false ∧
      adoptsM17 [cl "k" .assumed "s" 0 9] [ask "k" "s" 0 9 .tested] = true := by decide

end RealizationEvidence

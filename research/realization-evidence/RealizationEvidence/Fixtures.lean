import RealizationEvidence.DesignB
import RealizationEvidence.DesignC
import RealizationEvidence.DesignD

/-!
# Fixtures shared by the examples, the properties and the controls

Product code reused: the model `Examples.scale`, the implementations `directImpl`, `splitImpl`,
`fixedImpl` with their realizations and proofs, the needs, `boundsFull`, `boundsSmall`,
`boundsApprox`, `within_word`, `inputs`, the printed texts `splitRust`, `fixedWgsl`, and
`subject`. Research data: the claims below, written as an issuer would; the numbers of the
tested claims come from the compiled runs of `measure` (records under `records/`).
-/

namespace RealizationEvidence

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Examples

/-- A claim as an issuer writes it, over the inputs `lo..hi` of the parameter `x`. -/
def cl (id : String) (status : Assurance.Status) (subj : String) (lo hi : Int)
    (assumptions : List String := []) (evidence : String := "") : Assurance.Claim :=
  { id, status, evidence, scope := "", premises := [], assumptions,
    subject := some subj, domain := some (inputs lo hi) }

/-- An ask over `lo..hi` of `x`, as `rangeOf ["x"]` computes it from one interval. -/
def ask (claim subj : String) (lo hi : Int) (level : Level) (allowed : List String := []) :
    Ask :=
  { claim, subject := subj, range := rangeOf ["x"] [⟨lo, hi⟩], level, allowed }

theorem rangeOf_x (lo hi : Int) : rangeOf ["x"] [⟨lo, hi⟩] = inputs lo hi := rfl

/-! ## Subjects -/

def splitSubject : String := subject .rust splitRust
def fixedSubject : String := subject .wgsl fixedWgsl
def directSubject : String := subject .rust directRust

/-! ## Needs and bounds for the tiers of `fixedImpl` -/

def maxWord : Int := 4294967295

/-- Tier T2: `65536 ≤ a ≤ 93623`, within 2, in WGSL. -/
def needT2 : Need Site Nat where
  interface := wordInterface
  space := fun a => 65536 ≤ a ∧ a ≤ 93623
  accuracy := .within 2
  sites := fun s => s == .wgsl

def boundsT2 : Bounds needT2 wordConvention where
  intervals := [⟨65536, 93623⟩]
  inside := fun x (h : 65536 ≤ x.toNat ∧ x.toNat ≤ 93623) => within_word x ⟨by omega, by omega⟩

/-- Every word, within 2, in WGSL. -/
def needFullApprox : Need Site Nat where
  interface := wordInterface
  space := fun a => a < 2 ^ 32
  accuracy := .within 2
  sites := fun s => s == .wgsl

def boundsFullApprox : Bounds needFullApprox wordConvention where
  intervals := [⟨0, 4294967295⟩]
  inside := fun x _ => within_word x ⟨by omega, by have := x.isLt; omega⟩

/-! ## B candidates -/

def splitB : CandidateRealization Site scale wordInterface := toCandidate split splitSubject
def directB : CandidateRealization Site scale wordInterface := toCandidate direct directSubject
def fixedB : CandidateRealization Site scale wordInterface := toCandidate fixed fixedSubject

/-- `fixedImpl` stated on the wider tier, under the same id and subject. -/
def fixedWideB : CandidateRealization Site scale wordInterface :=
  { fixedB with domain := fun a => a ≤ 93623 }

/-- `fixedImpl` stated as exact on every word: a false statement (`falseB_not`). -/
def falseB : CandidateRealization Site scale wordInterface :=
  { fixedB with claim := "scale.fixedExact.realizes/exhaustive", domain := fun a => a < 2 ^ 32,
                accuracy := .exact }

theorem falseB_not : ¬ falseB.Statement := by
  intro h
  have := h.2 (10 : BitVec 32) (show (10 : BitVec 32).toNat < 2 ^ 32 by decide)
  change (fixedImpl (10 : BitVec 32)).toNat = scale (BitVec.toNat (10 : BitVec 32)) at this
  revert this
  decide

/-! ## E3 claims: one implementation, three tiers -/

def c1 : Assurance.Claim := cl fixed.claim .proven fixedSubject 0 65535
def c2 : Assurance.Claim := cl fixed.claim .tested fixedSubject 65536 93623
  (evidence := "measure e3: every input of the range, compiled")
def c3 : Assurance.Claim := cl fixed.claim .refuted fixedSubject 93624 93624
  (evidence := "fixedImpl 93624 = 0, scale 93624 = 65536 (refuted_93624)")

def e3Claims : List Assurance.Claim := [c1, c2, c3]

/-- The counterexample of `c3`, by the kernel. -/
theorem refuted_93624 :
    ¬ (Accuracy.within 2).Holds (scale 93624) (fixedImpl (93624 : BitVec 32)).toNat := by
  simp only [Accuracy.Holds]
  decide

/-- `fixed`'s accuracy, proved on the wider tier: E3′. -/
theorem fixedWide_realizes :
    Realizes scale BitVec.toNat BitVec.toNat (fun a => a ≤ 93623) (.within 2) fixedImpl := by
  refine ⟨fun a h => representable a (by omega), fun x h => ?_⟩
  have hw : x.toNat * 45875 % 2 ^ 32 = x.toNat * 45875 := Nat.mod_eq_of_lt (by omega)
  simp only [Accuracy.Holds, scale, fixedImpl, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.reduceToNat, Nat.shiftRight_eq_div_pow, hw]
  omega

end RealizationEvidence

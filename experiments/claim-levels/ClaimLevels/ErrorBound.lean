import Evidentc.Claim

/-!
# (c) Composing computations with different error bounds

A claim carries an error bound: a natural number of a stated unit (here `u = 2^-24`, relative).
Composing stage `f` (bound `e_f`) into stage `g` (bound `e_g`) gives the first-order bound
`e_g + ⌈κ e_f⌉`, where `κ = num / den` bounds `g`'s condition number on the segment between the
exact and the computed intermediate. `κ` is a parameter, and the claim that bounds it is a
premise of the `derive` that gives the composition its status.

* `le_composeBound_right`: the composed bound is never below the second stage's;
* `le_composeBound_left`: it is never below the first stage's when `κ ≥ 1`;
* `composeBound_lt_left`: refutation of the unconditional form: with `κ < 1` the first stage's
  error is contracted, and the composed bound is below it;
* `not_meets_of_lt_right`, `not_meets_dropped`: a requirement whose bound is below the second
  stage's, or that drops the first stage's error when `κ ≥ 1`, is unmet.

What this does not prove: that the formula bounds the real error. That needs the second-order
term, the condition that the computed intermediate lies in `g`'s domain (`Domain.lean`), and
no overflow; and a bound in ULPs does not add like one in units of `u` (takakazu #758).
-/

namespace ClaimLevels.ErrorBound

open Evident.Verification.Assurance (Claim Status derive combineStatus_le)

/-- A bound `num / den` on a condition number, with `den > 0`. -/
structure Cond where
  num : Nat
  den : Nat
  pos : 0 < den

/-- The first-order bound of stage `f` (bound `ef`) followed by stage `g` (bound `eg`). -/
def composeBound (κ : Cond) (ef eg : Nat) : Nat := eg + (κ.num * ef + κ.den - 1) / κ.den

theorem le_composeBound_right (κ : Cond) (ef eg : Nat) : eg ≤ composeBound κ ef eg :=
  Nat.le_add_right _ _

theorem le_composeBound_left (κ : Cond) (ef eg : Nat) (h : κ.den ≤ κ.num) :
    ef ≤ composeBound κ ef eg := by
  have : ef ≤ (κ.num * ef + κ.den - 1) / κ.den := by
    apply (Nat.le_div_iff_mul_le κ.pos).2
    have h1 : ef * κ.den ≤ ef * κ.num := Nat.mul_le_mul_left _ h
    rw [Nat.mul_comm ef κ.num] at h1
    have hp := κ.pos
    generalize κ.num * ef = m at *
    omega
  unfold composeBound
  omega

/-- Refutation of "the composed bound is never below either stage's": with `κ = 1/2`, a first
stage of 4 units and a second of 1, the composed bound is 3. -/
theorem composeBound_lt_left :
    ∃ κ : Cond, ∃ ef eg, composeBound κ ef eg < ef :=
  ⟨⟨1, 2, by decide⟩, 4, 1, by decide⟩

/-- A claim with an error bound. -/
structure BoundClaim where
  claim : Claim
  bound : Nat

/-- The composition `id` of stage `f` and stage `g`, with `κ` and the claim `cond` that bounds
`g`'s condition number by it. -/
def compose (id : String) (κ : Cond) (cond : Claim) (f g : BoundClaim) : BoundClaim :=
  ⟨derive id s!"{f.claim.id} then {g.claim.id}" "" [f.claim, cond, g.claim],
    composeBound κ f.bound g.bound⟩

/-- A requirement: at least `required`, with an error bound no larger than `bound`. -/
structure BoundRequirement where
  required : Status
  bound : Nat

def BoundRequirement.Meets (r : BoundRequirement) (c : BoundClaim) : Prop :=
  r.required ≤ c.claim.status ∧ c.bound ≤ r.bound

instance (r : BoundRequirement) (c : BoundClaim) : Decidable (r.Meets c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A requirement whose bound is below the second stage's is unmet by the composition. -/
theorem not_meets_of_lt_right {id : String} {κ : Cond} {cond : Claim} {f g : BoundClaim}
    {r : BoundRequirement} (h : r.bound < g.bound) : ¬ r.Meets (compose id κ cond f g) :=
  fun hm => by
    have := le_composeBound_right κ f.bound g.bound
    have := hm.2
    simp only [compose] at this
    omega

/-- A requirement that drops the first stage's error is unmet when `κ ≥ 1`. -/
theorem not_meets_dropped {id : String} {κ : Cond} {cond : Claim} {f g : BoundClaim}
    (hκ : κ.den ≤ κ.num) (hf : 0 < f.bound) (s : Status) :
    ¬ ({ required := s, bound := g.bound + f.bound - 1 } : BoundRequirement).Meets
      (compose id κ cond f g) := fun hm => by
  have h2 := hm.2
  simp only [compose, composeBound] at h2
  have : f.bound ≤ (κ.num * f.bound + κ.den - 1) / κ.den := by
    have := le_composeBound_left κ f.bound 0 hκ
    simpa [composeBound] using this
  omega

/-- The composition is not stronger than either stage or the condition-number claim. -/
theorem compose_status_le {id : String} {κ : Cond} {cond : Claim} {f g : BoundClaim} :
    (compose id κ cond f g).claim.status ≤ f.claim.status ∧
      (compose id κ cond f g).claim.status ≤ cond.status ∧
      (compose id κ cond f g).claim.status ≤ g.claim.status :=
  ⟨combineStatus_le (ps := [f.claim, cond, g.claim]) (by simp),
    combineStatus_le (ps := [f.claim, cond, g.claim]) (by simp),
    combineStatus_le (ps := [f.claim, cond, g.claim]) (by simp)⟩

/-! ## Controls: a two-stage program (q, then reflectance) on the CPU, bounds in units of `u = 2^-24`

The statuses are hypothetical (`proven` for both stages) in the first controls, so that only
the bounds decide; the last control uses the kinds of evidence a downstream project typically has. -/

private def claim (id : String) (status : Status) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := [] }

/-- `κ ≤ 1`, used as the bound (the true κ is below 1). -/
def one : Cond := ⟨1, 1, by decide⟩

/-- The q stage: 1 ULP, at most 2 units. -/
def qStage (s : Status) : BoundClaim := ⟨claim "q_within_bound" s, 2⟩
/-- The reflectance stage (form C): 3 ULP, at most 6 units. -/
def reflectStage (s : Status) : BoundClaim := ⟨claim "reflectance_within_bound" s, 6⟩

def twoStage (sq sc sr : Status) : BoundClaim :=
  compose "two_stage_within_bound" one (claim "kappa_le_one" sc) (qStage sq) (reflectStage sr)

#guard (twoStage .proven .proven .proven).bound == 8

/-- Negative control: the bound with the q stage's error dropped (6 units) is unmet. -/
theorem twoStage_dropped_unmet :
    ¬ ({ required := .proven, bound := 6 } : BoundRequirement).Meets
      (twoStage .proven .proven .proven) := by
  decide

theorem twoStage_met :
    ({ required := .proven, bound := 8 } : BoundRequirement).Meets
      (twoStage .proven .proven .proven) := by
  decide

-- With `κ = 1/2` the composed bound (7) is below the sum of the stages (8) and above the
-- reflectance stage alone.
#guard composeBound ⟨1, 2, by decide⟩ 2 6 == 7

/-- Heterogeneous evidence: stages `tested`, the condition-number claim `assumed`. The meet of
`tested` and `assumed` is `unknown`, so the composition meets no requirement at `tested` or
`assumed`, whatever its bound. -/
theorem twoStage_mixed_evidence_unmet :
    ¬ ({ required := .tested, bound := 100 } : BoundRequirement).Meets
      (twoStage .tested .assumed .tested) ∧
    ¬ ({ required := .assumed, bound := 100 } : BoundRequirement).Meets
      (twoStage .tested .assumed .tested) := by
  decide

end ClaimLevels.ErrorBound

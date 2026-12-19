import Evidentc.Claim

/-!
# (b) Composing guarantees over different input ranges

A claim carries the input domain it covers. A domain (`Box`) is a set of binary32 values: the
finite values whose order key lies in a closed interval, and any of +inf, -inf and NaN. The
order key of a finite value is its bit pattern read as sign and magnitude, so that the order of
keys is the order of values; +0 and -0 both have the key 0, so a domain cannot tell them apart.

A requirement over a domain `D` is met only by a claim with its id, at least its status, and a
domain that contains `D`. Composing stage `f` with stage `g` needs a claim that `f`'s outputs
lie in a range `Y`; it is refused unless `Y` is contained in `g`'s domain, and the composition
has `f`'s domain.

* `Box.sub_iff`: the inclusion test is set inclusion;
* `not_satisfied_of_point`: a requirement is unmet when its domain has a point outside the
  domain of every claim with its id;
* `composeStages_none`, `composeStages_domain`, `composeStages_status_le`: a composition is
  refused when the range leaves the next domain, has the first stage's domain, and is not
  stronger than any premise.

Two claims on adjacent domains do not meet a requirement on their union here. That is
conservative on purpose: the union would be sound for a pointwise property (`∀ x ∈ D, P x`) but
not for a relational one such as monotonicity, which can fail across the boundary.
-/

namespace ClaimLevels.Domain

open Evident.Verification.Assurance (Claim Status derive combineStatus_le)

/-- A binary32 value by class: a finite value by its order key, or a special value. -/
inductive Val where
  | finite (key : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- A set of binary32 values: finite values with a key in `[lo, hi]`, and the listed special
values. -/
structure Box where
  lo : Int
  hi : Int
  posInf : Bool := false
  negInf : Bool := false
  nan : Bool := false
  deriving DecidableEq, Repr

def Box.Mem (D : Box) : Val → Prop
  | .finite k => D.lo ≤ k ∧ k ≤ D.hi
  | .posInf => D.posInf = true
  | .negInf => D.negInf = true
  | .nan => D.nan = true

def Box.Subset (D E : Box) : Prop := ∀ v, D.Mem v → E.Mem v

/-- The inclusion test. -/
def Box.sub (D E : Box) : Bool :=
  (decide (D.hi < D.lo) || (decide (E.lo ≤ D.lo) && decide (D.hi ≤ E.hi))) &&
    (!D.posInf || E.posInf) && (!D.negInf || E.negInf) && (!D.nan || E.nan)

theorem Box.sub_iff (D E : Box) : D.sub E = true ↔ D.Subset E := by
  constructor
  · intro h v hv
    simp only [Box.sub, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hf, hp⟩, hn⟩, hnan⟩ := h
    cases v with
    | finite k => simp only [Box.Mem] at hv ⊢; omega
    | posInf => simp only [Box.Mem] at hv ⊢; rcases hp with hp | hp <;> simp_all
    | negInf => simp only [Box.Mem] at hv ⊢; rcases hn with hn | hn <;> simp_all
    | nan => simp only [Box.Mem] at hv ⊢; rcases hnan with h | h <;> simp_all
  · intro h
    have hf : D.hi < D.lo ∨ (E.lo ≤ D.lo ∧ D.hi ≤ E.hi) := by
      by_cases hle : D.lo ≤ D.hi
      · have h1 := h (.finite D.lo) ⟨Int.le_refl _, hle⟩
        have h2 := h (.finite D.hi) ⟨hle, Int.le_refl _⟩
        simp only [Box.Mem] at h1 h2
        omega
      · omega
    have hp := h .posInf
    have hn := h .negInf
    have hnan := h .nan
    simp only [Box.Mem] at hp hn hnan
    simp only [Box.sub, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hf, ?_⟩, ?_⟩, ?_⟩ <;> cases hD : D.posInf <;> cases hD' : D.negInf <;>
      cases hD'' : D.nan <;> simp_all

instance (D E : Box) : Decidable (D.Subset E) := decidable_of_iff _ (Box.sub_iff D E)

/-- The key of `2^e` for a normal exponent `e` (`-126 ≤ e ≤ 127`). -/
def pow2Key (e : Int) : Int := (e + 127) * 2 ^ 23

/-- The key of the largest finite binary32 value (`0x7f7fffff`). -/
def maxKey : Int := 2139095039

/-- Every binary32 value. -/
def all : Box := { lo := -maxKey, hi := maxKey, posInf := true, negInf := true, nan := true }

/-- A claim with the input domain it covers. -/
structure DomainClaim where
  claim : Claim
  domain : Box

/-- A requirement: claim `claim`, at least `required`, over every input of `domain`. -/
structure DomainRequirement where
  claim : String
  required : Status
  domain : Box

def DomainRequirement.Satisfied (cs : List DomainClaim) (r : DomainRequirement) : Prop :=
  ∃ c ∈ cs, c.claim.id = r.claim ∧ r.required ≤ c.claim.status ∧ r.domain.Subset c.domain

def DomainRequirement.holds (cs : List DomainClaim) (r : DomainRequirement) : Bool :=
  cs.any fun c => c.claim.id == r.claim && r.required.ble c.claim.status && r.domain.sub c.domain

theorem DomainRequirement.holds_iff (cs : List DomainClaim) (r : DomainRequirement) :
    r.holds cs = true ↔ r.Satisfied cs := by
  simp only [holds, Satisfied, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Box.sub_iff,
    and_assoc]
  rfl

instance (cs : List DomainClaim) (r : DomainRequirement) : Decidable (r.Satisfied cs) :=
  decidable_of_iff _ (DomainRequirement.holds_iff cs r)

/-- A requirement is unmet when its domain has a point outside the domain of every claim with
its id. -/
theorem not_satisfied_of_point {cs : List DomainClaim} {r : DomainRequirement} {v : Val}
    (hv : r.domain.Mem v) (h : ∀ c ∈ cs, c.claim.id = r.claim → ¬ c.domain.Mem v) :
    ¬ r.Satisfied cs := fun ⟨c, hc, hi, _, hsub⟩ => h c hc hi (hsub v hv)

/-- The composition `id` of stage `f` and stage `g`, given the claim `range` that `f`'s outputs
on its domain lie in `Y`. Refused (`none`) unless `Y` is contained in `g`'s domain. -/
def composeStages (id : String) (f : DomainClaim) (Y : Box) (range : Claim) (g : DomainClaim) :
    Option DomainClaim :=
  if Y.sub g.domain then
    some ⟨derive id s!"{f.claim.id} then {g.claim.id}" "" [f.claim, range, g.claim], f.domain⟩
  else none

theorem composeStages_none {id : String} {f g : DomainClaim} {Y : Box} {range : Claim}
    (h : ¬ Y.Subset g.domain) : composeStages id f Y range g = none := by
  have hs : Y.sub g.domain = false := by
    cases hs : Y.sub g.domain
    · rfl
    · exact absurd ((Box.sub_iff _ _).1 hs) h
  simp [composeStages, hs]

theorem composeStages_domain {id : String} {f g h : DomainClaim} {Y : Box} {range : Claim}
    (hc : composeStages id f Y range g = some h) : h.domain = f.domain := by
  unfold composeStages at hc
  split at hc <;> simp_all
  · cases hc; rfl

theorem composeStages_status_le {id : String} {f g h : DomainClaim} {Y : Box} {range : Claim}
    (hc : composeStages id f Y range g = some h) :
    h.claim.status ≤ f.claim.status ∧ h.claim.status ≤ range.status ∧
      h.claim.status ≤ g.claim.status := by
  unfold composeStages at hc
  split at hc
  · cases hc
    exact ⟨combineStatus_le (ps := [f.claim, range, g.claim]) (by simp),
      combineStatus_le (ps := [f.claim, range, g.claim]) (by simp),
      combineStatus_le (ps := [f.claim, range, g.claim]) (by simp)⟩
  · cases hc

/-! ## Controls -/

private def claim (id : String) (status : Status) : Claim :=
  { id, status, evidence := "", scope := "", premises := [], assumptions := [] }

/-- A claim on positive values in `[2^-30, 2^30]`. -/
def transmitInRange : DomainClaim :=
  ⟨claim "transmit_in_unit_interval" .proven, { lo := pow2Key (-30), hi := pow2Key 30 }⟩

/-- Negative control: it does not meet a requirement on all of binary32. -/
theorem transmit_all_unmet :
    ¬ ({ claim := "transmit_in_unit_interval", required := .proven, domain := all } :
        DomainRequirement).Satisfied [transmitInRange] := by
  decide

/-- Positive control: it meets a requirement on `[2^-20, 2^20]`. -/
theorem transmit_narrow_met :
    ({ claim := "transmit_in_unit_interval", required := .proven,
       domain := { lo := pow2Key (-20), hi := pow2Key 20 } } :
        DomainRequirement).Satisfied [transmitInRange] := by
  decide

-- One point outside is enough: 2^31, and NaN.
#guard !({ claim := "transmit_in_unit_interval", required := .proven,
           domain := { lo := pow2Key 31, hi := pow2Key 31 } } :
           DomainRequirement).holds [transmitInRange]
#guard !({ claim := "transmit_in_unit_interval", required := .proven,
           domain := { lo := 1, hi := 0, nan := true } } :
           DomainRequirement).holds [transmitInRange]
-- Adjacent domains do not meet a requirement on their union (conservative).
#guard !({ claim := "p", required := .proven, domain := { lo := 0, hi := 20 } } :
           DomainRequirement).holds
         [⟨claim "p" .proven, { lo := 0, hi := 10 }⟩, ⟨claim "p" .proven, { lo := 11, hi := 20 }⟩]

/-- The q stage on finite non-negative inputs. Its outputs include +inf (q overflows). -/
def qStage : DomainClaim := ⟨claim "q_within_bound" .tested, { lo := 0, hi := maxKey }⟩
def qRangeWithInf : Box := { lo := 0, hi := maxKey, posInf := true }
def qRangeFinite : Box := { lo := 0, hi := maxKey }
/-- The reflectance stage on finite non-negative q. -/
def reflectStage : DomainClaim :=
  ⟨claim "reflectance_within_bound" .tested, { lo := 0, hi := maxKey }⟩

/-- Negative control: q's range holds +inf, outside the reflectance stage's domain, so the
composition is refused. -/
theorem compose_q_inf_refused :
    (composeStages "two_stage_within_bound" qStage qRangeWithInf (claim "q_range" .tested)
      reflectStage).isNone = true := by
  decide

#guard (composeStages "two_stage_within_bound" qStage qRangeFinite (claim "q_range" .tested)
          reflectStage).isSome

end ClaimLevels.Domain

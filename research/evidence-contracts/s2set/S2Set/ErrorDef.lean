import S2Set.Reduce

/-!
# The error definition (Q5)

S2 tags the distance of an error definition, and gives a meaning only to the model's own
(`ErrorDef.model`: absolute distance from the true value). A ULP-defined contract has no `Holds`
(`ulpDef_not_holds`), and a ULP-defined record is not served to a use of the model's definition
(`ulpDef_not_served`; N7 is an exhaustive-run record, which can be built).

On the toy format of `RealizationEvidence/Accuracy.lean` (spacing 1 below 8, 2 on `[8, 16)`, 4
on `[16, 28]`), the least absolute bound that "within `k` ULP of the true value" implies on a
range `R` of true values is `k · maxSpacing(R)`, and it is attained (`ulp_to_abs_on_range`,
exhaustive over `k ∈ {1, 2}` and the ranges with endpoints at the spacing boundaries). The toy's
spacing is bounded, so the toy shows how the bound depends on the range and cannot show that it
grows without limit. The existing `steps_not_ulp` separates steps from ULP; it is cited, not
re-proved.
-/

namespace EvidenceContracts.S2Set

open Evident.Computation Evident.Verification Evidentc Evidentc.Realization RealizationEvidence
open Evidentc.Realization.Examples EvidenceContracts

variable {α : Type} {m : α → Nat} {I : Interface α}

/-! ## A ULP-defined contract -/

/-- A contract whose distance is a ULP distance has no `Holds`. -/
theorem ulpDef_not_holds (c : EContract m I) (u : UlpUnit) (h : c.errorDef.distance = .ulp u) :
    ¬ c.Holds := by
  intro hc
  rw [hc.1] at h
  cases h

/-- So no proof-kind evidence for it. -/
theorem ulpDef_no_proof (e : Evid m I) (u : UlpUnit) (h : e.contract.errorDef.distance = .ulp u) :
    e.kind ≠ .proof :=
  fun hk => ulpDef_not_holds e.contract u h (e.sound hk)

/-- A ULP-defined record is not served to a use of the model's error definition. -/
theorem ulpDef_not_served {S : RContract m I → Prop} (e : REvidG S) (u : RUse I) (w : UlpUnit)
    (hu : u.errorDef = .model) (h : e.contract.errorDef.distance = .ulp w) : usableR u e = false := by
  have hne : e.contract.errorDef ≠ u.errorDef := by
    rw [hu]
    intro he
    rw [he] at h
    cases h
  simp [usableR, hne]

def ulpED : ErrorDef := { ErrorDef.model with distance := .ulp .ofTrueValue }

/-- N7: an exhaustive run of `fixedImpl` recorded within 1, under a ULP error definition. -/
def ulpRunE : Evid scale W :=
  runE (ct hFixed (.within 1) 0 65535 [] wordConvention "word" ulpED) "scale.fixed.ulp" wfW

def ulpV2 : Valued2 scale W := ⟨"fixedUlp", hFixed, wordConvention, [ulpRunE], tied_one rfl rfl⟩

/-- N7 on its fixture: not served, under S2's `usable` and under `usableR`, so no value. -/
theorem N7_not_served :
    usable (useOf 0 65535) ulpRunE = false ∧
    usableR (Use.toR (useOf 0 65535)) (Evid.toR ulpRunE) = false ∧
    ((Valued2.toR ulpV2).toCandidate (Use.toR (useOf 0 65535)) rfl).values = [] := by
  decide +kernel

/-! ## The toy format: ULP to absolute -/

/-- Ranges of true values, in quarters, `[lo, hi)`, with endpoints at the spacing boundaries
(`1, 8, 16` and the format's end, 28): the three binades, the two pairs, and the full format. -/
def subRanges : List (Nat × Nat) := [(4, 32), (32, 64), (64, 113), (4, 64), (32, 113), (4, 113)]

def fullR : Nat × Nat := (4, 113)

def inR (R : Nat × Nat) (t4 : Nat) : Bool := decide (R.1 ≤ t4) && decide (t4 < R.2)

/-- The largest spacing of a true value of `R` on the grid. -/
def maxSp (R : Nat × Nat) : Nat := ((grid.filter (inR R)).map spacing4).foldl max 0

/-- On `R`, within `k` ULP of the true value implies within `t` absolute. -/
def absOn (k : Nat) (R : Nat × Nat) (t : Nat) : Bool :=
  grid.all fun t4 => !inR R t4 || toyValues.all fun v =>
    !withinUlpTrue k t4 v || decide (dist4 v t4 ≤ 4 * t)

/-- Some result within `k` ULP of a true value of `R` is exactly `t` from it. -/
def attainedOn (k : Nat) (R : Nat × Nat) (t : Nat) : Bool :=
  grid.any fun t4 => inR R t4 && toyValues.any fun v =>
    withinUlpTrue k t4 v && decide (dist4 v t4 = 4 * t)

/-- **[exh]** For `k ∈ {1, 2}` and every range of `subRanges`: the bound `k · maxSp R` holds and
is attained, and `k · maxSp R − 1` fails. The spacings are `1, 2, 4, 2, 4, 4`. -/
theorem ulp_to_abs_on_range :
    subRanges.map maxSp = [1, 2, 4, 2, 4, 4] ∧
    ([1, 2].all fun k => subRanges.all fun R =>
      absOn k R (k * maxSp R) && attainedOn k R (k * maxSp R) &&
        !absOn k R (k * maxSp R - 1)) = true := by
  decide +kernel

/-- **[exh]** On the full format, every `t` from 0 to `4k − 1` fails, and `t = 4k` holds and is
attained, for `k ∈ {1, 2}`. -/
theorem ulp_to_abs_full :
    ([1, 2].all fun k => (List.range (4 * k)).all (fun t => !absOn k fullR t) &&
      absOn k fullR (4 * k) && attainedOn k fullR (4 * k)) = true := by
  decide +kernel

/-- M8: the full format's bound `4k` as the least bound on every range. -/
def m8Claim (k : Nat) (R : Nat × Nat) : Bool := absOn k R (4 * k) && !absOn k R (4 * k - 1)

/-- **M8 refuted [exh].** On every range whose spacing is below 4, a smaller bound than `4k`
works, so M8's claim fails there; the real bound `k · maxSp R` holds. The smallest such range is
`[1, 8)`, where `k` itself works. -/
theorem M8_refuted :
    (subRanges.filter fun R => decide (maxSp R < 4)) = [(4, 32), (32, 64), (4, 64)] ∧
    ([1, 2].all fun k => (subRanges.filter fun R => decide (maxSp R < 4)).all fun R =>
      !m8Claim k R && absOn k R (k * maxSp R)) = true ∧
    absOn 1 (4, 32) 1 = true ∧ absOn 2 (4, 32) 2 = true := by
  decide +kernel

end EvidenceContracts.S2Set

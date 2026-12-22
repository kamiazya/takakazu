import RealizationEvidence.F32

/-!
# Accuracy semantics: what a contract must say

`Contract` names the coordinates that the product's `Accuracy` fixes implicitly (reference: the
`Nat` model; distance: absolute on `Nat`). It is data: only the distances checked below are
implemented.

Two counterexamples show that "within `k` steps of the rounded reference" and "within `k` ULP
of the true value" are different contracts: exhaustively on a toy format by the kernel, and on
stated binary32 points with the product's `F32.ulpDist`.
-/

namespace RealizationEvidence

open Evidentc.Backend

/-! ## Contract fields -/

inductive Reference where
  | trueValue
  | roundedReference
  | otherImplementation (subject : String)
  deriving DecidableEq, Repr

inductive UlpUnit where
  | ofTrueValue
  | ofResult
  | ofSpecification (name : String)
  deriving DecidableEq, Repr

inductive Distance where
  | absolute (num den : Nat)
  | relative (num den : Nat)
  /-- Steps between representable values by an order key (`F32.ulpDist`). -/
  | steps (k : Nat)
  | ulp (unit : UlpUnit) (num den : Nat)
  | bitwise
  | bitwiseUpToNaN
  deriving DecidableEq, Repr

inductive Specials where
  /-- Only finite inputs and results are in the contract. -/
  | finiteOnly
  /-- The order-key line: infinities are ordinary points, one step beyond the largest finite
  value (`Relation.boundedUlps_maxFinite_inf`); NaN rejected. -/
  | keyLine
  deriving DecidableEq, Repr

inductive Encoding where
  | unsignedBits
  | orderKey
  deriving DecidableEq, Repr

structure Contract where
  reference : Reference
  distance : Distance
  /-- For `ulp`: the spacing of the binade of the value the unit names. -/
  specials : Specials
  inputEncoding : Encoding
  deriving DecidableEq, Repr

/-- The contract that E2 checks. -/
def e2Contract : Contract :=
  { reference := .roundedReference, distance := .steps 1, specials := .finiteOnly,
    inputEncoding := .unsignedBits }

/-! ## Toy format, exhaustively by the kernel -/

/-- Values with 3 significant bits: spacing 1 below 8, 2 on `[8, 16)`, 4 on `[16, 28]`. -/
def toyValues : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28]

/-- The spacing at a point, in quarters (`t4 = 4 t`). -/
def spacing4 (t4 : Nat) : Nat := if t4 < 32 then 1 else if t4 < 64 then 2 else 4

def spacingV (v : Nat) : Nat := spacing4 (4 * v)

def significand (v : Nat) : Nat := v / spacingV v

def binade (t4 : Nat) : Nat := if t4 < 32 then 0 else if t4 < 64 then 1 else 2

def dist4 (v t4 : Nat) : Nat := if 4 * v ≥ t4 then 4 * v - t4 else t4 - 4 * v

/-- Round to nearest, ties to the even significand. -/
def roundToy (t4 : Nat) : Nat :=
  toyValues.foldl (fun best v =>
    if dist4 v t4 < dist4 best t4 then v
    else if dist4 v t4 = dist4 best t4 ∧ significand v % 2 = 0 then v else best) 1

def index (v : Nat) : Nat := toyValues.idxOf v

def stepsToy (a b : Nat) : Nat := if index a ≥ index b then index a - index b else index b - index a

/-- Within `k` steps of the rounded reference. -/
def withinSteps (k t4 v : Nat) : Bool := stepsToy (roundToy t4) v ≤ k

/-- Within `k` ULP of the true value: `|v - t| ≤ k · ulp(t)`, in quarters. -/
def withinUlpTrue (k t4 v : Nat) : Bool := dist4 v t4 ≤ 4 * k * spacing4 t4

/-- The grid `t ∈ [1, 28]` in quarters. -/
def grid : List Nat := (List.range 109).map (· + 4)

theorem round_ties : roundToy 30 = 8 ∧ roundToy 44 = 12 := by decide

/-- Steps ⊄ ULP of the true value: `t = 31/4`, `v = 10`. -/
theorem steps_not_ulp : withinSteps 1 31 10 = true ∧ withinUlpTrue 1 31 10 = false := by decide

/-- ULP of the true value ⊄ steps: `t = 8`, `v = 6`. -/
theorem ulp_not_steps : withinUlpTrue 1 32 6 = true ∧ withinSteps 1 32 6 = false := by decide

/-- Over the whole grid, within `k` steps of the rounded reference is within `2k + 1/2` ULP of
the true value (`8k + 2` in quarters of a spacing), and the bound is attained, at `t = 15/2`. -/
theorem steps_bound (k : Nat) (hk : k = 1 ∨ k = 4) :
    (grid.all fun t4 => toyValues.all fun v =>
      !withinSteps k t4 v || decide (dist4 v t4 ≤ (8 * k + 2) * spacing4 t4)) = true ∧
    (toyValues.any fun v => withinSteps k 30 v &&
      decide (dist4 v 30 = (8 * k + 2) * spacing4 30)) = true := by
  rcases hk with rfl | rfl <;> decide

/-- Within one binade (`t`, its rounding and `v` in one binade), the bound is `k + 1/2`, attained. -/
theorem steps_bound_binade (k : Nat) (hk : k = 1 ∨ k = 4) :
    (grid.all fun t4 => toyValues.all fun v =>
      !(withinSteps k t4 v && binade t4 == binade (4 * v) && binade t4 == binade (4 * roundToy t4))
        || decide (dist4 v t4 ≤ (4 * k + 2) * spacing4 t4)) = true ∧
    (grid.any fun t4 => toyValues.any fun v =>
      withinSteps k t4 v && binade t4 == binade (4 * v) && binade t4 == binade (4 * roundToy t4)
        && decide (dist4 v t4 = (4 * k + 2) * spacing4 t4)) = true := by
  rcases hk with rfl | rfl <;> decide

/-! ## Binary32 points, with the product's distance -/

/-- Point 1 (a tie): `t = 1 − 2^-25` rounds to `1.0` by ties to even (`Binary32.ofRat`), and
`v = 0x3F800004` is 4 steps from it (`F32.ulpDist`). In units of `2^-26`, `|v − t| = 34`, and
`ulp(t) = 2^-24 = 4` units, so `|v − t| = 17/2` ULP of `t`; in ULP of `v` (`2^-23`) it is `17/4`. -/
theorem f32_point1 :
    Evident.Numerics.Binary32.ofRat false ((2 ^ 26 - 2) * 2 ^ 123) 1 = 0x3F800000 ∧
      F32.ulpDist 0x3F800000 0x3F800004 = 4 ∧
      (2 ^ 26 + 2 ^ 5) - (2 ^ 26 - 2) = 34 ∧ 34 * 2 = 17 * 4 ∧ 34 * 4 = 17 * 8 := by
  decide +kernel

/-- Point 2 (no tie): `t = 1 − 2^-26` rounds to `1.0`; `|v − t| = 33` units of `2^-26`, `33/4`
ULP of `t`. -/
theorem f32_point2 :
    Evident.Numerics.Binary32.ofRat false ((2 ^ 26 - 1) * 2 ^ 123) 1 = 0x3F800000 ∧
      F32.ulpDist 0x3F800000 0x3F800004 = 4 ∧ (2 ^ 26 + 2 ^ 5) - (2 ^ 26 - 1) = 33 := by
  decide +kernel

/-- A raw bit difference is not a distance: `−min subnormal` and `+min subnormal` differ by
`2^31` as words and by 2 steps; `−0` and `+0` by `2^31` and 0 steps. -/
theorem raw_bits_not_steps :
    (0x80000001 - 0x00000001 : Nat) = 2 ^ 31 ∧ F32.ulpDist 0x80000001 0x00000001 = 2 ∧
      F32.ulpDist 0x80000000 0x00000000 = 0 := by
  decide +kernel

/-- `within 1` on keys is not `boundedUlps 1` at NaN: `0x7F800001` (a NaN) is one key step from
`+∞`; `boundedUlps` rejects it. -/
theorem within_key_nan :
    within1b (F32.key 0x7F800000) (F32.key 0x7F800001) = true ∧
      (Relation.boundedUlps 1).accepts 0x7F800000 0x7F800001 = false := by
  decide +kernel

end RealizationEvidence

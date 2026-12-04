import BinaryFormat.Round

/-!
# Arithmetic, for every format and every rounding direction

Addition, subtraction, multiplication, division and the conversion between two formats, each
defined as the exact result rounded by `round` (IEEE 754 § 5.4.1, § 5.4.2), with the
exceptional cases of § 6.1, § 6.2, § 7.2 and § 7.3 written out on `Val`. The sign of an exact
zero sum follows § 6.3: the sign of the operands when they agree, else `-0` under
roundTowardNegative and `+0` under the other directions.

The sum is exact in units. The product of two values in units is in units squared, and the
quotient is a pure number, so both need what a unit is worth (`Format.unitNum`,
`Format.unitDen`): this is where `emin` enters the arithmetic.

Not defined here: square root, fused multiply-add, remainder, comparisons, the exception flags
of § 7, and NaN payloads and signalling NaNs (`Val.nan` is one value).
-/

namespace BinaryFormat

/-- `u` units with a sign, as an integer. -/
def signedUnits (neg : Bool) (u : Nat) : Int := if neg then -(u : Int) else u

/-- `x + y`. -/
def add (F : Format) (mode : Mode) : Val → Val → Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf a, .inf b => if a = b then .inf a else .nan
  | .inf a, .fin .. => .inf a
  | .fin .., .inf b => .inf b
  | .fin a m e, .fin b n f =>
    let t := signedUnits a (m * 2 ^ e) + signedUnits b (n * 2 ^ f)
    if t = 0 then .fin (if a = b then a else decide (mode = .towardNegative)) 0 0
    else round F mode (decide (t < 0)) t.natAbs 1

/-- `x - y`, which is `x + (-y)`. -/
def sub (F : Format) (mode : Mode) (x y : Val) : Val := add F mode x y.neg

/-- `x * y`. -/
def mul (F : Format) (mode : Mode) : Val → Val → Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf a, .inf b => .inf (a != b)
  | .inf a, .fin b n _ => if n = 0 then .nan else .inf (a != b)
  | .fin a m _, .inf b => if m = 0 then .nan else .inf (a != b)
  | .fin a m e, .fin b n f =>
    round F mode (a != b) (m * 2 ^ e * (n * 2 ^ f) * F.unitNum) F.unitDen

/-- `x / y`. -/
def div (F : Format) (mode : Mode) : Val → Val → Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .inf a, .fin b _ _ => .inf (a != b)
  | .fin a _ _, .inf b => .fin (a != b) 0 0
  | .fin a m e, .fin b n f =>
    if n = 0 then (if m = 0 then .nan else .inf (a != b))
    else round F mode (a != b) (m * 2 ^ e * F.unitDen) (n * 2 ^ f * F.unitNum)

/-- A value of the format `F` converted to the format `G` (IEEE 754 § 5.4.2
convertFormat). -/
def convert (F G : Format) (mode : Mode) : Val → Val
  | .fin s m e => roundRat G mode s (m * 2 ^ e * F.unitNum) F.unitDen
  | v => v

/-! ## The results are values of the format -/

theorem add_canonical (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (x y : Val) :
    Canonical F (add F mode x y) := by
  have hz : ∀ s, Canonical F (.fin s 0 0) := fun _ =>
    ⟨Nat.pow_pos (by decide), Nat.zero_le _, Or.inl rfl⟩
  cases x <;> cases y <;> simp only [add] <;> try trivial
  · split <;> trivial
  · split
    · exact hz _
    · exact round_canonical F hprec mode _ _ _

theorem sub_canonical (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (x y : Val) :
    Canonical F (sub F mode x y) := add_canonical F hprec mode x y.neg

theorem mul_canonical (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (x y : Val) :
    Canonical F (mul F mode x y) := by
  cases x <;> cases y <;> simp only [mul] <;> try trivial
  · split <;> trivial
  · split <;> trivial
  · exact round_canonical F hprec mode _ _ _

theorem div_canonical (F : Format) (hprec : 1 ≤ F.prec) (mode : Mode) (x y : Val) :
    Canonical F (div F mode x y) := by
  cases x <;> cases y <;> simp only [div] <;> try trivial
  · exact ⟨Nat.pow_pos (by decide), Nat.zero_le _, Or.inl rfl⟩
  · split
    · split <;> trivial
    · exact round_canonical F hprec mode _ _ _

theorem convert_canonical (F G : Format) (hprec : 1 ≤ G.prec) (mode : Mode) (x : Val) :
    Canonical G (convert F G mode x) := by
  cases x <;> simp only [convert] <;> try trivial
  exact round_canonical G hprec mode _ _ _

end BinaryFormat

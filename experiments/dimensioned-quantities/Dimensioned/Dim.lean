/-!
# Dimensions

A dimension is a vector of integer exponents over the seven base dimensions of the
International System of Quantities (length, mass, time, electric current, thermodynamic
temperature, amount of substance, luminous intensity). Dimensions form an abelian group under
the product, which adds exponents: `Dim.mul_assoc`, `Dim.mul_comm`, `Dim.one_mul`,
`Dim.inv_mul_cancel`.

A search of Lean core and of this repository found no dimension or unit type (`Evidentc/`, `std/`
and the other experiments were searched for "dimension", "Dim", "Quantity", "unit conversion").
A search of the file names and the text of the mathlib copy pinned by
`experiments/derive-rayleigh` for a type of physical dimensions, units or quantities found none
either ("dimension" there is the rank of a module or of a manifold); this experiment does not
depend on mathlib, whose abelian group class `CommGroup` is what the laws below would
instantiate.
-/

namespace Dimensioned

/-- A dimension: the exponents of the seven base dimensions. -/
structure Dim where
  length : Int
  mass : Int
  time : Int
  current : Int
  temperature : Int
  amount : Int
  luminous : Int
  deriving DecidableEq, Repr

namespace Dim

/-- The dimension of a pure number. -/
def one : Dim := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The dimension of a product. -/
def mul (a b : Dim) : Dim :=
  ⟨a.length + b.length, a.mass + b.mass, a.time + b.time, a.current + b.current,
    a.temperature + b.temperature, a.amount + b.amount, a.luminous + b.luminous⟩

/-- The dimension of a reciprocal. -/
def inv (a : Dim) : Dim :=
  ⟨-a.length, -a.mass, -a.time, -a.current, -a.temperature, -a.amount, -a.luminous⟩

/-- The dimension of a quotient. -/
def div (a b : Dim) : Dim := a.mul b.inv

instance : Mul Dim := ⟨mul⟩
instance : Div Dim := ⟨div⟩
instance : OfNat Dim 1 := ⟨one⟩

theorem ext {a b : Dim} (h1 : a.length = b.length) (h2 : a.mass = b.mass) (h3 : a.time = b.time)
    (h4 : a.current = b.current) (h5 : a.temperature = b.temperature)
    (h6 : a.amount = b.amount) (h7 : a.luminous = b.luminous) : a = b := by
  cases a; cases b; simp_all

theorem mul_assoc (a b c : Dim) : a * b * c = a * (b * c) := by
  apply ext <;> exact Int.add_assoc _ _ _

theorem mul_comm (a b : Dim) : a * b = b * a := by
  apply ext <;> exact Int.add_comm _ _

theorem one_mul (a : Dim) : 1 * a = a := by
  apply ext <;> exact Int.zero_add _

theorem mul_one (a : Dim) : a * 1 = a := by
  apply ext <;> exact Int.add_zero _

theorem inv_mul_cancel (a : Dim) : a.inv * a = 1 := by
  apply ext <;> exact Int.add_left_neg _

theorem mul_inv_cancel (a : Dim) : a * a.inv = 1 := by
  apply ext <;> exact Int.add_right_neg _

theorem div_eq_mul_inv (a b : Dim) : a / b = a * b.inv := rfl

/-- The base dimensions used by the examples. -/
def L : Dim := ⟨1, 0, 0, 0, 0, 0, 0⟩
def T : Dim := ⟨0, 0, 1, 0, 0, 0, 0⟩
def Θ : Dim := ⟨0, 0, 0, 0, 1, 0, 0⟩

end Dim

end Dimensioned

import Dimensioned.Rational
import Dimensioned.Dim

/-!
# Units and dimension-indexed quantities

A unit (`MUnit`, a unit of measurement) is a dimension and a non-zero rational scale: the size
of the unit in the coherent unit of its dimension (for the SI base, µm is `(length, 10^-6)`).
Units multiply and divide: dimensions combine in the group of `Dim`, scales as rationals.

`Quantity d` is a quantity of dimension `d`, stored as its magnitude in the coherent unit. The
dimension is an index of the type, so Lean's type checker admits `+` and `-` only between
quantities of one dimension, and gives a product the product dimension. `Quantity.of u x` is
`x` units `u`; `q.mag u h` is the magnitude of `q` in the unit `u` of its dimension.

Scale conversion is exact: `convert u v x = x * u.scale / v.scale` is the magnitude in `v` of
`x` units `u` (`mag_of`), converting back returns `x` (`convert_convert`), and conversions
compose (`convert_trans`). These are equalities of rational numbers; nothing is rounded.
-/

namespace Dimensioned

/-- A unit of measurement: a dimension and the size of the unit in the coherent unit of that
dimension. -/
structure MUnit where
  dim : Dim
  scale : Q
  scale_ne : scale ≠ 0

namespace MUnit

theorem ext {u v : MUnit} (hd : u.dim = v.dim) (hs : u.scale = v.scale) : u = v := by
  cases u; cases v; simp_all

instance : DecidableEq MUnit := fun u v =>
  if h : u.dim = v.dim ∧ u.scale = v.scale then isTrue (ext h.1 h.2)
  else isFalse fun e => h (by subst e; exact ⟨rfl, rfl⟩)

/-- The coherent unit of a dimension. -/
def coherent (d : Dim) : MUnit := ⟨d, 1, by decide⟩

def mul (u v : MUnit) : MUnit := ⟨u.dim * v.dim, u.scale * v.scale, Q.mul_ne_zero u.scale_ne v.scale_ne⟩

def div (u v : MUnit) : MUnit :=
  ⟨u.dim / v.dim, u.scale / v.scale, Q.mul_ne_zero u.scale_ne (Q.inv_ne_zero v.scale_ne)⟩

instance : Mul MUnit := ⟨mul⟩
instance : Div MUnit := ⟨div⟩

/-- The unit of dimension `d` and scale `10^e`. -/
def pow10 (d : Dim) (e : Int) : MUnit := ⟨d, Q.zpow 10 (by decide) e, Q.zpow_ne_zero _ _ _⟩

end MUnit

/-- A quantity of dimension `d`: its magnitude in the coherent unit. -/
structure Quantity (d : Dim) where
  val : Q

namespace Quantity

variable {d d₁ d₂ : Dim}

theorem ext {a b : Quantity d} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : DecidableEq (Quantity d) := fun a b =>
  if h : a.val = b.val then isTrue (ext h) else isFalse fun e => h (by rw [e])

/-- Addition, at one dimension only. -/
instance : Add (Quantity d) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Sub (Quantity d) := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : Neg (Quantity d) := ⟨fun a => ⟨-a.val⟩⟩

/-- The product, of the product dimension. -/
def mul (a : Quantity d₁) (b : Quantity d₂) : Quantity (d₁ * d₂) := ⟨a.val * b.val⟩

/-- The quotient, of the quotient dimension. -/
def div (a : Quantity d₁) (b : Quantity d₂) : Quantity (d₁ / d₂) := ⟨a.val / b.val⟩

instance : HMul (Quantity d₁) (Quantity d₂) (Quantity (d₁ * d₂)) := ⟨mul⟩
instance : HDiv (Quantity d₁) (Quantity d₂) (Quantity (d₁ / d₂)) := ⟨div⟩

/-- `x` units `u`. -/
def of (u : MUnit) (x : Q) : Quantity u.dim := ⟨x * u.scale⟩

/-- The magnitude of `q` in the unit `u` of its dimension. -/
def mag (q : Quantity d) (u : MUnit) (_h : u.dim = d) : Q := q.val / u.scale

/-- The magnitude of `x` units `u`, in `u`, is `x`. -/
theorem mag_of (u : MUnit) (x : Q) : (of u x).mag u rfl = x :=
  Q.mul_div_cancel_right x u.scale_ne

/-- A quantity is its magnitude in `u` units `u`. -/
theorem of_mag (q : Quantity d) (u : MUnit) (h : u.dim = d) : h ▸ of u (q.mag u h) = q := by
  subst h
  exact ext (Q.div_mul_cancel q.val u.scale_ne)

/-- The magnitude of a sum is the sum of the magnitudes. -/
theorem mag_add (a b : Quantity d) (u : MUnit) (h : u.dim = d) :
    (a + b).mag u h = a.mag u h + b.mag u h := Q.add_mul _ _ _

/-- The magnitude of a difference is the difference of the magnitudes. -/
theorem mag_sub (a b : Quantity d) (u : MUnit) (h : u.dim = d) :
    (a - b).mag u h = a.mag u h - b.mag u h := Q.sub_mul _ _ _

/-- The magnitude of a product in the product unit is the product of the magnitudes. -/
theorem mag_mul (a : Quantity d₁) (b : Quantity d₂) (u v : MUnit) (hu : u.dim = d₁)
    (hv : v.dim = d₂) :
    (a * b).mag (u * v) (by rw [← hu, ← hv]; rfl) = a.mag u hu * b.mag v hv := by
  show a.val * b.val * (u.scale * v.scale)⁻¹ = a.val * u.scale⁻¹ * (b.val * v.scale⁻¹)
  rw [Q.mul_inv]
  ac_rfl

/-- The magnitude of a quotient in the quotient unit is the quotient of the magnitudes. -/
theorem mag_div (a : Quantity d₁) (b : Quantity d₂) (u v : MUnit) (hu : u.dim = d₁)
    (hv : v.dim = d₂) :
    (a / b).mag (u / v) (by rw [← hu, ← hv]; rfl) = a.mag u hu / b.mag v hv := by
  show a.val * b.val⁻¹ * (u.scale * v.scale⁻¹)⁻¹ = a.val * u.scale⁻¹ * (b.val * v.scale⁻¹)⁻¹
  rw [Q.mul_inv, Q.mul_inv]
  ac_rfl

end Quantity

/-! ## Scale conversion -/

/-- The magnitude in `v` of `x` units `u`. Meaningful when `u` and `v` have one dimension. -/
def convert (u v : MUnit) (x : Q) : Q := x * u.scale / v.scale

/-- `convert` is the magnitude, in `v`, of the quantity `x` units `u`. -/
theorem mag_of_eq_convert (u v : MUnit) (h : v.dim = u.dim) (x : Q) :
    (Quantity.of u x).mag v h = convert u v x := rfl

theorem convert_self (u : MUnit) (x : Q) : convert u u x = x :=
  Q.mul_div_cancel_right x u.scale_ne

/-- Conversions compose exactly. -/
theorem convert_trans (u v w : MUnit) (x : Q) : convert v w (convert u v x) = convert u w x := by
  unfold convert
  rw [Q.div_mul_cancel _ v.scale_ne]

/-- Converting there and back returns the magnitude. -/
theorem convert_convert (u v : MUnit) (x : Q) : convert v u (convert u v x) = x := by
  rw [convert_trans, convert_self]

/-- Conversion is linear: it distributes over sums. -/
theorem convert_add (u v : MUnit) (x y : Q) : convert u v (x + y) = convert u v x + convert u v y := by
  unfold convert
  rw [Q.add_mul, Q.div_eq_mul_inv, Q.add_mul]
  rfl

/-! ## Instances: the scales are satisfiable and the laws compute -/

namespace Units

def m : MUnit := .pow10 Dim.L 0
def km : MUnit := .pow10 Dim.L 3
def um : MUnit := .pow10 Dim.L (-6)
def nm : MUnit := .pow10 Dim.L (-9)
def s : MUnit := .pow10 Dim.T 0

end Units

/-- 550 nm is 0.55 µm, exactly. -/
example : convert Units.nm Units.um 550 = 55 / 100 := by decide

/-- 3 µm · 2 km is 6 units µm·km, and that unit is `10^-3` m². -/
example : (Quantity.of Units.um 3 * Quantity.of Units.km 2).mag (Units.um * Units.km) rfl = 6 := by
  decide

example : Units.um * Units.km = .pow10 (Dim.L * Dim.L) (-3) := by decide

end Dimensioned

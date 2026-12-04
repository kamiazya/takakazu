import Dimensioned.Quantity

/-!
# Affine units

A temperature in degrees Celsius is not a multiple of a unit: `0 °C` is `273.15 K`. Such a
reading is a *point* on a scale with an origin, and only differences of points are quantities
that add and scale. This module keeps the two apart in the types:

* `Point d` is a point of dimension `d` (its coordinate in the coherent unit, from the
  coherent origin); `Quantity d` is a difference;
* `q -ᵥ p : Quantity d` for points `p`, `q`, and `p +ᵥ v : Point d` for a point `p` and a
  difference `v`. There is no `Point + Point`: the type has no `Add` instance, and
  `negative/AddPoints.lean` shows Lean rejecting it. The laws are those of a torsor
  (mathlib's `AddTorsor`): `vadd_vsub`, `vsub_vadd`, `vadd_vadd`, `vsub_self`.

An `AffineUnit` is a unit with an origin: the point of reading `x` is `x * scale + origin`.
Conversion of readings is affine (`AffineUnit.convert`), exact, invertible and composable
(`convert_convert`, `convert_trans`). The difference of two readings converts by the scale
alone, the origins cancel (`reading_vsub`, `convert_sub`); converting a difference as if it
were a reading is wrong (`difference_is_not_a_reading`), and the affine conversion is not
additive (`convert_not_additive`).

This module is separate from the expression checker and the erasure (`Dimensioned.Expr`,
`Dimensioned.Erase`), which know linear units only.
-/

namespace Dimensioned

/-- A point of dimension `d`: its coordinate in the coherent unit, from the coherent origin
(for temperature: the thermodynamic temperature in kelvin). -/
structure Point (d : Dim) where
  coord : Q

namespace Point

variable {d : Dim}

theorem ext {p q : Point d} (h : p.coord = q.coord) : p = q := by
  cases p; cases q; simp_all

/-- The difference of two points. -/
def vsub (q p : Point d) : Quantity d := ⟨q.coord - p.coord⟩

/-- A point moved by a difference. -/
def vadd (p : Point d) (v : Quantity d) : Point d := ⟨p.coord + v.val⟩

@[inherit_doc] infixl:65 " -ᵥ " => vsub
@[inherit_doc] infixl:65 " +ᵥ " => vadd

theorem vadd_vsub (p : Point d) (v : Quantity d) : (p +ᵥ v) -ᵥ p = v :=
  Quantity.ext (by
    show p.coord + v.val - p.coord = v.val
    rw [Q.add_comm, Q.add_sub_cancel_right])

theorem vsub_vadd (p q : Point d) : p +ᵥ (q -ᵥ p) = q :=
  ext (by
    show p.coord + (q.coord - p.coord) = q.coord
    rw [Q.add_comm, Q.sub_add_cancel])

theorem vadd_vadd (p : Point d) (v w : Quantity d) : (p +ᵥ v) +ᵥ w = p +ᵥ (v + w) :=
  ext (Q.add_assoc _ _ _)

theorem vsub_self (p : Point d) : p -ᵥ p = ⟨0⟩ :=
  Quantity.ext (Q.add_neg_cancel _)

end Point

/-- A unit with an origin: the reading `x` is the point `x * scale + origin`. -/
structure AffineUnit where
  dim : Dim
  scale : Q
  origin : Q
  scale_ne : scale ≠ 0

namespace AffineUnit

/-- The linear unit of the differences of readings. -/
def linear (u : AffineUnit) : MUnit := ⟨u.dim, u.scale, u.scale_ne⟩

/-- The point of the reading `x`. -/
def point (u : AffineUnit) (x : Q) : Point u.dim := ⟨x * u.scale + u.origin⟩

/-- The reading of a point. -/
def reading (u : AffineUnit) (p : Point u.dim) : Q := (p.coord - u.origin) / u.scale

theorem reading_point (u : AffineUnit) (x : Q) : u.reading (u.point x) = x := by
  show (x * u.scale + u.origin - u.origin) / u.scale = x
  rw [Q.add_sub_cancel_right, Q.mul_div_cancel_right x u.scale_ne]

theorem point_reading (u : AffineUnit) (p : Point u.dim) : u.point (u.reading p) = p :=
  Point.ext (by
    show (p.coord - u.origin) / u.scale * u.scale + u.origin = p.coord
    rw [Q.div_mul_cancel _ u.scale_ne, Q.sub_add_cancel])

/-- The reading in `v` of the point of reading `x` in `u`. Meaningful when `u` and `v` have
one dimension. -/
def convert (u v : AffineUnit) (x : Q) : Q := (x * u.scale + u.origin - v.origin) / v.scale

theorem convert_self (u : AffineUnit) (x : Q) : convert u u x = x := reading_point u x

/-- Affine conversions compose exactly. -/
theorem convert_trans (u v w : AffineUnit) (x : Q) :
    convert v w (convert u v x) = convert u w x := by
  unfold convert
  rw [Q.div_mul_cancel _ v.scale_ne, Q.sub_add_cancel]

/-- Converting there and back returns the reading. -/
theorem convert_convert (u v : AffineUnit) (x : Q) : convert v u (convert u v x) = x := by
  rw [convert_trans, convert_self]

/-- `(a + o - c) - (b + o - c) = a - b`. -/
theorem sub_sub_sub_cancel (a b o c : Q) : (a + o - c) - (b + o - c) = a - b := by
  have h : a + o - c = (a - b) + (b + o - c) := by
    simp only [Q.sub_eq_add_neg]
    calc a + o + -c = a + (b + -b) + o + -c := by rw [Q.add_neg_cancel, Q.add_zero]
      _ = a + -b + (b + o + -c) := by ac_rfl
  rw [h, Q.add_sub_cancel_right]

/-- The difference of two readings is the difference of the readings, in the linear unit:
the origin cancels. -/
theorem reading_vsub (u : AffineUnit) (x y : Q) :
    u.point x -ᵥ u.point y = Quantity.of u.linear (x - y) :=
  Quantity.ext (by
    show x * u.scale + u.origin - (y * u.scale + u.origin) = (x - y) * u.scale
    rw [Q.sub_mul]
    have h : x * u.scale + u.origin = (x * u.scale - y * u.scale) + (y * u.scale + u.origin) := by
      rw [← Q.add_assoc, Q.sub_add_cancel]
    rw [h, Q.add_sub_cancel_right])

/-- A difference of readings converts by the scales alone: the difference of the converted
readings is the linear conversion of the difference. -/
theorem convert_sub (u v : AffineUnit) (x y : Q) :
    convert u v x - convert u v y = Dimensioned.convert u.linear v.linear (x - y) := by
  show (x * u.scale + u.origin - v.origin) * v.scale⁻¹ -
      (y * u.scale + u.origin - v.origin) * v.scale⁻¹ = (x - y) * u.scale * v.scale⁻¹
  rw [← Q.sub_mul, sub_sub_sub_cancel, Q.sub_mul x y]

/-- Moving a reading by a difference given in the linear unit adds the magnitudes. -/
theorem point_vadd (u : AffineUnit) (x y : Q) :
    u.point x +ᵥ Quantity.of u.linear y = u.point (x + y) :=
  Point.ext (by
    show x * u.scale + u.origin + y * u.scale = (x + y) * u.scale + u.origin
    rw [Q.add_mul]
    ac_rfl)

end AffineUnit

/-! ## Temperature -/

namespace Units

/-- The kelvin: scale 1, origin 0. -/
def kelvin : AffineUnit := ⟨Dim.Θ, 1, 0, by decide⟩

/-- The degree Celsius: scale 1, origin 273.15 K. -/
def celsius : AffineUnit := ⟨Dim.Θ, 1, 27315 / 100, by decide⟩

/-- The degree Fahrenheit: scale 5/9, origin 459.67 · 5/9 K. -/
def fahrenheit : AffineUnit := ⟨Dim.Θ, 5 / 9, 45967 * 5 / 900, by decide⟩

end Units

open Units

/-- 0 °C is 273.15 K and 32 °F; 100 °C is 212 °F; -40 °C is -40 °F. -/
theorem celsius_instances :
    AffineUnit.convert celsius kelvin 0 = 27315 / 100 ∧
      AffineUnit.convert celsius fahrenheit 0 = 32 ∧
      AffineUnit.convert celsius fahrenheit 100 = 212 ∧
      AffineUnit.convert celsius fahrenheit (0 - 40) = 0 - 40 := by decide

/-- A difference of 10 °C is a difference of 10 K and of 18 °F (the linear conversion), not the
283.15 and 50 that converting it as a reading would give. -/
theorem difference_is_not_a_reading :
    convert celsius.linear kelvin.linear 10 = 10 ∧
      convert celsius.linear fahrenheit.linear 10 = 18 ∧
      AffineUnit.convert celsius kelvin 10 ≠ 10 ∧
      AffineUnit.convert celsius fahrenheit 10 ≠ 18 := by decide

/-- The affine conversion is not additive: 1 °C + 1 °C read as 2 °C converts to 275.15 K, and
the converted readings add to 548.3. -/
theorem convert_not_additive :
    AffineUnit.convert celsius kelvin (1 + 1) ≠
      AffineUnit.convert celsius kelvin 1 + AffineUnit.convert celsius kelvin 1 := by decide

end Dimensioned

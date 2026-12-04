import Dimensioned.Expr

/-!
# Why dimensions: the denoted quantity does not depend on the base units

The scale of a unit is its size in the coherent unit of its dimension, and the coherent units
are a choice (metre or millimetre for length). A change of that choice multiplies the size of
every unit of dimension `d` by a factor `G d`, where `G` is multiplicative: `G (a * b) = G a *
G b` and `G a⁻¹ = (G a)⁻¹` (`Gauge`).

`Model.den_gauge`: a model that the checker accepts denotes, under the changed base, `G d`
times what it denotes under the original one, where `d` is the dimension of its result; that
is, the same quantity, expressed in the new coherent unit. This is what the dimension part of
the check buys. The scale part of the check alone would not: `mismatch_depends_on_base` is a
model that adds a length in metres to a time in seconds, which has equal scales and which the
checker rejects for its dimensions, and whose value on (1, 1) under the base "millimetre,
second" is neither `G(length)` nor `G(time)` times its value under "metre, second".

`Gauge.ofExponent` builds the gauge `p ^ f d` from a positive natural `p` and an additive
exponent `f` (for example the exponent of length), and `Gauge.mul` the product of two gauges,
with which changes of the base units by positive natural factors are built (`Gauge.millimetre`
is one). `den_gauge` itself holds for every multiplicative `G`; a `Gauge` is not required to be
non-zero, and for the factor that is zero everywhere the statement holds and says nothing.
-/

namespace Dimensioned

/-- A change of base units: the factor by which the size of a unit of each dimension is
multiplied. -/
structure Gauge where
  factor : Dim → Q
  map_mul : ∀ a b, factor (a * b) = factor a * factor b
  map_inv : ∀ a, factor a.inv = (factor a)⁻¹

namespace Gauge

/-- The size of a unit under the changed base. -/
def interp (G : Gauge) (u : MUnit) : Q := u.scale * G.factor u.dim

theorem map_div (G : Gauge) (a b : Dim) : G.factor (a / b) = G.factor a / G.factor b := by
  rw [Dim.div_eq_mul_inv, G.map_mul, G.map_inv]
  rfl

/-- The gauge `p ^ f d`, for an additive exponent `f`. -/
def ofExponent (p : Nat) (hp : 0 < p) (f : Dim → Int) (hmul : ∀ a b, f (a * b) = f a + f b)
    (hinv : ∀ a, f a.inv = -f a) : Gauge :=
  ⟨fun d => Q.zpow p hp (f d),
    fun a b => by show Q.zpow p hp (f (a * b)) = _; rw [hmul, Q.zpow_add],
    fun a => by show Q.zpow p hp (f a.inv) = _; rw [hinv, Q.zpow_neg]⟩

/-- The product of two gauges. -/
def mul (G H : Gauge) : Gauge :=
  ⟨fun d => G.factor d * H.factor d,
    fun a b => by
      show G.factor (a * b) * H.factor (a * b) = G.factor a * H.factor a * (G.factor b * H.factor b)
      rw [G.map_mul, H.map_mul]
      ac_rfl,
    fun a => by
      show G.factor a.inv * H.factor a.inv = (G.factor a * H.factor a)⁻¹
      rw [G.map_inv, H.map_inv, Q.mul_inv]⟩

/-- Length measured against the millimetre instead of the metre: every unit of dimension
`length^k` is `1000^k` times as large. -/
def millimetre : Gauge := ofExponent 1000 (by decide) Dim.length (fun _ _ => rfl) (fun _ => rfl)

end Gauge

/-- The environments of the two bases: each variable of unit `u` holds, under the changed
base, `G u.dim` times what it holds under the original one. -/
def GaugeRel (G : Gauge) (Γ : Ctx) (env env' : List (String × Q)) : Prop :=
  ∀ n u, Γ.lookup n = some u → env'.lookup n = (env.lookup n).map (G.factor u.dim * ·)

theorem GaugeRel.cons {G : Gauge} {Γ : Ctx} {env env' : List (String × Q)}
    (h : GaugeRel G Γ env env') (n : String) (u : MUnit) (v : Q) :
    GaugeRel G ((n, u) :: Γ) ((n, v) :: env) ((n, G.factor u.dim * v) :: env') := by
  intro k w hk
  simp only [List.lookup_cons] at hk ⊢
  cases hkn : k == n with
  | true => rw [hkn] at hk; cases hk; rfl
  | false => rw [hkn] at hk; exact h k w hk

/-- An accepted expression denotes, under the changed base, `G d` times what it denotes under
the original one, `d` the dimension of its unit. -/
theorem Expr.den_gauge (G : Gauge) {Γ : Ctx} {env env' : List (String × Q)}
    (hrel : GaugeRel G Γ env env') :
    ∀ (e : Expr) (u : MUnit), e.check Γ = .ok u →
      e.den G.interp env' = (e.den MUnit.scale env).map (G.factor u.dim * ·) := by
  intro e
  induction e with
  | var n =>
    intro u h
    simp only [Expr.check] at h
    cases hl : Γ.lookup n with
    | none => rw [hl] at h; cases h
    | some w =>
      rw [hl] at h
      have hw : w = u := by cases h; rfl
      subst hw
      exact hrel n w hl
  | lit m e w =>
    intro u h
    have hw : w = u := by cases h; rfl
    subst hw
    show some (Q.ofNat m / Q.ofNat (10 ^ e) * (w.scale * G.factor w.dim)) =
      some (G.factor w.dim * (Q.ofNat m / Q.ofNat (10 ^ e) * w.scale))
    congr 1
    ac_rfl
  | add a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        simp only [Expr.den, iha _ ha, ihb _ hb]
        cases a.den MUnit.scale env <;> cases b.den MUnit.scale env <;> try rfl
        exact congrArg some (Q.mul_add _ _ _).symm
  | sub a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        simp only [Expr.den, iha _ ha, ihb _ hb]
        cases a.den MUnit.scale env <;> cases b.den MUnit.scale env <;> try rfl
        exact congrArg some (Q.mul_sub _ _ _).symm
  | mul a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        cases h
        simp only [Expr.den, iha _ ha, ihb _ hb]
        cases a.den MUnit.scale env <;> cases b.den MUnit.scale env <;> try rfl
        rename_i x y
        show some (G.factor ua.dim * x * (G.factor ub.dim * y)) =
          some (G.factor (ua.dim * ub.dim) * (x * y))
        rw [G.map_mul]
        congr 1
        ac_rfl
  | div a b iha ihb =>
    intro u h
    simp only [Expr.check] at h
    cases ha : a.check Γ with
    | error _ => rw [ha] at h; cases h
    | ok ua =>
      cases hb : b.check Γ with
      | error _ => rw [ha, hb] at h; cases h
      | ok ub =>
        rw [ha, hb] at h
        cases h
        simp only [Expr.den, iha _ ha, ihb _ hb]
        cases a.den MUnit.scale env <;> cases b.den MUnit.scale env <;> try rfl
        rename_i x y
        show some (G.factor ua.dim * x * (G.factor ub.dim * y)⁻¹) =
          some (G.factor (ua.dim / ub.dim) * (x * y⁻¹))
        rw [G.map_div, Q.div_eq_mul_inv, Q.mul_inv]
        congr 1
        ac_rfl
  | conv a w p q iha =>
    intro u h
    obtain ⟨ua, ha, hd, -, -, -, rfl⟩ := conv_ok h
    simp only [Expr.den, iha _ ha, hd]

theorem denDecls_gauge (G : Gauge) :
    ∀ (ds : List (String × Expr)) (Γ Γ' : Ctx) (env env' : List (String × Q)),
      GaugeRel G Γ env env' → checkDecls Γ ds = .ok Γ' →
      (∃ e e', denDecls MUnit.scale env ds = some e ∧ denDecls G.interp env' ds = some e' ∧
          GaugeRel G Γ' e e') ∨
        (denDecls MUnit.scale env ds = none ∧ denDecls G.interp env' ds = none) := by
  intro ds
  induction ds with
  | nil =>
    intro Γ Γ' env env' hrel h
    cases h
    exact Or.inl ⟨env, env', rfl, rfl, hrel⟩
  | cons d ds ih =>
    intro Γ Γ' env env' hrel h
    obtain ⟨n, e⟩ := d
    simp only [checkDecls] at h
    cases he : e.check Γ with
    | error _ => rw [he] at h; cases h
    | ok u =>
      rw [he] at h
      have hden := Expr.den_gauge G hrel e u he
      simp only [denDecls, hden]
      cases hv : e.den MUnit.scale env with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some v => exact ih _ _ _ _ (hrel.cons n u v) h

theorem initEnv_gauge (G : Gauge) :
    ∀ (ps : List (String × MUnit)) (xs : List Q),
      GaugeRel G ps (initEnv MUnit.scale ps xs) (initEnv G.interp ps xs) := by
  intro ps
  induction ps with
  | nil => intro xs n u h; cases h
  | cons p ps ih =>
    intro xs
    obtain ⟨k, w⟩ := p
    cases xs with
    | nil => intro n u _; rfl
    | cons x xs =>
      have h := (ih xs).cons k w (x * w.scale)
      have e : G.factor w.dim * (x * w.scale) = x * G.interp w := by
        show G.factor w.dim * (x * w.scale) = x * (w.scale * G.factor w.dim)
        ac_rfl
      rw [e] at h
      exact h

/-- **The denoted quantity does not depend on the base units**: a model that the checker
accepts with the unit `u` denotes, under the base changed by `G`, `G u.dim` times what it
denotes under the original base, on every list of input magnitudes. -/
theorem Model.den_gauge (G : Gauge) (m : Model) (u : MUnit) (h : m.check = .ok u) (xs : List Q) :
    m.den G.interp xs = (m.den MUnit.scale xs).map (G.factor u.dim * ·) := by
  simp only [Model.check, Model.ctx] at h
  split at h
  · cases hc : checkDecls m.params m.decls with
    | error _ => rw [hc] at h; cases h
    | ok Γ =>
      rw [hc] at h
      simp only [bind, Except.bind] at h
      cases hr : m.result.check Γ with
      | error _ => rw [hr] at h; cases h
      | ok ur =>
        rw [hr] at h
        obtain ⟨rfl, rfl⟩ := sameUnit_ok h
        simp only [Model.den]
        rcases denDecls_gauge G m.decls _ _ _ _ (initEnv_gauge G m.params xs) hc with
          ⟨e, e', h1, h2, hrel⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact Expr.den_gauge G hrel _ _ hr
        · rw [h1, h2]
          rfl
  · cases h

/-! ## The negative example -/

/-- A length in metres plus a time in seconds. Both units have scale 1. -/
def mismatch : Model :=
  { params := [("x", Units.m), ("t", Units.s)], decls := [],
    result := .add (.var "x") (.var "t"), resultUnit := Units.m }

/-- The checker rejects it for its dimensions. -/
theorem mismatch_rejected : mismatch.check = .error (.dimMismatch Dim.L Dim.T) := by decide

/-- Its value depends on the base units: on 1 m and 1 s it denotes 2 under "metre, second" and
1001 under "millimetre, second", which is neither the factor of a length (`1000`) nor the
factor of a time (`1`) times 2. -/
theorem mismatch_depends_on_base :
    mismatch.den MUnit.scale [1, 1] = some 2 ∧
      mismatch.den Gauge.millimetre.interp [1, 1] = some 1001 ∧
      Gauge.millimetre.factor Dim.L = 1000 ∧ Gauge.millimetre.factor Dim.T = 1 ∧
      mismatch.den Gauge.millimetre.interp [1, 1] ≠
        (mismatch.den MUnit.scale [1, 1]).map (Gauge.millimetre.factor Dim.L * ·) ∧
      mismatch.den Gauge.millimetre.interp [1, 1] ≠
        (mismatch.den MUnit.scale [1, 1]).map (Gauge.millimetre.factor Dim.T * ·) := by decide

end Dimensioned

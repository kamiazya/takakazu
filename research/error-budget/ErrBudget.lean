/-!
# Error budgets for small expressions over exact rationals

Absolute error only. `Near xt x e` says `xt` is within `e` of `x`. Ranges are hypotheses on the
exact values. A rounding step is modelled as "within `δ` of the exact operation on the
approximations", so the propagated term and the rounding term stay separate.

Lean core only (`Rat`, `grind`); no Mathlib.

Limits. The rounding error `δ` is an absolute constant. Floating-point rounding is relative to
the magnitude of the result (half a ULP of it), so using these rules for a floating-point step
needs a range bound on the step's result to fix `δ` first; nothing here derives `δ`. Relative
error is covered only by `sub_relative_unbounded`. Overflow is a saturating `clamp`, not `±∞`.
-/

namespace ErrBudget

/-- Absolute value on `Rat`, local so that the lemmas used are the ones proved here. -/
def ab (q : Rat) : Rat := if 0 ≤ q then q else -q

/-- `xt` approximates `x` within absolute error `e`. -/
def Near (xt x e : Rat) : Prop := ab (xt - x) ≤ e

theorem ab_le {q e : Rat} : ab q ≤ e ↔ -e ≤ q ∧ q ≤ e := by
  unfold ab; split <;> grind

theorem ab_nonneg (q : Rat) : 0 ≤ ab q := by unfold ab; split <;> grind

theorem le_ab (q : Rat) : q ≤ ab q ∧ -q ≤ ab q := by unfold ab; split <;> grind

theorem ab_neg (q : Rat) : ab (-q) = ab q := by unfold ab; split <;> split <;> grind

theorem ab_sub_comm (a b : Rat) : ab (a - b) = ab (b - a) := by
  have : b - a = -(a - b) := by grind
  rw [this, ab_neg]

theorem ab_of_nonneg {q : Rat} (h : 0 ≤ q) : ab q = q := by unfold ab; simp [h]

theorem ab_add (a b : Rat) : ab (a + b) ≤ ab a + ab b := by
  have := le_ab a; have := le_ab b
  exact ab_le.mpr ⟨by grind, by grind⟩

theorem ab_mul (a b : Rat) : ab (a * b) = ab a * ab b := by
  rcases Rat.le_total (a := 0) (b := a) with ha | ha <;>
  rcases Rat.le_total (a := 0) (b := b) with hb | hb
  · have := Rat.mul_nonneg ha hb
    rw [ab_of_nonneg this, ab_of_nonneg ha, ab_of_nonneg hb]
  · have h1 := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
    have e1 : ab (a * b) = a * (-b) := by
      rw [show a * b = -(a * (-b)) by grind, ab_neg, ab_of_nonneg h1]
    rw [e1, ab_of_nonneg ha, show ab b = -b by rw [← ab_neg, ab_of_nonneg (by grind)]]
  · have h1 := Rat.mul_nonneg (show 0 ≤ -a by grind) hb
    have e1 : ab (a * b) = (-a) * b := by
      rw [show a * b = -((-a) * b) by grind, ab_neg, ab_of_nonneg h1]
    rw [e1, ab_of_nonneg hb, show ab a = -a by rw [← ab_neg, ab_of_nonneg (by grind)]]
  · have h1 := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
    rw [show a * b = (-a) * (-b) by grind, ab_of_nonneg h1,
      show ab a = -a by rw [← ab_neg, ab_of_nonneg (by grind)],
      show ab b = -b by rw [← ab_neg, ab_of_nonneg (by grind)]]

/-- Products of nonnegative bounds. -/
theorem mul_bound {a b A B : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) :
    a * b ≤ A * B := by
  have h1 : a * b ≤ A * b := Rat.mul_le_mul_of_nonneg_right hA hb
  have h2 : A * b ≤ A * B := Rat.mul_le_mul_of_nonneg_left hB (by grind)
  grind

theorem le_div_of_mul_le {a b D : Rat} (hD : 0 < D) (h : a * D ≤ b) : a ≤ b / D := by
  have hinv : 0 < D⁻¹ := Rat.inv_pos.mpr hD
  have hc : D * D⁻¹ = 1 := Rat.mul_inv_cancel D (by grind)
  have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hinv)
  rw [Rat.div_def]
  have e : a * D * D⁻¹ = a := by rw [Rat.mul_assoc, hc, Rat.mul_one]
  grind

/-! ## Addition and subtraction -/

theorem add_fwd {xt x yt y ex ey : Rat} (hx : Near xt x ex) (hy : Near yt y ey) :
    Near (xt + yt) (x + y) (ex + ey) := by
  unfold Near at *
  have := ab_add (xt - x) (yt - y)
  rw [show xt + yt - (x + y) = (xt - x) + (yt - y) by grind]; grind

theorem sub_fwd {xt x yt y ex ey : Rat} (hx : Near xt x ex) (hy : Near yt y ey) :
    Near (xt - yt) (x - y) (ex + ey) := by
  unfold Near at *
  have := ab_add (xt - x) (y - yt)
  rw [ab_sub_comm] at hy
  rw [show xt - yt - (x - y) = (xt - x) + (y - yt) by grind]; grind

/-- **Backward rule for addition, exact**: every pair of approximations within `ex`, `ey` gives a
sum within `eout` iff `ex + ey ≤ eout`. The sufficient condition is also necessary in the worst
case; it is not necessary for a particular pair (`add_cancel_lucky`). -/
theorem add_budget_iff (x y ex ey eout : Rat) (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    (∀ xt yt, Near xt x ex → Near yt y ey → Near (xt + yt) (x + y) eout) ↔ ex + ey ≤ eout := by
  constructor
  · intro h
    have := h (x + ex) (y + ey)
      (by unfold Near; rw [show x + ex - x = ex by grind, ab_of_nonneg hex]; grind)
      (by unfold Near; rw [show y + ey - y = ey by grind, ab_of_nonneg hey]; grind)
    unfold Near at this
    rw [show x + ex + (y + ey) - (x + y) = ex + ey by grind, ab_of_nonneg (by grind)] at this
    exact this
  · intro h xt yt hx hy
    have := add_fwd hx hy; unfold Near at *; grind

/-- For one particular pair, errors can cancel: within 1 each, sum exact. -/
theorem add_cancel_lucky : Near (1 + 1) (0 + 2) 0 ∧ Near 1 0 1 ∧ Near 1 2 1 := by
  unfold Near ab; refine ⟨?_, ?_, ?_⟩ <;> split <;> grind

/-- The same budget for subtraction: the errors add, they do not subtract. -/
theorem sub_budget_iff (x y ex ey eout : Rat) (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    (∀ xt yt, Near xt x ex → Near yt y ey → Near (xt - yt) (x - y) eout) ↔ ex + ey ≤ eout := by
  constructor
  · intro h
    have := h (x + ex) (y - ey)
      (by unfold Near; rw [show x + ex - x = ex by grind, ab_of_nonneg hex]; grind)
      (by unfold Near; rw [show y - ey - y = -ey by grind, ab_neg, ab_of_nonneg hey]; grind)
    unfold Near at this
    rw [show x + ex - (y - ey) - (x - y) = ex + ey by grind, ab_of_nonneg (by grind)] at this
    exact this
  · intro h xt yt hx hy
    have := sub_fwd hx hy; unfold Near at *; grind

/-- **Cancellation**: for every `K`, inputs with relative error at most `1/1000` whose difference
has relative error above `K`. The absolute rule `sub_fwd` still holds; the relative one has no
bound without a lower bound on `ab (x - y)`. -/
theorem sub_relative_unbounded (K : Nat) :
    ∃ x y xt yt : Rat,
      Near xt x (ab x / 1000) ∧ Near yt y (ab y / 1000) ∧
      ab ((xt - yt) - (x - y)) > (K : Rat) * ab (x - y) := by
  refine ⟨1000 * K + 1, 1000 * K, (1000 * K + 1) + (1000 * K + 1) / 1000,
    1000 * K - 1000 * K / 1000, ?_, ?_, ?_⟩
  · have hK : (0 : Rat) ≤ K := by exact_mod_cast Nat.zero_le K
    unfold Near
    rw [ab_of_nonneg (show (0 : Rat) ≤ 1000 * K + 1 by grind),
      show (1000 * K + 1) + (1000 * K + 1) / 1000 - (1000 * K + 1) = ((1000 : Rat) * K + 1) / 1000
        by grind]
    rw [ab_of_nonneg (by grind)]; grind
  · have hK : (0 : Rat) ≤ K := by exact_mod_cast Nat.zero_le K
    unfold Near
    rw [ab_of_nonneg (show (0 : Rat) ≤ 1000 * K by grind),
      show 1000 * K - 1000 * K / 1000 - 1000 * K = -((1000 : Rat) * K / 1000) by grind, ab_neg]
    rw [ab_of_nonneg (by grind)]; grind
  · have hK : (0 : Rat) ≤ K := by exact_mod_cast Nat.zero_le K
    rw [show (1000 * K + 1) + (1000 * K + 1) / 1000 - (1000 * K - 1000 * K / 1000)
          - ((1000 * K + 1) - 1000 * K) = ((2000 : Rat) * K + 1) / 1000 by grind,
      show ((1000 : Rat) * K + 1) - 1000 * K = 1 by grind,
      ab_of_nonneg (by grind), ab_of_nonneg (by grind)]
    grind

/-! ## Multiplication by a constant -/

theorem cmul_fwd (c : Rat) {xt x ex : Rat} (hx : Near xt x ex) :
    Near (c * xt) (c * x) (ab c * ex) := by
  unfold Near at *
  rw [show c * xt - c * x = c * (xt - x) by grind, ab_mul]
  exact Rat.mul_le_mul_of_nonneg_left hx (ab_nonneg c)

theorem cmul_budget_iff (c x ex eout : Rat) (hex : 0 ≤ ex) :
    (∀ xt, Near xt x ex → Near (c * xt) (c * x) eout) ↔ ab c * ex ≤ eout := by
  constructor
  · intro h
    have := h (x + ex) (by unfold Near; rw [show x + ex - x = ex by grind, ab_of_nonneg hex]; grind)
    unfold Near at this
    rwa [show c * (x + ex) - c * x = c * ex by grind, ab_mul, ab_of_nonneg hex] at this
  · intro h xt hx
    have := cmul_fwd c hx; unfold Near at *; grind

/-- The input error alone is not a bound for `c * x` with `ab c > 1`. -/
theorem cmul_naive_fails : ¬ Near (10 * 1) (10 * 0) 1 := by
  unfold Near ab; split <;> grind

/-! ## Multiplication -/

/-- **Forward rule for a product**: needs magnitude bounds on the exact values, and carries the
cross term `ex * ey`. -/
theorem mul_fwd {xt x yt y ex ey X Y : Rat} (hX : ab x ≤ X) (hY : ab y ≤ Y)
    (hx : Near xt x ex) (hy : Near yt y ey) :
    Near (xt * yt) (x * y) (X * ey + Y * ex + ex * ey) := by
  unfold Near at *
  have e : xt * yt - x * y = (xt - x) * y + x * (yt - y) + (xt - x) * (yt - y) := by grind
  have t1 := ab_add ((xt - x) * y + x * (yt - y)) ((xt - x) * (yt - y))
  have t2 := ab_add ((xt - x) * y) (x * (yt - y))
  rw [ab_mul] at t1 t2; rw [ab_mul] at t2
  have b1 := mul_bound (ab_nonneg _) (ab_nonneg _) hx hY
  have b2 := mul_bound (ab_nonneg _) (ab_nonneg _) hX hy
  have b3 := mul_bound (ab_nonneg _) (ab_nonneg _) hx hy
  rw [e]; grind

/-- The bound is attained at the corner of the range box, so it is also necessary there. -/
theorem mul_budget_iff (X Y ex ey eout : Rat) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hex : 0 ≤ ex)
    (hey : 0 ≤ ey) :
    (∀ x y xt yt, ab x ≤ X → ab y ≤ Y → Near xt x ex → Near yt y ey →
        Near (xt * yt) (x * y) eout) ↔ X * ey + Y * ex + ex * ey ≤ eout := by
  constructor
  · intro h
    have := h X Y (X + ex) (Y + ey) (by rw [ab_of_nonneg hX]; grind)
      (by rw [ab_of_nonneg hY]; grind)
      (by unfold Near; rw [show X + ex - X = ex by grind, ab_of_nonneg hex]; grind)
      (by unfold Near; rw [show Y + ey - Y = ey by grind, ab_of_nonneg hey]; grind)
    unfold Near at this
    have p1 := Rat.mul_nonneg hX hey
    have p2 := Rat.mul_nonneg hY hex
    have p3 := Rat.mul_nonneg hex hey
    rw [show (X + ex) * (Y + ey) - X * Y = X * ey + Y * ex + ex * ey by grind,
      ab_of_nonneg (by grind)] at this
    exact this
  · intro h x y xt yt hx hy hxt hyt
    have := mul_fwd hx hy hxt hyt; unfold Near at *; grind

/-- **Dropping the cross term fails**: `x = y = 1`, errors `1`, approximations `2`: the error is
`3`, above the first-order `X*ey + Y*ex = 2`. -/
theorem mul_cross_term_needed :
    ab 1 ≤ 1 ∧ Near 2 1 1 ∧ ¬ Near (2 * 2) (1 * 1) (1 * 1 + 1 * 1) := by
  unfold Near ab; refine ⟨?_, ?_, ?_⟩ <;> split <;> grind

/-- **No magnitude-free bound**: for every `B`, inputs within `1` whose product is off by more
than `B`. A forward rule for multiplication needs a range. -/
theorem mul_needs_range (B : Rat) :
    ∃ x y xt yt, Near xt x 1 ∧ Near yt y 1 ∧ ¬ Near (xt * yt) (x * y) B := by
  refine ⟨ab B + 1, 0, ab B + 2, 1, ?_, ?_, ?_⟩
  · unfold Near; rw [show ab B + 2 - (ab B + 1) = 1 by grind, ab_of_nonneg (by grind)]; grind
  · unfold Near; rw [show (1 : Rat) - 0 = 1 by grind, ab_of_nonneg (by grind)]; grind
  · unfold Near
    have := le_ab B; have := ab_nonneg B
    rw [show (ab B + 2) * 1 - (ab B + 1) * 0 = ab B + 2 by grind, ab_of_nonneg (by grind)]; grind

/-! ## Division -/

theorem ab_pos_of_ne {q : Rat} (h : q ≠ 0) : 0 < ab q := by unfold ab; split <;> grind

/-- **Forward rule for a quotient**: `ab x ≤ X`, `m ≤ ab y` with `0 < m`, and `ey < m` (so that
the approximate divisor is bounded away from zero by `m - ey`). -/
theorem div_fwd {xt x yt y ex ey X m : Rat} (hm : 0 < m) (hX : ab x ≤ X) (hy0 : m ≤ ab y)
    (hem : ey < m) (hx : Near xt x ex) (hy : Near yt y ey) :
    Near (xt / yt) (x / y) ((ex * m + X * ey) / (m * (m - ey))) := by
  unfold Near at *
  have hex : 0 ≤ ex := Rat.le_trans (ab_nonneg _) hx
  have hey : 0 ≤ ey := Rat.le_trans (ab_nonneg _) hy
  -- the approximate divisor is at least `m - ey`
  have hyt : m - ey ≤ ab yt := by
    have := ab_add yt (y - yt); rw [show yt + (y - yt) = y by grind, ab_sub_comm] at this; grind
  have yne : y ≠ 0 := by intro h; rw [h] at hy0; unfold ab at hy0; simp at hy0; grind
  have ytne : yt ≠ 0 := by intro h; rw [h] at hyt; unfold ab at hyt; simp at hyt; grind
  -- cleared form: `(xt/yt - x/y) * (yt*y) = (xt - x)*y - x*(yt - y)`
  have e : (xt / yt - x / y) * (yt * y) = (xt - x) * y - x * (yt - y) := by
    rw [Rat.div_def, Rat.div_def]
    have h1 : yt * yt⁻¹ = 1 := Rat.mul_inv_cancel yt ytne
    have h2 : y * y⁻¹ = 1 := Rat.mul_inv_cancel y yne
    grind
  generalize hrd : xt / yt - x / y = r at e ⊢
  have hr : ab r * (ab yt * ab y) ≤ ex * ab y + X * ey := by
    rw [← ab_mul, ← ab_mul, e]
    have := ab_add ((xt - x) * y) (-(x * (yt - y)))
    rw [ab_neg, ab_mul, ab_mul] at this
    have b1 := mul_bound (ab_nonneg _) (ab_nonneg _) hx (Rat.le_refl (a := ab y))
    have b2 := mul_bound (ab_nonneg _) (ab_nonneg _) hX hy
    rw [show (xt - x) * y - x * (yt - y) = (xt - x) * y + -(x * (yt - y)) by grind]; grind
  -- replace `ab yt` by its lower bound `m - ey`
  have hme : 0 < m - ey := by grind
  have s1 : ab r * ((m - ey) * ab y) ≤ ab r * (ab yt * ab y) :=
    Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right hyt (ab_nonneg _)) (ab_nonneg _)
  -- with `t = ab r * (m - ey)`: `(t - ex) * ab y ≤ X * ey`, then replace `ab y` by `m`
  have hXe : 0 ≤ X * ey := Rat.mul_nonneg (Rat.le_trans (ab_nonneg _) hX) hey
  have key : ab r * (m - ey) * m ≤ ex * m + X * ey := by
    rcases Rat.le_total (a := ab r * (m - ey)) (b := ex) with h | h
    · have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hm); grind
    · have h0 : 0 ≤ ab r * (m - ey) - ex := by grind
      have := Rat.mul_le_mul_of_nonneg_left hy0 h0
      grind
  apply le_div_of_mul_le (Rat.mul_pos hm hme)
  grind

/-- The bound is attained at `x = X`, `y = m`, `xt = X + ex`, `yt = m - ey`. -/
theorem div_attained (X m ex ey : Rat) (hm : 0 < m) (hem : ey < m) :
    (X + ex) / (m - ey) - X / m = (ex * m + X * ey) / (m * (m - ey)) := by
  have h1 : m ≠ 0 := by grind
  have h2 : m - ey ≠ 0 := by grind
  have h3 : m * (m - ey) ≠ 0 := by
    have := Rat.mul_pos hm (show 0 < m - ey by grind); grind
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have i1 := Rat.mul_inv_cancel m h1
  have i2 := Rat.mul_inv_cancel (m - ey) h2
  have i3 := Rat.mul_inv_cancel (m * (m - ey)) h3
  grind

/-- The witness of `div_attained` meets every hypothesis of `div_fwd`. -/
theorem div_witness_hyps (X m ex ey : Rat) (hX : 0 ≤ X) (hm : 0 < m) (hex : 0 ≤ ex)
    (hey : 0 ≤ ey) :
    ab X ≤ X ∧ m ≤ ab m ∧ Near (X + ex) X ex ∧ Near (m - ey) m ey := by
  refine ⟨by rw [ab_of_nonneg hX]; grind, by rw [ab_of_nonneg (by grind)]; grind, ?_, ?_⟩
  · unfold Near; rw [show X + ex - X = ex by grind, ab_of_nonneg hex]; grind
  · unfold Near; rw [show m - ey - m = -ey by grind, ab_neg, ab_of_nonneg hey]; grind

/-- **Backward rule for division, exact**: over the range `ab x ≤ X`, `m ≤ ab y`, with
`ey < m`, every approximation within `ex`, `ey` gives a quotient within `eout` iff
`(ex * m + X * ey) / (m * (m - ey)) ≤ eout`. -/
theorem div_budget_iff (X m ex ey eout : Rat) (hX : 0 ≤ X) (hm : 0 < m) (hex : 0 ≤ ex)
    (hey : 0 ≤ ey) (hem : ey < m) :
    (∀ x y xt yt, ab x ≤ X → m ≤ ab y → Near xt x ex → Near yt y ey →
        Near (xt / yt) (x / y) eout) ↔ (ex * m + X * ey) / (m * (m - ey)) ≤ eout := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := div_witness_hyps X m ex ey hX hm hex hey
    have := h X m (X + ex) (m - ey) h1 h2 h3 h4
    unfold Near at this
    rw [div_attained X m ex ey hm hem] at this
    have hpos : 0 ≤ (ex * m + X * ey) / (m * (m - ey)) := by
      have hn : 0 ≤ ex * m + X * ey :=
        Rat.add_nonneg (Rat.mul_nonneg hex (Rat.le_of_lt hm)) (Rat.mul_nonneg hX hey)
      have hd : 0 < m * (m - ey) := Rat.mul_pos hm (by grind)
      exact le_div_of_mul_le hd (by grind)
    rwa [ab_of_nonneg hpos] at this
  · intro h x y xt yt hx hy hxt hyt
    have := div_fwd hm hx hy hem hxt hyt; unfold Near at *; grind

/-- **The first-order bound fails**: `x = y = 1`, errors `1/2`, approximations `3/2` and `1/2`.
The quotient is off by `2`; the linearised `ex/m + X*ey/m^2` is `1`. (`div_fwd` gives `2`.) -/
theorem div_first_order_fails :
    Near (3 / 2) 1 (1 / 2) ∧ Near (1 / 2) 1 (1 / 2) ∧
    ¬ Near ((3 / 2) / (1 / 2)) (1 / 1) ((1 / 2) / 1 + 1 * (1 / 2) / (1 * 1)) := by
  unfold Near ab; refine ⟨?_, ?_, ?_⟩ <;> split <;> grind

/-- **Without `ey < m` the error is unbounded**: `y = 1`, `m = ey = 1`, and for every `N` an
approximate divisor `1/(N+2)` within `1` of `1` gives a quotient off by `N + 1`. -/
theorem div_needs_margin (N : Nat) :
    Near (1 / ((N : Rat) + 2)) 1 1 ∧ ¬ Near (1 / (1 / ((N : Rat) + 2))) (1 / 1) N := by
  have hN : (0 : Rat) ≤ N := by exact_mod_cast Nat.zero_le N
  have hp : (0 : Rat) < (N : Rat) + 2 := by grind
  have hne : (N : Rat) + 2 ≠ 0 := by grind
  have hinv := Rat.inv_pos.mpr hp
  have hc := Rat.mul_inv_cancel ((N : Rat) + 2) hne
  have small : 1 / ((N : Rat) + 2) ≤ 1 / 2 := by
    rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
    have : ((N : Rat) + 2)⁻¹ * 2 ≤ ((N : Rat) + 2)⁻¹ * ((N : Rat) + 2) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hinv)
    have h2 : (2 : Rat) * 2⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    grind
  have pos : 0 < 1 / ((N : Rat) + 2) := by rw [Rat.div_def, Rat.one_mul]; exact hinv
  have back : 1 / (1 / ((N : Rat) + 2)) = (N : Rat) + 2 := by
    rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.inv_inv]
  constructor
  · unfold Near; exact ab_le.mpr ⟨by grind, by grind⟩
  · unfold Near; rw [back, show (1 : Rat) / 1 = 1 by grind,
      show (N : Rat) + 2 - 1 = (N : Rat) + 1 by grind, ab_of_nonneg (by grind)]
    grind

/-! ## Composition with a function that is Lipschitz on a range -/

/-- `f` changes by at most `L` times the change of its argument, on `[lo, hi]`. -/
def LipOn (f : Rat → Rat) (L lo hi : Rat) : Prop :=
  ∀ a b, lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi → ab (f a - f b) ≤ L * ab (a - b)

/-- **Forward rule for a function**: both the exact value and the approximation must be in the
range. -/
theorem comp_fwd {f : Rat → Rat} {L lo hi xt x ex : Rat} (hL : 0 ≤ L) (hf : LipOn f L lo hi)
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) (ht1 : lo ≤ xt) (ht2 : xt ≤ hi) (hx : Near xt x ex) :
    Near (f xt) (f x) (L * ex) := by
  unfold Near at *
  exact Rat.le_trans (hf xt x ht1 ht2 hx1 hx2) (Rat.mul_le_mul_of_nonneg_left hx hL)

/-- One rounding step after the function: the propagated term and the rounding term add. -/
theorem comp_round {f : Rat → Rat} {L lo hi xt x ex δ yt : Rat} (hL : 0 ≤ L)
    (hf : LipOn f L lo hi) (hx1 : lo ≤ x) (hx2 : x ≤ hi) (ht1 : lo ≤ xt) (ht2 : xt ≤ hi)
    (hx : Near xt x ex) (hr : Near yt (f xt) δ) : Near yt (f x) (L * ex + δ) := by
  have := comp_fwd hL hf hx1 hx2 ht1 ht2 hx
  unfold Near at *
  have := ab_add (yt - f xt) (f xt - f x)
  rw [show yt - f xt + (f xt - f x) = yt - f x by grind] at this; grind

/-- **Backward rule for a function**: `L * ex + δ ≤ eout` suffices; it requires `δ ≤ eout`, and
the range must hold of the approximation too, i.e. `[x - ex, x + ex] ⊆ [lo, hi]`. -/
theorem comp_budget {f : Rat → Rat} {L lo hi x ex δ eout : Rat} (hL : 0 ≤ L)
    (hf : LipOn f L lo hi) (hlo : lo ≤ x - ex) (hhi : x + ex ≤ hi) (hb : L * ex + δ ≤ eout)
    (xt yt : Rat) (hx : Near xt x ex) (hr : Near yt (f xt) δ) : Near yt (f x) eout := by
  have hx' := ab_le.mp hx
  have hex : 0 ≤ ex := Rat.le_trans (ab_nonneg _) hx
  have := comp_round hL hf (by grind) (by grind) (by grind) (by grind) hx hr
  unfold Near at *; grind

/-- The budget is not necessary: `L` is only an upper bound. The constant function `5` is
Lipschitz on `[0, 1]` with `L = 1`. At the exact input `x = 0`, the approximation `xt = 1` is
within `ex = 1` (both in the range), and with no rounding (`δ = 0`) the output error is `0`, so
`eout = 0` is met while the budget `L * ex + δ = 1` exceeds it. -/
theorem comp_budget_not_necessary :
    LipOn (fun _ => 5) 1 0 1 ∧ Near 1 0 1 ∧
    Near ((fun _ => (5 : Rat)) 1) ((fun _ => (5 : Rat)) 0) 0 ∧
    ¬ (1 * 1 + 0 ≤ (0 : Rat)) := by
  refine ⟨?_, by unfold Near ab; split <;> grind, ?_, by grind⟩
  · intro a b _ _ _ _
    rw [show (5 : Rat) - 5 = 0 by grind, ab_of_nonneg (Rat.le_refl)]
    exact Rat.mul_nonneg (by grind) (ab_nonneg _)
  · unfold Near; rw [show (5 : Rat) - 5 = 0 by grind, ab_of_nonneg (Rat.le_refl)]; grind

/-- **The approximation must be in the range**: `g` is the identity on `[0, 1]` (Lipschitz `1`)
and jumps by `100` above it. At `x = 1`, `xt = 101/100` is within `1/100`, and `g xt` is off by
more than `100`, far above `L * ex = 1/100`. -/
def g (a : Rat) : Rat := if a ≤ 1 then a else a + 100

theorem comp_needs_range_of_approx :
    LipOn g 1 0 1 ∧ Near (101 / 100) 1 (1 / 100) ∧ ¬ Near (g (101 / 100)) (g 1) (1 * (1 / 100)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b _ ha _ hb
    unfold g; simp only [ha, hb, ite_true]; grind
  · unfold Near ab; split <;> grind
  · unfold Near g ab; split <;> split <;> split <;> grind

/-- **A steep function has no global constant**: squaring is not Lipschitz on all of `Rat`. -/
theorem sq_not_lipschitz (L : Rat) : ¬ ∀ a b : Rat, ab (a * a - b * b) ≤ L * ab (a - b) := by
  intro h
  have := h (ab L + 1) 0
  have hL := le_ab L; have hL0 := ab_nonneg L
  rw [show (ab L + 1) * (ab L + 1) - 0 * 0 = (ab L + 1) * (ab L + 1) by grind,
    show ab L + 1 - 0 = ab L + 1 by grind,
    ab_of_nonneg (Rat.mul_nonneg (show 0 ≤ ab L + 1 by grind) (show 0 ≤ ab L + 1 by grind)),
    ab_of_nonneg (show 0 ≤ ab L + 1 by grind)] at this
  have := Rat.mul_le_mul_of_nonneg_right (show L ≤ ab L by grind) (show 0 ≤ ab L + 1 by grind)
  grind

/-- On `[-R, R]` it is, with constant `2 * R`. -/
theorem sq_lipOn (R : Rat) : LipOn (fun a => a * a) (2 * R) (-R) R := by
  intro a b ha1 ha2 hb1 hb2
  show ab (a * a - b * b) ≤ 2 * R * ab (a - b)
  rw [show a * a - b * b = (a + b) * (a - b) by grind, ab_mul]
  have : ab (a + b) ≤ 2 * R := ab_le.mpr ⟨by grind, by grind⟩
  exact Rat.mul_le_mul_of_nonneg_right this (ab_nonneg _)

/-- Composition multiplies, it does not add: `f x = 10 * x` turns an input error `ex` into
`10 * ex`, above `ex + 0` (no rounding at all). -/
theorem comp_naive_fails : Near (1 / 10) 0 (1 / 10) ∧ ¬ Near (10 * (1 / 10)) (10 * 0) (1 / 10 + 0) := by
  unfold Near ab; refine ⟨?_, ?_⟩ <;> split <;> grind

/-- Two functions in sequence, each followed by a rounding step: `Lg * (Lf * ex + δ₁) + δ₂`,
with the range condition of `g` on the rounded intermediate. -/
theorem comp_two {f h : Rat → Rat} {Lf Lh lo hi lo' hi' x xt ex δ₁ δ₂ y₁ y₂ : Rat}
    (hLf : 0 ≤ Lf) (hLh : 0 ≤ Lh) (hf : LipOn f Lf lo hi) (hh : LipOn h Lh lo' hi')
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) (ht1 : lo ≤ xt) (ht2 : xt ≤ hi) (hx : Near xt x ex)
    (hr1 : Near y₁ (f xt) δ₁) (hf1 : lo' ≤ f x) (hf2 : f x ≤ hi') (hy1 : lo' ≤ y₁) (hy2 : y₁ ≤ hi')
    (hr2 : Near y₂ (h y₁) δ₂) : Near y₂ (h (f x)) (Lh * (Lf * ex + δ₁) + δ₂) :=
  comp_round hLh hh hf1 hf2 hy1 hy2 (comp_round hLf hf hx1 hx2 ht1 ht2 hx hr1) hr2

/-! ## Exact sub-steps -/

/-- `(x + y)` rounded within `δ₁`, then `c * ·` rounded within `δ₂`. -/
theorem add_then_scale {xt x yt y ex ey s r c δ₁ δ₂ : Rat} (hx : Near xt x ex) (hy : Near yt y ey)
    (h1 : Near s (xt + yt) δ₁) (h2 : Near r (c * s) δ₂) :
    Near r (c * (x + y)) (ab c * (ex + ey + δ₁) + δ₂) := by
  have hs : Near s (x + y) (ex + ey + δ₁) := by
    have := add_fwd hx hy; unfold Near at *
    have := ab_add (s - (xt + yt)) (xt + yt - (x + y))
    rw [show s - (xt + yt) + (xt + yt - (x + y)) = s - (x + y) by grind] at this; grind
  have := cmul_fwd c hs; unfold Near at *
  have := ab_add (r - c * s) (c * s - c * (x + y))
  rw [show r - c * s + (c * s - c * (x + y)) = r - c * (x + y) by grind] at this; grind

/-- **An exact sub-step contributes no rounding term, and still propagates**: with `δ₁ = δ₂ = 0`
(both steps computed exactly) the error is still `ab c * (ex + ey)`, attained. -/
theorem exact_step_still_propagates (c x y ex ey : Rat) (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    Near (c * ((x + ex) + (y + ey))) (c * (x + y)) (ab c * (ex + ey + 0) + 0) ∧
    ab (c * ((x + ex) + (y + ey)) - c * (x + y)) = ab c * (ex + ey) := by
  constructor
  · exact add_then_scale (s := (x + ex) + (y + ey))
      (by unfold Near; rw [show x + ex - x = ex by grind, ab_of_nonneg hex]; grind)
      (by unfold Near; rw [show y + ey - y = ey by grind, ab_of_nonneg hey]; grind)
      (by unfold Near; rw [show x + ex + (y + ey) - (x + ex + (y + ey)) = 0 by grind,
        ab_of_nonneg (Rat.le_refl)]; grind)
      (by unfold Near; rw [show c * (x + ex + (y + ey)) - c * (x + ex + (y + ey)) = 0 by grind,
        ab_of_nonneg (Rat.le_refl)]; grind)
  · rw [show c * ((x + ex) + (y + ey)) - c * (x + y) = c * (ex + ey) by grind, ab_mul,
      ab_of_nonneg (show 0 ≤ ex + ey by grind)]

/-! ## Overflow of an intermediate -/

/-- A bounded format: magnitudes above `M` saturate to `± M`. -/
def clamp (M q : Rat) : Rat := if M < q then M else if q < -M then -M else q

/-- **Precondition that excludes overflow of a product**: magnitudes of the approximations are
at most `X + ex`, `Y + ey`, so `(X + ex) * (Y + ey) ≤ M` keeps the product unclamped. -/
theorem mul_no_overflow {xt x yt y ex ey X Y M : Rat} (hX : ab x ≤ X) (hY : ab y ≤ Y)
    (hx : Near xt x ex) (hy : Near yt y ey) (hM : (X + ex) * (Y + ey) ≤ M) :
    clamp M (xt * yt) = xt * yt := by
  unfold Near at *
  have a1 : ab xt ≤ X + ex := by
    have := ab_add (xt - x) x; rw [show xt - x + x = xt by grind] at this; grind
  have a2 : ab yt ≤ Y + ey := by
    have := ab_add (yt - y) y; rw [show yt - y + y = yt by grind] at this; grind
  have : ab (xt * yt) ≤ M := by
    rw [ab_mul]; exact Rat.le_trans (mul_bound (ab_nonneg _) (ab_nonneg _) a1 a2) hM
  have := ab_le.mp this
  unfold clamp; split <;> (try split) <;> grind

/-- The clamp saturates on both sides. -/
theorem clamp_both_sides :
    clamp 100 500 = 100 ∧ clamp 100 (-500) = -100 ∧ clamp 100 (-100) = -100 ∧ clamp 100 7 = 7 := by
  unfold clamp; refine ⟨?_, ?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> grind

/-- **An intermediate overflow invalidates the bound although the inputs and the exact result
are in range**: `M = 100`, `(50 * 10) / 10` gives `10` through the clamp, against the exact `50`. -/
theorem intermediate_overflow :
    ab 50 ≤ 100 ∧ ab 10 ≤ 100 ∧ ab ((50 * 10) / 10 : Rat) ≤ 100 ∧
    clamp 100 (clamp 100 (50 * 10) / 10) = 10 ∧ (50 * 10) / 10 = (50 : Rat) := by
  unfold clamp ab; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try split) <;> (try split) <;> grind

end ErrBudget

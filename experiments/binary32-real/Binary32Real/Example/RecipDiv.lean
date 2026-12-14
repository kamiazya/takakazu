import Binary32Real.Interval
import Binary32Real.Recip

/-!
# Example: a division by a constant, rewritten as a multiplication by its rounded reciprocal

The unit conversion `x / 1000` (for example from nm to µm) on `1 ≤ x ≤ 10^6`, as an IR program
`perMilleIr`. Read in binary32 with round-to-nearest-even, its error is at most `u` relative
(`perMille_f32_error`, through `rneModel`). `Evidentc.Ir.F32Program.rewriteDivRecip` rewrites it
to `x * 0.001`, whose literal denotes `rne(1/1000)`; every value of the rewritten program is
within `2u + u^2` relative of `x / 1000` (`perMille_rewritten_error`, the same expression
through `recipModel`, with no lemma specific to the rewrite). A control shows that the bound
`u` does not hold for the rewritten program (`perMille_rewritten_exceeds_u`), so its error
budget has to carry the larger bound.
-/

set_option exponentiation.threshold 512

-- `2 ^ k` on `ℝ` must not unfold through `npowRec`: see `Binary32Real/Basic.lean`.
attribute [local irreducible] npowRec

namespace Binary32Real.Example

open Evidentc Evidentc.Binary32 Binary32Real

/-- `fn(x: f32) -> f32 { x / 1000.0 }`. -/
def perMilleIr : Ir.F32Program := ⟨[("x", .f32)], [], [], .div (.var "x") (.lit 1000 0)⟩

/-- `x / 1000` as an `Expr`. -/
def perMille : Expr := .div (.input "x") (.lit 1000 0)

theorem perMille_ofIr : Expr.ofIr perMilleIr.result = some perMille := rfl

/-- The input box: `1 ≤ x ≤ 10^6`. -/
noncomputable def perMilleBox (_ : String) : ℝ × ℝ := (1, 10 ^ 6)

theorem perMille_safeOn_rne : perMille.SafeOn rneModel perMilleBox := by
  have := u_pos; have := u_lt
  norm_num [perMille, perMilleBox, Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange,
    rneModel, abs_of_pos]

theorem perMille_safeOn_recip : perMille.SafeOn recipModel perMilleBox := by
  have := u_pos; have := u_lt
  norm_num [perMille, perMilleBox, Expr.SafeOn, Expr.ival, Expr.bounds, litExact, InRange,
    recipModel, abs_of_pos]

theorem perMille_inBox (x : BitVec 32) (h1 : 1 ≤ toReal x) (h2 : toReal x ≤ 10 ^ 6) :
    perMille.InBox perMilleBox (fun _ => toReal x) := by
  simp only [perMille, Expr.InBox, perMilleBox]
  exact ⟨⟨h1, h2⟩, trivial⟩

theorem perMille_real (x : BitVec 32) :
    perMille.evalReal (fun _ => toReal x) = toReal x / 1000 := by
  simp only [perMille, Expr.evalReal]; norm_num

/-- **Before the rewrite**: for a finite `x` with `1 ≤ x ≤ 10^6`, `x / 1000` in binary32 with
round-to-nearest-even is finite and within `u` relative of `x / 1000`. -/
theorem perMille_f32_error (x : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) :
    isFinite (perMille.evalF32 Binary32.rne fun _ => x) = true ∧
      |toReal (perMille.evalF32 Binary32.rne fun _ => x) - toReal x / 1000| ≤
        u * (toReal x / 1000) := by
  obtain ⟨hf, hr, he⟩ := perMille.rne_error_on perMilleBox perMille_safeOn_rne (fun _ => x)
    (fun _ => hx) (perMille_inBox x h1 h2)
  rw [perMille_real] at hr he
  refine ⟨hf, le_trans he (le_of_eq ?_)⟩
  congr 1
  have := u_pos
  simp only [perMille, Expr.bounds, litExact, rneModel]
  norm_num

theorem perMille_bound_recip :
    max ((perMille.bounds recipModel).2 - 1) (1 - (perMille.bounds recipModel).1) =
      2 * u + u ^ 2 := by
  simp only [perMille, Expr.bounds, litExact, recipModel]
  norm_num

/-- **After the rewrite**: for a finite `x` with `1 ≤ x ≤ 10^6`, every value of the program
rewritten by `F32Program.rewriteDivRecip`, in the IR's semantics, is finite and within
`2u + u^2` relative of `x / 1000`. -/
theorem perMille_rewritten_error (x z : BitVec 32) (hx : isFinite x = true) (h1 : 1 ≤ toReal x)
    (h2 : toReal x ≤ 10 ^ 6) (hz : perMilleIr.rewriteDivRecip.1.eval [.inr x] = some z) :
    isFinite z = true ∧ |toReal z - toReal x / 1000| ≤ (2 * u + u ^ 2) * (toReal x / 1000) := by
  unfold perMilleIr at hz
  have ha := rewriteDivRecip_allowed "x" (.div (.var "x") (.lit 1000 0)) perMille perMille_ofIr
    x z hz
  obtain ⟨hf, hr, he⟩ := perMille.allowed_error_on recipAllowed recipModel recipAllowed_within
    recipModel_valid perMilleBox perMille_safeOn_recip (fun _ => x) (fun _ => hx)
    (perMille_inBox x h1 h2) ha
  rw [perMille_real] at hr he
  rw [perMille_bound_recip] at he
  exact ⟨hf, he⟩

/-- **Control**: the bound `u` of the division does not hold for `x * rne(1/1000)`: at
`x = 0x3FFA005C` (about `1.9531360`), `x * rne(1/1000)` is `0x3B000030`, whose relative error
is about `1.79·u`. -/
theorem perMille_rewritten_exceeds_u :
    mul 0x3FFA005C (recip (ofDecimal 1000 0)) = 0x3B000030 ∧
      u * (toReal 0x3FFA005C / 1000) < |toReal 0x3B000030 - toReal 0x3FFA005C / 1000| := by
  refine ⟨by decide +kernel, ?_⟩
  have hx : toReal 0x3FFA005C = 1393804401402603127930642049656493524792639488 / 2 ^ 149 := by
    rw [toReal_eq, show signBit 0x3FFA005C = false by decide,
      show units 0x3FFA005C = 1393804401402603127930642049656493524792639488 by decide]
    simp [sgn]
  have hz : toReal 0x3B000030 = 1393804550276138655841219814882884276191232 / 2 ^ 149 := by
    rw [toReal_eq, show signBit 0x3B000030 = false by decide,
      show units 0x3B000030 = 1393804550276138655841219814882884276191232 by decide]
    simp [sgn]
  rw [hx, hz]
  unfold u
  norm_num [abs_of_pos]


/-- `fn(x: f32, y: f32) -> f32 { let q = x / 1000.0; q * y }`: two arguments and a
declaration. -/
def scaledIr : Ir.F32Program :=
  ⟨[("x", .f32), ("y", .f32)], [], [("q", .div (.var "x") (.lit 1000 0))],
    .mul (.var "q") (.var "y")⟩

/-- **Declarations and several arguments**: every value of `scaledIr` rewritten by
`F32Program.rewriteDivRecip`, in the IR's semantics, on the arguments `x` and `y`, is a result
that `recipAllowed` allows of `(x / 1000) * y`, the declaration inlined, with the input `x`
read as `x` and `y` as `y`; so the bounds that `Expr.allowed_rel` proves with `recipModel` for
that expression hold for the rewritten program. -/
theorem scaled_rewritten_allowed (x y z : BitVec 32)
    (hz : scaledIr.rewriteDivRecip.1.eval [.inr x, .inr y] = some z) :
    (Expr.mul (.div (.input "x") (.lit 1000 0)) (.input "y")).Allowed recipAllowed
      (fun n => (((["x", "y"]).zip [x, y]).lookup n).getD 0) z :=
  rewriteDivRecip_allowed_decls scaledIr [("q", .div (.input "x") (.lit 1000 0))]
    (.mul (.input "q") (.input "y")) rfl [.inr x, .inr y] _
    (argsAgree_f32 0 ["x", "y"] [x, y] rfl) z hz

end Binary32Real.Example

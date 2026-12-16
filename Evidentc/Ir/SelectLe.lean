import Evidentc.Ir.RustLower
import Evidentc.Ir.WgslLower

/-!
# `a ≤ b` and `step` through the lowerings

`Ir.FExpr.selectLe a b t f` (`t` if `a ≤ b`, IEEE 754 compareQuietLessEqual, otherwise `f`) and
`Ir.FExpr.step` are definitions on `selectLt` and literals (`Evidentc.Ir`), so both lowerings
print them as they print any `selectLt`: no new lowering code. This module states:

* a sufficient condition for them to be checked (`Ir.FExpr.selectLe_checked`,
  `Ir.FExpr.step_checked`): one compared operand reads a variable and each reads a variable or
  is a literal, which has no NaN guard; so `x ≤ 87.0` and `step 87.0 x` are checked
  (`Ir.FExpr.selectLe_lit_checked`, `Ir.FExpr.step_lit_checked`), and a comparison of two
  literals is not (`Ir.FExpr.selectLe_lits_not_checked`);
* their values through the Rust and WGSL ASTs in `Binary32.rne`, instances of
  `Ir.FExpr.toRust_evalF32` and `Ir.FExpr.toWgsl_evalF32` composed with `Ir.FExpr.selectLe_rne`
  and `Ir.FExpr.step_rne`;
* controls, decided by the kernel: `Binary32.le` on NaNs, zeros and equal values; `step` on a
  NaN, where `selectLt` with exchanged operands gives `1.0`; and, on eight inputs, that
  `x < P` with `P = 0x42AE0001`, the successor of `87`, is `x ≤ 87`, in the model and through
  both lowered ASTs (`Ir.FExpr.selectLe_lowered_succ87_controls`). That equality for every `x`
  is not proven here.
-/

namespace Evidentc

/-- The NaN guard is checked when `c` reads a variable or is a literal (which has no guard), and
`c`, `y` and `n` are checked. -/
theorem Ir.FExpr.selectLeGuard_checked {c y n : Ir.FExpr}
    (hc : c.hasVar = true ∨ ∃ m e, c = .lit m e) (cc : c.checked = true)
    (cy : y.checked = true) (cn : n.checked = true) :
    (Ir.FExpr.selectLeGuard c y n).checked = true := by
  rcases hc with hv | ⟨m, e, rfl⟩
  · have hnl : ∀ m e, c ≠ .lit m e := fun m e he => by
      subst he
      simp [Ir.FExpr.hasVar] at hv
    have l1 : Binary32.literalOk 1 0 = true := by decide +kernel
    have l0 : Binary32.literalOk 0 0 = true := by decide +kernel
    rw [Ir.FExpr.selectLeGuard_of_not_lit hnl]
    simp [Ir.FExpr.checked, Ir.FExpr.hasVar, hv, cc, cy, cn, l1, l0]
  · exact cy

/-- `selectLe a b t f` is checked when one of `a` and `b` reads a variable, each reads a variable
or is a literal, and all four operands are checked: `x ≤ 87.0` is
(`Ir.FExpr.selectLe_lit_checked`), a comparison of two literals is not
(`Ir.FExpr.selectLe_lits_not_checked`). -/
theorem Ir.FExpr.selectLe_checked {a b t f : Ir.FExpr} (hab : (a.hasVar || b.hasVar) = true)
    (ha : a.hasVar = true ∨ ∃ m e, a = .lit m e) (hb : b.hasVar = true ∨ ∃ m e, b = .lit m e)
    (ca : a.checked = true) (cb : b.checked = true)
    (ct : t.checked = true) (cf : f.checked = true) :
    (Ir.FExpr.selectLe a b t f).checked = true := by
  have ga := Ir.FExpr.selectLeGuard_checked ha ca (Ir.FExpr.selectLeGuard_checked hb cb ct cf) cf
  simp only [Ir.FExpr.selectLe, Ir.FExpr.checked, ga, ca, cb, cf, Bool.and_true]
  rw [Bool.or_comm]
  exact hab

/-- `step edge x` is checked when one of `edge` and `x` reads a variable, each reads a variable
or is a literal, and both are checked. -/
theorem Ir.FExpr.step_checked {edge x : Ir.FExpr} (hex : (edge.hasVar || x.hasVar) = true)
    (he : edge.hasVar = true ∨ ∃ m e, edge = .lit m e)
    (hx : x.hasVar = true ∨ ∃ m e, x = .lit m e)
    (ce : edge.checked = true) (cx : x.checked = true) :
    (Ir.FExpr.step edge x).checked = true :=
  Ir.FExpr.selectLe_checked hex he hx ce cx (by decide +kernel) (by decide +kernel)

/-- `selectLe a b t f`, checked, through the Rust AST in `Binary32.rne`: `t` if
`Binary32.le x y`, otherwise `f`. -/
theorem Ir.FExpr.selectLe_toRust (env : Ir.Env) (fenv : List (String × BitVec 32))
    (a b t f : Ir.FExpr) (h : (Ir.FExpr.selectLe a b t f).checked = true) :
    Rust.Expr.evalF32 Binary32.rne env fenv (Ir.FExpr.selectLe a b t f).toRust = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      let u ← t.evalWith Binary32.rne env fenv
      let v ← f.evalWith Binary32.rne env fenv
      pure (if Binary32.le x y then u else v)) := by
  rw [Ir.FExpr.toRust_evalF32 _ _ _ _ h, Ir.FExpr.selectLe_rne]

/-- `selectLe a b t f`, checked, through the WGSL AST in `Binary32.rne`: `t` if
`Binary32.le x y`, otherwise `f`. -/
theorem Ir.FExpr.selectLe_toWgsl (env : Ir.Env) (fenv : List (String × BitVec 32))
    (a b t f : Ir.FExpr) (h : (Ir.FExpr.selectLe a b t f).checked = true) :
    Wgsl.Expr.evalF32 Binary32.rne env fenv (Ir.FExpr.selectLe a b t f).toWgsl = (do
      let x ← a.evalWith Binary32.rne env fenv
      let y ← b.evalWith Binary32.rne env fenv
      let u ← t.evalWith Binary32.rne env fenv
      let v ← f.evalWith Binary32.rne env fenv
      pure (if Binary32.le x y then u else v)) := by
  rw [Ir.FExpr.toWgsl_evalF32 _ _ _ _ h, Ir.FExpr.selectLe_rne]

/-- `step edge x`, checked, through the Rust AST in `Binary32.rne`: `1.0` if `Binary32.le e y`,
otherwise `+0`. -/
theorem Ir.FExpr.step_toRust (env : Ir.Env) (fenv : List (String × BitVec 32))
    (edge x : Ir.FExpr) (h : (Ir.FExpr.step edge x).checked = true) :
    Rust.Expr.evalF32 Binary32.rne env fenv (Ir.FExpr.step edge x).toRust = (do
      let e ← edge.evalWith Binary32.rne env fenv
      let y ← x.evalWith Binary32.rne env fenv
      pure (if Binary32.le e y then 0x3F800000 else 0x00000000)) := by
  rw [Ir.FExpr.toRust_evalF32 _ _ _ _ h, Ir.FExpr.step_rne]

/-- `step edge x`, checked, through the WGSL AST in `Binary32.rne`: `1.0` if `Binary32.le e y`,
otherwise `+0`. -/
theorem Ir.FExpr.step_toWgsl (env : Ir.Env) (fenv : List (String × BitVec 32))
    (edge x : Ir.FExpr) (h : (Ir.FExpr.step edge x).checked = true) :
    Wgsl.Expr.evalF32 Binary32.rne env fenv (Ir.FExpr.step edge x).toWgsl = (do
      let e ← edge.evalWith Binary32.rne env fenv
      let y ← x.evalWith Binary32.rne env fenv
      pure (if Binary32.le e y then 0x3F800000 else 0x00000000)) := by
  rw [Ir.FExpr.toWgsl_evalF32 _ _ _ _ h, Ir.FExpr.step_rne]

/-! ## Controls -/

/-- `step 87.0 x` is checked: the literal edge has no guard. -/
theorem Ir.FExpr.step_lit_checked :
    (Ir.FExpr.step (.lit 87 0) (.var "x")).checked = true := by
  decide +kernel

/-- `x ≤ 87.0`, choosing `1.0` or `0.0`, is checked. -/
theorem Ir.FExpr.selectLe_lit_checked :
    (Ir.FExpr.selectLe (.var "x") (.lit 87 0) (.lit 1 0) (.lit 0 0)).checked = true := by
  decide +kernel

/-- A comparison of two literals is still not checked. -/
theorem Ir.FExpr.selectLe_lits_not_checked :
    (Ir.FExpr.selectLe (.lit 1 0) (.lit 87 0) (.lit 1 0) (.lit 0 0)).checked = false := by
  decide +kernel

/-- The lowered Rust and the lowered WGSL of `x ≤ 87.0` (`selectLe x 87.0 1.0 0.0`) have the
values of the lowered workaround of `Ir.ExpTotal`, `selectLt x P 1.0 0.0`, with `P` its literal
`87.00000762939453125` (`0x42AE0001`, `Binary32.lt_succ87_controls`), at `x` = `87.0`, `P`,
`0x42ADFFFF`, a NaN, `+∞`, `-∞`, `-87.0` and `+0`. -/
theorem Ir.FExpr.selectLe_lowered_succ87_controls :
    ([0x42AE0000, 0x42AE0001, 0x42ADFFFF, 0x7FC00000, 0x7F800000, 0xFF800000, 0xC2AE0000,
        0x00000000] : List (BitVec 32)).all (fun v =>
      let le87 : Ir.FExpr := .selectLe (.var "x") (.lit 87 0) (.lit 1 0) (.lit 0 0)
      let ltP : Ir.FExpr := .selectLt (.var "x") (.lit 8700000762939453125 17) (.lit 1 0) (.lit 0 0)
      Rust.Expr.evalF32 Binary32.rne [] [("x", v)] le87.toRust ==
          Rust.Expr.evalF32 Binary32.rne [] [("x", v)] ltP.toRust &&
        Wgsl.Expr.evalF32 Binary32.rne [] [("x", v)] le87.toWgsl ==
          Wgsl.Expr.evalF32 Binary32.rne [] [("x", v)] ltP.toWgsl &&
        (Rust.Expr.evalF32 Binary32.rne [] [("x", v)] le87.toRust).isSome) = true := by
  decide +kernel

/-- `≤` is false when an operand is a NaN: (NaN, 1.0), (1.0, NaN), (NaN, NaN). -/
theorem Binary32.le_nan_controls :
    Binary32.le 0x7FC00000 0x3F800000 = false ∧ Binary32.le 0x3F800000 0x7FC00000 = false ∧
      Binary32.le 0x7FC00000 0x7FC00000 = false := by
  decide +kernel

/-- `≤` is true on two zeros of different signs and on equal values (`1.0`, `-∞`, `+∞`). -/
theorem Binary32.le_eq_controls :
    Binary32.le 0x80000000 0x00000000 = true ∧ Binary32.le 0x00000000 0x80000000 = true ∧
      Binary32.le 0x3F800000 0x3F800000 = true ∧ Binary32.le 0xFF800000 0xFF800000 = true ∧
      Binary32.le 0x7F800000 0x7F800000 = true := by
  decide +kernel

/-- `step e x` is `+0` on a NaN `x` (`e = 1.0`), where `selectLt x e 0.0 1.0`, `e ≤ x` written
by exchanging the operands, is `1.0`; and `1.0` on `e = x = 1.0`. -/
theorem Ir.FExpr.step_controls :
    (Ir.FExpr.step (.var "e") (.var "x")).evalWith Binary32.rne []
        [("e", 0x3F800000), ("x", 0x7FC00000)] = some 0x00000000 ∧
      (Ir.FExpr.selectLt (.var "x") (.var "e") (.lit 0 0) (.lit 1 0)).evalWith Binary32.rne []
        [("e", 0x3F800000), ("x", 0x7FC00000)] = some 0x3F800000 ∧
      (Ir.FExpr.step (.var "e") (.var "x")).evalWith Binary32.rne []
        [("e", 0x3F800000), ("x", 0x3F800000)] = some 0x3F800000 := by
  decide +kernel

/-- The literals `87.0` and `P = 87.00000762939453125` (`Ir.ExpTotal.pLit`) are `0x42AE0000` and
`0x42AE0001`; and `x < P` is `x ≤ 87.0` on `x` = `87.0`, `P`, the predecessor `0x42ADFFFF` of
`87.0`, a NaN, `+∞`, `-∞`, `-87.0` and `+0`. -/
theorem Binary32.lt_succ87_controls :
    Binary32.ofDecimal 87 0 = 0x42AE0000 ∧ Binary32.ofDecimal 8700000762939453125 17 = 0x42AE0001 ∧
      ([0x42AE0000, 0x42AE0001, 0x42ADFFFF, 0x7FC00000, 0x7F800000, 0xFF800000, 0xC2AE0000,
          0x00000000] : List (BitVec 32)).all
        (fun x => Binary32.lt x 0x42AE0001 == Binary32.le x 0x42AE0000) = true := by
  decide +kernel

end Evidentc

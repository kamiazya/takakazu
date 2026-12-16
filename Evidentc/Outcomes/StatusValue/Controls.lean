import Evidentc.Outcomes.StatusValue.Instances

/-!
# Candidate: negative controls of the status/value realizations

**Candidate fragment under research. This module declares no guarantee of the Rust or WGSL
backend**; see `Evidentc.Outcomes.StatusValue` and `StatusValue/RESEARCH.md`.

Each control is a theorem, decided or refuted by the kernel:

* N1, the unguarded `a / b`: `select(b == 0, 0, a / b)` is rejected by `ArrayProgram.checked`
  (`unguarded_rejected`), so by both checked lowerings (`unguarded_rust_refused`,
  `unguarded_wgsl_refused`). The IR semantics alone does not see the difference:
  `unguarded_eval_eq` proves that the unguarded program returns the same words as `divProg` on
  every input (the IR gives `a / 0 = 0`, `BitVec.udiv`), so a decoded IR result that matches the
  declaration is no evidence of a safe division. For the same reason `Realizes` holds of the
  unguarded program (`unguarded_realizes`): `Realizes` does not express safety, which rests only
  on the hypothesis `p.checked` of the lifting theorems. In the AST semantics of the targets, the
  unchecked lowerings (`toRust`, `toWgsl`, not the checked entry points) of the unguarded
  program have no value at `b = 0` (`unguarded_rust_none`, `unguarded_wgsl_none`). These are
  facts about the AST models, not about the targets: the model of the Rust AST evaluates both
  values of an `if`, which is stricter than Rust, and the model of the WGSL AST gives a division
  by zero no value, whereas WGSL defines a non-constant `u32` division by zero at run time
  (its result is the dividend `e1`).
* N2, an always-error impostor `[1, 0]`: it passes `ArrayProgram.checked`
  (`alwaysErr_checked`), and is refuted against `divDecl` at the input `(7, 2)`
  (`alwaysErr_refuted`, `alwaysErr_rust_refuted`).
* N3, swapped precedence: `sumDivSwapped` tests overflow before the zero divisor. It passes
  `ArrayProgram.checked` (`swapped_checked`), reports `overflow` at `(2^32 - 1, 1, 0)` where
  `sumDivDecl` declares `zeroDivisor` (`swapped_reports_overflow`), and is refuted there
  (`swapped_refuted`, `swapped_rust_refuted`, `swapped_wgsl_refuted`).
* N4, status code collision: an encoding that gives both failures of `sumDivDecl` the status
  `1` admits no decoder that recovers the declared outcomes (`collision_refuted`). The codes of
  `code` wrap at `2^32` failures, where the code of a failure is the code of success
  (`code_wraps`), which is why `decode_encode` bounds the number of names.
-/

namespace Evidentc.Outcomes.StatusValue

open Evidentc Evidentc.Outcomes

/-! ## N1: the unguarded division -/

/-- `[select(b == 0, 1, 0), select(b == 0, 0, a / b)]`: the division by `b` itself. -/
def divUnguarded : Ir.ArrayProgram where
  params := ["a", "b"]
  body := []
  results := [ifZero (.var "b") (.lit 1) (.lit 0),
    ifZero (.var "b") (.lit 0) (.div (.var "a") (.var "b"))]

theorem unguarded_rejected : divUnguarded.checked = false := by decide +kernel

theorem unguarded_rust_refused (name : String) : ¬ ∃ f, divUnguarded.toRust? name = .ok f := by
  rw [Ir.ArrayProgram.toRust?_ok_iff, unguarded_rejected]; simp

theorem unguarded_wgsl_refused (name : String) : ¬ ∃ f, divUnguarded.toWgsl? name = .ok f := by
  rw [Ir.ArrayProgram.toWgsl?_ok_iff, unguarded_rejected]; simp

/-- The IR gives the unguarded program the words of the guarded one, on every input. -/
theorem unguarded_eval_eq (a b : BitVec 32) : divUnguarded.eval [a, b] = divProg.eval [a, b] := by
  rw [div_eval]
  by_cases hb : b = 0
  · subst hb
    simp [divUnguarded, ifZero, Ir.ArrayProgram.eval, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval,
      Ir.Env.lookup, Ir.CmpOp.apply]
  · simp [divUnguarded, ifZero, Ir.ArrayProgram.eval, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval,
      Ir.Env.lookup, Ir.CmpOp.apply]

/-- `Realizes` holds of the unguarded program too: it is about the IR semantics, where
`a / 0 = 0`, and does not express safety. The program is still refused by both checked
lowerings (`unguarded_rust_refused`, `unguarded_wgsl_refused`). -/
theorem unguarded_realizes : Realizes divReq divDecl divUnguarded enc2 := by
  have h : ∀ x, decodeRun (names divDecl) divUnguarded.eval enc2 x =
      decodeRun (names divDecl) divProg.eval enc2 x := by
    intro x; simp only [decodeRun, enc2, unguarded_eval_eq]
  have hr : realized divDecl divUnguarded.eval enc2 = realized divDecl divProg.eval enc2 := by
    funext x; simp only [realized, h]
  exact ⟨fun x hx => by rw [h]; exact div_realizes.decodes x hx, by rw [hr]; exact div_realizes.certified⟩

/-- In the AST semantics of WGSL, the unchecked WGSL lowering of the unguarded program has no
value at `b = 0`. This is a fact about the model: WGSL itself defines a non-constant integer
division by zero at run time (the result is the dividend `e1`). -/
theorem unguarded_wgsl_none : (divUnguarded.toWgsl "f").eval [7, 0] = none := by decide +kernel

/-- In the AST semantics of Rust, the unchecked Rust lowering of the unguarded program has no
value at `b = 0`: the model evaluates both values of an `if`, which is stricter than Rust
(where the `if` does not evaluate the division at `b = 0`). -/
theorem unguarded_rust_none : (divUnguarded.toRust "f").eval [7, 0] = none := by decide +kernel

/-! ## N2: an always-error impostor -/

/-- `[1, 0]`: the failure `zeroDivisor` on every input. -/
def alwaysErr : Ir.ArrayProgram where
  params := ["a", "b"]
  body := []
  results := [.lit 1, .lit 0]

theorem alwaysErr_checked : alwaysErr.checked = true := by decide +kernel

theorem alwaysErr_counterexample :
    checkAt divReq divDecl (realized divDecl alwaysErr.eval enc2) (7, 2) = false := by
  decide +kernel

theorem alwaysErr_refuted : ¬ Certified divReq divDecl (realized divDecl alwaysErr.eval enc2) :=
  fun h => by
    have := checkAt_of_satisfies h.1 (7, 2)
    rw [alwaysErr_counterexample] at this
    cases this

theorem alwaysErr_rust_refuted (name : String) :
    ¬ Certified divReq divDecl (realized divDecl (alwaysErr.toRust name).eval enc2) := by
  have : realized divDecl (alwaysErr.toRust name).eval enc2 = realized divDecl alwaysErr.eval enc2 := by
    funext x; simp only [realized, decodeRun_rust name alwaysErr_checked]
  rw [this]; exact alwaysErr_refuted

/-! ## N3: swapped precedence -/

/-- `sumDivProg` with the two tests in the other order: overflow first. -/
def sumDivSwapped : Ir.ArrayProgram where
  params := ["a", "b", "c"]
  body := []
  results := [.select .lt sumAB (.var "a") (.lit 2) (ifZero (.var "c") (.lit 1) (.lit 0)),
    .select .lt sumAB (.var "a") sumAB (ifZero (.var "c") (.lit 0) (.div sumAB (guarded (.var "c"))))]

theorem swapped_checked : sumDivSwapped.checked = true := by decide +kernel

/-- Both failures apply at `(2^32 - 1, 1, 0)`; the declaration's outcome is `zeroDivisor`. -/
theorem sumDiv_expected_both :
    sumDivDecl.expected (0xFFFFFFFF, 1, 0) = some ("zeroDivisor", 0) := by decide

theorem swapped_reports_overflow :
    decodeRun (names sumDivDecl) sumDivSwapped.eval enc3 (0xFFFFFFFF, 1, 0) =
      some (.err "overflow" 0) := by decide +kernel

theorem swapped_counterexample :
    checkAt sumDivReq sumDivDecl (realized sumDivDecl sumDivSwapped.eval enc3) (0xFFFFFFFF, 1, 0)
      = false := by decide +kernel

theorem swapped_refuted :
    ¬ Certified sumDivReq sumDivDecl (realized sumDivDecl sumDivSwapped.eval enc3) := fun h => by
  have := checkAt_of_satisfies h.1 (0xFFFFFFFF, 1, 0)
  rw [swapped_counterexample] at this
  cases this

theorem swapped_rust_refuted (name : String) :
    ¬ Certified sumDivReq sumDivDecl (realized sumDivDecl (sumDivSwapped.toRust name).eval enc3) := by
  have : realized sumDivDecl (sumDivSwapped.toRust name).eval enc3 =
      realized sumDivDecl sumDivSwapped.eval enc3 := by
    funext x; simp only [realized, decodeRun_rust name swapped_checked]
  rw [this]; exact swapped_refuted

theorem swapped_wgsl_refuted (name : String) :
    ¬ Certified sumDivReq sumDivDecl (realized sumDivDecl (sumDivSwapped.toWgsl name).eval enc3) := by
  have : realized sumDivDecl (sumDivSwapped.toWgsl name).eval enc3 =
      realized sumDivDecl sumDivSwapped.eval enc3 := by
    funext x; simp only [realized, decodeRun_wgsl name swapped_checked]
  rw [this]; exact swapped_refuted

/-! ## N4: status code collision -/

/-- An encoding that gives every failure the status `1`. -/
def collide : Out → List (BitVec 32)
  | .ok v => [0, v]
  | .err _ e => [1, e]

/-- No decoder recovers the declared failures of `sumDivDecl` from `collide`: `zeroDivisor` at
`(0, 0, 0)` and `overflow` at `(2^32 - 1, 1, 1)` have the same words `[1, 0]`. -/
theorem collision_refuted :
    ¬ ∃ dec : List (BitVec 32) → Option Out, ∀ x, sumDivDecl.space x = true → ∀ n e,
      sumDivDecl.expected x = some (n, e) → dec (collide (.err n e)) = some (.err n e) := by
  rintro ⟨dec, h⟩
  have h1 := h (0, 0, 0) rfl "zeroDivisor" 0 (by decide)
  have h2 := h (0xFFFFFFFF, 1, 1) rfl "overflow" 0 (by decide)
  simp only [collide] at h1 h2
  rw [h1] at h2
  simp at h2

/-- The code of the failure at position `2^32 - 1` is the code of success. -/
theorem code_wraps : code (2 ^ 32 - 1) = 0 := by decide

end Evidentc.Outcomes.StatusValue

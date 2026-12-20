import Evidentc.Transform.Program

/-!
# Negative controls

1. **Mismatched intermediate language.** The output of the Rust lowering is a Rust function; the
   WGSL lowering takes an IR program. Their composition does not elaborate (the first
   `#guard_msgs` below, which the build requires to fail with this message).
2. **Missing side condition.** The identity pass `idPass` applies to every program and
   establishes nothing (`True`). Composing it with the WGSL lowering needs a bridge from `True`
   to the check, which does not elaborate from the identity (the second `#guard_msgs`), and
   cannot be proven at all (`no_bridge`): `rotlZero` meets `True` and not the check. The
   end-to-end statement that such a composition would give, that the WGSL lowering keeps the
   value of every program, is refuted on `rotlZero` (`unchecked_wgsl_refuted`): the IR gives
   `1` on `[1]`, the WGSL AST no value, since its rotation by two shifts shifts by `32`.
3. **Rejected legalization.** With a `Target.validName` function name, the checked chains
   refuse `rotlZero` with the existing diagnostic `Ir.Program.uncheckedMessage`
   (`wgslChecked_rejects`, `rustChecked_rejects`), so no end-to-end statement is made for it.
   (With another name they refuse every program, with `Target.invalidNameMessage`.)
-/

namespace Evidentc.Transform.Negative

open Evidentc Evidentc.Transform

/-- `x` rotated left by 0: the check of the shared IR refuses it. -/
def rotlZero : Ir.Program where
  params := ["x"]
  body := []
  result := .rotl (.var "x") 0

/-! ## 1. Mismatched intermediate language -/

/--
error: Application type mismatch: The argument
  wgslLower "f"
has type
  Pass irU32 wgslU32
but is expected to have type
  Pass rustU32 wgslU32
in the application
  (rustLower "f").comp (wgslLower "f")
-/
#guard_msgs in
example : Pass irU32 wgslU32 := (rustLower "f").comp (wgslLower "f") (fun _ h => h)

/-! ## 2. Missing side condition -/

/-- The identity: every program, nothing established. -/
def idPass : Pass irU32 irU32 :=
  Pass.exact id (fun _ => True) (fun _ => True) (fun _ _ _ => rfl) (fun _ _ => trivial)

/--
error: Type mismatch
  h
has type
  idPass.post x✝
but is expected to have type
  (wgslLower "f").pre x✝
-/
#guard_msgs in
example : Pass irU32 wgslU32 := idPass.comp (wgslLower "f") (fun _ h => h)

theorem rotlZero_not_checked : rotlZero.checked = false := by decide

/-- No bridge from what `idPass` establishes to what the WGSL lowering requires exists. -/
theorem no_bridge (name : String) :
    ¬ ∀ q, idPass.post q → (wgslLower name).pre q := by
  intro h
  have := h rotlZero trivial
  simp only [wgslLower, Pass.exact, Checked32, rotlZero_not_checked] at this
  exact Bool.false_ne_true this

/-- Without the side condition, the WGSL lowering does not keep the value. -/
theorem unchecked_wgsl_refuted :
    ¬ ∀ (p : Ir.Program) (args : List (BitVec 32)),
      (p.toWgsl "rotl_zero").eval args = p.eval args := by
  intro h
  have h1 := h rotlZero [1]
  have h2 : (rotlZero.toWgsl "rotl_zero").eval [1] = none ∧ rotlZero.eval [1] = some 1 := by
    decide
  rw [h2.1, h2.2] at h1
  cases h1

/-! ## 3. Rejected legalization -/

/-- The rewrite leaves `rotlZero` unchecked. -/
theorem rotlZero_rewrite_not_checked : rotlZero.rewrite.1.checked = false := by decide

theorem wgslChecked_rejects (name : String) (hn : Target.validName name = true) :
    (wgslChecked name).run rotlZero = .error Ir.Program.uncheckedMessage := by
  simp only [wgslChecked_run, Ir.Program.toWgsl?, Target.checkName_of_valid _ hn,
    rotlZero_rewrite_not_checked]
  rfl

theorem rustChecked_rejects (name : String) (hn : Target.validName name = true) :
    (rustChecked name).run rotlZero = .error Ir.Program.uncheckedMessage := by
  simp only [rustChecked_run, Ir.Program.toRust?, Target.checkName_of_valid _ hn,
    rotlZero_rewrite_not_checked]
  rfl

end Evidentc.Transform.Negative

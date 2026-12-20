import Evidentc.Backend.Adapter

/-!
# A capability difference, and the programs of the negative controls

`rotlZero` (`x.rotate_left(0)`) is legal for Rust and not for WGSL, whose emulation of a
rotation by two shifts would shift by `32`; `uselessComparison` (`if x < 0 { x } else { 1 }`)
is legal for WGSL and not for Rust, whose `unused_comparisons` lint rejects it under
`-D warnings`. The existing check rejects both for both targets. `rotAdd` (`rotl(x, 7) + x`)
is a checked program that rotates, used by the negative controls.

`shiftFar` (`x << 40`) is valid for the IR, whose validity no longer bounds shift amounts
(`Scope.rustAndWgsl`), and legal for neither target (`shiftFar_irValid`).
-/

namespace Evidentc.Backend.Difference

open Evidentc Evidentc.Ir Evidentc.Backend

/-- `rotl(x, 7) + x`: a checked program that uses rotation and `+`. -/
def rotAdd : Program where
  params := ["x"]
  body := []
  result := .add (.rotl (.var "x") 7) (.var "x")

theorem rotAdd_checked : rotAdd.checked = true := by decide

/-- `x` rotated left by `0`. -/
def rotlZero : Program where
  params := ["x"]
  body := []
  result := .rotl (.var "x") 0

/-- `x < 0 ? x : 1`, whose comparison is always false. -/
def uselessComparison : Program where
  params := ["x"]
  body := []
  result := .select .lt (.var "x") (.lit 0) (.var "x") (.lit 1)

/-- The existing check rejects both programs, for both targets. -/
theorem difference_not_checked : rotlZero.checked = false ∧ uselessComparison.checked = false := by
  decide

/-- The only issue of `rotlZero` is WGSL's emulation of the rotation. -/
theorem rotlZero_issues : Program.issues rotlZero = [⟨.rotl, .wgslRotationEmulation⟩] := by decide

/-- The only issue of `uselessComparison` is Rust's lint on the comparison. -/
theorem uselessComparison_issues :
    Program.issues uselessComparison = [⟨.select, .rustUselessComparison⟩] := by decide

/-- **H5.** The Rust adapter emits `rotlZero`, and what it emits returns what the program
returns. -/
theorem rotlZero_rust :
    rustAdapter.emit rustAssumptions [] "rotl_zero" rotlZero = .ok (rotlZero.toRust "rotl_zero") :=
  rustAdapter.emit_of_legal _ _ _ (by decide) (by decide) (by decide)

/-- **H5.** The WGSL adapter rejects `rotlZero` with one diagnostic: the rotation's emulation. -/
theorem rotlZero_wgsl :
    wgslAdapter.emit wgslAssumptions [] "rotl_zero" rotlZero =
      .error [.illegal .wgsl ⟨.rotl, .wgslRotationEmulation⟩] := by
  rw [wgslAdapter.emit_of_illegal _ _ _ (by decide)]
  exact congrArg Except.error (by decide)

/-- **H5.** The WGSL adapter emits `uselessComparison`. -/
theorem uselessComparison_wgsl :
    wgslAdapter.emit wgslAssumptions [] "useless_comparison" uselessComparison =
      .ok (uselessComparison.toWgsl "useless_comparison") :=
  wgslAdapter.emit_of_legal _ _ _ (by decide) (by decide) (by decide)

/-- **H5.** The Rust adapter rejects `uselessComparison` with one diagnostic: the lint. -/
theorem uselessComparison_rust :
    rustAdapter.emit rustAssumptions [] "useless_comparison" uselessComparison =
      .error [.illegal .rust ⟨.select, .rustUselessComparison⟩] := by
  rw [rustAdapter.emit_of_illegal _ _ _ (by decide)]
  exact congrArg Except.error (by decide)

/-- `x << 40`. -/
def shiftFar : Program where
  params := ["x"]
  body := []
  result := .shl (.var "x") 40

/-- `x << 40` is valid for the IR: its only issue is the amount bound, a restriction of Rust and
WGSL, which makes it illegal for both. -/
theorem shiftFar_irValid :
    Program.issues shiftFar = [⟨.shl, .shiftAmountRange⟩] ∧ Program.irValid shiftFar = true ∧
      Program.legalFor .rust shiftFar = false ∧ Program.legalFor .wgsl shiftFar = false := by
  decide

/-- Both adapters reject `x << 40`, each with the single diagnostic that the amount bound is
its target's own. -/
theorem shiftFar_rejected :
    rustAdapter.emit rustAssumptions [] "shift_far" shiftFar =
        .error [.illegal .rust ⟨.shl, .shiftAmountRange⟩] ∧
      wgslAdapter.emit wgslAssumptions [] "shift_far" shiftFar =
        .error [.illegal .wgsl ⟨.shl, .shiftAmountRange⟩] := by
  rw [rustAdapter.emit_of_illegal _ _ _ (by decide), wgslAdapter.emit_of_illegal _ _ _ (by decide)]
  exact ⟨congrArg Except.error (by decide), congrArg Except.error (by decide)⟩

end Evidentc.Backend.Difference

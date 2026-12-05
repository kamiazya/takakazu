import TargetCapabilities.Difference

/-!
# Negative controls

Each control is a declaration, a request or an environment that must be rejected, with the
theorem that it is. The fourth control of the pre-registration, invalid emitted source, is in
`check.sh`: the programs that the adapters reject, printed through the unchecked lowerings,
are rejected by naga and by rustc.

1. **False capability declaration.** `wgslNativeRotation` declares WGSL's rotation native,
   with the amount range as its only prerequisite. The declaration check flags the two WGSL
   reasons it omits (`wgslNativeRotation_flagged`), `legalize` rejects every program under it
   (`wgslNativeRotation_rejects`), and the claim it makes is refuted: `rotlZero` meets the
   declared prerequisite and the WGSL AST gives it no value (`wgsl_rotation_zero_refuted`).
2. **Wrong numeric semantics.** Through the interface, a WGSL backend that declares the shift by
   an expression without its prerequisite `Reason.shiftByAmountRange` is flagged and rejects
   every program (`wgslShiftByUnbounded_flagged`, `wgslShiftByUnbounded_rejects`). Separately,
   a hand-written numeric declaration that WGSL's run-time shift (the amount taken modulo `32`,
   as the WGSL specification says; `Evidentc.Wgsl`'s AST semantics instead gives a shift by 32
   or more no value) is exact with no prerequisite is refuted
   (`wgslShiftBy_unconditional_refuted`), and holds with the prerequisite
   (`wgslShiftBy_below32_exact`). A backend that declares only `upToNaN` for `+` is
   rejected for a request of `exact` (`upToNaN_rejected_for_exact`).
3. **Missing target assumption.** The Rust backend in an environment that grants none of its
   assumptions rejects `rotAdd` with a diagnostic that names the assumption
   (`missing_assumption_rejected`).
5. **Assurance above what is available.** A Rust backend whose rotation is library-backed and
   only tested is rejected for a request of `proven` (`tested_rotation_rejected_for_proven`)
   and accepted for a request of `tested` (`tested_rotation_accepted_for_tested`).
-/

namespace TargetCapabilities.Negative

open Evidentc Evidentc.Ir TargetCapabilities TargetCapabilities.Difference

/-! ## 1. A false capability declaration -/

/-- WGSL's rotation declared native, with the amount range as its only prerequisite. -/
def wgslNativeRotation : Backend :=
  { wgslBackend with
    support := fun op => if op = .rotl then wgslCap .native [.rotationAmountRange]
      else wgslBackend.support op }

theorem wgslNativeRotation_flagged :
    wgslNativeRotation.declarationDiagnostics =
      [.falseDeclaration .rotl .wgslRotationEmulation, .falseDeclaration .rotl .wgslConstShift] := by
  decide

/-- Every program is rejected under the false declaration. -/
theorem wgslNativeRotation_rejects (env : List String) (reqs : List Request) (p : Ir.Program) :
    ∃ ds, legalize wgslNativeRotation env reqs p = .error ds ∧
      Diagnostic.falseDeclaration .rotl .wgslRotationEmulation ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, wgslNativeRotation_flagged, List.mem_append]
  simp

/-- `rotlZero` meets the falsely declared prerequisite of rotation (its rotation amount is
below `32`), and the WGSL AST lowered from it gives no value where the IR gives one. -/
theorem wgsl_rotation_zero_refuted :
    (wgslNativeRotation.support .rotl).prerequisites.all
        (fun r => !(Program.issues rotlZero).any (·.reason == r)) = true ∧
      (rotlZero.toWgsl "rotl_zero").eval [1] = none ∧ rotlZero.eval [1] = some 1 := by
  decide

/-! ## 2. Wrong numeric semantics -/

/-- A declared numeric semantics of a binary `u32` operation: the target's function, the IR's,
and the prerequisite under which the declaration says they are equal. -/
structure NumericDecl where
  target : BitVec 32 → BitVec 32 → BitVec 32
  ir : BitVec 32 → BitVec 32 → BitVec 32
  pre : BitVec 32 → BitVec 32 → Bool

/-- The declaration is true: wherever the prerequisite holds, the target computes the IR's
value. -/
def NumericDecl.Exact (d : NumericDecl) : Prop := ∀ x y, d.pre x y = true → d.target x y = d.ir x y

/-- WGSL's `<<` on `u32` by a run-time amount, which WGSL takes modulo `32` (§ 8.10 Bit
Expressions of the WGSL specification), against the IR's `shlBy`, which shifts by the amount
itself (`0` from `32` on). -/
def wgslShiftBy (pre : BitVec 32 → BitVec 32 → Bool) : NumericDecl :=
  ⟨fun x b => x <<< (b.toNat % 32), fun x b => x <<< b.toNat, pre⟩

theorem wgslShiftBy_unconditional_refuted : ¬ (wgslShiftBy fun _ _ => true).Exact := by
  intro h
  have := h 1 32 rfl
  revert this
  decide

theorem wgslShiftBy_below32_exact : (wgslShiftBy fun _ b => decide (b.toNat < 32)).Exact := by
  intro x b h
  simp only [wgslShiftBy, decide_eq_true_eq] at h ⊢
  rw [Nat.mod_eq_of_lt h]

/-- A WGSL backend that declares the shifts by an expression without the amount bound: the
declaration through the interface that `wgslShiftBy (fun _ _ => true)` states as a separate
numeric semantics. -/
def wgslShiftByUnbounded : Backend :=
  { wgslBackend with
    support := fun op => if op = .shlBy then wgslCap .conditional [.wgslConstShift]
      else wgslBackend.support op }

theorem wgslShiftByUnbounded_flagged :
    wgslShiftByUnbounded.declarationDiagnostics = [.falseDeclaration .shlBy .shiftByAmountRange] := by
  decide

/-- Every program is rejected under the declaration without the amount bound. -/
theorem wgslShiftByUnbounded_rejects (env : List String) (reqs : List Request) (p : Ir.Program) :
    ∃ ds, legalize wgslShiftByUnbounded env reqs p = .error ds ∧
      Diagnostic.falseDeclaration .shlBy .shiftByAmountRange ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, wgslShiftByUnbounded_flagged, List.mem_append]
  simp

/-- A WGSL backend that declares `+` exact only up to NaN. -/
def wgslAddUpToNaN : Backend :=
  { wgslBackend with
    support := fun op => if op = .add then { wgslBackend.support .add with relation := .upToNaN }
      else wgslBackend.support op }

theorem upToNaN_rejected_for_exact :
    ∃ ds, legalize wgslAddUpToNaN wgslAssumptions [⟨.add, .exact, .proven⟩]
        rotAdd = .error ds ∧
      Diagnostic.relationTooWeak .add .exact .upToNaN ∈ ds :=
  legalize_rejects_relation (r := ⟨.add, .exact, .proven⟩) (List.mem_singleton.mpr rfl) rfl

/-! ## 3. A missing target assumption -/

theorem missing_assumption_rejected :
    ∃ ds, legalize rustBackend [] [] rotAdd = .error ds ∧
      Diagnostic.missingAssumption .rotl "rust_semantics_faithful" ∈ ds :=
  legalize_rejects_missing_assumption (by decide) (by decide) (by decide)

/-! ## 5. A request for more assurance than is available -/

/-- A Rust backend whose rotation is a library call, known by tests only. -/
def rustTestedRotation : Backend :=
  { rustBackend with
    support := fun op => if op = .rotl then
        ⟨.libraryBacked, .exact, [.rotationAmountRange, .rustUntypedReceiver], .tested,
          ["a test of the library call"], rustAssumptions⟩
      else rustBackend.support op }

theorem tested_rotation_rejected_for_proven :
    ∃ ds, legalize rustTestedRotation rustAssumptions [⟨.rotl, .exact, .proven⟩]
        rotAdd = .error ds ∧
      Diagnostic.assuranceTooLow .rotl .proven .tested ∈ ds :=
  legalize_rejects_assurance (r := ⟨.rotl, .exact, .proven⟩) (List.mem_singleton.mpr rfl)
    (by decide)

theorem tested_rotation_accepted_for_tested :
    ∃ q, legalize rustTestedRotation rustAssumptions [⟨.rotl, .exact, .tested⟩]
        rotAdd = .ok q :=
  (legalize_isOk_iff _ _ _ _).mpr ⟨by decide, by decide⟩

end TargetCapabilities.Negative

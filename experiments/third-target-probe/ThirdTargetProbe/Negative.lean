import ThirdTargetProbe.Interface

/-!
# Negative controls

* **Zero-value bypass.** A Go type that refines `uint32` to non-zero values cannot keep its zero
  value out: `var d NonZero` has the field `0` whatever the constructor checks (Go
  specification, The zero value). A lowering that trusted such a type for the divisor of `x / d`,
  instead of the IR's `Ir.Expr.nonZero`, would emit `x / d` for a parameter `d`. The Go legality
  rejects that program with the single diagnostic of the zero divisor
  (`divByParam_diagnostics`), and the claim that the lowering is exact on it is refuted at
  `d = 0`: Go panics (no value), while the IR's `x / 0` is `0` (`zeroValue_bypass_refuted`).
  check.sh runs the bypass in Go (`runner/zerovalue`).
* **Dropping the zero-divisor reason.** A Go legality without `divisorNotNonZero` admits that
  program, so no `OpenAdapter` with that legality, the Go lowering and the Go semantics exists
  (`no_adapter_without_divisor`): the proof obligation is what rejects it.
* **Constant overflow and a constant zero divisor.** `uint32(4294967295) + uint32(1)` and
  `x / uint32(0)` are rejected with `constOverflow` and `divisorNotNonZero`
  (`constOverflow_diagnostics`, `constZeroDiv_diagnostics`); check.sh prints both through the
  unchecked lowering and requires the Go compiler to reject them.
* **A tool-only reason.** A declared variable that nothing reads is rejected with
  `unusedVariable` (`unused_diagnostics`); check.sh requires the compiler to reject it.
* **Unsupported capabilities.** An exact binary32 multiply-add written without conversions and a
  parallel loop are rejected as unsupported; the multiply-add with an explicit conversion is
  rejected for a request of `proven`, as its relation is only assumed; a rotation is accepted
  for `proven` (`requests`).
-/

namespace ThirdTargetProbe.Negative

open Evidentc Evidentc.Ir TargetCapabilities

/-- `x / d` for a parameter `d`. -/
def divByParam : Program := ⟨["x", "d"], [], .div (.var "x") (.var "d")⟩

theorem divByParam_diagnostics :
    goDiagnostics divByParam = [.shared ⟨.div, .divisorNotNonZero⟩] := by
  decide

/-- At the zero value of the divisor, the Go function has no value (a run-time panic) and the
IR's has one. -/
theorem zeroValue_bypass_refuted :
    (lowerProgram "div_by" divByParam).eval [7, 0] = none ∧
      divByParam.eval [7, 0] = some 0 ∧
      ¬ ∀ args, (lowerProgram "div_by" divByParam).eval args = divByParam.eval args := by
  have h1 : (lowerProgram "div_by" divByParam).eval [7, 0] = none := by decide
  have h2 : divByParam.eval [7, 0] = some 0 := by decide
  exact ⟨h1, h2, fun h => by have := h [7, 0]; rw [h1, h2] at this; cases this⟩

/-- Go's legality without the zero-divisor reason. -/
def goLegalNoDivisor (p : Program) : Bool :=
  clearOf (fun r => goShared r && r != .divisorNotNonZero) (Program.issues p) &&
    (Program.goIssues p).isEmpty

theorem divByParam_goLegalNoDivisor : goLegalNoDivisor divByParam = true := by decide

/-- The proof obligation of an `OpenAdapter` with the Go lowering, the Go semantics and a
legality without the zero-divisor reason is false, so no such adapter can be built. -/
theorem no_adapter_without_divisor :
    ¬ ∀ name p, goLegalNoDivisor p = true →
      ∀ args, (lowerProgram name p).eval args = Program.eval p args :=
  fun h => zeroValue_bypass_refuted.2.2 (h "div_by" divByParam divByParam_goLegalNoDivisor)

/-- `uint32(4294967295) + uint32(1)`, a constant expression that overflows. -/
def constOverflow : Program := ⟨["x"], [], .xor (.var "x") (.add (.lit 0xFFFFFFFF) (.lit 1))⟩

theorem constOverflow_diagnostics :
    goDiagnostics constOverflow = [.own ⟨.add, .constOverflow⟩] := by
  decide

/-- The IR gives the overflowing sum a value (`x ^ 0`), and the Go AST semantics none, as Go
rejects the constant at compile time. -/
theorem constOverflow_values :
    constOverflow.eval [5] = some 5 ∧ (lowerProgram "const_overflow" constOverflow).eval [5] = none := by
  decide

/-- `x / uint32(0)`. -/
def constZeroDiv : Program := ⟨["x"], [], .div (.var "x") (.lit 0)⟩

theorem constZeroDiv_diagnostics :
    goDiagnostics constZeroDiv = [.shared ⟨.div, .divisorNotNonZero⟩] := by
  decide

/-- `t := x; return x`: `t` is declared and not used. -/
def unused : Program := ⟨["x"], [.decl "t" (.var "x")], .var "x"⟩

theorem unused_diagnostics :
    goDiagnostics unused = [.own ⟨.bindings, .unusedVariable⟩] := by
  decide

/-- The requests of the capability table. -/
theorem requests :
    requestDiagnostics .f32MulAddPlain .exact .assumed = [.unsupported .f32MulAddPlain] ∧
      requestDiagnostics .parallelFor .exact .assumed = [.unsupported .parallelFor] ∧
      requestDiagnostics .f32MulAddRounded .exact .proven =
        [.assuranceTooLow .f32MulAddRounded .proven .assumed] ∧
      requestDiagnostics (.u32 .rotl) .exact .proven = [] := by
  decide

end ThirdTargetProbe.Negative

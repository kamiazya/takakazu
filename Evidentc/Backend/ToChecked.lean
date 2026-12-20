import Evidentc.Backend.Negative
import Evidentc.Transform.Program
import Evidentc.Transform.Refusal

/-!
# Diagnostics as kinds of refusal, and adapters as checked passes

**Kinds.** `Diagnostic.kind` sorts each diagnostic of `legalize` into a `Refusal.Kind`
(`Evidentc.Transform.Refusal`), one lemma per constructor:

| diagnostic | kind |
| --- | --- |
| `unsupported`, `relationTooWeak` | `capability` |
| `invalidIr`, `illegal` | `precondition` |
| `assuranceTooLow`, `missingAssumption` | `evidence` |
| `falseDeclaration`, `extraDeclaration` | `internal` |

These are compile-time refusals: what an emitted program does at run time is in the
observations of the target AST, not here.

**Controls.** Each kind is the kind of a concrete refusal, computed by the kernel (`decide`,
`rfl`) on the programs and backends of `Evidentc.Backend.Difference` and
`Evidentc.Backend.Negative`:

* `capability`: `wgslAddUpToNaN` for a request of `exact` `+` (`relationTooWeak`), and the Rust
  backend without rotation on `rotAdd` (`unsupported`);
* `precondition`: the WGSL adapter on `rotlZero` (`illegal`);
* `evidence`: the Rust backend with no granted assumption on `rotAdd` (`missingAssumption`),
  and `rustTestedRotation` for a request of `proven` rotation (`assuranceTooLow`);
* `internal`: `wgslNativeRotation` (`falseDeclaration`).

**Adapters as checked passes.** `Adapter.toCheckedE a env reqs name` is `Adapter.emit` as a
`CheckedE` from the shared `u32` IR (`irU32`) to the adapter's AST, with the list of diagnostics
as its error, equality of inputs and of observations, and its soundness from
`Adapter.emit_eval`. A backend that passes the declaration check, realizes every operation and
whose assumptions the environment grants accepts every checked program with a
`Target.validName` function name (`Adapter.toCheckedE_accepts`, from `emit_of_checked`); in particular the bundled Rust and WGSL
adapters (`rustAdapter_toCheckedE_accepts`, `wgslAdapter_toCheckedE_accepts`).

This module depends on Lean core and evident.
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir Evidentc.Transform

/-- The kind of refusal of a diagnostic. -/
def Diagnostic.kind : Diagnostic → Refusal.Kind
  | .unsupported .. | .relationTooWeak .. => .capability
  | .invalidIr .. | .illegal .. => .precondition
  | .assuranceTooLow .. | .missingAssumption .. => .evidence
  | .falseDeclaration .. | .extraDeclaration .. => .internal

@[simp] theorem Diagnostic.kind_invalidIr (i : Issue) : (Diagnostic.invalidIr i).kind =
    .precondition := rfl
@[simp] theorem Diagnostic.kind_illegal (t : Target) (i : Issue) :
    (Diagnostic.illegal t i).kind = .precondition := rfl
@[simp] theorem Diagnostic.kind_unsupported (t : Target) (op : Op) :
    (Diagnostic.unsupported t op).kind = .capability := rfl
@[simp] theorem Diagnostic.kind_relationTooWeak (op : Op) (r a : Relation) :
    (Diagnostic.relationTooWeak op r a).kind = .capability := rfl
@[simp] theorem Diagnostic.kind_assuranceTooLow (op : Op) (r a : Assurance) :
    (Diagnostic.assuranceTooLow op r a).kind = .evidence := rfl
@[simp] theorem Diagnostic.kind_missingAssumption (op : Op) (a : String) :
    (Diagnostic.missingAssumption op a).kind = .evidence := rfl
@[simp] theorem Diagnostic.kind_falseDeclaration (op : Op) (r : Reason) :
    (Diagnostic.falseDeclaration op r).kind = .internal := rfl
@[simp] theorem Diagnostic.kind_extraDeclaration (op : Op) (r : Reason) :
    (Diagnostic.extraDeclaration op r).kind = .internal := rfl

/-- When there is a diagnostic, `legalize` rejects with every diagnostic. -/
theorem legalize_eq_error {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} (h : diagnostics b env reqs p ≠ []) :
    legalize b env reqs p = .error (diagnostics b env reqs p) := by
  simp only [legalize, h, ite_false, dite_eq_ite, ite_self]

/-! ## Controls: a concrete refusal of each kind -/

namespace RefusalControl

open Evidentc.Backend.Difference Evidentc.Backend.Negative

/-- `capability`: `+` declared only up to NaN, for a request of `exact`. -/
theorem relationTooWeak_kinds :
    legalize wgslAddUpToNaN wgslAssumptions [⟨.add, .exact, .proven⟩] rotAdd =
        .error [.relationTooWeak .add .exact .upToNaN] ∧
      [Diagnostic.relationTooWeak .add .exact .upToNaN].map Diagnostic.kind = [.capability] := by
  refine ⟨?_, rfl⟩
  rw [legalize_eq_error (by decide)]
  exact congrArg Except.error (by decide)

/-- `capability`: the Rust backend without rotation, on `rotAdd`. -/
theorem unsupported_kinds :
    legalize (rustBackend.without .rotl) rustAssumptions [] rotAdd =
        .error [.unsupported .rust .rotl] ∧
      [Diagnostic.unsupported .rust .rotl].map Diagnostic.kind = [.capability] := by
  refine ⟨?_, rfl⟩
  rw [legalize_eq_error (by decide)]
  exact congrArg Except.error (by decide)

/-- `precondition`: the WGSL adapter on `rotlZero`, whose rotation WGSL cannot emulate. -/
theorem illegal_kinds :
    wgslAdapter.emit wgslAssumptions [] "rotl_zero" rotlZero =
        .error [.illegal .wgsl ⟨.rotl, .wgslRotationEmulation⟩] ∧
      [Diagnostic.illegal .wgsl ⟨.rotl, .wgslRotationEmulation⟩].map Diagnostic.kind =
        [.precondition] :=
  ⟨rotlZero_wgsl, rfl⟩

/-- `evidence`: the Rust backend in an environment that grants none of its assumptions, on
`rotAdd`: eight diagnostics, the two assumptions missing for each of four operations (names,
bindings, `+`, rotation), each of kind `evidence`. -/
theorem missingAssumption_kinds :
    legalize rustBackend [] [] rotAdd = .error
        ([Op.names, .bindings, .add, .rotl].flatMap fun op =>
          rustAssumptions.map (Diagnostic.missingAssumption op)) ∧
      (([Op.names, .bindings, .add, .rotl].flatMap fun op =>
          rustAssumptions.map (Diagnostic.missingAssumption op)).map Diagnostic.kind =
        List.replicate 8 .evidence) := by
  refine ⟨?_, by decide⟩
  rw [legalize_eq_error (by decide)]
  exact congrArg Except.error (by decide)

/-- `evidence`: rotation known by tests only, for a request of `proven`. -/
theorem assuranceTooLow_kinds :
    legalize rustTestedRotation rustAssumptions [⟨.rotl, .exact, .proven⟩] rotAdd =
        .error [.assuranceTooLow .rotl .proven .tested] ∧
      [Diagnostic.assuranceTooLow .rotl .proven .tested].map Diagnostic.kind = [.evidence] := by
  refine ⟨?_, rfl⟩
  rw [legalize_eq_error (by decide)]
  exact congrArg Except.error (by decide)

/-- `internal`: WGSL's rotation falsely declared native. -/
theorem falseDeclaration_kinds :
    legalize wgslNativeRotation wgslAssumptions [] rotAdd =
        .error [.falseDeclaration .rotl .wgslRotationEmulation,
          .falseDeclaration .rotl .wgslConstShift] ∧
      [Diagnostic.falseDeclaration .rotl .wgslRotationEmulation,
          .falseDeclaration .rotl .wgslConstShift].map Diagnostic.kind =
        [.internal, .internal] := by
  refine ⟨?_, rfl⟩
  rw [legalize_eq_error (by decide)]
  exact congrArg Except.error (by decide)

end RefusalControl

/-! ## Adapters as checked passes -/

/-- `Adapter.emit` as a checked pass from the shared `u32` IR to the adapter's AST, whose
refusals carry the diagnostics of `legalize`; inputs and observations are related by
equality. -/
def Adapter.toCheckedE (a : Adapter) (env : List String) (reqs : List Request) (name : String) :
    CheckedE irU32 ⟨a.Ast, a.eval⟩ (List Diagnostic) where
  run p := a.emit env reqs name p
  inRel y x := y = x
  outRel u v := u = v
  sound p q hq y x hyx := by subst hyx; exact (Adapter.emit_eval hq y).symm

/-- A backend that passes the declaration check, realizes every operation and whose assumptions
the environment grants accepts every checked program without requests. -/
theorem Adapter.toCheckedE_accepts (a : Adapter) (env : List String)
    (hb : a.backend.declarationDiagnostics = [])
    (hops : ∀ op, opDiagnostics a.backend env op = []) (name : String)
    (hn : Target.validName name = true) :
    (a.toCheckedE env [] name).Accepts Checked32 :=
  fun _ h => ⟨_, emit_of_checked a env hb hops name hn h⟩

/-- The Rust adapter, in an environment that grants its assumptions, accepts every checked
program, with a `Target.validName` function name. -/
theorem rustAdapter_toCheckedE_accepts (name : String) (hn : Target.validName name = true) :
    (rustAdapter.toCheckedE rustAssumptions [] name).Accepts Checked32 :=
  Adapter.toCheckedE_accepts _ _ rustBackend_consistent rust_opDiagnostics name hn

/-- The WGSL adapter, in an environment that grants its assumptions, accepts every checked
program, with a `Target.validName` function name. -/
theorem wgslAdapter_toCheckedE_accepts (name : String) (hn : Target.validName name = true) :
    (wgslAdapter.toCheckedE wgslAssumptions [] name).Accepts Checked32 :=
  Adapter.toCheckedE_accepts _ _ wgslBackend_consistent wgsl_opDiagnostics name hn

/-- The Rust adapter accepts some program: `rotAdd`. -/
theorem rustAdapter_toCheckedE_acceptsSome (name : String) (hn : Target.validName name = true) :
    (rustAdapter.toCheckedE rustAssumptions [] name).AcceptsSome :=
  (rustAdapter_toCheckedE_accepts name hn).acceptsSome Difference.rotAdd_checked

/-- The WGSL adapter accepts some program: `rotAdd`. -/
theorem wgslAdapter_toCheckedE_acceptsSome (name : String) (hn : Target.validName name = true) :
    (wgslAdapter.toCheckedE wgslAssumptions [] name).AcceptsSome :=
  (wgslAdapter_toCheckedE_accepts name hn).acceptsSome Difference.rotAdd_checked

end Evidentc.Backend

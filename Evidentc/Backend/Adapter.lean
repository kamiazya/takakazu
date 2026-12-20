import Evidentc.Backend.Capability
import Evidentc.Backend.RustLegal
import Evidentc.Backend.WgslLegal

/-!
# Rust and WGSL adapters

An `Adapter` is a backend (its capability declarations) together with the target AST, the
lowering, the AST's semantics, the printer, and the proof obligation `sound`: for every program
legal for the backend's target, the lowered AST returns what the program returns. The
obligation is a field, so an adapter cannot be built without the proof. `Adapter.emit` lowers
only what `legalize` accepts, under a function name without issue for the target
(`nameIssuesFor`, since the name is printed verbatim), and reports the diagnostics of both
otherwise (`legalize`'s, followed by the name's); there is no other path to an AST. What it
emits has a lower snake case name (`Adapter.emit_isLowerSnake`).

`rustAdapter` and `wgslAdapter` reuse the shared lowerings `Ir.Program.toRust` and
`Ir.Program.toWgsl` unchanged; their `sound` fields are `Program.toRust_eval_of_legal` and
`Program.toWgsl_eval_of_legal`, which assume only the IR validity and the target's own
legality. `emit_eq_lower` says that an accepted program is lowered by exactly the shared
lowering, so the emitted AST, and the printed text, is that of the existing pipeline.

The capability tables declare every operation `exact` with assurance `proven`: proven relative
to the target AST's semantics, which the named assumptions say agrees with rustc and with WGSL.
The tool-only prerequisites (lints, naming, const-expression shifts, redeclarations) are
declared too, so the target's legality enforces them, but nothing here proves that rustc or
naga accepts every legal program; that is tested on the emitted files only.
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir

/-- A backend with its lowering and the proof that the lowering preserves the value of every
program legal for its target. -/
structure Adapter where
  backend : Backend
  Ast : Type
  lower : String → Ir.Program → Ast
  eval : Ast → List (BitVec 32) → Option (BitVec 32)
  print : Ast → String
  sound : ∀ name p, Program.legalFor backend.target p = true →
    ∀ args, eval (lower name p) args = p.eval args

/-- The AST of the program, if `legalize` accepts it and the function name, which is printed
verbatim, has no issue for the target (`nameIssuesFor`); otherwise the diagnostics of
`legalize`, followed by those of the name (`nameDiagnostics`). -/
def Adapter.emit (a : Adapter) (env : List String) (reqs : List Request) (name : String)
    (p : Ir.Program) : Except (List Diagnostic) a.Ast :=
  match legalize a.backend env reqs p with
  | .ok q =>
    if nameIssuesFor a.backend.target name = [] then .ok (a.lower name q.1)
    else .error (nameDiagnostics a.backend.target name)
  | .error ds => .error (ds ++ nameDiagnostics a.backend.target name)

/-- What an adapter emits is the lowering of the program itself, which is legal. -/
theorem Adapter.emit_eq_lower {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f) :
    f = a.lower name p ∧ Program.legalFor a.backend.target p = true := by
  unfold Adapter.emit at h
  split at h
  · next q hq =>
    split at h
    · cases h
      obtain ⟨h1, h2, _⟩ := legalize_ok hq
      exact ⟨by rw [h1], h2⟩
    · cases h
  · cases h

/-- What an adapter emits has a function name without issue for the target. -/
theorem Adapter.emit_name {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f) :
    nameIssuesFor a.backend.target name = [] := by
  unfold Adapter.emit at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- What an adapter emits has a lower snake case ASCII function name. -/
theorem Adapter.emit_isLowerSnake {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f) :
    Target.isLowerSnake name = true :=
  isLowerSnake_of_nameIssuesFor (Adapter.emit_name h)

/-- What an adapter emits returns what the program returns, on every list of arguments. -/
theorem Adapter.emit_eval {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f)
    (args : List (BitVec 32)) : a.eval f args = p.eval args := by
  obtain ⟨rfl, hl⟩ := Adapter.emit_eq_lower h
  exact a.sound name p hl args

/-- With a `Target.validName` function name, the adapter emits exactly when `legalize`
accepts, with the same diagnostics otherwise. -/
theorem Adapter.emit_error {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {ds : List Diagnostic} (hn : Target.validName name = true) :
    a.emit env reqs name p = .error ds ↔ legalize a.backend env reqs p = .error ds := by
  unfold Adapter.emit
  split <;> simp_all [nameDiagnostics, nameIssuesFor_of_validName hn]

/-- A program that `legalize` rejects is rejected with its diagnostics, followed by those of the
function name, whatever the name. -/
theorem Adapter.emit_of_legalize_error {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {ds : List Diagnostic}
    (h : legalize a.backend env reqs p = .error ds) :
    a.emit env reqs name p = .error (ds ++ nameDiagnostics a.backend.target name) := by
  simp [Adapter.emit, h]

/-- A legal program without diagnostics is emitted as its lowering, with a `Target.validName`
function name. -/
theorem Adapter.emit_of_legal (a : Adapter) (env : List String) (reqs : List Request)
    (name : String) {p : Ir.Program} (hl : Program.legalFor a.backend.target p = true)
    (hd : diagnostics a.backend env reqs p = []) (hn : Target.validName name = true) :
    a.emit env reqs name p = .ok (a.lower name p) := by
  simp [Adapter.emit, legalize, hl, hd, nameIssuesFor_of_validName hn]

/-- A program that is not legal for the target is rejected with every diagnostic, followed by
those of the function name. -/
theorem Adapter.emit_of_illegal (a : Adapter) (env : List String) (reqs : List Request)
    (name : String) {p : Ir.Program} (hl : Program.legalFor a.backend.target p = false) :
    a.emit env reqs name p =
      .error (diagnostics a.backend env reqs p ++ nameDiagnostics a.backend.target name) := by
  simp [Adapter.emit, legalize, hl]

/-! ## The Rust backend -/

/-- The assumptions of the Rust capabilities: the semantics and the printer of the Rust AST
agree with rustc on the emitted subset (the claims of the same names in the manifests of the
experiments that use the shared lowering). -/
def rustAssumptions : List String := ["rust_semantics_faithful", "rust_printer_faithful"]

/-- A Rust capability: exact, proven by `Program.toRust_eval_of`. -/
def rustCap (level : Level) (prereqs : List Reason) : Capability :=
  ⟨level, .exact, prereqs, .proven, ["Evidentc.Backend.Program.toRust_eval_of"], rustAssumptions⟩

/-- The Rust backend of the shared lowering. -/
def rustBackend : Backend where
  target := .rust
  toolchain := "rustc 1.97.1, edition 2021, -Dwarnings"
  support
    | .xor | .and | .or | .not => rustCap .native []
    | .shl | .shr => rustCap .native [.shiftAmountRange]
    | .add | .sub | .mul => rustCap .native [.rustUntypedReceiver]
    | .rotl => rustCap .native [.rotationAmountRange, .rustUntypedReceiver]
    | .rem | .div => rustCap .native [.divisorNotNonZero]
    | .shlBy | .shrBy => rustCap .conditional [.shiftByAmountRange]
    | .select => rustCap .native [.rustUselessComparison]
    | .loop => rustCap .native [.loopCountRange]
    | .names => rustCap .native [.nameNotLowerSnake, .rustKeyword, .nameOutOfScope]
    | .bindings => rustCap .native [.rustUnusedValue]
    | .results => ⟨.native, .exact, [], .proven,
        ["Evidentc.Backend.ArrayProgram.toRust_eval_of"], rustAssumptions⟩
    | .state => ⟨.native, .exact,
        [.stateArity, .stateNameCaptured, .nameNotLowerSnake, .rustKeyword], .proven,
        ["Evidentc.Backend.ArrayProgram.toRustInPlace_run_of"], rustAssumptions⟩

theorem rustBackend_consistent : rustBackend.declarationDiagnostics = [] := by decide

/-- The Rust adapter: the shared `Ir.Program.toRust`, sound under Rust's legality alone. -/
def rustAdapter : Adapter where
  backend := rustBackend
  Ast := Rust.U32FnDef
  lower name p := p.toRust name
  eval := Rust.U32FnDef.eval
  print := Rust.U32FnDef.print
  sound name p h args := Program.toRust_eval_of_legal name p h args

/-! ## The WGSL backend -/

/-- The assumptions of the WGSL capabilities. -/
def wgslAssumptions : List String := ["wgsl_semantics_faithful", "wgsl_printer_faithful"]

/-- A WGSL capability: exact, proven by `Program.toWgsl_eval_of`. -/
def wgslCap (level : Level) (prereqs : List Reason) : Capability :=
  ⟨level, .exact, prereqs, .proven, ["Evidentc.Backend.Program.toWgsl_eval_of"], wgslAssumptions⟩

/-- The WGSL backend of the shared lowering. -/
def wgslBackend : Backend where
  target := .wgsl
  toolchain := "naga-cli 30.0.2"
  support
    | .xor | .and | .or | .not => wgslCap .native []
    | .shl | .shr => wgslCap .native [.shiftAmountRange, .wgslConstShift]
    | .add | .sub | .mul => wgslCap .native [.wgslConstArith]
    | .rotl => wgslCap .emulated [.rotationAmountRange, .wgslRotationEmulation, .wgslConstShift]
    | .rem => wgslCap .native [.divisorNotNonZero]
    | .div => wgslCap .native [.divisorNotNonZero, .wgslConstArith]
    | .shlBy | .shrBy => wgslCap .conditional [.shiftByAmountRange, .wgslConstShift]
    | .select => wgslCap .native []
    | .loop => wgslCap .native [.loopCountRange, .wgslLoopRedeclaresCounter]
    | .names => wgslCap .native [.nameNotLowerSnake, .wgslReservedName, .nameOutOfScope]
    | .bindings => wgslCap .native [.wgslRedeclaration]
    | .results => ⟨.native, .exact, [.wgslEmptyArray], .proven,
        ["Evidentc.Backend.ArrayProgram.toWgsl_eval_of"], wgslAssumptions⟩
    | .state => ⟨.native, .exact,
        [.stateArity, .stateNameCaptured, .nameNotLowerSnake, .wgslReservedName], .proven,
        ["Evidentc.Backend.ArrayProgram.toWgslInPlace_run_of"], wgslAssumptions⟩

theorem wgslBackend_consistent : wgslBackend.declarationDiagnostics = [] := by decide

/-- The WGSL adapter: the shared `Ir.Program.toWgsl`, sound under WGSL's legality alone. -/
def wgslAdapter : Adapter where
  backend := wgslBackend
  Ast := Wgsl.U32FnDef
  lower name p := p.toWgsl name
  eval := Wgsl.U32FnDef.eval
  print := Wgsl.U32FnDef.print
  sound name p h args := Program.toWgsl_eval_of_legal name p h args

/-- What the WGSL adapter emits has no const-expression `+`, `-`, `*` or `/`. -/
theorem wgslAdapter_noConstArith {env : List String} {reqs : List Request} {name : String}
    {p : Ir.Program} {f : Wgsl.U32FnDef} (h : wgslAdapter.emit env reqs name p = .ok f) :
    f.noConstArith = true := by
  obtain ⟨rfl, hl⟩ := Adapter.emit_eq_lower h
  exact Program.toWgsl_noConstArith_of name p (semReady_of_legalFor .wgsl hl)

/-! ## Acceptance of checked programs -/

/-- A checked program is legal for every target. -/
theorem legalFor_of_checked (t : Target) {p : Ir.Program} (h : p.checked = true) :
    Program.legalFor t p = true := by
  rw [Program.checked_iff_issues] at h
  simp [Program.legalFor, h]

/-- A backend that passes the declaration check, realizes every operation and whose
assumptions the environment grants accepts every checked program without requests, with a
`Target.validName` function name. -/
theorem emit_of_checked (a : Adapter) (env : List String)
    (hb : a.backend.declarationDiagnostics = [])
    (hops : ∀ op, opDiagnostics a.backend env op = []) (name : String)
    (hn : Target.validName name = true) {p : Ir.Program}
    (h : p.checked = true) : a.emit env [] name p = .ok (a.lower name p) := by
  have hl := legalFor_of_checked a.backend.target h
  have hi : issueDiagnostics a.backend.target p = [] := by
    rw [Program.checked_iff_issues] at h
    simp [issueDiagnostics, h]
  have hd : diagnostics a.backend env [] p = [] := by
    simp [diagnostics, hb, hi, List.flatMap_eq_nil_iff, hops]
  simp [Adapter.emit, legalize, hl, hd, nameIssuesFor_of_validName hn]

theorem rust_opDiagnostics (op : Op) : opDiagnostics rustBackend rustAssumptions op = [] := by
  cases op <;> decide

theorem wgsl_opDiagnostics (op : Op) : opDiagnostics wgslBackend wgslAssumptions op = [] := by
  cases op <;> decide

/-- The Rust adapter, in an environment that grants its assumptions, emits the shared lowering
of every checked program, with a `Target.validName` function name. -/
theorem rustAdapter_emit_checked (name : String) (hn : Target.validName name = true)
    {p : Ir.Program} (h : p.checked = true) :
    rustAdapter.emit rustAssumptions [] name p = .ok (p.toRust name) :=
  emit_of_checked rustAdapter _ rustBackend_consistent rust_opDiagnostics name hn h

/-- The WGSL adapter, in an environment that grants its assumptions, emits the shared lowering
of every checked program, with a `Target.validName` function name. -/
theorem wgslAdapter_emit_checked (name : String) (hn : Target.validName name = true)
    {p : Ir.Program} (h : p.checked = true) :
    wgslAdapter.emit wgslAssumptions [] name p = .ok (p.toWgsl name) :=
  emit_of_checked wgslAdapter _ wgslBackend_consistent wgsl_opDiagnostics name hn h

end Evidentc.Backend

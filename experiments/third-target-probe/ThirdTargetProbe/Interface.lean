import ThirdTargetProbe.Lower

/-!
# A target-parametric adapter, Go's diagnostics and capabilities, and the difference with the
IR validity

`TargetCapabilities.Adapter` states its proof obligation over
`Program.legalFor backend.target`, where `Target` is a closed type with the values `rust` and
`wgsl`, and `Capability.prerequisites` is a list of the closed type `Reason`. An `Adapter`
with the Go lowering can borrow WGSL's legality (`ThirdTargetProbe.goViaWgsl`), but no `Adapter`
can carry Go's own legality or name a Go reason without editing those types (a new `Target`
value, new `Reason` values, `Reason.appliesTo`), that is, without changing the package that
every adapter depends on (`ThirdTargetProbe.Closed`).

`OpenAdapter` takes the legality predicate as a field instead. `OpenAdapter.ofAdapter` turns
every existing `Adapter` into one with its own proof (`sound` is reused, not reproved), and
`goAdapter` is one whose obligation is `lowerProgram_eval_of_legal`. That is the interface
change a third target needs: the legality, and the reason type behind it, belong to the
target, not to a closed enumeration of targets.

`goLegalize` returns a program with a proof of `goLegal` or every diagnostic: the shared
issues that apply to Go and Go's own issues (`goLegalize_ok`, `goLegalize_error_ne_nil`).

`goCapability` is Go's capability table, reusing `Level`, `Relation` and `Assurance` of
target-capabilities, over `GoOp`: the operations of the `u32` family and, as entries outside
it, a binary32 multiply-add written without explicit conversions (which Go may fuse), one
written with them, and a parallel loop. `requestDiagnostics` rejects a request the table
cannot meet.

`Difference` exhibits programs that are legal for Go and for neither Rust nor WGSL: a shift
by 40, a rotation by 40 and a shift by an expression that is not bounded below 32. Each is
valid for the IR of target-capabilities; its single issue is an amount bound, which
target-capabilities files under `Scope.rustAndWgsl`, not `Scope.ir`, and which Go's legality
does not include.
-/

namespace ThirdTargetProbe

open Evidentc TargetCapabilities

/-! ## A target-parametric adapter -/

/-- An adapter whose legality is a field: the target's own predicate, with the proof that the
lowering preserves the value of every legal program. -/
structure OpenAdapter where
  target : String
  legal : Ir.Program → Bool
  Ast : Type
  lower : String → Ir.Program → Ast
  eval : Ast → List (BitVec 32) → Option (BitVec 32)
  print : Ast → String
  sound : ∀ name p, legal p = true → ∀ args, eval (lower name p) args = p.eval args

/-- The lowering of a legal program, and nothing for any other. -/
def OpenAdapter.emit (a : OpenAdapter) (name : String) (p : Ir.Program) : Option a.Ast :=
  if a.legal p then some (a.lower name p) else none

/-- What an open adapter emits returns what the program returns. -/
theorem OpenAdapter.emit_eval {a : OpenAdapter} {name : String} {p : Ir.Program} {f : a.Ast}
    (h : a.emit name p = some f) (args : List (BitVec 32)) : a.eval f args = p.eval args := by
  unfold OpenAdapter.emit at h
  split at h
  · next hl =>
    cases h
    exact a.sound name p hl args
  · cases h

/-- Every adapter of target-capabilities is an open adapter, with its own proof. -/
def OpenAdapter.ofAdapter (a : Adapter) (target : String) : OpenAdapter where
  target := target
  legal := Program.legalFor a.backend.target
  Ast := a.Ast
  lower := a.lower
  eval := a.eval
  print := a.print
  sound := a.sound

/-- The Go adapter. -/
def goAdapter : OpenAdapter where
  target := "go"
  legal := goLegal
  Ast := Go.FnDef
  lower := lowerProgram
  eval := Go.FnDef.eval
  print := Go.FnDef.print
  sound := lowerProgram_eval_of_legal

/-- The three adapters behind one interface. -/
def openAdapters : List OpenAdapter :=
  [OpenAdapter.ofAdapter rustAdapter "rust", OpenAdapter.ofAdapter wgslAdapter "wgsl", goAdapter]

/-- The open Rust adapter emits a legal program as the Rust adapter does, in an environment
that grants the Rust assumptions and without requests. -/
theorem ofAdapter_rust_emit (name : String) {p : Ir.Program} (h : p.checked = true) :
    (OpenAdapter.ofAdapter rustAdapter "rust").emit name p = some (p.toRust name) ∧
      rustAdapter.emit rustAssumptions [] name p = .ok (p.toRust name) := by
  refine ⟨?_, rustAdapter_emit_checked name h⟩
  have hl : Program.legalFor .rust p = true := legalFor_of_checked .rust h
  simp [OpenAdapter.emit, OpenAdapter.ofAdapter, rustAdapter, rustBackend, hl]

/-! ## Go's capability table -/

/-- The operations of Go's table: those of the `u32` family, and entries outside it. -/
inductive GoOp where
  | u32 (op : Op)
  /-- `x*y + z` on `float32` without explicit conversions. -/
  | f32MulAddPlain
  /-- `float32(x*y) + z`: the product explicitly rounded. -/
  | f32MulAddRounded
  /-- A loop whose iterations run in goroutines, with a claim of race freedom. -/
  | parallelFor
  deriving DecidableEq, Repr

/-- What Go's table declares for one operation. -/
structure GoCapability where
  level : TargetCapabilities.Level
  relation : TargetCapabilities.Relation
  assurance : TargetCapabilities.Assurance
  evidence : String
  deriving Repr

def goCapability : GoOp → GoCapability
  | .u32 .rotl => ⟨.libraryBacked, .exact, .proven,
      "ThirdTargetProbe.lowerProgram_eval_of (math/bits.RotateLeft32)"⟩
  | .u32 .select => ⟨.emulated, .exact, .proven,
      "ThirdTargetProbe.lowerProgram_eval_of (the helper selectU32)"⟩
  | .u32 .div | .u32 .rem => ⟨.conditional, .exact, .proven,
      "ThirdTargetProbe.lowerProgram_eval_of (a divisor shown non-zero)"⟩
  | .u32 _ => ⟨.native, .exact, .proven, "ThirdTargetProbe.lowerProgram_eval_of"⟩
  | .f32MulAddPlain => ⟨.unsupported, .exact, .none,
      "Go specification, Floating-point operators: an implementation may fuse x*y + z"⟩
  | .f32MulAddRounded => ⟨.emulated, .exact, .assumed,
      "Go specification, Floating-point operators: an explicit conversion rounds and prevents fusion"⟩
  | .parallelFor => ⟨.unsupported, .exact, .none,
      "Go memory model: only data-race-free programs are sequentially consistent; nothing here shows race freedom"⟩

/-- Why Go rejects a program or a request. -/
inductive GoDiagnostic where
  /-- A shared issue (target-capabilities' reason code) that applies to Go. -/
  | shared (issue : Issue)
  /-- An issue of Go's own. -/
  | own (issue : GoIssue)
  | unsupported (op : GoOp)
  | relationTooWeak (op : GoOp) (required available : TargetCapabilities.Relation)
  | assuranceTooLow (op : GoOp) (required available : TargetCapabilities.Assurance)
  deriving DecidableEq, Repr

/-- The diagnostics of a request for an operation with a relation and an assurance. -/
def requestDiagnostics (op : GoOp) (rel : TargetCapabilities.Relation)
    (asr : TargetCapabilities.Assurance) : List GoDiagnostic :=
  let c := goCapability op
  if c.level = .unsupported then [.unsupported op] else
    (if c.relation.satisfies rel then [] else [.relationTooWeak op rel c.relation]) ++
      (if asr.rank ≤ c.assurance.rank then [] else [.assuranceTooLow op asr c.assurance])

/-! ## Legalization -/

/-- Every diagnostic of a program for Go. -/
def goDiagnostics (p : Ir.Program) : List GoDiagnostic :=
  ((Program.issues p).filter (goShared ·.reason)).map .shared ++ (Program.goIssues p).map .own

theorem goLegal_of_diagnostics_nil {p : Ir.Program} (h : goDiagnostics p = []) :
    goLegal p = true := by
  simp only [goDiagnostics, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff] at h
  simp only [goLegal, clearOf, h.2, List.isEmpty_nil, Bool.and_true, List.all_eq_true,
    Bool.not_eq_true']
  intro i hi
  simpa using h.1 i hi

/-- The program with a proof that it is legal for Go, or every diagnostic. -/
def goLegalize (p : Ir.Program) : Except (List GoDiagnostic) { q : Ir.Program // goLegal q = true } :=
  if h : goLegal p = true then .ok ⟨p, h⟩ else .error (goDiagnostics p)

theorem goLegalize_ok {p : Ir.Program} {q : { q : Ir.Program // goLegal q = true }}
    (h : goLegalize p = .ok q) : q.1 = p ∧ goLegal p = true := by
  unfold goLegalize at h
  split at h
  · next hl => cases h; exact ⟨rfl, hl⟩
  · cases h

theorem goLegalize_error_ne_nil {p : Ir.Program} {ds : List GoDiagnostic}
    (h : goLegalize p = .error ds) : ds ≠ [] := by
  unfold goLegalize at h
  split at h
  · cases h
  · next hl =>
    cases h
    intro hn
    exact hl (goLegal_of_diagnostics_nil hn)

/-! ## H1: legal for Go, illegal for Rust and WGSL by an amount bound -/

namespace Difference

open Ir

/-- `x << 40`. -/
def shiftFar : Program := ⟨["x"], [], .shl (.var "x") 40⟩

/-- `x` rotated left by 40. -/
def rotlFar : Program := ⟨["x"], [], .rotl (.var "x") 40⟩

/-- `x << y`, the amount not bounded below 32. -/
def shiftByAny : Program := ⟨["x", "y"], [], .shlBy (.var "x") (.var "y")⟩

/-- Each program is legal for Go and valid for the IR of target-capabilities; its single issue
is the amount bound, whose scope is `Scope.rustAndWgsl` (a restriction of Rust and WGSL, not of
every target), so it is legal for neither Rust nor WGSL. Go's legality does not include the
amount bounds (`goShared`). -/
theorem go_legal_rust_wgsl_illegal :
    goLegal shiftFar = true ∧ goLegal rotlFar = true ∧ goLegal shiftByAny = true ∧
      Program.irValid shiftFar = true ∧ Program.irValid rotlFar = true ∧
      Program.irValid shiftByAny = true ∧
      Program.issues shiftFar = [⟨.shl, .shiftAmountRange⟩] ∧
      Program.issues rotlFar = [⟨.rotl, .rotationAmountRange⟩] ∧
      Program.issues shiftByAny = [⟨.shlBy, .shiftByAmountRange⟩] ∧
      Reason.shiftAmountRange.scope = .rustAndWgsl ∧
      Reason.rotationAmountRange.scope = .rustAndWgsl ∧
      Reason.shiftByAmountRange.scope = .rustAndWgsl ∧
      goShared .shiftAmountRange = false ∧ goShared .rotationAmountRange = false ∧
      goShared .shiftByAmountRange = false ∧
      Program.legalFor .rust shiftFar = false ∧ Program.legalFor .wgsl shiftFar = false ∧
      Program.legalFor .rust rotlFar = false ∧ Program.legalFor .wgsl rotlFar = false ∧
      Program.legalFor .rust shiftByAny = false ∧ Program.legalFor .wgsl shiftByAny = false := by
  decide

/-- The Go adapter emits them, and the Go functions return the IR's values: `0` for the shift by
40, `x` rotated by 8 for the rotation by 40. -/
theorem go_values (x : BitVec 32) :
    goAdapter.emit "shift_far" shiftFar = some (lowerProgram "shift_far" shiftFar) ∧
      (lowerProgram "shift_far" shiftFar).eval [x] = some 0 ∧
      (lowerProgram "rotl_far" rotlFar).eval [x] = some (x.rotateLeft 8) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [OpenAdapter.emit, goAdapter, go_legal_rust_wgsl_illegal.1]
  · rw [lowerProgram_eval_of_legal _ _ go_legal_rust_wgsl_illegal.1]
    simp [shiftFar, Program.eval, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup]
  · rw [lowerProgram_eval_of_legal _ _ go_legal_rust_wgsl_illegal.2.1]
    simp [rotlFar, Program.eval, Ir.paramEnv, Ir.execStmts, Ir.Expr.eval, Ir.Env.lookup,
      BitVec.rotateLeft]

end Difference

end ThirdTargetProbe

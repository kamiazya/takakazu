import TargetCapabilities.Difference

/-!
# Adapters whose legality and issues are their own

An `Adapter` states its proof obligation over `Program.legalFor backend.target`, where `Target`
and `Reason` are closed types: an adapter cannot carry a legality, or name a reason, that is
not Rust's or WGSL's. An `OpenAdapter` takes them as fields instead: its own type of issues,
the issues of a program, the legality, the proof that a program is legal exactly when it has no
issue, and the proof obligation `sound` over that legality. Its definition names neither
`Target` nor `Reason`, so an adapter of another target brings its own.

`Adapter.toOpen` turns every adapter into an open adapter whose issues are those of
`Program.issues` that apply to its target, whose legality is `Program.legalFor`, and whose
`sound` is the adapter's own proof, not reproved. `rustOpenAdapter` and `wgslOpenAdapter` are the
Rust and WGSL adapters in that form: their obligations are discharged by
`Program.toRust_eval_of_legal` and `Program.toWgsl_eval_of_legal`. An open adapter emits every
AST that the adapter emits (`Adapter.toOpen_emit`), and so the shared lowering of every checked
program. The converse does not hold: the open form checks the target's legality only, and drops
what `legalize` checks besides (the declaration check, unsupported operations, assumptions and
requests), so it accepts more. `Difference.toOpen_accepts_more`: the WGSL adapter over the
backend without rotation rejects `rotl(x, 7) + x` as unsupported, and its open form emits it.

The capability interface (`Backend`, `legalize`, `Diagnostic`) stays on the closed types; an
open adapter has no capability table and no requests.
-/

namespace TargetCapabilities

open Evidentc Evidentc.Ir

/-- An adapter whose issue type and legality are fields, with the proof that its lowering
preserves the value of every legal program. -/
structure OpenAdapter where
  /-- The adapter's own type of issues. -/
  Issue : Type
  /-- The issues of a program for this adapter's target. -/
  issues : Ir.Program → List Issue
  /-- The target's legality. -/
  legal : Ir.Program → Bool
  /-- A program is legal exactly when it has no issue. -/
  legal_iff : ∀ p, legal p = true ↔ issues p = []
  Ast : Type
  lower : String → Ir.Program → Ast
  eval : Ast → List (BitVec 32) → Option (BitVec 32)
  print : Ast → String
  sound : ∀ name p, legal p = true → ∀ args, eval (lower name p) args = p.eval args

/-- The lowering of a legal program, or its issues. -/
def OpenAdapter.emit (a : OpenAdapter) (name : String) (p : Ir.Program) :
    Except (List a.Issue) a.Ast :=
  if a.legal p then .ok (a.lower name p) else .error (a.issues p)

/-- What an open adapter emits is the lowering of the program itself, which is legal. -/
theorem OpenAdapter.emit_eq_lower {a : OpenAdapter} {name : String} {p : Ir.Program}
    {f : a.Ast} (h : a.emit name p = .ok f) : f = a.lower name p ∧ a.legal p = true := by
  unfold OpenAdapter.emit at h
  split at h
  · next hl =>
    cases h
    exact ⟨rfl, hl⟩
  · cases h

/-- What an open adapter emits returns what the program returns, on every list of arguments. -/
theorem OpenAdapter.emit_eval {a : OpenAdapter} {name : String} {p : Ir.Program} {f : a.Ast}
    (h : a.emit name p = .ok f) (args : List (BitVec 32)) : a.eval f args = p.eval args := by
  obtain ⟨rfl, hl⟩ := OpenAdapter.emit_eq_lower h
  exact a.sound name p hl args

/-- A rejection carries at least one issue. -/
theorem OpenAdapter.emit_error_ne_nil {a : OpenAdapter} {name : String} {p : Ir.Program}
    {ds : List a.Issue} (h : a.emit name p = .error ds) : ds ≠ [] := by
  unfold OpenAdapter.emit at h
  split at h
  · cases h
  · next hl =>
    cases h
    intro hn
    exact hl ((a.legal_iff p).mpr hn)

/-- A legal program is emitted as its lowering. -/
theorem OpenAdapter.emit_of_legal (a : OpenAdapter) (name : String) {p : Ir.Program}
    (h : a.legal p = true) : a.emit name p = .ok (a.lower name p) := by
  simp [OpenAdapter.emit, h]

/-! ## The adapters of this experiment as open adapters -/

/-- The issues of a program that apply to `t`. -/
def Program.issuesFor (t : Target) (p : Ir.Program) : List Issue :=
  (Program.issues p).filter (·.reason.appliesTo t)

theorem clearOf_iff_filter_eq_nil (P : Reason → Bool) (l : List Issue) :
    clearOf P l = true ↔ l.filter (P ·.reason) = [] := by
  simp [clearOf_iff, List.filter_eq_nil_iff]

theorem Program.legalFor_iff_issuesFor (t : Target) (p : Ir.Program) :
    Program.legalFor t p = true ↔ Program.issuesFor t p = [] :=
  clearOf_iff_filter_eq_nil _ _

/-- Every issue of `Program.issuesFor t` applies to `t`. -/
theorem Program.issuesFor_appliesTo {t : Target} {p : Ir.Program} {i : Issue}
    (h : i ∈ Program.issuesFor t p) : i.reason.appliesTo t = true :=
  (List.mem_filter.mp h).2

/-- An adapter as an open adapter: the issues that apply to its target, its target's legality,
and its own proof obligation. -/
def Adapter.toOpen (a : Adapter) : OpenAdapter where
  Issue := Issue
  issues := Program.issuesFor a.backend.target
  legal := Program.legalFor a.backend.target
  legal_iff := Program.legalFor_iff_issuesFor a.backend.target
  Ast := a.Ast
  lower := a.lower
  eval := a.eval
  print := a.print
  sound := a.sound

/-- The open adapter emits every AST that the adapter emits, in any environment and under any
requests. One direction only: the open form does not run the declaration check, nor check
unsupported operations, assumptions or requests, so it can emit what the adapter rejects
(`Difference.toOpen_accepts_more`). -/
theorem Adapter.toOpen_emit {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f) :
    a.toOpen.emit name p = .ok f := by
  obtain ⟨rfl, hl⟩ := Adapter.emit_eq_lower h
  exact OpenAdapter.emit_of_legal a.toOpen name hl

/-- The Rust adapter as an open adapter: `sound` is `Program.toRust_eval_of_legal`. -/
def rustOpenAdapter : OpenAdapter := rustAdapter.toOpen

/-- The WGSL adapter as an open adapter: `sound` is `Program.toWgsl_eval_of_legal`. -/
def wgslOpenAdapter : OpenAdapter := wgslAdapter.toOpen

/-- The legality and the issues of the open Rust and WGSL adapters are their targets'. -/
theorem openAdapters_legal :
    rustOpenAdapter.legal = Program.legalFor .rust ∧
      rustOpenAdapter.issues = Program.issuesFor .rust ∧
      wgslOpenAdapter.legal = Program.legalFor .wgsl ∧
      wgslOpenAdapter.issues = Program.issuesFor .wgsl :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The open Rust adapter emits the shared lowering of every checked program. -/
theorem rustOpenAdapter_emit_checked (name : String) {p : Ir.Program} (h : p.checked = true) :
    rustOpenAdapter.emit name p = .ok (p.toRust name) :=
  Adapter.toOpen_emit (rustAdapter_emit_checked name h)

/-- The open WGSL adapter emits the shared lowering of every checked program. -/
theorem wgslOpenAdapter_emit_checked (name : String) {p : Ir.Program} (h : p.checked = true) :
    wgslOpenAdapter.emit name p = .ok (p.toWgsl name) :=
  Adapter.toOpen_emit (wgslAdapter_emit_checked name h)

/-- What the open WGSL adapter emits has no const-expression `+`, `-`, `*` or `/`. -/
theorem wgslOpenAdapter_noConstArith {name : String} {p : Ir.Program} {f : Wgsl.U32FnDef}
    (h : wgslOpenAdapter.emit name p = .ok f) : f.noConstArith = true := by
  obtain ⟨rfl, hl⟩ := OpenAdapter.emit_eq_lower h
  exact Program.toWgsl_noConstArith_of name p (semReady_of_legalFor .wgsl hl)

/-! ## The difference programs through the open adapters -/

namespace Difference

/-- `x` rotated by `0`: emitted by the open Rust adapter, rejected by the open WGSL adapter with
the single issue of the rotation's emulation. -/
theorem rotlZero_open :
    rustOpenAdapter.emit "rotl_zero" rotlZero = .ok (rotlZero.toRust "rotl_zero") ∧
      wgslOpenAdapter.emit "rotl_zero" rotlZero = .error [⟨.rotl, .wgslRotationEmulation⟩] := by
  refine ⟨OpenAdapter.emit_of_legal rustOpenAdapter _ (by decide), ?_⟩
  rw [OpenAdapter.emit, if_neg (by decide)]
  exact congrArg Except.error (show Program.issuesFor .wgsl rotlZero = _ by decide)

/-- `x < 0 ? x : 1`: emitted by the open WGSL adapter, rejected by the open Rust adapter with the
single issue of the lint. -/
theorem uselessComparison_open :
    wgslOpenAdapter.emit "useless_comparison" uselessComparison =
        .ok (uselessComparison.toWgsl "useless_comparison") ∧
      rustOpenAdapter.emit "useless_comparison" uselessComparison =
        .error [⟨.select, .rustUselessComparison⟩] := by
  refine ⟨OpenAdapter.emit_of_legal wgslOpenAdapter _ (by decide), ?_⟩
  rw [OpenAdapter.emit, if_neg (by decide)]
  exact congrArg Except.error (show Program.issuesFor .rust uselessComparison = _ by decide)

/-- `x << 40`, valid for the IR, is rejected by both open adapters with the amount bound. -/
theorem shiftFar_open_rejected :
    rustOpenAdapter.emit "shift_far" shiftFar = .error [⟨.shl, .shiftAmountRange⟩] ∧
      wgslOpenAdapter.emit "shift_far" shiftFar = .error [⟨.shl, .shiftAmountRange⟩] := by
  refine ⟨?_, ?_⟩
  · rw [OpenAdapter.emit, if_neg (by decide)]
    exact congrArg Except.error (show Program.issuesFor .rust shiftFar = _ by decide)
  · rw [OpenAdapter.emit, if_neg (by decide)]
    exact congrArg Except.error (show Program.issuesFor .wgsl shiftFar = _ by decide)

/-- The WGSL adapter over the WGSL backend without rotation. -/
def wgslNoRotationAdapter : Adapter := { wgslAdapter with backend := wgslBackend.without .rotl }

/-- `Adapter.toOpen_emit` has no converse: the WGSL adapter without rotation rejects
`rotl(x, 7) + x` with the diagnostic `unsupported`, and its open form, which checks only WGSL's
legality, emits the shared lowering. -/
theorem toOpen_accepts_more :
    (∃ ds, wgslNoRotationAdapter.emit wgslAssumptions [] "rot_add" rotAdd = .error ds ∧
        Diagnostic.unsupported .wgsl .rotl ∈ ds) ∧
      wgslNoRotationAdapter.toOpen.emit "rot_add" rotAdd = .ok (rotAdd.toWgsl "rot_add") := by
  refine ⟨?_, OpenAdapter.emit_of_legal _ _ (by decide)⟩
  obtain ⟨ds, h, hm⟩ := legalize_without_rejects wgslBackend .rotl wgslAssumptions [] rotAdd
    (by decide)
  exact ⟨ds, Adapter.emit_error.mpr h, hm⟩

end Difference

end TargetCapabilities

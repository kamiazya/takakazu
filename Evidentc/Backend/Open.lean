import Evidentc.Backend.Negative

/-!
# Adapters whose legality and issues are their own

An `Adapter` states its proof obligation over `Program.legalFor backend.target`, where `Target`
and `Reason` are closed types: an adapter cannot carry a legality, or name a reason, that is
not Rust's or WGSL's. An `OpenAdapter` takes them as fields instead: its own type of issues,
the issues of a program, the legality, the proof that a program is legal exactly when it has no
issue, and the proof obligation `sound` over that legality. Its definition names neither the
type `Target` nor `Reason`, so an adapter of another target brings its own.

`Adapter.toOpen` turns every adapter into an open adapter whose issues are those of
`Program.issues` that apply to its target, whose legality is `Program.legalFor`, and whose
`sound` is the adapter's own proof, not reproved. `rustOpenAdapter` and `wgslOpenAdapter` are
the Rust and WGSL adapters in that form: their obligations are discharged by
`Program.toRust_eval_of_legal` and `Program.toWgsl_eval_of_legal`. An open adapter emits every
AST that the adapter emits (`Adapter.toOpen_emit`), and so the shared lowering of every checked
program with a `Target.validName` function name. The converse does not hold: the open form
checks the target's legality only, and drops what `legalize` checks besides (the declaration
check, unsupported operations, assumptions and requests), so it accepts more.
`Difference.toOpen_accepts_more`: the WGSL adapter over the backend without rotation rejects
`rotl(x, 7) + x` as unsupported, and its open form emits it.

An open adapter also brings the issues of a function name (`nameIssues`; `nameIssuesFor` of the
target for `Adapter.toOpen`), since `emit` prints the name verbatim, with the obligation
`nameIssues_sound` that a name without issue is lower snake case ASCII (`Target.isLowerSnake`, a
rule of every target), so no open adapter emits a name that ends the function. `emit` reports
the issues of a program, followed by those of the name.

An open adapter also offers a relation (`offers`), with the obligation `offers_sound` stated
through `Relation.relates`, which lifts `Relation.accepts` to results that may have no value.
`sound` stays, so an open adapter can offer only a relation that `exact` satisfies.
`OpenAdapter.emitFor` checks a required relation against the offered one with
`Relation.satisfies`, and rejects with `relationTooWeak` when it is not satisfied
(`OpenAdapter.emitFor_relates`, `OpenAdapter.emitFor_of_not_satisfies`). `Adapter.toOpen`
offers `exact`. The controls are in `Offered`.

The capability interface (`Backend`, `legalize`, `Diagnostic`) stays on the closed types; an
open adapter has no capability table and no requests.
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir

/-! ## Relations between results that may have no value -/

/-- `r` relates the program's result `expected` and the AST's result `observed`: both have no
value, or both have one and `r` accepts their bit patterns. -/
def Relation.relates (r : Relation) : Option (BitVec 32) → Option (BitVec 32) → Bool
  | none, none => true
  | some a, some b => r.accepts (UInt32.ofBitVec a) (UInt32.ofBitVec b)
  | _, _ => false

/-- `exact` relates two results exactly when they are equal. -/
theorem Relation.relates_exact_iff {x y : Option (BitVec 32)} :
    Relation.exact.relates x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [Relation.relates, Relation.accepts, beq_iff_eq,
    reduceCtorEq, Option.some.injEq, iff_true, iff_false, Bool.false_eq_true]
  constructor
  · exact congrArg UInt32.toBitVec
  · intro h; rw [h]

/-- A relation that a provided one satisfies relates every pair that the provided one relates
(`Relation.satisfies_iff_accepts`). -/
theorem Relation.relates_of_satisfies {r s : Relation} (h : r.satisfies s = true)
    {x y : Option (BitVec 32)} (hr : r.relates x y = true) : s.relates x y = true := by
  match x, y with
  | none, none => rfl
  | some _, some _ => exact (Relation.satisfies_iff_accepts r s).mp h _ _ hr
  | none, some _ | some _, none => simp [Relation.relates] at hr

/-- A relation that `exact` satisfies relates every result to itself. -/
theorem Relation.relates_self {r : Relation} (h : Relation.exact.satisfies r = true)
    (x : Option (BitVec 32)) : r.relates x x = true :=
  Relation.relates_of_satisfies h (Relation.relates_exact_iff.mpr rfl)

/-! ## Open adapters -/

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
  /-- The issues of a function name for this adapter's target: `emit` prints the name
  verbatim, and refuses one with an issue. -/
  nameIssues : String → List Issue
  /-- A name without issue is lower snake case ASCII. -/
  nameIssues_sound : ∀ n, nameIssues n = [] → Target.isLowerSnake n = true
  Ast : Type
  lower : String → Ir.Program → Ast
  eval : Ast → List (BitVec 32) → Option (BitVec 32)
  print : Ast → String
  sound : ∀ name p, legal p = true → ∀ args, eval (lower name p) args = p.eval args
  /-- The relation the adapter offers between the program's result and the AST's. -/
  offers : Relation
  /-- On every legal program, the program's result and the AST's are related by `offers`. -/
  offers_sound : ∀ name p, legal p = true → ∀ args,
    offers.relates (p.eval args) (eval (lower name p) args) = true

/-- The lowering of a legal program with a function name without issue, or the issues: the
program's, followed by the name's. -/
def OpenAdapter.emit (a : OpenAdapter) (name : String) (p : Ir.Program) :
    Except (List a.Issue) a.Ast :=
  if a.legal p then
    if a.nameIssues name = [] then .ok (a.lower name p) else .error (a.nameIssues name)
  else .error (a.issues p ++ a.nameIssues name)

/-- What an open adapter emits is the lowering of the program itself, which is legal. -/
theorem OpenAdapter.emit_eq_lower {a : OpenAdapter} {name : String} {p : Ir.Program}
    {f : a.Ast} (h : a.emit name p = .ok f) : f = a.lower name p ∧ a.legal p = true := by
  unfold OpenAdapter.emit at h
  split at h
  · next hl =>
    split at h
    · cases h
      exact ⟨rfl, hl⟩
    · cases h
  · cases h

/-- What an open adapter emits has a function name without issue. -/
theorem OpenAdapter.emit_name {a : OpenAdapter} {name : String} {p : Ir.Program} {f : a.Ast}
    (h : a.emit name p = .ok f) : a.nameIssues name = [] := by
  unfold OpenAdapter.emit at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- What an open adapter emits has a lower snake case ASCII function name. -/
theorem OpenAdapter.emit_isLowerSnake {a : OpenAdapter} {name : String} {p : Ir.Program}
    {f : a.Ast} (h : a.emit name p = .ok f) : Target.isLowerSnake name = true :=
  a.nameIssues_sound name (OpenAdapter.emit_name h)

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
  · split at h
    · cases h
    · next hn =>
      cases h
      exact hn
  · next hl =>
    cases h
    intro hn
    exact hl ((a.legal_iff p).mpr (List.append_eq_nil_iff.mp hn).1)

/-- A legal program is emitted as its lowering, with a function name without issue. -/
theorem OpenAdapter.emit_of_legal (a : OpenAdapter) (name : String) {p : Ir.Program}
    (h : a.legal p = true) (hn : a.nameIssues name = []) : a.emit name p = .ok (a.lower name p) := by
  simp [OpenAdapter.emit, h, hn]

/-! ## Matching a required relation -/

/-- Why an open adapter rejects a program under a required relation. -/
inductive OpenRejection (Issue : Type) where
  /-- The adapter offers a relation that does not satisfy the required one. -/
  | relationTooWeak (required offered : Relation)
  /-- The program is not legal for the adapter's target. -/
  | issues (issues : List Issue)

/-- The lowering of a legal program if the offered relation satisfies `required`; otherwise the
reason, with both relations, whatever the program. -/
def OpenAdapter.emitFor (a : OpenAdapter) (required : Relation) (name : String)
    (p : Ir.Program) : Except (OpenRejection a.Issue) a.Ast :=
  if a.offers.satisfies required then (a.emit name p).mapError .issues
  else .error (.relationTooWeak required a.offers)

/-- An offered relation that does not satisfy the required one rejects every program, naming
both. -/
theorem OpenAdapter.emitFor_of_not_satisfies (a : OpenAdapter) {required : Relation}
    (h : a.offers.satisfies required = false) (name : String) (p : Ir.Program) :
    a.emitFor required name p = .error (.relationTooWeak required a.offers) := by
  simp [OpenAdapter.emitFor, h]

/-- An offered relation that satisfies the required one decides as `emit` does. -/
theorem OpenAdapter.emitFor_of_satisfies (a : OpenAdapter) {required : Relation}
    (h : a.offers.satisfies required = true) (name : String) (p : Ir.Program) :
    a.emitFor required name p = (a.emit name p).mapError .issues := by
  simp [OpenAdapter.emitFor, h]

/-- What `emitFor` emits is what `emit` emits, and the offered relation satisfies the required
one. -/
theorem OpenAdapter.emitFor_ok {a : OpenAdapter} {required : Relation} {name : String}
    {p : Ir.Program} {f : a.Ast} (h : a.emitFor required name p = .ok f) :
    a.emit name p = .ok f ∧ a.offers.satisfies required = true := by
  unfold OpenAdapter.emitFor at h
  split at h
  · next hs =>
    refine ⟨?_, hs⟩
    cases he : a.emit name p <;> simp [he, Except.mapError] at h
    rw [h]
  · cases h

/-- What `emitFor` emits has a lower snake case ASCII function name. -/
theorem OpenAdapter.emitFor_isLowerSnake {a : OpenAdapter} {required : Relation}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emitFor required name p = .ok f) :
    Target.isLowerSnake name = true :=
  OpenAdapter.emit_isLowerSnake (OpenAdapter.emitFor_ok h).1

/-- What `emitFor` emits and the program have results related by the required relation, on
every list of arguments. -/
theorem OpenAdapter.emitFor_relates {a : OpenAdapter} {required : Relation} {name : String}
    {p : Ir.Program} {f : a.Ast} (h : a.emitFor required name p = .ok f)
    (args : List (BitVec 32)) : required.relates (p.eval args) (a.eval f args) = true := by
  obtain ⟨he, hs⟩ := OpenAdapter.emitFor_ok h
  obtain ⟨rfl, hl⟩ := OpenAdapter.emit_eq_lower he
  exact Relation.relates_of_satisfies hs (a.offers_sound name p hl args)

/-- A rejection of `emitFor` is the relation's, or carries at least one issue. -/
theorem OpenAdapter.emitFor_error {a : OpenAdapter} {required : Relation} {name : String}
    {p : Ir.Program} {e : OpenRejection a.Issue} (h : a.emitFor required name p = .error e) :
    (a.offers.satisfies required = false ∧ e = .relationTooWeak required a.offers) ∨
      ∃ ds, ds ≠ [] ∧ e = .issues ds := by
  unfold OpenAdapter.emitFor at h
  split at h
  · cases he : a.emit name p with
    | ok f => simp [he, Except.mapError] at h
    | error ds =>
      simp only [he, Except.mapError, Except.error.injEq] at h
      exact .inr ⟨ds, OpenAdapter.emit_error_ne_nil he, h.symm⟩
  · next hs =>
    cases h
    exact .inl ⟨by simpa using hs, rfl⟩

/-! ## The Rust and WGSL adapters as open adapters -/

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
  nameIssues := nameIssuesFor a.backend.target
  nameIssues_sound _ h := isLowerSnake_of_nameIssuesFor h
  Ast := a.Ast
  lower := a.lower
  eval := a.eval
  print := a.print
  sound := a.sound
  offers := .exact
  offers_sound name p h args := Relation.relates_exact_iff.mpr (a.sound name p h args).symm

/-- The open adapter emits every AST that the adapter emits, in any environment and under any
requests. One direction only: the open form does not run the declaration check, nor check
unsupported operations, assumptions or requests, so it can emit what the adapter rejects
(`Difference.toOpen_accepts_more`). -/
theorem Adapter.toOpen_emit {a : Adapter} {env : List String} {reqs : List Request}
    {name : String} {p : Ir.Program} {f : a.Ast} (h : a.emit env reqs name p = .ok f) :
    a.toOpen.emit name p = .ok f := by
  obtain ⟨rfl, hl⟩ := Adapter.emit_eq_lower h
  exact OpenAdapter.emit_of_legal a.toOpen name hl (Adapter.emit_name h)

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

/-- The open Rust adapter emits the shared lowering of every checked program, with a
`Target.validName` function name. -/
theorem rustOpenAdapter_emit_checked (name : String) (hn : Target.validName name = true)
    {p : Ir.Program} (h : p.checked = true) :
    rustOpenAdapter.emit name p = .ok (p.toRust name) :=
  Adapter.toOpen_emit (rustAdapter_emit_checked name hn h)

/-- The open WGSL adapter emits the shared lowering of every checked program, with a
`Target.validName` function name. -/
theorem wgslOpenAdapter_emit_checked (name : String) (hn : Target.validName name = true)
    {p : Ir.Program} (h : p.checked = true) :
    wgslOpenAdapter.emit name p = .ok (p.toWgsl name) :=
  Adapter.toOpen_emit (wgslAdapter_emit_checked name hn h)

/-- What the open WGSL adapter emits has no const-expression `+`, `-`, `*` or `/`. -/
theorem wgslOpenAdapter_noConstArith {name : String} {p : Ir.Program} {f : Wgsl.U32FnDef}
    (h : wgslOpenAdapter.emit name p = .ok f) : f.noConstArith = true := by
  obtain ⟨rfl, hl⟩ := OpenAdapter.emit_eq_lower h
  exact Program.toWgsl_noConstArith_of name p (semReady_of_legalFor .wgsl hl)

/-! ## The relation the open adapters offer -/

/-- Every adapter, as an open adapter, offers `exact`. -/
theorem Adapter.toOpen_offers (a : Adapter) : a.toOpen.offers = .exact := rfl

/-- The open Rust and WGSL adapters offer `exact`. -/
theorem openAdapters_offer : rustOpenAdapter.offers = .exact ∧ wgslOpenAdapter.offers = .exact :=
  ⟨rfl, rfl⟩

/-- Under a required relation that `exact` satisfies (`exact` or `upToNaN`), the open Rust and
WGSL adapters emit the shared lowering of every checked program, with a `Target.validName`
function name. -/
theorem openAdapters_emitFor_checked {required : Relation}
    (hr : Relation.exact.satisfies required = true) (name : String)
    (hn : Target.validName name = true) {p : Ir.Program} (h : p.checked = true) :
    rustOpenAdapter.emitFor required name p = .ok (p.toRust name) ∧
      wgslOpenAdapter.emitFor required name p = .ok (p.toWgsl name) := by
  rw [OpenAdapter.emitFor_of_satisfies _ hr, OpenAdapter.emitFor_of_satisfies _ hr,
    rustOpenAdapter_emit_checked name hn h, wgslOpenAdapter_emit_checked name hn h]
  exact ⟨rfl, rfl⟩

/-- Under a required `boundedUlps n`, which `exact` does not satisfy (two equal NaN patterns,
`Relation.exact_nan_not_boundedUlps`), the open Rust and WGSL adapters reject every program,
naming both relations. -/
theorem openAdapters_reject_boundedUlps (n : Nat) (name : String) (p : Ir.Program) :
    rustOpenAdapter.emitFor (.boundedUlps n) name p =
        .error (.relationTooWeak (.boundedUlps n) .exact) ∧
      wgslOpenAdapter.emitFor (.boundedUlps n) name p =
        .error (.relationTooWeak (.boundedUlps n) .exact) :=
  ⟨OpenAdapter.emitFor_of_not_satisfies rustOpenAdapter (by simp [rustOpenAdapter,
      Adapter.toOpen, Relation.satisfies]) name p,
    OpenAdapter.emitFor_of_not_satisfies wgslOpenAdapter (by simp [wgslOpenAdapter,
      Adapter.toOpen, Relation.satisfies]) name p⟩

/-! ## Negative controls of the offered relation -/

namespace Offered

open Difference

/-- The open Rust adapter, offering only `upToNaN`: its obligation follows from equality. -/
def rustUpToNaN : OpenAdapter :=
  { rustOpenAdapter with
    offers := .upToNaN
    offers_sound := fun name p h args => by
      rw [rustOpenAdapter.sound name p h args]
      exact Relation.relates_self rfl _ }

/-- **Weak offer.** Under a required `exact`, the adapter that offers `upToNaN` rejects
`rotl(x, 7) + x` naming both relations, and the open Rust adapter emits it. -/
theorem weak_offer_rejected :
    rustUpToNaN.emitFor .exact "rot_add" rotAdd = .error (.relationTooWeak .exact .upToNaN) ∧
      rustOpenAdapter.emitFor .exact "rot_add" rotAdd = .ok (rotAdd.toRust "rot_add") :=
  ⟨OpenAdapter.emitFor_of_not_satisfies rustUpToNaN rfl _ _,
    (openAdapters_emitFor_checked rfl "rot_add" (by decide) rotAdd_checked).1⟩

/-- `x`, the identity on one parameter. -/
def ident : Program where
  params := ["x"]
  body := []
  result := .var "x"

/-- **False offer of a bounded error.** With the legality, the lowering and the semantics of the
open Rust adapter, the obligation of `boundedUlps n` is false for every `n`: `ident` is legal
and returns the NaN pattern `0x7fc00000` it is given, and no `boundedUlps` relates a NaN. -/
theorem boundedUlps_offer_refuted (n : Nat) :
    ¬ ∀ name p, rustOpenAdapter.legal p = true → ∀ args,
      (Relation.boundedUlps n).relates (p.eval args)
        (rustOpenAdapter.eval (rustOpenAdapter.lower name p) args) = true := by
  intro h
  have hl : rustOpenAdapter.legal ident = true := by decide
  have hv := h "ident" ident hl [0x7fc00000]
  rw [rustOpenAdapter.sound "ident" ident hl, show ident.eval [0x7fc00000] = some 0x7fc00000 by
    decide] at hv
  have := (Relation.exact_nan_not_boundedUlps n).2
  simp only [Relation.relates] at hv
  exact absurd (this.symm.trans hv) (by decide)

/-- **False offer of exactness.** With the WGSL lowering and semantics and Rust's legality, the
obligation of `exact` is false: `x` rotated by `0` is legal for Rust, and its WGSL lowering gives
no value on `1` where the program gives `1` (`Negative.wgsl_rotation_zero_refuted`). -/
theorem wgsl_exact_under_rust_refuted :
    ¬ ∀ name p, Program.legalFor .rust p = true → ∀ args,
      Relation.exact.relates (p.eval args) ((p.toWgsl name).eval args) = true := by
  intro h
  have hv := Relation.relates_exact_iff.mp (h "rotl_zero" rotlZero (by decide) [1])
  obtain ⟨_, hw, hp⟩ := Negative.wgsl_rotation_zero_refuted
  rw [hw, hp] at hv
  cases hv

end Offered

/-! ## The difference programs through the open adapters -/

namespace Difference

/-- `x` rotated by `0`: emitted by the open Rust adapter, rejected by the open WGSL adapter with
the single issue of the rotation's emulation. -/
theorem rotlZero_open :
    rustOpenAdapter.emit "rotl_zero" rotlZero = .ok (rotlZero.toRust "rotl_zero") ∧
      wgslOpenAdapter.emit "rotl_zero" rotlZero = .error [⟨.rotl, .wgslRotationEmulation⟩] := by
  refine ⟨OpenAdapter.emit_of_legal rustOpenAdapter _ (by decide) (by decide), ?_⟩
  rw [OpenAdapter.emit, if_neg (by decide)]
  exact congrArg Except.error (show Program.issuesFor .wgsl rotlZero ++
    nameIssuesFor .wgsl "rotl_zero" =
    ([⟨.rotl, .wgslRotationEmulation⟩] : List Evidentc.Backend.Issue) by decide)

/-- `x < 0 ? x : 1`: emitted by the open WGSL adapter, rejected by the open Rust adapter with the
single issue of the lint. -/
theorem uselessComparison_open :
    wgslOpenAdapter.emit "useless_comparison" uselessComparison =
        .ok (uselessComparison.toWgsl "useless_comparison") ∧
      rustOpenAdapter.emit "useless_comparison" uselessComparison =
        .error [⟨.select, .rustUselessComparison⟩] := by
  refine ⟨OpenAdapter.emit_of_legal wgslOpenAdapter _ (by decide) (by decide), ?_⟩
  rw [OpenAdapter.emit, if_neg (by decide)]
  exact congrArg Except.error (show Program.issuesFor .rust uselessComparison ++
    nameIssuesFor .rust "useless_comparison" =
    ([⟨.select, .rustUselessComparison⟩] : List Evidentc.Backend.Issue) by decide)

/-- `x << 40`, valid for the IR, is rejected by both open adapters with the amount bound. -/
theorem shiftFar_open_rejected :
    rustOpenAdapter.emit "shift_far" shiftFar = .error [⟨.shl, .shiftAmountRange⟩] ∧
      wgslOpenAdapter.emit "shift_far" shiftFar = .error [⟨.shl, .shiftAmountRange⟩] := by
  refine ⟨?_, ?_⟩
  · rw [OpenAdapter.emit, if_neg (by decide)]
    exact congrArg Except.error (show Program.issuesFor .rust shiftFar ++
      nameIssuesFor .rust "shift_far" =
      ([⟨.shl, .shiftAmountRange⟩] : List Evidentc.Backend.Issue) by decide)
  · rw [OpenAdapter.emit, if_neg (by decide)]
    exact congrArg Except.error (show Program.issuesFor .wgsl shiftFar ++
      nameIssuesFor .wgsl "shift_far" =
      ([⟨.shl, .shiftAmountRange⟩] : List Evidentc.Backend.Issue) by decide)

/-- The WGSL adapter over the WGSL backend without rotation. -/
def wgslNoRotationAdapter : Adapter := { wgslAdapter with backend := wgslBackend.without .rotl }

/-- `Adapter.toOpen_emit` has no converse: the WGSL adapter without rotation rejects
`rotl(x, 7) + x` with the diagnostic `unsupported`, and its open form, which checks only WGSL's
legality, emits the shared lowering. -/
theorem toOpen_accepts_more :
    (∃ ds, wgslNoRotationAdapter.emit wgslAssumptions [] "rot_add" rotAdd = .error ds ∧
        Diagnostic.unsupported .wgsl .rotl ∈ ds) ∧
      wgslNoRotationAdapter.toOpen.emit "rot_add" rotAdd = .ok (rotAdd.toWgsl "rot_add") := by
  refine ⟨?_, OpenAdapter.emit_of_legal _ _ (by decide) (by decide)⟩
  obtain ⟨ds, h, hm⟩ := legalize_without_rejects wgslBackend .rotl wgslAssumptions [] rotAdd
    (by decide)
  exact ⟨ds, (Adapter.emit_error (by decide)).mpr h, hm⟩

end Difference


/-! ## Refused function names

The adapters print the function name verbatim. `Adapter.emit` refuses a name with an issue for
its target with `nameDiagnostics`, and the open adapters with their `nameIssues`
(`nameIssuesFor` for `Adapter.toOpen`). Checked by the kernel, on a checked program: a name
that would end the function and start another, the empty name, two keywords and a name with
upper case letters are refused, and with a valid name the shared lowering is emitted. -/

namespace NameTest

/-- `x + 8`. -/
private def incr8 : Ir.Program := ⟨["x"], [], .add (.var "x") (.lit 8)⟩

example : ["f(x: u32) -> u32 { 0 }\npub fn g", "", "fn", "loop", "CamelCase"].all (fun n =>
    (match rustAdapter.emit rustAssumptions [] n incr8 with
      | .error ds => ds == nameDiagnostics .rust n && !ds.isEmpty
      | .ok _ => false) &&
    (match wgslAdapter.emit wgslAssumptions [] n incr8 with
      | .error ds => ds == nameDiagnostics .wgsl n && !ds.isEmpty
      | .ok _ => false) &&
    (match rustOpenAdapter.emit n incr8 with
      | .error is => @BEq.beq (List Issue) _ is (nameIssuesFor .rust n) && !is.isEmpty
      | .ok _ => false) &&
    (match wgslOpenAdapter.emit n incr8 with
      | .error is => @BEq.beq (List Issue) _ is (nameIssuesFor .wgsl n) && !is.isEmpty
      | .ok _ => false) &&
    (match rustOpenAdapter.emitFor .exact n incr8 with
      | .error (.issues is) => @BEq.beq (List Issue) _ is (nameIssuesFor .rust n) && !is.isEmpty
      | _ => false)) = true := by
  decide +kernel
example : rustAdapter.emit rustAssumptions [] "inc" incr8 = .ok (incr8.toRust "inc") := rfl
example : wgslAdapter.emit wgslAssumptions [] "inc" incr8 = .ok (incr8.toWgsl "inc") := rfl
example : rustOpenAdapter.emit "inc" incr8 = .ok (incr8.toRust "inc") := rfl
example : wgslOpenAdapter.emitFor .exact "inc" incr8 = .ok (incr8.toWgsl "inc") := rfl

-- A program with an issue and a name with one: both are reported, the program's first.
example : (match wgslAdapter.emit wgslAssumptions [] "Bad" Difference.rotlZero with
      | .error ds => ds == [.illegal .wgsl ⟨.rotl, .wgslRotationEmulation⟩,
          .invalidIr ⟨.names, .nameNotLowerSnake⟩]
      | .ok _ => false) &&
    (match wgslOpenAdapter.emit "Bad" Difference.rotlZero with
      | .error is => @BEq.beq (List Issue) _ is
          [⟨.rotl, .wgslRotationEmulation⟩, ⟨.names, .nameNotLowerSnake⟩]
      | .ok _ => false) = true := by
  decide +kernel

end NameTest

end Evidentc.Backend

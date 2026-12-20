import Evidentc.Backend.Split

/-!
# Capabilities, legalization and diagnostics

A `Backend` declares, for each operation of the `u32` program family (`Op`), a `Capability`:
how the target realizes it (`Level`: native, emulated, library-backed, conditional,
unsupported), the semantic relation to the IR (`Relation`), the reasons that condition the
support (its prerequisites, as `Reason` codes), the assurance of the relation (`Assurance`:
none, assumed, tested, proven) and its evidence (theorem names or checks), and the named target
assumptions it relies on. Availability (the level) and assurance are separate fields, so a
supported operation can still be rejected for a request that needs more assurance.

`legalize` takes a backend, the assumptions the environment grants, the requests of a caller
and a program. It returns either the program with a proof that it is legal for the backend's
target (`LegalProgram`), or a non-empty list of `Diagnostic`s, each naming the operation and the
reason: an IR issue, a target issue, an unsupported operation, a relation or an assurance below
what a request requires (with both levels), a missing assumption, or a false declaration (a
capability that omits a prerequisite of the target's legality). There is no fallback: a
program is never lowered under another target's rules, and a request is never weakened.

Theorems:

* `Relation.satisfies_iff_accepts`: a provided relation satisfies a required one exactly when
  every pair of binary32 results it accepts, the required one accepts (`Relation.accepts`).
  `Relation.exact_nan_not_boundedUlps`: `exact` accepts two equal NaNs, which no `boundedUlps`
  accepts, so `exact` does not satisfy `boundedUlps`.
* `Relation.boundedUlps_accepts_inf`, `Relation.boundedUlps_maxFinite_inf`: infinities are
  ordinary points of the ordered line that `boundedUlps` measures on. `(+∞, +∞)` is accepted at
  every `n`, and the largest finite value with `+∞` at every `n ≥ 1`, so `boundedUlps` does not
  imply a finite result: a requirement that needs one states finiteness (`F32.isFinite`)
  separately. `Relation.boundedUlps_finite_of_margin`: where the expected result is more than
  `n` steps inside both infinities (`F32.isFinite_iff_key`), acceptance implies a finite
  observed result. The converse is not stated.
* `legalize_ok`: acceptance implies `Program.legalFor`, that is `Program.irValid` and the
  target's legality (`Program.legalFor_rust`, `Program.legalFor_wgsl`).
* `legalize_error_ne_nil`: a rejection carries at least one diagnostic.
* `legalize_rejects_assurance`, `legalize_rejects_relation`: a request that needs more
  assurance, or a stronger relation, than the backend declares is rejected with a diagnostic
  that names the required and the available level.
* `legalize_rejects_missing_assumption`: an operation of the program whose capability relies on
  an assumption the environment does not grant is rejected with a diagnostic that names it.
* `legalize_without_rejects`, `legalize_without_eq`: a partial backend (`Backend.without`)
  rejects every program that uses the missing operation, and decides every other request as
  the full backend does, so a program accepted by the full backend that does not use the
  operation is accepted with the same result.
* `consistent_prerequisites`: when the backend's declarations pass the declaration check, every
  issue of every program that applies to the target is a declared prerequisite of its
  operation (`Expr.issues_table`, `Program.issues_table` give the table of reasons).
-/

namespace Evidentc.Backend

open Evidentc Evidentc.Ir

/-! ## Vocabulary -/

/-- How a target realizes an operation. -/
inductive Level where
  /-- An operator or method of the target with the operation's meaning. -/
  | native
  /-- A composition of other target operations (WGSL's rotation as two shifts and an xor). -/
  | emulated
  /-- A call into a library that is not part of the target language. -/
  | libraryBacked
  /-- Native, but only where a prerequisite that is not decided by the operation alone holds
  (a shift by an expression whose amount is shown to be below `32`). -/
  | conditional
  /-- Not realized: a program that uses it is rejected. -/
  | unsupported
  deriving DecidableEq, Repr

/-- The relation between the target's result and the IR's. On binary32 results, `accepts`
gives the pairs of bit patterns each relation accepts. -/
inductive Relation where
  /-- The same value on every input where the prerequisites hold: the same bits. -/
  | exact
  /-- The same value, except that any NaN may stand for any NaN (floating point). -/
  | upToNaN
  /-- Neither result is a NaN, and they are at most `n` units in the last place apart
  (floating point; `+0` and `-0` are `0` apart). An infinity is a point like any other, one
  unit beyond the largest finite magnitude: the relation does not say that a result is finite
  (`Relation.boundedUlps_accepts_inf`). -/
  | boundedUlps (n : Nat)
  deriving DecidableEq, Repr

/-! The binary32 vocabulary of `Relation.accepts`: the same definitions as the comparator
contracts of tests/conformance-harness (`isNaN`, `key`, `ulpDist`), repeated here so that
the library does not depend on that suite. -/
namespace F32

/-- The bit pattern is a binary32 NaN: exponent field all ones, nonzero trailing significand. -/
def isNaN (w : UInt32) : Bool := (w &&& 0x7fffffff) > 0x7f800000

/-- The position of a pattern on the ordered line of binary32 values (`2^31` for both zeros).
Meaningful for patterns that are not NaNs. -/
def key (w : UInt32) : Nat :=
  if w >>> 31 == 1 then 2 ^ 31 - (w &&& 0x7fffffff).toNat else 2 ^ 31 + w.toNat

/-- The number of steps between two patterns on that line. -/
def ulpDist (a b : UInt32) : Nat :=
  if key a ≤ key b then key b - key a else key a - key b

/-- The largest distance between two patterns that are not NaNs (from `-∞` to `+∞`). A
tolerance of at least this accepts every pair of non-NaN patterns. -/
def maxUlps : Nat := 2 * 0x7f800000

/-- The bit pattern is a finite binary32 value: neither a NaN nor an infinity (the exponent
field is not all ones), as `Evident.Numerics.Binary32.isFinite` on the same bits
(`isFinite_eq_binary32`). `boundedUlps` does not imply it:
`Relation.boundedUlps_accepts_inf`. -/
def isFinite (w : UInt32) : Bool := (w &&& 0x7fffffff) < 0x7f800000

end F32

/-- The pairs of binary32 results (expected, observed) that the relation accepts.

`boundedUlps n` measures the distance on the ordered line of `F32.key`, of which `-∞`
(`0xff800000`) and `+∞` (`0x7f800000`) are the two end points of the patterns that are not
NaNs, one step beyond the largest finite magnitude. They are ordinary points of that line:
`(+∞, +∞)` and `(-∞, -∞)` are accepted
at every `n` (`Relation.boundedUlps_accepts_inf`), and so is the largest finite value with `+∞`
at every `n ≥ 1` (`Relation.boundedUlps_maxFinite_inf`). A finite expected result therefore
does not make the observed one finite, and a requirement that needs a finite result states
finiteness (`F32.isFinite`) separately. Where the expected result is more than `n` steps inside
both infinities, acceptance implies a finite observed result
(`Relation.boundedUlps_finite_of_margin`). -/
def Relation.accepts : Relation → UInt32 → UInt32 → Bool
  | .exact, a, b => a == b
  | .upToNaN, a, b => if F32.isNaN a || F32.isNaN b then F32.isNaN a && F32.isNaN b else a == b
  | .boundedUlps n, a, b => !F32.isNaN a && !F32.isNaN b && decide (F32.ulpDist a b ≤ n)

/-- The provided relation is at least as strong as the required one: every pair it accepts, the
required one accepts too (`Relation.satisfies_iff_accepts`). `exact` does not satisfy
`boundedUlps`, which rejects a NaN that `exact` accepts; `boundedUlps n` satisfies neither
`exact` nor `upToNaN`, which tell `+0` from `-0`. -/
def Relation.satisfies : Relation → Relation → Bool
  | .exact, .exact | .exact, .upToNaN => true
  | .upToNaN, .upToNaN => true
  | .boundedUlps n, .boundedUlps m => decide (n ≤ m ∨ F32.maxUlps ≤ m)
  | _, _ => false

/-- How the relation is known. -/
inductive Assurance where
  | none
  | assumed
  | tested
  | proven
  deriving DecidableEq, Repr

/-- The order of assurances: `none < assumed < tested < proven`. -/
def Assurance.rank : Assurance → Nat
  | .none => 0
  | .assumed => 1
  | .tested => 2
  | .proven => 3

/-- What a backend declares for one operation. -/
structure Capability where
  level : Level
  relation : Relation
  /-- The reasons that condition the support: a program meets them or is rejected. -/
  prerequisites : List Reason
  assurance : Assurance
  /-- Theorem names or checks that support the relation. -/
  evidence : List String
  /-- The names of the target assumptions the relation relies on. -/
  assumptions : List String
  deriving Repr

/-- The capability of an operation that a backend does not realize. -/
def Capability.unsupported : Capability :=
  ⟨.unsupported, .exact, [], .none, [], []⟩

/-- A backend: a target, the identity of its toolchain, and a capability per operation. -/
structure Backend where
  target : Target
  toolchain : String
  support : Op → Capability

/-- The backend with one operation removed. -/
def Backend.without (b : Backend) (op : Op) : Backend :=
  { b with support := fun o => if o = op then Capability.unsupported else b.support o }

/-- What a caller requires of one operation. -/
structure Request where
  op : Op
  relation : Relation
  assurance : Assurance
  deriving Repr

/-- Why a program or a request is rejected. -/
inductive Diagnostic where
  /-- An issue of every target (`Scope.ir`): the program is outside the IR's portable domain. -/
  | invalidIr (issue : Issue)
  /-- An issue of the target's own legality. -/
  | illegal (target : Target) (issue : Issue)
  /-- The program or a request uses an operation the backend does not realize. -/
  | unsupported (target : Target) (op : Op)
  /-- A request requires a stronger relation than the backend declares. -/
  | relationTooWeak (op : Op) (required available : Relation)
  /-- A request requires more assurance than the backend declares. -/
  | assuranceTooLow (op : Op) (required available : Assurance)
  /-- A capability that the program uses relies on an assumption the environment does not
  grant. -/
  | missingAssumption (op : Op) (assumption : String)
  /-- A capability omits a reason that the target's legality raises for its operation. -/
  | falseDeclaration (op : Op) (reason : Reason)
  /-- A capability lists a prerequisite that does not apply to the target or that the table
  `opReasons` does not raise for its operation (`Backend.extraDiagnostics`). -/
  | extraDeclaration (op : Op) (reason : Reason)
  deriving DecidableEq, Repr

/-! ## Which operations a program uses, and which reasons each operation can raise -/

/-- Every operation. -/
def allOps : List Op :=
  [.xor, .and, .or, .not, .shl, .shr, .add, .sub, .mul, .rotl, .rem, .div, .shlBy, .shrBy,
    .select, .loop, .names, .bindings, .results, .state]

theorem mem_allOps (op : Op) : op ∈ allOps := by
  cases op <;> simp [allOps]

/-- The operations of an expression. -/
def Expr.ops : Ir.Expr → List Op
  | .var _ | .lit _ => []
  | .xor a b => .xor :: (Expr.ops a ++ Expr.ops b)
  | .and a b => .and :: (Expr.ops a ++ Expr.ops b)
  | .or a b => .or :: (Expr.ops a ++ Expr.ops b)
  | .not a => .not :: Expr.ops a
  | .shl a _ => .shl :: Expr.ops a
  | .shr a _ => .shr :: Expr.ops a
  | .add a b => .add :: (Expr.ops a ++ Expr.ops b)
  | .sub a b => .sub :: (Expr.ops a ++ Expr.ops b)
  | .mul a b => .mul :: (Expr.ops a ++ Expr.ops b)
  | .rotl a _ => .rotl :: Expr.ops a
  | .rem a b => .rem :: (Expr.ops a ++ Expr.ops b)
  | .div a b => .div :: (Expr.ops a ++ Expr.ops b)
  | .shlBy a b => .shlBy :: (Expr.ops a ++ Expr.ops b)
  | .shrBy a b => .shrBy :: (Expr.ops a ++ Expr.ops b)
  | .select _ a b t f => .select :: (Expr.ops a ++ Expr.ops b ++ Expr.ops t ++ Expr.ops f)

mutual
/-- The operations of a statement. -/
def Stmt.ops : Ir.Stmt → List Op
  | .decl _ e | .assign _ e => Expr.ops e
  | .loop _ _ body => .loop :: stmtsOps body

/-- The operations of statements. -/
def stmtsOps : List Ir.Stmt → List Op
  | [] => []
  | s :: ss => Stmt.ops s ++ stmtsOps ss
end

/-- The operations of a program: those of its body and result, and its names and bindings. -/
def Program.ops (p : Ir.Program) : List Op :=
  .names :: .bindings :: (stmtsOps p.body ++ Expr.ops p.result)

/-- The reasons that `Program.issues` can raise for each operation. -/
def opReasons : Op → List Reason
  | .xor | .and | .or | .not => []
  | .shl | .shr => [.shiftAmountRange, .wgslConstShift]
  | .add | .sub | .mul => [.rustUntypedReceiver, .wgslConstArith]
  | .rotl => [.rotationAmountRange, .wgslRotationEmulation, .rustUntypedReceiver, .wgslConstShift]
  | .rem => [.divisorNotNonZero]
  | .div => [.divisorNotNonZero, .wgslConstArith]
  | .shlBy | .shrBy => [.shiftByAmountRange, .wgslConstShift]
  | .select => [.rustUselessComparison]
  | .loop => [.loopCountRange, .wgslLoopRedeclaresCounter]
  | .names => [.nameNotLowerSnake, .rustKeyword, .wgslReservedName, .nameOutOfScope]
  | .bindings => [.rustUnusedValue, .wgslRedeclaration]
  | .results => [.wgslEmptyArray]
  | .state => [.stateArity, .stateNameCaptured, .nameNotLowerSnake, .rustKeyword,
      .wgslReservedName]

/-- Every reason of the list is in the table of its operation. -/
def inTable (l : List Issue) : Bool := l.all fun i => (opReasons i.op).contains i.reason

@[simp] theorem inTable_append (l₁ l₂ : List Issue) :
    inTable (l₁ ++ l₂) = (inTable l₁ && inTable l₂) := List.all_append

@[simp] theorem inTable_nil : inTable [] = true := rfl

@[simp] theorem inTable_cons (i : Issue) (l : List Issue) :
    inTable (i :: l) = ((opReasons i.op).contains i.reason && inTable l) := rfl

@[simp] theorem inTable_need (c : Bool) (is : List Issue) :
    inTable (need c is) = (c || inTable is) := by
  cases c <;> rfl

/-- The simp set that evaluates `inTable` on the issue lists. -/
macro "table_simp" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Expr.issues, Stmt.issues, stmtsIssues,
    Program.issues, nameIssues, inTable_append, inTable_need, inTable_cons, inTable_nil,
    opReasons, Bool.or_true, Bool.and_true, Bool.true_and, Bool.and_self])

theorem Expr.issues_table : ∀ e : Ir.Expr, inTable (Expr.issues e) = true
  | .var _ | .lit _ => rfl
  | .xor a b | .and a b | .or a b | .add a b | .sub a b | .mul a b | .rem a b | .div a b
  | .shlBy a b | .shrBy a b => by
    have := Expr.issues_table a
    have := Expr.issues_table b
    table_simp
    simp [*]
  | .not a | .shl a _ | .shr a _ | .rotl a _ => by
    have := Expr.issues_table a
    table_simp
    simp [*]
  | .select _ a b t f => by
    have := Expr.issues_table a
    have := Expr.issues_table b
    have := Expr.issues_table t
    have := Expr.issues_table f
    table_simp
    simp [*]

mutual
theorem Stmt.issues_table : ∀ s : Ir.Stmt, inTable (Stmt.issues s) = true
  | .decl _ e | .assign _ e => Expr.issues_table e
  | .loop _ _ body => by
    have := stmtsIssues_table body
    table_simp
    simp [*]

theorem stmtsIssues_table : ∀ ss : List Ir.Stmt, inTable (stmtsIssues ss) = true
  | [] => rfl
  | s :: ss => by
    have := Stmt.issues_table s
    have := stmtsIssues_table ss
    table_simp
    simp [*]
end

/-- Every issue of every program has a reason that `opReasons` lists for its operation. -/
theorem Program.issues_table (p : Ir.Program) : inTable (Program.issues p) = true := by
  have := stmtsIssues_table p.body
  have := Expr.issues_table p.result
  table_simp
  simp [*]

/-! ## Legalization -/

/-- A program with a proof that it is legal for `t`. -/
def LegalProgram (t : Target) : Type := { p : Ir.Program // Program.legalFor t p = true }

/-- The declarations of the backend that omit a reason of its target: for every operation
that it does not declare unsupported, every reason of `opReasons` that applies to the target
must be a prerequisite. -/
def Backend.declarationDiagnostics (b : Backend) : List Diagnostic :=
  allOps.flatMap fun op =>
    if (b.support op).level = .unsupported then []
    else (opReasons op).filterMap fun r =>
      if r.appliesTo b.target && !(b.support op).prerequisites.contains r then
        some (.falseDeclaration op r)
      else none

/-- The issues of the program that apply to the target. -/
def issueDiagnostics (t : Target) (p : Ir.Program) : List Diagnostic :=
  (Program.issues p).filterMap fun i =>
    if i.reason.scope.is .ir then some (.invalidIr i)
    else if i.reason.appliesTo t then some (.illegal t i) else none

/-- The issues of a function name for `t` (`nameIssuesFor`), sorted as `issueDiagnostics` sorts
those of a program. -/
def nameDiagnostics (t : Target) (name : String) : List Diagnostic :=
  (nameIssuesFor t name).map fun i => if i.reason.scope.is .ir then .invalidIr i else .illegal t i

/-- For an operation that the program uses: unsupported, or a missing assumption. -/
def opDiagnostics (b : Backend) (env : List String) (op : Op) : List Diagnostic :=
  (if (b.support op).level = .unsupported then [.unsupported b.target op] else []) ++
    ((b.support op).assumptions.filter (!env.contains ·)).map (.missingAssumption op)

/-- For a request: unsupported, too weak a relation, too little assurance. -/
def requestDiagnostics (b : Backend) (r : Request) : List Diagnostic :=
  let c := b.support r.op
  (if c.level = .unsupported then [.unsupported b.target r.op] else []) ++
    (if c.relation.satisfies r.relation then [] else [.relationTooWeak r.op r.relation c.relation]) ++
    (if r.assurance.rank ≤ c.assurance.rank then [] else
      [.assuranceTooLow r.op r.assurance c.assurance])

/-- Every diagnostic of the backend, the environment, the requests and the program. -/
def diagnostics (b : Backend) (env : List String) (reqs : List Request) (p : Ir.Program) :
    List Diagnostic :=
  b.declarationDiagnostics ++ issueDiagnostics b.target p ++
    (Program.ops p).flatMap (opDiagnostics b env) ++ reqs.flatMap (requestDiagnostics b)

/-- The program as a legal program of the backend's target, or every diagnostic. -/
def legalize (b : Backend) (env : List String) (reqs : List Request) (p : Ir.Program) :
    Except (List Diagnostic) (LegalProgram b.target) :=
  if h : Program.legalFor b.target p = true then
    if diagnostics b env reqs p = [] then .ok ⟨p, h⟩ else .error (diagnostics b env reqs p)
  else .error (diagnostics b env reqs p)

/-! ## Theorems about `legalize` -/

/-- **H3, acceptance.** What `legalize` accepts is the program itself, legal for the target,
and no diagnostic was raised. -/
theorem legalize_ok {b : Backend} {env : List String} {reqs : List Request} {p : Ir.Program}
    {q : LegalProgram b.target} (h : legalize b env reqs p = .ok q) :
    q.1 = p ∧ Program.legalFor b.target p = true ∧ diagnostics b env reqs p = [] := by
  unfold legalize at h
  split at h
  · next hl =>
    split at h
    · next hd =>
      cases h
      exact ⟨rfl, hl, hd⟩
    · cases h
  · cases h

/-- `legalize` accepts exactly the legal programs without diagnostics. -/
theorem legalize_isOk_iff (b : Backend) (env : List String) (reqs : List Request) (p : Ir.Program) :
    (∃ q, legalize b env reqs p = .ok q) ↔
      Program.legalFor b.target p = true ∧ diagnostics b env reqs p = [] := by
  constructor
  · intro ⟨q, h⟩
    exact (legalize_ok h).2
  · intro ⟨hl, hd⟩
    refine ⟨⟨p, hl⟩, ?_⟩
    simp [legalize, hl, hd]

/-- An issue that applies to the target gives a diagnostic. -/
theorem issueDiagnostics_ne_nil {t : Target} {p : Ir.Program}
    (h : Program.legalFor t p = false) : issueDiagnostics t p ≠ [] := by
  have hc : ¬ ∀ i ∈ Program.issues p, i.reason.appliesTo t = false := by
    intro hall
    have := (clearOf_iff (·.appliesTo t) (Program.issues p)).mpr hall
    simp only [Program.legalFor] at h
    rw [h] at this
    cases this
  have : ∃ i ∈ Program.issues p, i.reason.appliesTo t = true :=
    Classical.byContradiction fun hn => hc fun i hi => by
      cases hr : i.reason.appliesTo t
      · rfl
      · exact absurd ⟨i, hi, hr⟩ hn
  obtain ⟨i, hi, hr⟩ := this
  intro hnil
  have hm : (if i.reason.scope.is .ir then some (Diagnostic.invalidIr i)
      else if i.reason.appliesTo t then some (Diagnostic.illegal t i) else none).isSome := by
    split
    · rfl
    · simp [hr]
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hm
  have : d ∈ issueDiagnostics t p := List.mem_filterMap.mpr ⟨i, hi, hd⟩
  rw [hnil] at this
  cases this

/-- A rejection always carries a diagnostic. -/
theorem legalize_error_ne_nil {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {ds : List Diagnostic} (h : legalize b env reqs p = .error ds) : ds ≠ [] := by
  unfold legalize at h
  split at h
  · split at h
    · cases h
    · next hd => cases h; exact hd
  · next hl =>
    cases h
    have := issueDiagnostics_ne_nil (Bool.eq_false_iff.mpr hl)
    intro hnil
    simp only [diagnostics, List.append_eq_nil_iff] at hnil
    exact this hnil.1.1.2

/-- If a diagnostic is raised, `legalize` rejects with it. -/
theorem legalize_rejects_of_mem {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {d : Diagnostic} (hd : d ∈ diagnostics b env reqs p) :
    ∃ ds, legalize b env reqs p = .error ds ∧ d ∈ ds := by
  refine ⟨diagnostics b env reqs p, ?_, hd⟩
  have hne : diagnostics b env reqs p ≠ [] := by
    intro h; rw [h] at hd; cases hd
  unfold legalize
  split <;> simp [hne]

/-- **H3, assurance.** A request that requires more assurance than the backend declares for its
operation is rejected, with a diagnostic naming the required and the available assurance. -/
theorem legalize_rejects_assurance {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {r : Request} (hr : r ∈ reqs)
    (hlt : (b.support r.op).assurance.rank < r.assurance.rank) :
    ∃ ds, legalize b env reqs p = .error ds ∧
      Diagnostic.assuranceTooLow r.op r.assurance (b.support r.op).assurance ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, List.mem_append, List.mem_flatMap]
  refine Or.inr ⟨r, hr, ?_⟩
  simp [requestDiagnostics, Nat.not_le.mpr hlt]

/-- **H3, relation.** A request that requires a stronger relation than the backend declares is
rejected, with a diagnostic naming both. -/
theorem legalize_rejects_relation {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {r : Request} (hr : r ∈ reqs)
    (hw : (b.support r.op).relation.satisfies r.relation = false) :
    ∃ ds, legalize b env reqs p = .error ds ∧
      Diagnostic.relationTooWeak r.op r.relation (b.support r.op).relation ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, List.mem_append, List.mem_flatMap]
  refine Or.inr ⟨r, hr, ?_⟩
  simp [requestDiagnostics, hw]

/-- **Missing assumption.** An operation of the program whose capability relies on an
assumption that the environment does not grant is rejected, with a diagnostic naming it. -/
theorem legalize_rejects_missing_assumption {b : Backend} {env : List String}
    {reqs : List Request} {p : Ir.Program} {op : Op} {a : String} (hop : op ∈ Program.ops p)
    (ha : a ∈ (b.support op).assumptions) (hn : a ∉ env) :
    ∃ ds, legalize b env reqs p = .error ds ∧ Diagnostic.missingAssumption op a ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, List.mem_append, List.mem_flatMap]
  refine Or.inl (Or.inr ⟨op, hop, ?_⟩)
  simp [opDiagnostics, ha, hn]

/-- **H3, partial backend.** A backend without an operation rejects every program that uses it,
with the diagnostic `unsupported`. -/
theorem legalize_without_rejects (b : Backend) (op : Op) (env : List String)
    (reqs : List Request) (p : Ir.Program) (hop : op ∈ Program.ops p) :
    ∃ ds, legalize (b.without op) env reqs p = .error ds ∧
      Diagnostic.unsupported b.target op ∈ ds := by
  apply legalize_rejects_of_mem
  simp only [diagnostics, List.mem_append, List.mem_flatMap]
  refine Or.inl (Or.inr ⟨op, hop, ?_⟩)
  simp [opDiagnostics, Backend.without, Capability.unsupported]

theorem flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons]
    rw [h x (List.mem_cons_self), flatMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Removing an operation changes no declaration diagnostic of the other operations, and adds
none: the removed one is declared unsupported, which the declaration check does not inspect. -/
theorem declarationDiagnostics_without (b : Backend) (op : Op)
    (h : b.declarationDiagnostics = []) : (b.without op).declarationDiagnostics = [] := by
  simp only [Backend.declarationDiagnostics, List.flatMap_eq_nil_iff] at h ⊢
  intro o ho
  by_cases hoo : o = op
  · simp [Backend.without, hoo, Capability.unsupported]
  · have := h o ho
    simpa [Backend.without, hoo] using this

/-- **H3, partial backend.** For a backend whose declarations pass the declaration check, the
backend without `op` decides every program that does not use `op`, under requests that do not
name `op`, exactly as the full backend does: same acceptance, same legal program, same
diagnostics. -/
theorem legalize_without_eq (b : Backend) (op : Op) (env : List String) (reqs : List Request)
    (p : Ir.Program) (hb : b.declarationDiagnostics = []) (hop : op ∉ Program.ops p)
    (hreq : ∀ r ∈ reqs, r.op ≠ op) :
    legalize (b.without op) env reqs p = legalize b env reqs p := by
  have hd : diagnostics (b.without op) env reqs p = diagnostics b env reqs p := by
    simp only [diagnostics, declarationDiagnostics_without b op hb, hb]
    have h₁ : (Program.ops p).flatMap (opDiagnostics (b.without op) env) =
        (Program.ops p).flatMap (opDiagnostics b env) := by
      apply flatMap_congr
      intro o ho
      have : o ≠ op := fun e => hop (e ▸ ho)
      simp [opDiagnostics, Backend.without, this]
    have h₂ : reqs.flatMap (requestDiagnostics (b.without op)) =
        reqs.flatMap (requestDiagnostics b) := by
      apply flatMap_congr
      intro r hr
      simp [requestDiagnostics, Backend.without, hreq r hr]
    rw [h₁, h₂]
    rfl
  unfold legalize
  simp only [hd]
  rfl

/-- A program accepted by a consistent full backend that does not use `op` is accepted by the
backend without `op`, with the same result. -/
theorem legalize_without_ok (b : Backend) (op : Op) (env : List String) (reqs : List Request)
    (p : Ir.Program) (hb : b.declarationDiagnostics = []) (hop : op ∉ Program.ops p)
    (hreq : ∀ r ∈ reqs, r.op ≠ op) (q : LegalProgram b.target)
    (h : legalize b env reqs p = .ok q) : legalize (b.without op) env reqs p = .ok q := by
  rw [legalize_without_eq b op env reqs p hb hop hreq, h]
  -- The two `Except.ok q` differ in their implicit `(b.without op).target` and `b.target`,
  -- equal only once `Backend.without` unfolds, which the reducible `rfl` of `rw` does not do.
  exact rfl

/-- **False declarations.** When the declaration check passes, every issue of every program
that applies to the target is a declared prerequisite of its operation, unless the operation
is declared unsupported. -/
theorem consistent_prerequisites (b : Backend) (hb : b.declarationDiagnostics = [])
    (p : Ir.Program) (i : Issue) (hi : i ∈ Program.issues p)
    (ht : i.reason.appliesTo b.target = true) :
    (b.support i.op).level = .unsupported ∨ i.reason ∈ (b.support i.op).prerequisites := by
  have htab : (opReasons i.op).contains i.reason = true := by
    have := Program.issues_table p
    simp only [inTable, List.all_eq_true] at this
    exact this i hi
  by_cases hl : (b.support i.op).level = .unsupported
  · exact Or.inl hl
  · refine Or.inr (Classical.byContradiction fun hn => ?_)
    simp only [Backend.declarationDiagnostics, List.flatMap_eq_nil_iff] at hb
    have := hb i.op (mem_allOps _)
    rw [if_neg hl, List.filterMap_eq_nil_iff] at this
    have hr := this i.reason (List.elem_iff.mp htab)
    simp [ht, hn] at hr

/-! ## Relations as sets of accepted pairs -/

namespace F32

theorem toNat_mask (w : UInt32) : (w &&& 0x7fffffff).toNat = w.toNat % 2 ^ 31 := by
  rw [UInt32.toNat_and, show (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem isNaN_eq (w : UInt32) : isNaN w = decide (0x7f800000 < w.toNat % 2 ^ 31) := by
  unfold isNaN
  rw [← toNat_mask]
  exact Bool.eq_iff_iff.mpr (by simp [UInt32.lt_iff_toNat_lt])

theorem key_eq (w : UInt32) :
    key w = if w.toNat / 2 ^ 31 = 1 then 2 ^ 31 - w.toNat % 2 ^ 31 else 2 ^ 31 + w.toNat := by
  have : (w >>> 31 == 1) = decide (w.toNat / 2 ^ 31 = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ← UInt32.toNat_inj, UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
    rfl
  unfold key
  rw [this, toNat_mask]
  by_cases h : w.toNat / 2 ^ 31 = 1 <;> simp [h]

theorem key_bounds {w : UInt32} (h : isNaN w = false) :
    2 ^ 31 - 0x7f800000 ≤ key w ∧ key w ≤ 2 ^ 31 + 0x7f800000 := by
  rw [isNaN_eq] at h
  have h' : ¬ 0x7f800000 < w.toNat % 2 ^ 31 := by simpa using h
  have := UInt32.toNat_lt w
  rw [key_eq]
  split <;> omega

theorem ulpDist_le_maxUlps {a b : UInt32} (ha : isNaN a = false) (hb : isNaN b = false) :
    ulpDist a b ≤ maxUlps := by
  have := key_bounds ha
  have := key_bounds hb
  unfold ulpDist maxUlps
  split <;> omega

theorem exists_ulpDist {d : Nat} (hd : d ≤ maxUlps) :
    ∃ a b, isNaN a = false ∧ isNaN b = false ∧ ulpDist a b = d := by
  unfold maxUlps at hd
  by_cases hs : d ≤ 0x7f800000
  · refine ⟨0, UInt32.ofNat d, rfl, ?_, ?_⟩
    · rw [isNaN_eq, UInt32.toNat_ofNat']; simp; omega
    · unfold ulpDist
      rw [key_eq, key_eq, UInt32.toNat_ofNat']
      simp
      split <;> split <;> omega
  · refine ⟨UInt32.ofNat (2 ^ 31 + (d - 0x7f800000)), 0x7f800000, ?_, rfl, ?_⟩
    · rw [isNaN_eq, UInt32.toNat_ofNat']; simp; omega
    · unfold ulpDist
      rw [key_eq, key_eq, UInt32.toNat_ofNat']
      simp
      split <;> split <;> omega

theorem isFinite_eq (w : UInt32) : isFinite w = decide (w.toNat % 2 ^ 31 < 0x7f800000) := by
  unfold isFinite
  rw [← toNat_mask]
  exact Bool.eq_iff_iff.mpr (by simp [UInt32.lt_iff_toNat_lt])

/-- The finite patterns are exactly those strictly between the two infinities on the ordered
line. No hypothesis on NaNs is needed: the key of a NaN lies outside the two infinities. -/
theorem isFinite_iff_key (w : UInt32) :
    isFinite w = true ↔ key 0xff800000 < key w ∧ key w < key 0x7f800000 := by
  have hlo : key 0xff800000 = 2 ^ 31 - 0x7f800000 := by decide
  have hhi : key 0x7f800000 = 2 ^ 31 + 0x7f800000 := by decide
  have := UInt32.toNat_lt w
  rw [isFinite_eq, hlo, hhi, key_eq, decide_eq_true_eq]
  split <;> omega

/-- `isFinite` is the finiteness of the binary32 model (`Evident.Numerics.Binary32.isFinite`)
on the same bits. -/
theorem isFinite_eq_binary32 (w : UInt32) :
    isFinite w = Evident.Numerics.Binary32.isFinite w.toBitVec := by
  have := UInt32.toNat_lt w
  rw [isFinite_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Evident.Numerics.Binary32.isFinite, Evident.Numerics.Binary32.expField,
    decide_eq_true_eq, bne_iff_ne, ne_eq, UInt32.toNat_toBitVec]
  omega

/-- A finite pattern is not a NaN. -/
theorem isNaN_of_isFinite {w : UInt32} (h : isFinite w = true) : isNaN w = false := by
  rw [isFinite_eq, decide_eq_true_eq] at h
  rw [isNaN_eq, decide_eq_false_iff_not]
  omega

end F32

/-- **Infinities are accepted.** `(+∞, +∞)` and `(-∞, -∞)` are `0` units apart and neither is a
NaN, so every `boundedUlps` accepts them: the relation does not imply a finite result. -/
theorem Relation.boundedUlps_accepts_inf (n : Nat) :
    (Relation.boundedUlps n).accepts 0x7f800000 0x7f800000 = true ∧
      (Relation.boundedUlps n).accepts 0xff800000 0xff800000 = true := by
  have hp : F32.isNaN 0x7f800000 = false := by decide
  have hm : F32.isNaN 0xff800000 = false := by decide
  have hdp : F32.ulpDist 0x7f800000 0x7f800000 = 0 := by decide
  have hdm : F32.ulpDist 0xff800000 0xff800000 = 0 := by decide
  simp [Relation.accepts, hp, hm, hdp, hdm]

/-- **A finite expected result does not make the observed one finite.** The largest finite
value (`0x7f7fffff`) and `+∞` are `1` unit apart, so every `boundedUlps n` with `n ≥ 1` accepts
an overflow to `+∞` against a finite expected result. -/
theorem Relation.boundedUlps_maxFinite_inf (n : Nat) (h : 1 ≤ n) :
    (Relation.boundedUlps n).accepts 0x7f7fffff 0x7f800000 = true := by
  have ha : F32.isNaN 0x7f7fffff = false := by decide
  have hb : F32.isNaN 0x7f800000 = false := by decide
  have hd : F32.ulpDist 0x7f7fffff 0x7f800000 = 1 := by decide
  simp [Relation.accepts, ha, hb, hd, h]

/-- **The margin that makes the observed result finite.** When the expected result `a` is more
than `n` steps inside both infinities on the ordered line (which makes `a` finite,
`F32.isFinite_iff_key`), every observed result that `boundedUlps n` accepts is finite. The
margin cannot be `n` steps: `Relation.boundedUlps_maxFinite_inf` is that case at `n = 1`. -/
theorem Relation.boundedUlps_finite_of_margin {n : Nat} {a b : UInt32}
    (hlo : F32.key 0xff800000 + n < F32.key a) (hhi : F32.key a + n < F32.key 0x7f800000)
    (h : (Relation.boundedUlps n).accepts a b = true) : F32.isFinite b = true := by
  simp only [Relation.accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd := h.2
  unfold F32.ulpDist at hd
  rw [F32.isFinite_iff_key]
  split at hd <;> omega

/-- **The NaN mismatch.** `exact` accepts the pair of the same NaN bits; no `boundedUlps`
accepts it, so `exact` does not satisfy `boundedUlps`. -/
theorem Relation.exact_nan_not_boundedUlps (n : Nat) :
    Relation.exact.accepts 0x7fc00000 0x7fc00000 = true ∧
      (Relation.boundedUlps n).accepts 0x7fc00000 0x7fc00000 = false := by
  have : F32.isNaN 0x7fc00000 = true := by decide
  simp [Relation.accepts, this]

/-- `+0` and `-0` are `0` units apart, accepted by every `boundedUlps` and rejected by `exact`
and `upToNaN`. -/
theorem Relation.boundedUlps_signed_zeros (n : Nat) :
    (Relation.boundedUlps n).accepts 0 0x80000000 = true ∧
      Relation.upToNaN.accepts 0 0x80000000 = false ∧ Relation.exact.accepts 0 0x80000000 = false := by
  have h0 : F32.isNaN 0 = false := by decide
  have h1 : F32.isNaN 0x80000000 = false := by decide
  have hd : F32.ulpDist 0 0x80000000 = 0 := by decide
  refine ⟨?_, by decide, by decide⟩
  simp [Relation.accepts, h0, h1, hd]

/-- Two NaNs with different bits: accepted by `upToNaN`, rejected by `exact`. -/
theorem Relation.upToNaN_nan_bits :
    Relation.upToNaN.accepts 0x7fc00000 0x7fc00001 = true ∧
      Relation.exact.accepts 0x7fc00000 0x7fc00001 = false := by decide

/-- A pair that `r` accepts and `s` rejects refutes the inclusion. -/
theorem Relation.not_included {r s : Relation} (a b : UInt32) (h₁ : r.accepts a b = true)
    (h₂ : s.accepts a b = false) : ¬ ∀ a b, r.accepts a b = true → s.accepts a b = true :=
  fun h => by have := h a b h₁; rw [h₂] at this; exact Bool.false_ne_true this

/-- **Relation inclusion.** `satisfies r s` holds exactly when every pair that `r` accepts, `s`
accepts. -/
theorem Relation.satisfies_iff_accepts (r s : Relation) :
    r.satisfies s = true ↔ ∀ a b, r.accepts a b = true → s.accepts a b = true := by
  cases r <;> cases s
  case exact.exact => simp [Relation.satisfies]
  case exact.upToNaN =>
    simp only [Relation.satisfies, true_iff]
    intro a b h
    simp only [Relation.accepts, beq_iff_eq] at h
    subst h
    cases F32.isNaN a <;> simp [Relation.accepts]
  case exact.boundedUlps n =>
    simp only [Relation.satisfies, Bool.false_eq_true, false_iff]
    exact Relation.not_included _ _ (Relation.exact_nan_not_boundedUlps n).1
      (Relation.exact_nan_not_boundedUlps n).2
  case upToNaN.exact =>
    simp only [Relation.satisfies, Bool.false_eq_true, false_iff]
    exact Relation.not_included _ _ Relation.upToNaN_nan_bits.1 Relation.upToNaN_nan_bits.2
  case upToNaN.upToNaN => simp [Relation.satisfies]
  case upToNaN.boundedUlps n =>
    simp only [Relation.satisfies, Bool.false_eq_true, false_iff]
    have : F32.isNaN 0x7fc00000 = true := by decide
    exact Relation.not_included 0x7fc00000 0x7fc00000 (by decide) (by simp [Relation.accepts, this])
  case boundedUlps.exact n =>
    simp only [Relation.satisfies, Bool.false_eq_true, false_iff]
    exact Relation.not_included _ _ (Relation.boundedUlps_signed_zeros n).1
      (Relation.boundedUlps_signed_zeros n).2.2
  case boundedUlps.upToNaN n =>
    simp only [Relation.satisfies, Bool.false_eq_true, false_iff]
    exact Relation.not_included _ _ (Relation.boundedUlps_signed_zeros n).1
      (Relation.boundedUlps_signed_zeros n).2.1
  case boundedUlps.boundedUlps n m =>
    simp only [Relation.satisfies, decide_eq_true_eq]
    constructor
    · intro h a b hab
      simp only [Relation.accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hab ⊢
      refine ⟨hab.1, ?_⟩
      rcases h with h | h
      · exact Nat.le_trans hab.2 h
      · exact Nat.le_trans (F32.ulpDist_le_maxUlps hab.1.1 hab.1.2) h
    · intro h
      refine Classical.byContradiction fun hn => ?_
      have hm : m + 1 ≤ F32.maxUlps := by omega
      obtain ⟨a, b, ha, hb, hd⟩ := F32.exists_ulpDist hm
      refine Relation.not_included a b ?_ ?_ h
      · simp [Relation.accepts, ha, hb, hd]; omega
      · simp [Relation.accepts, ha, hb, hd]

/-! ## Controls: `boundedUlps` and finiteness are independent

Checks on single pairs of bit patterns (`+∞` is `0x7f800000`, `-∞` `0xff800000`, the largest
finite value `0x7f7fffff`, a NaN `0x7fc00000`, `1.0` `0x3f800000`, `2.0` `0x40000000`). They
show what the definitions compute on these pairs; the general statements are the theorems
above. -/

-- Infinities are points of the line: equal infinities are `0` apart, the largest finite value
-- and `+∞` are `1` apart, and the two infinities are `F32.maxUlps` apart.
#guard (Relation.boundedUlps 0).accepts 0x7f800000 0x7f800000
#guard (Relation.boundedUlps 0).accepts 0xff800000 0xff800000
#guard !(Relation.boundedUlps 0).accepts 0x7f7fffff 0x7f800000
#guard (Relation.boundedUlps 1).accepts 0x7f7fffff 0x7f800000
#guard !(Relation.boundedUlps (F32.maxUlps - 1)).accepts 0xff800000 0x7f800000
#guard (Relation.boundedUlps F32.maxUlps).accepts 0xff800000 0x7f800000

-- A NaN is rejected against anything, at the largest tolerance too.
#guard [0x7fc00000, 0x7f800000, 0x3f800000, 0].all fun b : UInt32 =>
  !(Relation.boundedUlps F32.maxUlps).accepts 0x7fc00000 b &&
    !(Relation.boundedUlps F32.maxUlps).accepts b 0x7fc00000

-- A finite pair far apart (`1.0` and `2.0`, `2^23` units) is rejected below its distance.
#guard F32.ulpDist 0x3f800000 0x40000000 = 2 ^ 23
#guard !(Relation.boundedUlps (2 ^ 23 - 1)).accepts 0x3f800000 0x40000000
#guard (Relation.boundedUlps (2 ^ 23)).accepts 0x3f800000 0x40000000

-- `F32.isFinite` on the boundary patterns.
#guard F32.isFinite 0x7f7fffff && F32.isFinite 0xff7fffff && F32.isFinite 0 &&
  F32.isFinite 0x80000000
#guard !F32.isFinite 0x7f800000 && !F32.isFinite 0xff800000 && !F32.isFinite 0x7fc00000 &&
  !F32.isFinite 0xffc00000

-- Neither requirement implies the other. `boundedUlps` holds and finiteness fails: an overflow
-- to `+∞` against the largest finite value, and `+∞` against itself.
#guard (Relation.boundedUlps 1).accepts 0x7f7fffff 0x7f800000 && !F32.isFinite 0x7f800000
#guard (Relation.boundedUlps 0).accepts 0x7f800000 0x7f800000 && !F32.isFinite 0x7f800000
-- Finiteness holds and `boundedUlps` fails: `1.0` against `2.0`, both finite.
#guard F32.isFinite 0x3f800000 && F32.isFinite 0x40000000 &&
  !(Relation.boundedUlps 1).accepts 0x3f800000 0x40000000

-- The margin of `Relation.boundedUlps_finite_of_margin` is strict: the largest finite value is
-- exactly `1` step inside `+∞`, which is not enough at `n = 1`.
#guard F32.key 0x7f7fffff + 1 = F32.key 0x7f800000

end Evidentc.Backend

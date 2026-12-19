import Evidentc.Backend.Adapter

/-!
# Static counts of a `u32` program

`Program.staticCost` counts, in the operations that a program of the shared `u32` IR uses
(`Program.ops`, of `Capability`), the operations, the divisions and the branches. Nothing is
stated by hand: the counts are computed from the program, as its operations are.

A `StaticCost` is a count of what is written in the program. It is not a measurement and not a
time. Its three fields are plain `Nat`s: that it is not a measurement is carried by the name of
the type and by the absence of fields for a provenance, a unit or an environment, and is not
enforced beyond that. The body of a loop is counted once, whatever the loop's count, so a count bounds neither the
operations that a run executes nor its duration. `branches` counts selections and loops; the
IR's `select` itself has no branch.

* `Program.staticCost_divisions_eq_zero_iff`, `Program.staticCost_branches_eq_zero_iff`: a
  count is zero exactly when the operations it counts are not among `Program.ops`.
* `Program.staticCost_divisions_add_branches_le`: the divisions and the branches together are
  at most the operations.
* `legalize_ok_supported`: a backend declares no operation of a program it accepts unsupported.
* `legalize_ok_divisions_eq_zero`: a backend that declares `.div` and `.rem` unsupported
  accepts only programs whose division count is zero. An `example` among the controls
  instantiates it with the Rust backend without `.div` and `.rem` and a program it accepts.

## Relation to `Evidentc.Target.Cost`

`Evidentc.Target.Cost` (namespace `Evidentc.Cost`) also gives static counts, of another object:
a function of a target AST (Rust or WGSL), after a target is chosen and the program is lowered.
It counts per kind of target operation (`u32.div`, `u32.rem`, `select`, loads, stores,
conversions and others), once where written (`static`) and once per iteration of the enclosing
loops (`per_call`), and lists the loops. This module counts in `Program.ops` of the IR, before
a target is chosen, in three totals, and its theorems tie the counts to `legalize`. The two
vocabularies differ: for instance a target `select` or `if` counts a comparison and a
selection there, and an IR `select` counts one operation and one branch here. Neither is a
measurement: both count what is written, and say nothing of a compiler, a machine or a run.

No relation between the two counts is proved. In particular it is not proved that a zero
division count here implies that the static cost of the lowered Rust or WGSL function has no
`u32.div` or `u32.rem`.

The library builds this module by its globs. `Evidentc.lean` does not import it, so
`import Evidentc` does not bring it; it is reachable by its own module name,
`Evidentc.Backend.Count`. It depends on Lean core and evident.
-/

namespace Evidentc.Backend

/-- Static counts of a program: how often kinds of operation are written in it. A loop body is
counted once. This is not a measured cost. The fields are three `Nat`s, so nothing in the type
checks that: it is carried by the name of the type and by the absence of provenance fields, and
is not enforced beyond that. -/
structure StaticCost where
  /-- The operations, other than the names and the bindings. -/
  operations : Nat
  /-- The divisions and remainders (`.div`, `.rem`). -/
  divisions : Nat
  /-- The selections and loops (`.select`, `.loop`). In the IR a `select` evaluates all four
  operands and has no branch: this counts where a target may emit one, not where one is. -/
  branches : Nat
  deriving DecidableEq, Repr

/-- The static counts over a list of operations. -/
def StaticCost.ofOps (ops : List Op) : StaticCost where
  operations := ops.countP fun o => o != .names && o != .bindings
  divisions := ops.countP fun o => o == .div || o == .rem
  branches := ops.countP fun o => o == .select || o == .loop

/-- The static counts of a program, from its operations (`Program.ops`). -/
def Program.staticCost (p : Ir.Program) : StaticCost := .ofOps (Program.ops p)

/-- The division count is zero exactly when the program uses neither `.div` nor `.rem`. -/
theorem Program.staticCost_divisions_eq_zero_iff (p : Ir.Program) :
    (Program.staticCost p).divisions = 0 ↔ Op.div ∉ Program.ops p ∧ Op.rem ∉ Program.ops p := by
  simp only [Program.staticCost, StaticCost.ofOps, List.countP_eq_zero]
  constructor
  · exact fun h => ⟨fun hd => h _ hd (by decide), fun hr => h _ hr (by decide)⟩
  · rintro ⟨hd, hr⟩ o ho
    cases o <;> first | decide | exact absurd ho hd | exact absurd ho hr

/-- The branch count is zero exactly when the program uses neither `.select` nor `.loop`. -/
theorem Program.staticCost_branches_eq_zero_iff (p : Ir.Program) :
    (Program.staticCost p).branches = 0 ↔
      Op.select ∉ Program.ops p ∧ Op.loop ∉ Program.ops p := by
  simp only [Program.staticCost, StaticCost.ofOps, List.countP_eq_zero]
  constructor
  · exact fun h => ⟨fun hs => h _ hs (by decide), fun hl => h _ hl (by decide)⟩
  · rintro ⟨hs, hl⟩ o ho
    cases o <;> first | decide | exact absurd ho hs | exact absurd ho hl

/-- The divisions and the branches together are at most the operations. -/
theorem Program.staticCost_divisions_add_branches_le (p : Ir.Program) :
    (Program.staticCost p).divisions + (Program.staticCost p).branches ≤
      (Program.staticCost p).operations := by
  simp only [Program.staticCost, StaticCost.ofOps]
  induction Program.ops p with
  | nil => simp
  | cons o os ih => cases o <;> simp <;> omega

/-- A backend declares no operation of a program that it accepts unsupported. -/
theorem legalize_ok_supported {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {q : LegalProgram b.target} (h : legalize b env reqs p = .ok q) :
    ∀ op ∈ Program.ops p, (b.support op).level ≠ .unsupported := by
  intro op hop hun
  have hd := (legalize_ok h).2.2
  simp only [diagnostics, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hd
  have := hd.1.2 op hop
  simp [opDiagnostics, hun] at this

/-- A backend that declares `.div` and `.rem` unsupported accepts only programs whose division
count is zero. -/
theorem legalize_ok_divisions_eq_zero {b : Backend} {env : List String} {reqs : List Request}
    {p : Ir.Program} {q : LegalProgram b.target} (h : legalize b env reqs p = .ok q)
    (hdiv : (b.support .div).level = .unsupported)
    (hrem : (b.support .rem).level = .unsupported) : (Program.staticCost p).divisions = 0 :=
  (Program.staticCost_divisions_eq_zero_iff p).2
    ⟨fun hop => legalize_ok_supported h _ hop hdiv, fun hop => legalize_ok_supported h _ hop hrem⟩

/-! ## Controls -/

namespace Count

/-- `a / 3`. -/
def quotient : Ir.Program where
  params := ["a"]
  body := []
  result := .div (.var "a") (.lit 3)

/-- `a + 3`. -/
def sum : Ir.Program where
  params := ["a"]
  body := []
  result := .add (.var "a") (.lit 3)

/-- A loop of four runs whose body divides once and selects once. -/
def looped : Ir.Program where
  params := ["a"]
  body := [.decl "s" (.var "a"), .loop "i" 4 [.assign "s"
    (.select .lt (.var "s") (.lit 9) (.div (.var "s") (.lit 3)) (.var "s"))]]
  result := .var "s"

-- A program with `/` lists `.div`, and one without does not.
#guard Program.ops quotient == [.names, .bindings, .div]
#guard Program.ops sum == [.names, .bindings, .add]
#guard Program.staticCost quotient == ⟨1, 1, 0⟩
#guard Program.staticCost sum == ⟨1, 0, 0⟩
-- The loop body is counted once, not four times: one loop, one selection, one division.
#guard Program.staticCost looped == ⟨3, 1, 2⟩

/-- The Rust backend without `.div` rejects `quotient`, with the diagnostic `unsupported`. -/
example : ∃ ds, legalize (rustBackend.without .div) rustAssumptions [] quotient = .error ds ∧
    Diagnostic.unsupported .rust .div ∈ ds :=
  legalize_without_rejects rustBackend .div rustAssumptions [] quotient (by decide)

/-- The same backend accepts `sum`, which has no division. -/
example : ∃ q, legalize (rustBackend.without .div) rustAssumptions [] sum = .ok q :=
  (legalize_isOk_iff _ _ _ _).2 (by decide)

/-- `legalize_ok_divisions_eq_zero` is not vacuous: the Rust backend without `.div` and `.rem`
declares both unsupported and accepts `sum`, and the theorem then gives that the division count
of `sum` is zero. -/
example : ∃ q, legalize ((rustBackend.without .div).without .rem) rustAssumptions [] sum = .ok q ∧
    (Program.staticCost sum).divisions = 0 := by
  obtain ⟨q, h₀⟩ : ∃ q, legalize rustBackend rustAssumptions [] sum = .ok q :=
    (legalize_isOk_iff _ _ _ _).2 (by decide)
  have h₁ := legalize_without_ok rustBackend .div rustAssumptions [] sum rustBackend_consistent
    (by decide) (by simp) q h₀
  have h₂ := legalize_without_ok (rustBackend.without .div) .rem rustAssumptions [] sum
    (declarationDiagnostics_without _ .div rustBackend_consistent) (by decide) (by simp) q h₁
  exact ⟨q, h₂, legalize_ok_divisions_eq_zero h₂ (by decide) (by decide)⟩

end Count

end Evidentc.Backend

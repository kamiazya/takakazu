import Evidentc.Realization.Evidence.Refusal
import Evidentc.Realization.Evidence.MarkScan
import Evidentc.Realization.Evidence.Registry

/-!
# Evidence, stage 6: the gate

Generation from derived claims goes through one command and one entry:

* **`#generate_with_evidence job`** names one constant `job : Job m need conv`, which holds the
  generation input and everything handed in from outside (`Submission`). The command evaluates
  `Job.choose job` once, in compiled code: the position of the offer chosen, its encoding and
  its printed text, or why nothing was chosen. The kernel compares the encoding (2 below) and
  is asked to compare the text (3) at that position, and the rest of what compiled code runs is
  covered by the mark scan (4, `MarkScan`), with its residual. The job's type may be given
  through reducible definitions (an `abbrev`). With `as name`, an accepted generation also adds
  the constant `name : GeneratedText input`: the label, the printed text and its digest as
  `Job.choose` returned them (the text the generation's code prints, and the one `Job.textAt`
  gives at the returned position: `Job.choose_ok`), the report, the job's claims and the
  environments asked, site by site (`Submission.asked`). A refused generation adds nothing.
  When nothing is chosen, the refusal says why (`Internal.refusalText`): why `Offer.generate`
  refused, and, run by run, the failure, the mismatches, or why a file is unreadable. Every
  refusal and acceptance is printed with control and line-separator characters escaped
  (`Internal.escapeControl`), the values of a file and the names of marks alike.
* **`#verify_generated name`** (`verifyGenerated`, in `MetaM`) succeeds only if `name` was
  recorded by `#generate_with_evidence … as name` (the persistent extension
  `Internal.generatedExt`, `Registry`, written by that command alone in this library, across
  imports), the digest the constant holds is the recorded one, compared by the kernel, and the
  text the kernel finds in the constant is a literal whose digest (`Offer.textRef`) is the
  recorded one. **The type `GeneratedText` alone does not show that a constant came from the
  command**: a metaprogram can build the private constructor's name
  (`_private.….GeneratedText.mk`, and `AxiomReport.mk` likewise) and add a declaration the
  kernel accepts; `open private` is not syntax in this toolchain, so that is
  the bypass. A tool that writes a generated text to a file runs `#verify_generated` on the
  constant first. A metaprogram that writes `Internal.generatedExt` directly (it is in the
  namespace `Internal`, not private: the command's module and the module that declares it are
  two), with a text and its own digest, is not told apart (residual): the check binds the text
  to the recorded digest, not to the job.
* **`Offer.generateDerived d report inv? refuted`** takes the derived claims (`Derived`, made by
  `deriveClaims` only), an `AxiomReport` for the same input and the optional outside inventory,
  and returns the generation with the report and the claims beside it (`Generation`).
  `AxiomReport` has a private constructor: the command builds it, and nowhere else in the
  library. That does not make the command the only route to `Offer.generateDerived`: a report
  can be read back from the `report` field of a `GeneratedText`, and reused with another
  derivation of the same input. So every rule of the judgement lives in `checked`, which
  `Offer.generateDerived`, `judge` and `Job.choose` all run. **A verdict `fail` or `unchecked`
  refuses generation** (`Offer.generateDerived_passed`); the printed text is accepted when
  checked by the kernel or by the mark scan, and the report records which. What `Job.choose`
  returns is the generation `Offer.generateDerived` returns under every report that passes
  (`Job.choose_ok`), and the command accepts exactly when the report it builds passes
  (`AxiomReport.passed_eq`).
* **The inventory is optional** (`Submission.inventory`) when one environment is asked at each
  site. Without an outside issuer, the derived inventory (`inventoryOf`) is used, against which
  completeness adds nothing (`complete_redundant`): the two-way audit is then the only check,
  and the acceptance says `no outside issuer`. **When more than one environment is asked at a
  site, an outside inventory is required** (`inventoryMissing`, read from the environments the
  derivation holds; `Offer.generateDerived_inventoryRequired`, `Job.choose_inventoryMissing`):
  without one, an environment dropped from both the environments and the runs would leave
  nothing that sees the drop. With one environment per site, a drop down to that one is not
  seen without an issuer either; the record shows the environments asked, so a reader can
  compare them with what was meant to be asked.

## What the command checks, recorded in the report

The **roots** are every constant the command evaluates or asks the kernel to reduce: `job`,
`Job.choose`, `Job.keyAt` and `Job.textAt`. The axioms (1, `Internal.outsideAxioms`) and the
mark scan (4, `Internal.markScan`) are taken over that one list. The names of `MarkScan` cited
below without `Internal.` (`reached`, `coreModules`, `generatedCtorIdx`, `trustedPartial`) are
private to it: they name the implementation for a reader of the source, and no public
statement depends on them.

1. **Axioms** (`axioms`): the roots, and each `@[csimp]` theorem outside the core library that
   the mark scan reached, depend on no axiom outside `standardAxioms` (`propext`, `Classical.choice`, `Quot.sound`). `sorryAx`, also the
   one an elaboration error leaves behind, the axiom that `native_decide` adds and any declared
   axiom give `fail`. A failure to collect them gives `unchecked`.
2. **The candidate, in the kernel** (`candidate`): `Job.choose` names the offer it chose (its
   position in the input's offers, which holds the chosen candidate, `Job.choose_ok`) and that
   offer's encoding, a list of numbers that determines the candidate
   (`Internal.CandidateId.encode_injective`: the lowered model and the site). The command asks the **kernel** (`Lean.Kernel.isDefEq`, no compiled evaluation)
   whether the encoding the kernel computes for the offer at that position of the constant is
   that list. `true` gives `pass`; `false` gives `fail`; an exception gives `unchecked`.
3. **The printed text** (`text : TextCheck`), for the text the chosen offer prints under the
   input's name (`Offer.code?`, `Code.print`):
   * `kernel` when the kernel answers that the text it computes is the running one. **In this
     toolchain the kernel does not reduce the printers**: it stops at `String` functions
     defined by well-founded recursion (`String.toList` of a printed text, `String.splitOn`),
     so this does not happen on the toy inputs. The kernel comparison is the **open
     upgrade**: a printer the kernel reduces, or a proof of the printed text by its equation
     lemmas.
   * otherwise `markScan` when the scan of 4 ran and found no mark: the text is the one the
     compiled printer computed, and no constant of the closure of 4 carries a mark;
   * otherwise `unchecked` (a mark found, the walk reached its limit, or the scan did not
     run), which refuses.
4. **The mark scan**, not auxiliary. The closure (`reached`) of the roots: every constant named
   in the type or the value of a constant reached, and, for a constant `f` reached, core or
   not, each constant whose type is `@f = @g` (the only shape `@[csimp]` accepts), with the
   attribute or without it: the attribute is not read, since a `local` one whose section is
   closed is gone from the environment while code compiled under it keeps the replacement. The
   constant is reached itself, so the replacement compiled code runs and the proof are reached
   too; an honest equation of that shape that was never a `csimp` is listed alike, a harmless
   false positive. For a constant with an `@[implemented_by]` target, that target; and for a
   constant `n`, the constant `n._unsafe_rec` when it exists, which the compiler compiles in
   place of `n` (`Lean.Compiler.LCNF.getDeclInfo?`). A walk that reaches its limit gives
   `unchecked`. Every constant of the closure is scanned, whether or not it has a
   declaration range, except those of a core module (`coreModules`): a module under `Init`,
   `Std` or `Lean` whose `.olean`, found on the search path, lies under the toolchain's library
   directory; a module of that name found anywhere else is scanned. A mark is
   `@[implemented_by]`, `@[extern]`, `@[init]`, an `opaque` other than a trusted partial
   (below), an `n._unsafe_rec` not of the shape Lean generates for a recursive definition
   (safety `partial`, in the module of `n`, beside a trusted partial or a safe definition that
   Lean tagged as recursive, in a block of tagged members' `_unsafe_rec`s that lists it, with a
   body that calls a member of that block; one written by hand is safe), or a `@[csimp]`
   replacement whose theorem depends on an axiom outside `standardAxioms`. These are the
   substitutions the compiler makes in this toolchain: `_unsafe_rec`, `@[extern]` and `@[init]`
   in `getDeclInfo?`, `@[implemented_by]` and `@[csimp]` in the LCNF passes. A `@[csimp]`
   replacement is judged by the module of its theorem: one whose theorem is outside
   the core library is listed and its axioms checked, also when it replaces a core function,
   and its theorem is added to the roots of the axiom check (1). One `@[implemented_by]` is not
   a mark: a `T.ctorIdx` whose type and value, and whose target `T.ctorIdx._impl` with its
   value, are equal as terms to what Lean's `mkCtorIdx` builds for `T` (`generatedCtorIdx`,
   which rebuilds them). Apart from the closure, the **whole environment** is searched for
   constants outside the core library with a name the compiler gives the declarations it
   derives from a function `f` and finds by name (`compilerName`: `f._redArg`, `f._boxed`,
   `f._at_.g.spec_i`, and the numbered `f._closed_i`, `f._lam_i`, `f._elam_i`,
   `f._boxed_const_i`); each is a mark (`compiler name n`), whether or not the job reaches it,
   since a hand-written constant of such a name can be what compiled code runs in place of the
   derived one and no term names it (`ExamplesCompilerNames`). The marks are
   recorded in the report (`markList`), and what was accepted in `trusted`.

## Two accepted kinds of substitution: a design judgement for review

The printer path of the library itself carries two substitutions the scan sees: the
`@[csimp]` of `Evidentc.Target.codeMem` (reached through `Target.validName`) and the
`partial def Evidentc.Template.fill`, whose `go` is an opaque. Refusing both would refuse every
job. The gate accepts them, narrowly and on the record; **this is a design judgement, open to
review**, not a property the library proves:

* **A `@[csimp]` replacement whose theorem passes the axiom allowlist** (`accepted csimp: f by
  thm` in `trusted`). Lean requires a theorem `@f = @g` for `@[csimp]`, so the replacement
  compiled code runs is equal to the definition by a checked theorem; a theorem that rests on
  `sorryAx` or another axiom makes it a mark.
* **An opaque produced by a `partial def` named in `trustedPartials`** (today
  `Evidentc.Template.fill.go` alone; `trustedPartial`; `trusted partial: n` in `trusted`), in
  an imported module under `Evidentc`, with what `partial def` leaves (a safe opaque `n`
  beside a definition `n._unsafe_rec` of safety `partial` in the same module). The body the
  compiler runs, `n._unsafe_rec`, is walked and scanned like any other constant. The kernel
  knows nothing of such a function: **the text depends on partial code that is not checked**,
  and the record says so. Any other `partial def`, in the command's own module, in another
  `Evidentc` module or outside it, is a mark; a module of another package that declares the
  allowlisted name is not told apart (residual).

The upgrades remove the judgement, and both change modules outside this one: (A) a
structurally recursive `Template.fill`; (B) `codeMem` without its `@[csimp]` (a structural
definition the compiler accepts directly).

**What `Internal.markScan` trusts**: the compiler, and that the compiled printer is the one the
kernel would reduce apart from the marks the scan sees. The scan does not see the core library
(the modules `coreModules` finds under the toolchain's directory, whose compiled
implementations are trusted), a scoped or local `@[implemented_by]` or `@[extern]` no longer
active when the command runs, such an attribute removed after compilation (a `@[csimp]` is not
read from its attribute, 4), or compiled code that differs from its declaration without any of
the marks of 4, such as a declaration the compiler finds by a name outside the list of compiler
names (read from this toolchain's compiler source, not derived from it) or one a metaprogram
adds to the compiler's state without a constant of the environment. What still rests on a name
or a shape rather than on a term is also outside it:
a trusted partial is recognised by its name, its `._unsafe_rec` companion and its module's
root name; a generated `_unsafe_rec` by its safety, module, recursion tag, block and a call to
that block, so one a metaprogram adds with safety `partial` and a recursion tag, in a block that
lists it beside only `_unsafe_rec`s of tagged safe definitions of the same module (another
recursive definition of that module will do), with a body that names any of them (not
necessarily itself), is not told apart; a
core module by the path of the file the search path finds, which is not the file actually
loaded if the search path changed after the import; and a `ctorIdx` by equality with the terms
Lean builds and by the attributes its `_impl` holds when the command runs, which trusts that
`getObjTagNat`, the core library's tag reader, returns the constructor index and that the
compiler runs `_impl` as written when it carries none of those attributes.
The case of a core module found outside the toolchain is tested only by a probe outside the
library build: the library build cannot place a module under `Std`. These, and the other
bypasses of a mark scan found by exploration in the design, are the **residual** of
`Internal.markScan`, and the kernel comparison of the text is the upgrade that removes them.

## What the gate does not establish

* **The selection is compiled.** Which offer was chosen comes from the compiled run; the kernel
  checks the encoding of that offer, not that `Offer.generate` chooses it (the kernel does not
  reduce the selection either, for the reason of 3); the mark scan covers the selection's
  closure too, with the residual above.
* Imported `.olean` files are read as written, and the environment is not replayed (a checker
  such as `leanchecker` is a CI step whose verdict is outside this report).
* A metaprogram that builds the private names of the constructors of `AxiomReport`,
  `Derived` and `GeneratedText` reaches them (`open private` is not syntax in this toolchain);
  for a `GeneratedText`, `#verify_generated` is the defence, and a metaprogram that writes its
  extension directly is the residual. Refusing such metaprograms, and direct calls of
  `Offer.generate` in code that claims a derived guarantee, is CI's.
* **A `_unsafe_rec` of safety `partial` added by a metaprogram** that also tags the definition
  as recursive (`Meta.markAsRecursive`), lists it in a block with only `_unsafe_rec`s of tagged
  safe definitions of the same module (another recursive definition of that module will do) and
  names any of them in the body, not necessarily itself: the scan accepts it as generated, and
  compiled code then runs its value in place of the job's. One `addDecl` alone, a body that calls
  itself without the tag, and a tagged one whose block names a constant that is not such an
  `_unsafe_rec` are refused (`ExamplesUnsafeRec`). Requiring a call to itself would refuse
  honest mutual recursion, where a member may call only another. Refusing `run_cmd`, `addDecl` and
  `initialize` in a job's module is CI's, and the cheapest defence.
* **That a printed text cannot be computed without the gate.** `Job.choose`, `Job.textAt` and
  `Offer.generate` are public and each returns one. The guarantee is about a `GeneratedText`
  constant that `#verify_generated` accepts: a text taken from anywhere else carries none.
* **That a result file came from a run.** A result file written by hand, with the right digests
  and counts, derives `tested`; only a re-run of the audit, or provenance of the file from the
  runner established outside this library, tells it apart.
* The issuer of the inventory and of the outside refutations is trusted: an inventory and
  refutations reissued together with the runs detect nothing.

## The judgement before generation (`judge`, `checked`)

`judge d inv? refuted` returns the `CandidateId` that generation would return, or why not, and
returns no code: under every report that passes, it is the `CandidateId` of the offer
`Offer.generateDerived` chooses, and it refuses exactly as that does (`judge_eq`). The
judgement (`checked`, private) refuses, in this order:

1. **without an outside inventory, when more than one environment is asked at a site**
   (`inventoryMissing`, `inventoryMissing_iff`);
2. **the two-way audit**: unless the claims of the input are the derived claims, as multisets
   (`Offer.generateDerived_ok`), so a dropped, an added and a duplicated claim each refuse
   (`Offer.generateDerived_audit_drop`, `Offer.generateDerived_audit_add`);
3. when `Offer.generate` on the input with its claims **replaced by the derived claims**
   refuses;
4. **fail-closed against outside refutations**: for every record of `refuted` with the id of a
   requirement asked of the chosen offer, whatever its subject (none, or that of an older
   text), its range and its stated level (`Offer.generateDerived_refuted_outside`);
5. **unless complete against the inventory** (`Assurance.checkComplete`, against the outside
   inventory when given, else the derived one).

## Public guarantees

Theorems, each stated over public names only:

* the report: `AxiomReport.passed_iff` (which verdicts pass), `AxiomReport.passed_eq` (passing
  is having no failing verdict);
* the inventory: `inventoryMissing_iff`, `complete_redundant`;
* the entry: `Offer.generateDerived_passed`, `Offer.generateDerived_unverified`,
  `Offer.generateDerived_ok`, `Offer.generateDerived_inventoryRequired`,
  `Offer.generateDerived_not_proven`, `Offer.generateDerived_refuted_outside`,
  `Offer.generateDerived_inventory`, `Offer.generateDerived_audit_add`,
  `Offer.generateDerived_audit_drop`;
* the judgement and the one evaluation: `judge_eq`, `Job.choose_ok`,
  `Job.choose_inventoryMissing`.

**Meta-level only**, with no theorem: that a `GeneratedText` constant holds the text, digest
and report `Job.choose` and the command produced (the command builds it, and a metaprogram can
build another; `#verify_generated` checks the record and the digest), and what each verdict of
an `AxiomReport` means (sections 1 to 4: what the command observed, recorded by it). The
`Internal` names (`Internal.markScan`, `Internal.outsideAxioms`, `Internal.generatedExt`,
`Internal.escapeControl`, `Internal.refusalText`, `Internal.sites`) are the command's
implementation and rendering; no public statement mentions them.
-/

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}

/-- **What is handed in from outside**: the reviewed references, the environments asked, the
runs with their files, and, from the issuer of the runs, the inventory of the records it issued
and the refuted records it issued. -/
structure Submission where
  references : References
  environments : Environments
  runs : List Run
  /-- The outside issuer's inventory, or `none` when there is no outside issuer: the derived
  inventory (`inventoryOf`) is used, and the two-way audit is then the only check of
  completeness (`complete_redundant`). Required when more than one environment is asked at a
  site (`inventoryMissing`). -/
  inventory : Option Assurance.ClaimInventory := none
  refuted : List Assurance.Claim

/-- **The inventory of the claims `cs` themselves**: for each id and subject, how many of `cs`
have them. -/
def inventoryOf (cs : List Assurance.Claim) : Assurance.ClaimInventory :=
  fun id s => cs.countP fun c => c.id == id && c.subject == s

/-- The inventory the claims `cs` are checked against: the outside issuer's when given, else
the derived one. -/
def inventoryFor (inv? : Option Assurance.ClaimInventory) (cs : List Assurance.Claim) :
    Assurance.ClaimInventory :=
  inv?.getD (inventoryOf cs)

/-- Every site, each once. -/
def Internal.sites : List Site := [.rust, .wgsl]

theorem Internal.mem_sites (s : Site) : s ∈ Internal.sites := by
  cases s <;> simp [Internal.sites]

/-- **The environments asked**, site by site, as a record shows them. -/
def Submission.asked (s : Submission) : List (Site × List String) :=
  Internal.sites.map fun st => (st, s.environments st)

/-- **What `Submission.asked` lists**: each site once, Rust then WGSL, with the environments the
submission asks there. -/
theorem Submission.asked_eq (s : Submission) :
    s.asked = [(.rust, s.environments .rust), (.wgsl, s.environments .wgsl)] := rfl

/-- **Whether an outside inventory is missing where it is required**: no inventory, and more
than one environment asked at some site (`inventoryMissing_iff`). Without an outside issuer, an
environment dropped from both the environments and the runs leaves claims that are complete
against their own inventory (`complete_redundant`), so nothing else would see the drop. -/
def inventoryMissing (envs : Environments) (inv? : Option Assurance.ClaimInventory) : Bool :=
  inv?.isNone && Internal.sites.any fun st => 1 < (envs st).length

/-- **An outside inventory is missing exactly when** none is given and more than one
environment is asked at some site. -/
theorem inventoryMissing_iff {envs : Environments} {inv? : Option Assurance.ClaimInventory} :
    inventoryMissing envs inv? = true ↔ inv? = none ∧ ∃ st, 1 < (envs st).length := by
  simp only [inventoryMissing, Bool.and_eq_true, Option.isNone_iff_eq_none, List.any_eq_true,
    decide_eq_true_eq]
  exact and_congr_right fun _ =>
    ⟨fun ⟨st, _, h⟩ => ⟨st, h⟩, fun ⟨st, h⟩ => ⟨st, Internal.mem_sites st, h⟩⟩

/-- **Against their own inventory, completeness adds nothing**: the claims are complete exactly
when they satisfy the profile. -/
theorem complete_redundant (cs : List Assurance.Claim) (p : Assurance.Profile) :
    Assurance.checkComplete (inventoryOf cs) cs p = .met ↔ ∀ r ∈ p, r.Satisfied cs := by
  rw [Assurance.checkComplete_met_iff]
  have h (r : Assurance.Requirement) :
      cs.countP r.reads = cs.countP (fun c => c.id == r.claim && c.subject == r.subject) := rfl
  simp [Assurance.Requirement.SatisfiedComplete, inventoryOf, h]

/-- **What the command generates from**: the input and what is handed in, in one constant. -/
structure Job (m : α → Nat) (need : Need Site α) (conv : Convention need.interface) where
  input : GenerationInput m need conv
  submission : Submission

/-- A verdict of the gate. -/
inductive GateVerdict where
  | pass
  | fail (why : String)
  | unchecked (why : String)
  deriving DecidableEq, Repr, Lean.ToExpr

private def GateVerdict.isPass : GateVerdict → Bool
  | .pass => true
  | _ => false

private def GateVerdict.text : GateVerdict → String
  | .pass => "pass"
  | .fail w => s!"fail: {w}"
  | .unchecked w => s!"unchecked: {w}"

/-- **How the printed text was checked**: by the kernel, by the mark scan (the compiled printer
computed it, and nothing it reaches carries a substitution mark), or not at all. -/
inductive TextCheck where
  | kernel
  | markScan
  | unchecked (why : String)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- `kernel` and `markScan` are accepted; `unchecked` is not. -/
private def TextCheck.accepted : TextCheck → Bool
  | .unchecked _ => false
  | _ => true

private def TextCheck.text : TextCheck → String
  | .kernel => "kernel"
  | .markScan => "mark scan, not kernel"
  | .unchecked w => s!"unchecked: {w}"

/-- **The report of the command** on one job, for its input. Its constructor is private: the
command builds it. -/
structure AxiomReport (input : GenerationInput m need conv) where
  private mk ::
  /-- The constant the command was given. -/
  job : Lean.Name
  axioms : GateVerdict
  candidate : GateVerdict
  /-- How the printed text was checked: the record says which. -/
  text : TextCheck
  /-- The substitution marks found, as text. -/
  markList : List String
  /-- What the text depends on that the kernel does not check and the scan accepted: each
  trusted partial and each accepted `csimp` replacement, as text. -/
  trusted : List String

variable {input : GenerationInput m need conv}

/-- The axioms and the candidate `pass`, and the printed text was checked by the kernel or by
the mark scan. -/
def AxiomReport.passed (r : AxiomReport input) : Bool :=
  r.axioms.isPass && r.candidate.isPass && r.text.accepted

/-- The verdicts that do not pass, as text. -/
private def failingVerdicts (axioms candidate : GateVerdict) (text : TextCheck) : List String :=
  (([("axioms", axioms), ("candidate", candidate)].filter (!·.2.isPass)).map
      fun (k, v) => s!"{k} {v.text}") ++
    (if text.accepted then [] else [s!"printed text {text.text}"])

/-- The verdicts of a report that do not pass, as text. -/
def AxiomReport.failing (r : AxiomReport input) : List String :=
  failingVerdicts r.axioms r.candidate r.text

/-- **A report passes exactly when no verdict fails**: the command, which accepts when
`failingVerdicts` is empty, accepts exactly the reports that pass. -/
theorem AxiomReport.passed_eq (r : AxiomReport input) : r.passed = r.failing.isEmpty := by
  cases ha : r.axioms <;> cases hc : r.candidate <;> cases ht : r.text <;>
    simp [AxiomReport.passed, AxiomReport.failing, failingVerdicts, ha, hc, ht,
      GateVerdict.isPass, TextCheck.accepted]

/-- **A report passes exactly when** its axioms and its candidate are `pass` and the printed
text was checked by the kernel or by the mark scan. -/
theorem AxiomReport.passed_iff (r : AxiomReport input) :
    r.passed = true ↔
      r.axioms = .pass ∧ r.candidate = .pass ∧ (r.text = .kernel ∨ r.text = .markScan) := by
  cases ha : r.axioms <;> cases hc : r.candidate <;> cases ht : r.text <;>
    simp [AxiomReport.passed, ha, hc, ht, GateVerdict.isPass, TextCheck.accepted]

/-- **A generation from derived claims**, with the claims it rests on and the report. -/
structure Generation (input : GenerationInput m need conv) where
  generated : Offer.Generated m need conv
  claims : List Assurance.Claim
  report : AxiomReport input

/-! ## The audit -/

/-- **The audit, both ways**: the claims passed are the derived claims, as multisets. -/
private def audit (used derived : List Assurance.Claim) : Bool := used.isPerm derived

private theorem audit_iff {used derived : List Assurance.Claim} :
    audit used derived = true ↔ used.Perm derived := List.isPerm_iff

private theorem audit_length {used derived : List Assurance.Claim}
    (h : audit used derived = true) : used.length = derived.length :=
  (audit_iff.1 h).length_eq

/-- An added claim fails the audit, a duplicated one included. -/
private theorem audit_add (c : Assurance.Claim) (derived : List Assurance.Claim) :
    audit (c :: derived) derived = false := by
  cases h : audit (c :: derived) derived
  · rfl
  · have := audit_length h; simp at this

/-- A dropped claim fails the audit. -/
private theorem audit_drop (c : Assurance.Claim) (used : List Assurance.Claim) :
    audit used (c :: used) = false := by
  cases h : audit used (c :: used)
  · rfl
  · have := audit_length h; simp at this

end Evidentc.Realization.Evidence

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Evidence

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {input : GenerationInput m need conv}

/-- What the generation asked of the claims for the offer it chose. -/
def Offer.chosenProfile (input : GenerationInput m need conv) (g : Offer.Generated m need conv) :
    Assurance.Profile :=
  g.chosen.offer.feasibleProfile g.chosen.member input g.code

/-- The judgement before generation: the inventory required, audit, generate with the derived
claims, outside refutations, completeness. Private, which keeps nothing from computing a
printed text: `Job.choose` and `Job.textAt` are public and return one, and so does
`Offer.generate`. What the gate guarantees is about a `GeneratedText` constant that
`#verify_generated` accepts, not that the text cannot be computed elsewhere. -/
private def checked (d : Derived input) (inv? : Option Assurance.ClaimInventory)
    (refuted : List Assurance.Claim) : Except EvidenceRefusal (Offer.Generated m need conv) :=
  if inventoryMissing d.environments inv? then .error .inventoryRequired else
  if audit input.claims d.claims then
    match Offer.generate { input with claims := d.claims } with
    | .error r => .error (.generation r)
    | .ok g =>
      match (Offer.chosenProfile input g).filter (fun r => refuted.any (·.id == r.claim)) with
      | [] =>
        match Assurance.checkComplete (inventoryFor inv? d.claims) d.claims
            (Offer.chosenProfile input g) with
        | .met => .ok g
        | .unmet f => .error (.incomplete f)
      | hit@(_ :: _) => .error (.refutedOutside (hit.map (·.claim)))
  else .error (.audit input.claims.length d.claims.length)

/-- **Generate from derived claims**: refuse unless every verdict of the report is `pass`, then
the judgement of `judge`; the result carries the claims and the report. -/
def Offer.generateDerived (d : Derived input) (r : AxiomReport input)
    (inv? : Option Assurance.ClaimInventory) (refuted : List Assurance.Claim) :
    Except EvidenceRefusal (Generation input) :=
  if r.passed then (checked d inv? refuted).map fun g => ⟨g, d.claims, r⟩
  else .error (.unverified r.failing)

variable {d : Derived input} {inv? : Option Assurance.ClaimInventory}
  {refuted : List Assurance.Claim} {g : Offer.Generated m need conv}

private theorem checked_ok (h : checked d inv? refuted = .ok g) :
    inventoryMissing d.environments inv? = false ∧
      input.claims.Perm d.claims ∧ Offer.generate { input with claims := d.claims } = .ok g ∧
      (∀ r ∈ Offer.chosenProfile input g, ∀ c ∈ refuted, c.id ≠ r.claim) ∧
      Assurance.checkComplete (inventoryFor inv? d.claims) d.claims
        (Offer.chosenProfile input g) = .met := by
  unfold checked at h
  split at h
  · cases h
  · next hinv =>
    split at h
    · next ha =>
      split at h
      · cases h
      · next g' hg =>
        split at h
        · next hnil =>
          split at h
          · next hm =>
            cases h
            refine ⟨by simpa using hinv, audit_iff.1 ha, hg, ?_, hm⟩
            intro r hr c hc hid
            have := List.filter_eq_nil_iff.1 hnil r hr
            exact this (List.any_eq_true.2 ⟨c, hc, beq_iff_eq.2 hid⟩)
          · cases h
        · cases h
    · cases h

variable {r : AxiomReport input} {res : Generation input}

/-- **Generation refuses unless every verdict is `pass`.** -/
theorem Offer.generateDerived_passed (h : Offer.generateDerived d r inv? refuted = .ok res) :
    r.passed = true ∧ res.report = r ∧ res.claims = d.claims := by
  unfold Offer.generateDerived at h
  cases hp : r.passed with
  | false => simp [hp] at h
  | true =>
    simp only [hp, ite_true] at h
    cases hc : checked d inv? refuted with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-- A verdict `fail` or `unchecked` refuses. -/
theorem Offer.generateDerived_unverified (hp : r.passed = false) :
    Offer.generateDerived d r inv? refuted = .error (.unverified r.failing) := by
  simp [Offer.generateDerived, hp]

/-- **What generation from derived claims accepts**: every verdict `pass`; an outside
inventory unless one environment is asked at each site; claims passed equal to the derived
claims as multisets; a generation of the input with the derived claims; no outside refutation
with the id of a requirement asked of the offer chosen; the derived claims complete against
the inventory. -/
theorem Offer.generateDerived_ok (h : Offer.generateDerived d r inv? refuted = .ok res) :
    r.passed = true ∧ inventoryMissing d.environments inv? = false ∧
      input.claims.Perm d.claims ∧
      Offer.generate { input with claims := d.claims } = .ok res.generated ∧
      (∀ q ∈ Offer.chosenProfile input res.generated, ∀ c ∈ refuted, c.id ≠ q.claim) ∧
      Assurance.checkComplete (inventoryFor inv? d.claims) d.claims
        (Offer.chosenProfile input res.generated) = .met := by
  have hp := (Offer.generateDerived_passed h).1
  unfold Offer.generateDerived at h
  simp only [hp, ite_true] at h
  cases hc : checked d inv? refuted with
  | error e => rw [hc] at h; cases h
  | ok g =>
    rw [hc] at h; cases h
    exact ⟨hp, checked_ok hc⟩

/-- **Without an outside inventory, more than one environment asked at a site refuses.** -/
theorem Offer.generateDerived_inventoryRequired
    (hm : inventoryMissing d.environments inv? = true) :
    Offer.generateDerived d r inv? refuted ≠ .ok res := fun h => by
  have := (Offer.generateDerived_ok h).2.1
  rw [hm] at this
  cases this

/-- **Generation from derived claims never rests on a `proven` claim.** -/
theorem Offer.generateDerived_not_proven (h : Offer.generateDerived d r inv? refuted = .ok res) :
    ∀ c ∈ input.claims, c.status ≠ .proven := fun c hc =>
  derive_not_proven d c ((Offer.generateDerived_ok h).2.2.1.mem_iff.1 hc)

/-- **An outside refutation with the id of a requirement asked refuses**, whatever its subject,
its range and its stated level. -/
theorem Offer.generateDerived_refuted_outside {c : Assurance.Claim} {q : Assurance.Requirement}
    (hc : c ∈ refuted) (hq : q ∈ Offer.chosenProfile input res.generated)
    (hqc : c.id = q.claim) : Offer.generateDerived d r inv? refuted ≠ .ok res :=
  fun h => (Offer.generateDerived_ok h).2.2.2.2.1 q hq c hc hqc

/-- **Complete against the inventory**: the outside one when given, else the derived one. -/
theorem Offer.generateDerived_inventory (h : Offer.generateDerived d r inv? refuted = .ok res) :
    ∀ q ∈ Offer.chosenProfile input res.generated,
      d.claims.countP q.reads = inventoryFor inv? d.claims q.claim q.subject :=
  fun q hq =>
    (Assurance.checkComplete_met_iff.1 (Offer.generateDerived_ok h).2.2.2.2.2 q hq).1

/-- **A claim added to the derived claims refuses**: claims passed that are the derived claims
with one more claim (a duplicated one included) make generation refuse. -/
theorem Offer.generateDerived_audit_add {c : Assurance.Claim}
    (hc : input.claims = c :: d.claims) : Offer.generateDerived d r inv? refuted ≠ .ok res :=
  fun h => by
    have := (Offer.generateDerived_ok h).2.2.1.length_eq
    rw [hc] at this
    simp at this

/-- **A derived claim dropped refuses**: claims passed that are the derived claims with one
claim less make generation refuse. -/
theorem Offer.generateDerived_audit_drop {c : Assurance.Claim}
    (hc : d.claims = c :: input.claims) : Offer.generateDerived d r inv? refuted ≠ .ok res :=
  fun h => by
    have := (Offer.generateDerived_ok h).2.2.1.length_eq
    rw [hc] at this
    simp at this

end Evidentc.Realization

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {input : GenerationInput m need conv}

/-- **The judgement before generation**: the `CandidateId` generation would return, or why not.
It returns no code. -/
def judge (d : Derived input) (inv? : Option Assurance.ClaimInventory)
    (refuted : List Assurance.Claim) : Except EvidenceRefusal CandidateId :=
  (Realization.checked d inv? refuted).map (·.chosen.offer.candidateId)

/-- **The judgement is the generation's**: under every report that passes, `judge` returns the
`CandidateId` of the offer that `Offer.generateDerived` chooses, and refuses exactly as it
does. -/
theorem judge_eq {d : Derived input} {inv? : Option Assurance.ClaimInventory}
    {refuted : List Assurance.Claim} {r : AxiomReport input} (hr : r.passed = true) :
    judge d inv? refuted =
      (Offer.generateDerived d r inv? refuted).map (·.generated.chosen.offer.candidateId) := by
  simp only [judge, Offer.generateDerived, hr, ite_true]
  cases Realization.checked d inv? refuted <;> rfl

/-- The encoding of the offer at position `i` of the job's input: what the kernel computes. -/
def Job.keyAt (job : Job m need conv) (i : Nat) : Option (List Nat) :=
  (job.input.offers[i]?).map (Internal.CandidateId.encode ·.candidateId)

/-- The text the offer at position `i` prints under the input's name. -/
def Job.textAt (job : Job m need conv) (i : Nat) : Option String :=
  (job.input.offers[i]?).bind fun o =>
    match o.code? job.input.name with
    | .ok c => some c.print
    | .error _ => none

/-- What compiled code returns for a job whose judgement chose an offer: the chosen offer's
encoding and label, the printed text, its digest (`Offer.textRef`), and whether an outside
issuer's inventory was given. -/
structure Accepted where
  key : List Nat
  label : String
  text : String
  digest : String
  outsideInventory : Bool

/-- **The one evaluation of a job**: the position in the input's offers of the offer the
judgement chose, with what `Accepted` holds of it, or why nothing was chosen, escaped
(`Internal.escapeControl`). The command evaluates this once, compares `Job.keyAt` and `Job.textAt` at
the returned position in the kernel, and stores the returned text (`Job.choose_ok`). -/
def Job.choose (job : Job m need conv) : Except String (Nat × Accepted) :=
  match deriveClaims job.input job.submission.references job.submission.environments
      job.submission.runs with
  | .error rs => .error (Internal.escapeControl (EvidenceRefusal.derivation rs).text)
  | .ok d =>
    match Realization.checked d job.submission.inventory job.submission.refuted with
    | .error e => .error (Internal.escapeControl (Internal.refusalText d e))
    | .ok g =>
      match job.input.offers.findIdx? (·.candidateId == g.chosen.offer.candidateId) with
      | none => .error "the chosen offer is not among the input's offers"
      | some i =>
        .ok (i, { key := Internal.CandidateId.encode g.chosen.offer.candidateId
                  label := g.chosen.offer.label
                  text := g.code.print, digest := Offer.textRef g.code.print
                  outsideInventory := job.submission.inventory.isSome })

/-- **What the one evaluation returns is the generation's**: a submission whose inventory is
not missing; the derivation `d` of the job; a generation `g` that `Offer.generateDerived`
returns under every report that passes; the label, the text and the digest of `g`'s code; that
the offer at the returned position has the chosen candidate; and, at that position, the encoding (`Job.keyAt`) and the printed text (`Job.textAt`) that
the kernel compares are the returned ones. -/
theorem Job.choose_ok {job : Job m need conv} {i : Nat} {a : Accepted}
    (h : job.choose = .ok (i, a)) :
    inventoryMissing job.submission.environments job.submission.inventory = false ∧
    ∃ d g, deriveClaims job.input job.submission.references job.submission.environments
        job.submission.runs = .ok d ∧
      (∀ r : AxiomReport job.input, r.passed = true →
        Offer.generateDerived d r job.submission.inventory job.submission.refuted =
          .ok ⟨g, d.claims, r⟩) ∧
      a.label = g.chosen.offer.label ∧ a.text = g.code.print ∧ a.digest = Offer.textRef a.text ∧
      (job.input.offers[i]?).map (·.candidateId) = some g.chosen.offer.candidateId ∧
      job.keyAt i = some a.key ∧ job.textAt i = some a.text := by
  unfold Job.choose at h
  split at h
  · cases h
  · next d hd =>
    split at h
    · cases h
    · next g hg =>
      split at h
      · cases h
      · next i' hi =>
        cases h
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
        have hid : job.input.offers[i].candidateId = g.chosen.offer.candidateId := by
          simpa using hp
        obtain ⟨hinv, -, hgen, -, -⟩ := checked_ok hg
        rw [(deriveClaims_ok hd).2.1] at hinv
        obtain ⟨-, -, -, -, -, -, -, hck, -⟩ := Offer.generate_ok hgen
        have hcode : g.chosen.offer.code? job.input.name = .ok g.code :=
          (Plan.check_ok_iff.1 hck).1
        refine ⟨hinv, d, g, hd, fun r hr => ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · simp [Offer.generateDerived, hr, hg]; rfl
        · simp [List.getElem?_eq_getElem hlt, hid]
        · simp [Job.keyAt, List.getElem?_eq_getElem hlt, hid]
        · simp [Job.textAt, List.getElem?_eq_getElem hlt,
            (Offer.code?_of_candidateId hid job.input.name).1, hcode]

/-- **A missing inventory refuses**: nothing is chosen. -/
theorem Job.choose_inventoryMissing {job : Job m need conv}
    (h : inventoryMissing job.submission.environments job.submission.inventory = true)
    (i : Nat) (a : Accepted) : job.choose ≠ .ok (i, a) := fun hc => by
  have := (Job.choose_ok hc).1
  rw [h] at this
  cases this

/-- **A generated text with its record**, the constant that `#generate_with_evidence job as
name` adds on acceptance and only then. Its constructor is private: the command builds it. The
text and the digest are what `Job.choose` returned, the text the one the kernel was asked to
compare with `Job.textAt`; `report` says how the text was checked (`report.text`) and what was
trusted; `claims` are the job's claims, which the audit found equal, as multisets, to the
derived ones; `environments` are the environments asked, site by site. -/
structure GeneratedText (input : GenerationInput m need conv) where
  private mk ::
  label : String
  text : String
  digest : String
  report : AxiomReport input
  claims : List Assurance.Claim
  /-- `outside issuer` or `no outside issuer` (the derived inventory). -/
  inventory : String
  /-- The environments asked, site by site (`Submission.asked`). -/
  environments : List (Site × List String)

/-! ## The command -/

open Lean Elab Command Term Meta

/-- **Whether a `GeneratedText` constant came from the command**: `n` is recorded in
`Internal.generatedExt`, its type is `GeneratedText` of the recorded job's input, the kernel finds its
digest equal to the recorded one, and the text the kernel finds in it is a literal whose digest
(`Offer.textRef`) is that digest. Returns the record; throws otherwise. -/
def verifyGenerated (n : Name) : MetaM GeneratedRecord := do
  let env ← getEnv
  let some r := (Internal.generatedExt.getState env).find? n
    | throwError "{n} was not added by #generate_with_evidence … as"
  let some info := env.find? n | throwError "unknown constant {n}"
  let ty ← whnfR info.type
  unless ty.isAppOf ``GeneratedText do throwError "{n} is not a GeneratedText"
  let inputE := ty.appArg!
  unless inputE.isAppOf ``Job.input && inputE.appArg! == Lean.mkConst r.job do
    throwError "{n} is not the generated text of the recorded job {r.job}"
  let digestE := mkApp (mkAppN (Lean.mkConst ``GeneratedText.digest) ty.getAppArgs)
    (Lean.mkConst n)
  unless Kernel.isDefEq env {} digestE (toExpr r.digest) matches .ok true do
    throwError "{n}: the digest it holds is not the recorded {r.digest}"
  let textE := mkApp (mkAppN (Lean.mkConst ``GeneratedText.text) ty.getAppArgs) (Lean.mkConst n)
  match Kernel.whnf env {} textE with
  | .ok (.lit (.strVal t)) =>
    unless Offer.textRef t == r.digest do
      throwError "{n}: the digest of the text it holds is not the recorded {r.digest}"
    return r
  | _ => throwError "{n}: the kernel does not reduce the text it holds to a literal"

/-- `#verify_generated name`: `verifyGenerated`, logged. -/
syntax (name := verifyGeneratedCmd) "#verify_generated " ident : command

@[command_elab verifyGeneratedCmd]
private def elabVerifyGenerated : CommandElab
  | `(#verify_generated $i) => do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    let r ← liftTermElabM (verifyGenerated n)
    logInfo m!"verified {n}: generated from {r.job}, {r.digest}"
  | _ => throwUnsupportedSyntax

/-- `#generate_with_evidence job`: evaluate `Job.choose job` once, build the `AxiomReport` of
the constant `job` from it (axioms, the candidate and the printed text in the kernel,
substitution marks), and log the result, an error unless the report passes. -/
syntax (name := generateWithEvidenceCmd)
  "#generate_with_evidence " ident (" as " ident)? : command

@[command_elab generateWithEvidenceCmd]
private unsafe def elabGenerateWithEvidence : CommandElab
  | `(#generate_with_evidence $i $[as $out?]?) => do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
    let env ← getEnv
    let some info := env.find? name | throwErrorAt i "unknown constant {name}"
    unless info.levelParams.isEmpty do throwErrorAt i "the job may not be universe polymorphic"
    -- A type given through reducible definitions (an `abbrev`) is unfolded first.
    let ty ← liftTermElabM (whnfR info.type)
    unless ty.isAppOfArity ``Job 4 do throwErrorAt i "{name} is not a Job"
    let args := ty.getAppArgs
    let job := Lean.mkConst name
    let inputE := mkAppN (Lean.mkConst ``Job.input) (args.push job)
    -- Every constant the command evaluates (`Job.choose`) or asks the kernel to reduce (`job`,
    -- `Job.keyAt`, `Job.textAt`): one list, for the axioms (1) and the mark scan (4).
    let roots := [name, ``Job.choose, ``Job.keyAt, ``Job.textAt]
    -- 4. the mark scan, over the closure of the roots (the printer included).
    let scan ← liftTermElabM (Internal.markScan roots)
    let scanResult := scan.map (·.1)
    let trusted := (scan.map (·.2.1)).getD []
    -- 1. axioms, of the roots and of every `csimp` theorem outside the core library that the
    -- scan reached: compiled code runs the replacement such a theorem asserts equal.
    let csimpRoots := (scan.map (·.2.2)).getD []
    let axiomsV ←
      try
        let out ← Internal.outsideAxioms (roots ++ csimpRoots)
        pure (if out.isEmpty then GateVerdict.pass else .fail s!"depends on {out}")
      catch _ => pure (GateVerdict.unchecked "the axioms were not collected")
    -- The one evaluation (`Job.choose`): its key and its text are what the kernel compares (2,
    -- 3), and its text is what `as name` stores.
    let chooseE := mkAppN (Lean.mkConst ``Job.choose) (args.push job)
    let chosen ← liftTermElabM do
      evalExpr (Except String (Nat × Accepted)) (← inferType chooseE) chooseE
    let env ← getEnv
    let (candV, textV) := match chosen with
      | .error why =>
        (GateVerdict.unchecked s!"nothing was chosen ({why})",
          TextCheck.unchecked "nothing was chosen")
      | .ok (idx, a) =>
        let keyE := mkAppN (Lean.mkConst ``Job.keyAt) ((args.push job).push (toExpr idx))
        let textE := mkAppN (Lean.mkConst ``Job.textAt) ((args.push job).push (toExpr idx))
        let cand := match Kernel.isDefEq env {} keyE (toExpr (some a.key)) with
          | .ok true => GateVerdict.pass
          | .ok false => .fail "the kernel's encoding of the chosen offer is not the running one"
          | .error _ => .unchecked "the kernel did not compare the encodings"
        let txt := match Kernel.isDefEq env {} textE (toExpr (some a.text)) with
          | .ok true => TextCheck.kernel
          | _ =>
            -- The kernel did not reduce the printed text: the mark scan, fail-closed.
            match scanResult with
            | some [] => .markScan
            | some bad => .unchecked ("substitution marks " ++ ", ".intercalate bad)
            | none => .unchecked "the mark scan did not run"
        (cand, txt)
    let reportE := mkAppN (Lean.mkConst ``AxiomReport.mk) ((args.push inputE) ++
      #[toExpr name, toExpr axiomsV, toExpr candV, toExpr textV, toExpr (scanResult.getD []),
        toExpr trusted])
    -- Accepted exactly when the report passes (`AxiomReport.passed_eq`); a report that passes
    -- has a chosen offer, since nothing chosen leaves the candidate `unchecked`.
    let failing := failingVerdicts axiomsV candV textV
    match chosen, failing with
    | .ok (_, a), [] =>
      let msg := s!"generated {a.label}: {a.digest}; printed text checked by {textV.text}" ++
        (if trusted.isEmpty then "" else "; " ++ "; ".intercalate trusted) ++
        (if a.outsideInventory then "" else "; no outside issuer: the inventory is the derived one")
      -- `as name`: the generated text, with its report, as a constant, on acceptance only.
      if let some out := out? then
        let outName := (← getCurrNamespace) ++ out.getId
        let inv := if a.outsideInventory then "outside issuer" else "no outside issuer"
        let value := mkAppN (Lean.mkConst ``GeneratedText.mk) ((args.push inputE) ++
          #[toExpr a.label, toExpr a.text, toExpr a.digest, reportE,
            mkApp (mkAppN (Lean.mkConst ``GenerationInput.claims) args) inputE, toExpr inv,
            mkApp (Lean.mkConst ``Submission.asked)
              (mkAppN (Lean.mkConst ``Job.submission) (args.push job))])
        let type := mkAppN (Lean.mkConst ``GeneratedText) (args.push inputE)
        let decl := Declaration.defnDecl
          (mkDefinitionValEx outName [] type value .abbrev .safe [outName])
        liftCoreM do
          addDecl decl
          compileDecl decl
        modifyEnv (Internal.generatedExt.addEntry ·
          { name := outName, digest := a.digest, job := name })
      logInfo m!"accept {name}: {Internal.escapeControl msg}"
    | _, _ =>
      logErrorAt i
        m!"refuse {name}: {Internal.escapeControl (EvidenceRefusal.unverified failing).text}"
  | _ => throwUnsupportedSyntax

end Evidentc.Realization.Evidence

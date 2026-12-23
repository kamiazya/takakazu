import Evidentc.Realization.Evidence.Derive
import Lean

/-!
# Evidence, stages 4 and 5: the gate

Generation from derived claims goes through one command and one entry:

* **`#generate_with_evidence job`** names one constant `job : Job m need conv`, which holds the
  generation input and everything handed in from outside (`Submission`). The command evaluates
  `Job.choose job` once, in compiled code: the position of the offer chosen, its encoding and
  its printed text, or why nothing was chosen. The kernel compares the encoding (2 below) and
  is asked to compare the text (3) at that position, and the rest of what compiled code runs is
  covered by the mark scan (4), with its residual. The job's type may be given through
  reducible definitions (an `abbrev`). With `as name`, an accepted generation also adds the
  constant `name : GeneratedText input`: the label, the printed text and its digest as
  `Job.choose` returned them (the text the generation's code prints, and the one `Job.textAt`
  gives at the returned position: `Job.choose_ok`), the report, the job's claims and the
  environments asked, site by site (`Submission.asked`). A refused generation adds nothing.
  When nothing is chosen, the refusal says why: why `Offer.generate` refused, and, run by run,
  the failure, the mismatches, or why a file is unreadable. Every refusal and acceptance is
  printed with control and line-separator characters escaped (`escapeControl`), the values of
  a file and the names of marks alike.
* **`#verify_generated name`** (`verifyGenerated`, in `MetaM`) succeeds only if `name` was
  recorded by `#generate_with_evidence … as name` (the persistent extension `generatedExt`,
  written by that command alone, across imports), the digest the constant holds is the
  recorded one, compared by the kernel, and the text the kernel finds in the constant is a
  literal whose digest (`Offer.textRef`) is the recorded one. **The type `GeneratedText` alone
  does not show that a constant came from the command**: a metaprogram can build the private
  constructor's name (`_private.….GeneratedText.mk`, and `AxiomReport.mk` likewise) and add a
  declaration the kernel accepts; `open private` is not syntax in this toolchain, so that is
  the bypass. A tool that writes a generated text to a file runs `#verify_generated` on the
  constant first. A metaprogram that writes `generatedExt` directly, with a text and its own
  digest, is not told apart (residual): the check binds the text to the recorded digest, not
  to the job.
* **The inventory is optional** (`Submission.inventory`) when one environment is asked at each
  site. Without an outside issuer, the derived inventory (`inventoryOf`) is used, against which
  completeness adds nothing (`complete_redundant`): the two-way audit is then the only check,
  and the acceptance says `no outside issuer`. **When more than one environment is asked at a
  site, an outside inventory is required** (`Submission.inventoryMissing`,
  `Job.choose_inventoryMissing`): without one, an environment dropped from both the
  environments and the runs would leave nothing that sees the drop. With one environment per
  site, a drop down to that one is not seen without an issuer either; the record shows the
  environments asked, so a reader can compare them with what was meant to be asked.
* **`Offer.generateDerived d report inv refuted`** takes the derived claims (`Derived`, made by
  `derive` only) and an `AxiomReport` for the same input, and returns the generation with the
  report and the claims beside it (`Generation`). `AxiomReport` has a private constructor: it
  is made by the command, as a term the command builds, and nowhere else in the library.
  **A verdict `fail` or `unchecked` refuses generation** (`Offer.generateDerived_passed`); the
  printed text is accepted when checked by the kernel or by the mark scan, and the report
  records which. What `Job.choose` returns is the generation `Offer.generateDerived` returns
  under every report that passes (`Job.choose_ok`), and the command accepts exactly when the
  report it builds passes (`AxiomReport.passed_eq`).

## What the command checks, recorded in the report

The **roots** are every constant the command evaluates or asks the kernel to reduce: `job`,
`Job.choose`, `Job.keyAt` and `Job.textAt`. The axioms (1) and the mark scan (4) are taken over
that one list.

1. **Axioms** (`axioms`): the roots depend on no axiom
   outside `standardAxioms` (`propext`, `Classical.choice`, `Quot.sound`). `sorryAx`, also the
   one an elaboration error leaves behind, the axiom that `native_decide` adds and any declared
   axiom give `fail`. A failure to collect them gives `unchecked`.
2. **The candidate, in the kernel** (`candidate`): `Job.choose` names the
   offer it chose (its position in the input's offers) and that offer's `CandidateId.encode`, a
   list of numbers that is injective (`CandidateId.encode_injective`: the lowered model and the
   site). The command asks the **kernel** (`Lean.Kernel.isDefEq`, no compiled evaluation)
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
   in the type or
   the value of a constant reached, and, for a constant with a `@[csimp]` replacement, every
   constant named in the type of its csimp theorem (so the replacement compiled code runs is
   reached too), and, for a constant with an `@[implemented_by]` target, that target. A walk
   that reaches its limit gives `unchecked`. Every constant of the closure is scanned, whether
   or not it has a declaration range, except those of a core module (`coreModules`): a module
   under `Init`, `Std` or `Lean` whose `.olean`, found on the search path, lies under the
   toolchain's library directory; a module of that name found anywhere else is scanned. A
   mark is `@[implemented_by]`, `@[extern]`, an `opaque` other than a trusted partial
   (below), or a `@[csimp]` replacement whose theorem depends on an axiom outside
   `standardAxioms`. One `@[implemented_by]` is not a mark: a `T.ctorIdx` whose type
   and value, and whose target `T.ctorIdx._impl` with its value, are equal as terms to what
   Lean's `mkCtorIdx` builds for `T` (`generatedCtorIdx`, which rebuilds them). The marks are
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
* **An opaque produced by `partial def` in an imported module under `Evidentc`**
  (`trustedPartial`; `trusted partial: n` in `trusted`). It is detected by what `partial def`
  leaves (a safe opaque `n` beside a definition `n._unsafe_rec` of safety `partial` in the
  same module),
  not by its name. The kernel knows nothing of such a function: **the text depends on partial
  code that is not checked**, and the record says so. A `partial def` in the command's own
  module or outside `Evidentc` is a mark; a module of another package that declares itself
  under `Evidentc` is not told apart (residual).

The upgrades remove the judgement, and both change modules outside this one: (A) a
structurally recursive `Template.fill`; (B) `codeMem` without its `@[csimp]` (a structural
definition the compiler accepts directly).

**What `markScan` trusts**: the compiler, and that the compiled printer is the one the kernel
would reduce apart from the marks the scan sees. The scan does not see the core library (the
modules `coreModules` finds under the toolchain's directory, whose compiled implementations are
trusted), a scoped or local attribute no longer active when the command runs, an attribute
removed after compilation, or compiled code that differs from its declaration without any of
the four marks. What still rests on a name or a shape rather than on a term is also outside it:
a trusted partial is recognised by its `._unsafe_rec` companion and its module's root name; a
core module by the path of the file the search path finds, which is not the file actually
loaded if the search path changed after the import; and a `ctorIdx` by equality with the terms
Lean builds and by the attributes its `_impl` holds when the command runs, which trusts that
`getObjTagNat`, the core library's tag reader, returns the constructor index and that the
compiler runs `_impl` as written when it carries none of those attributes.
The case of a core module found outside the toolchain is tested only by a probe outside the
library build: the library build cannot place a module under `Std`. These, and the other
bypasses of a mark scan found by exploration in the design, are the **residual** of
`markScan`, and the kernel comparison of the text is the upgrade that removes them.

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
* The issuer of the inventory and of the outside refutations is trusted: an inventory and
  refutations reissued together with the runs detect nothing.

## The judgement before generation (`judge`)

`judge d inv refuted` returns the `CandidateId` that generation would return, or why not, and
returns no code:

1. **the two-way audit** (`audit`): the claims of the input are the derived claims, as
   multisets;
2. `Offer.generate` on the input with its claims **replaced by the derived claims**;
3. **fail-closed against outside refutations**: every record of `refuted` with the id of a
   requirement asked of the chosen offer refuses, whatever its subject (none, or that of an
   older text), its range and its stated level (`Offer.generateDerived_refuted_outside`);
4. **complete against an outside inventory** (`Assurance.checkComplete inv`).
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
  completeness (`complete_redundant`). -/
  inventory : Option Assurance.ClaimInventory := none
  refuted : List Assurance.Claim

/-- **The inventory of the claims `cs` themselves**: for each id and subject, how many of `cs`
have them. -/
def inventoryOf (cs : List Assurance.Claim) : Assurance.ClaimInventory :=
  fun id s => cs.countP fun c => c.id == id && c.subject == s

/-- The inventory a submission's claims `cs` are checked against: the outside issuer's when
given, else the derived one. -/
def Submission.inventoryFor (s : Submission) (cs : List Assurance.Claim) :
    Assurance.ClaimInventory :=
  s.inventory.getD (inventoryOf cs)

/-- Every site, each once. -/
def sites : List Site := [.rust, .wgsl]

theorem mem_sites (s : Site) : s ∈ sites := by cases s <;> simp [sites]

/-- **The environments asked**, site by site, as a record shows them. -/
def Submission.asked (s : Submission) : List (Site × List String) :=
  sites.map fun st => (st, s.environments st)

/-- **Whether an outside inventory is missing where it is required**: no inventory, and more
than one environment asked at some site. Without an outside issuer, an environment dropped from
both the environments and the runs leaves claims that are complete against their own inventory
(`complete_redundant`), so nothing else would see the drop. -/
def Submission.inventoryMissing (s : Submission) : Bool :=
  s.inventory.isNone && sites.any fun st => 1 < (s.environments st).length

/-- The refusal of a submission whose inventory is missing (`Submission.inventoryMissing`). -/
def inventoryRequired : String :=
  "an outside inventory is required when more than one environment is asked"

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
  deriving DecidableEq, Repr

def GateVerdict.isPass : GateVerdict → Bool
  | .pass => true
  | _ => false

def GateVerdict.text : GateVerdict → String
  | .pass => "pass"
  | .fail w => s!"fail: {w}"
  | .unchecked w => s!"unchecked: {w}"

/-- **How the printed text was checked**: by the kernel, by the mark scan (the compiled printer
computed it, and nothing it reaches carries a substitution mark), or not at all. -/
inductive TextCheck where
  | kernel
  | markScan
  | unchecked (why : String)
  deriving DecidableEq, Repr

/-- `kernel` and `markScan` are accepted; `unchecked` is not. -/
def TextCheck.accepted : TextCheck → Bool
  | .unchecked _ => false
  | _ => true

def TextCheck.text : TextCheck → String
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
def failingVerdicts (axioms candidate : GateVerdict) (text : TextCheck) : List String :=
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

/-- **Why generation from evidence refuses.** -/
inductive EvidenceRefusal where
  /-- The derivation refused. -/
  | derivation (rs : List DeriveRefusal)
  /-- A verdict of the report is `fail` or `unchecked`. -/
  | unverified (failing : List String)
  /-- The claims passed are not the derived claims: their numbers. -/
  | audit (passed derived : Nat)
  /-- `Offer.generate` refused. -/
  | generation (r : Offer.GenerationRefusal)
  /-- Records refuted outside the derivation are read by requirements asked: their claim ids. -/
  | refutedOutside (claims : List String)
  /-- The derived claims are not complete against the outside inventory. -/
  | incomplete (failing : List Assurance.Requirement)

/-- A part of a fit as text. -/
def fitReasonText : FitReason → String
  | .domain => "domain"
  | .accuracy => "accuracy"
  | .site => "site"

/-- A refusal of a plan as text. -/
def planRefusalText : Refusal → String
  | .siteUnavailable s => s!"site {siteName s} unavailable"
  | .unmetAssurance r => s!"unmet {r.claim}"
  | .notLowerable msg => s!"not lowerable: {msg}"
  | .siteMismatch p r => s!"planned for {siteName p}, asked for {siteName r}"
  | .invalidName n => s!"invalid name {n}"

/-- Why an offer was dropped, as text. -/
def dropReasonText : DropReason → String
  | .reservedClaim id => s!"an entry has the code link's claim id {id}"
  | .unfit why => s!"unfit ({fitReasonText why})"
  | .fitUnknown why => s!"fit unknown ({fitReasonText why})"
  | .noFit => "no entry fits"
  | .ambiguous n => s!"{n} entries fit"
  | .siteUnavailable s => s!"site {siteName s} unavailable"
  | .noProof => "no proof"
  | .notGenerated r => s!"not generated: {planRefusalText r}"
  | .unmetAssurance f => s!"unmet {f.map (·.claim)}"

/-- Why the selection chose nothing, as text. -/
def selectionReasonText : Offer.RefusalReason → String
  | .profileUnsupported => "the profile is not empty"
  | .reservedClaim id => s!"a further requirement has the code link's claim id {id}"
  | .missingObjective mt => s!"no value of {mt.name} for a feasible offer"
  | .notChosen => "no candidate chosen"

/-- Why `Offer.generate` refused, as text. -/
def generationRefusalText : Offer.GenerationRefusal → String
  | .collisions cs => s!"offers share one candidate: {cs.map (·.labels)}"
  | .selection _ dropped reason =>
    s!"{selectionReasonText reason}; dropped: {dropped.map (dropReasonText ·.2)}"
  | .profileUnsupported => "the profile is not empty"

/-- A refusal as text. -/
def EvidenceRefusal.text : EvidenceRefusal → String
  | .derivation rs => "no claims derived: " ++ "; ".intercalate (rs.map (·.text))
  | .unverified f => "not verified: " ++ "; ".intercalate f
  | .audit p d => s!"the claims passed ({p}) are not the derived claims ({d})"
  | .generation g => s!"generation refused ({generationRefusalText g})"
  | .refutedOutside ids => s!"refuted outside the derivation: {ids}"
  | .incomplete f => s!"incomplete against the inventory: {f.map (·.claim)}"

/-- **A generation from derived claims**, with the claims it rests on and the report. -/
structure Generation (input : GenerationInput m need conv) where
  generated : Offer.Generated m need conv
  claims : List Assurance.Claim
  report : AxiomReport input

end Evidentc.Realization.Evidence

namespace Evidentc.Realization

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization.Evidence

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {input : GenerationInput m need conv}

/-- What the generation asked of the claims for the offer it chose. -/
def Offer.chosenProfile (input : GenerationInput m need conv) (g : Offer.Generated m need conv) :
    Assurance.Profile :=
  g.chosen.offer.feasibleProfile g.chosen.member input g.code

/-- The judgement before generation: audit, generate with the derived claims, outside
refutations, outside inventory. Private: outside this module it gives no code. -/
private def checked (d : Derived input) (inv : Assurance.ClaimInventory)
    (refuted : List Assurance.Claim) : Except EvidenceRefusal (Offer.Generated m need conv) :=
  if audit input.claims d.claims then
    match Offer.generate { input with claims := d.claims } with
    | .error r => .error (.generation r)
    | .ok g =>
      match (Offer.chosenProfile input g).filter (fun r => refuted.any (·.id == r.claim)) with
      | [] =>
        match Assurance.checkComplete inv d.claims (Offer.chosenProfile input g) with
        | .met => .ok g
        | .unmet f => .error (.incomplete f)
      | hit@(_ :: _) => .error (.refutedOutside (hit.map (·.claim)))
  else .error (.audit input.claims.length d.claims.length)

/-- **Generate from derived claims**: refuse unless every verdict of the report is `pass`, then
the judgement of `judge`; the result carries the claims and the report. -/
def Offer.generateDerived (d : Derived input) (r : AxiomReport input)
    (inv : Assurance.ClaimInventory) (refuted : List Assurance.Claim) :
    Except EvidenceRefusal (Generation input) :=
  if r.passed then (checked d inv refuted).map fun g => ⟨g, d.claims, r⟩
  else .error (.unverified r.failing)

variable {d : Derived input} {inv : Assurance.ClaimInventory} {refuted : List Assurance.Claim}
  {g : Offer.Generated m need conv}

private theorem checked_ok (h : checked d inv refuted = .ok g) :
    input.claims.Perm d.claims ∧ Offer.generate { input with claims := d.claims } = .ok g ∧
      (∀ r ∈ Offer.chosenProfile input g, ∀ c ∈ refuted, c.id ≠ r.claim) ∧
      Assurance.checkComplete inv d.claims (Offer.chosenProfile input g) = .met := by
  unfold checked at h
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
          refine ⟨audit_iff.1 ha, hg, ?_, hm⟩
          intro r hr c hc hid
          have := List.filter_eq_nil_iff.1 hnil r hr
          exact this (List.any_eq_true.2 ⟨c, hc, beq_iff_eq.2 hid⟩)
        · cases h
      · cases h
  · cases h

variable {r : AxiomReport input} {res : Generation input}

/-- **Generation refuses unless every verdict is `pass`.** -/
theorem Offer.generateDerived_passed (h : Offer.generateDerived d r inv refuted = .ok res) :
    r.passed = true ∧ res.report = r ∧ res.claims = d.claims := by
  unfold Offer.generateDerived at h
  cases hp : r.passed with
  | false => simp [hp] at h
  | true =>
    simp only [hp, ite_true] at h
    cases hc : checked d inv refuted with
    | error e => rw [hc] at h; cases h
    | ok g => rw [hc] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-- A verdict `fail` or `unchecked` refuses. -/
theorem Offer.generateDerived_unverified (hp : r.passed = false) :
    Offer.generateDerived d r inv refuted = .error (.unverified r.failing) := by
  simp [Offer.generateDerived, hp]

/-- **What generation from derived claims accepts**: every verdict `pass`; claims passed equal
to the derived claims as multisets; a generation of the input with the derived claims; no
outside refutation with the id of a requirement asked of the offer chosen; the derived claims
complete against the outside inventory. -/
theorem Offer.generateDerived_ok (h : Offer.generateDerived d r inv refuted = .ok res) :
    r.passed = true ∧ input.claims.Perm d.claims ∧
      Offer.generate { input with claims := d.claims } = .ok res.generated ∧
      (∀ q ∈ Offer.chosenProfile input res.generated, ∀ c ∈ refuted, c.id ≠ q.claim) ∧
      Assurance.checkComplete inv d.claims (Offer.chosenProfile input res.generated) = .met := by
  have hp := (Offer.generateDerived_passed h).1
  unfold Offer.generateDerived at h
  simp only [hp, ite_true] at h
  cases hc : checked d inv refuted with
  | error e => rw [hc] at h; cases h
  | ok g =>
    rw [hc] at h; cases h
    exact ⟨hp, checked_ok hc⟩

/-- **Generation from derived claims never rests on a `proven` claim.** -/
theorem Offer.generateDerived_not_proven (h : Offer.generateDerived d r inv refuted = .ok res) :
    ∀ c ∈ input.claims, c.status ≠ .proven := fun c hc =>
  derive_not_proven d c ((Offer.generateDerived_ok h).2.1.mem_iff.1 hc)

/-- **An outside refutation with the id of a requirement asked refuses**, whatever its subject,
its range and its stated level. -/
theorem Offer.generateDerived_refuted_outside {c : Assurance.Claim} {q : Assurance.Requirement}
    (hc : c ∈ refuted) (hq : q ∈ Offer.chosenProfile input res.generated)
    (hqc : c.id = q.claim) : Offer.generateDerived d r inv refuted ≠ .ok res :=
  fun h => (Offer.generateDerived_ok h).2.2.2.1 q hq c hc hqc

/-- **Complete against the outside inventory.** -/
theorem Offer.generateDerived_inventory (h : Offer.generateDerived d r inv refuted = .ok res) :
    ∀ q ∈ Offer.chosenProfile input res.generated,
      d.claims.countP q.reads = inv q.claim q.subject :=
  fun q hq => (Assurance.checkComplete_met_iff.1 (Offer.generateDerived_ok h).2.2.2.2 q hq).1

/-- **No generation from derived claims has further requirements**: they are not derived. -/
theorem Offer.generateDerived_further (_h : Offer.generateDerived d r inv refuted = .ok res) :
    input.request.further = [] :=
  derived_further d

end Evidentc.Realization

namespace Evidentc.Realization.Evidence

open Evidentc Evident.Computation Evident.Verification

variable {α : Type} {m : α → Nat} {need : Need Site α} {conv : Convention need.interface}
  {input : GenerationInput m need conv}

/-- **The judgement before generation**: the `CandidateId` generation would return, or why not.
It returns no code. -/
def judge (d : Derived input) (inv : Assurance.ClaimInventory) (refuted : List Assurance.Claim) :
    Except EvidenceRefusal CandidateId :=
  (Realization.checked d inv refuted).map (·.chosen.offer.candidateId)

/-- A status as text. -/
def statusText : Assurance.Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

/-- **Why each run's claims do not support generation**: for each run asked whose derived
claims are not all `tested`, the offer, the environment and each such claim with its status
and evidence (the failure, the mismatches, or why the file is unreadable). -/
def Derived.reasons (d : Derived input) : List String :=
  d.sets.filterMap fun (k, cs) =>
    match cs.filter (·.status != .tested) with
    | [] => none
    | bad => some (s!"{k.offer.label} in {k.environment}: " ++
        "; ".intercalate (bad.map fun c => s!"{c.id} {statusText c.status}: {c.evidence}"))

/-- A refusal with the reasons of each run when the generation refused. -/
def refusalText (d : Derived input) : EvidenceRefusal → String
  | .generation r =>
    (EvidenceRefusal.generation r).text ++
      (match d.reasons with
        | [] => ""
        | rs => ": " ++ " | ".intercalate rs)
  | e => e.text

/-- Whether a character is escaped before a refusal is printed: a control character
(U+0000–U+001F, U+007F) or a line or paragraph separator (U+2028, U+2029). -/
def escaped (c : Char) : Bool :=
  c.toNat < 0x20 || c.toNat == 0x7F || c.toNat == 0x2028 || c.toNat == 0x2029

/-- A text with each `escaped` character written `\u{XXXX}` (four hex digits), so a value read
from a file cannot break or recolour the line it is printed on. -/
def escapeControl (s : String) : String :=
  s.foldl (fun acc c =>
    if escaped c then
      let ds := Nat.toDigits 16 c.toNat
      acc ++ "\\u{" ++ String.ofList (List.replicate (4 - ds.length) '0' ++ ds) ++ "}"
    else acc.push c) ""

/-- The encoding of the offer at position `i` of the job's input: what the kernel computes. -/
def Job.keyAt (job : Job m need conv) (i : Nat) : Option (List Nat) :=
  (job.input.offers[i]?).map (·.candidateId.encode)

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
(`escapeControl`). A submission whose inventory is missing (`Submission.inventoryMissing`)
refuses first. The command evaluates this once, compares `Job.keyAt` and `Job.textAt` at the
returned position in the kernel, and stores the returned text (`Job.choose_ok`). -/
def Job.choose (job : Job m need conv) : Except String (Nat × Accepted) :=
  if job.submission.inventoryMissing then .error inventoryRequired else
  match derive job.input job.submission.references job.submission.environments
      job.submission.runs with
  | .error rs => .error (escapeControl (EvidenceRefusal.derivation rs).text)
  | .ok d =>
    match Realization.checked d (job.submission.inventoryFor d.claims) job.submission.refuted with
    | .error e => .error (escapeControl (refusalText d e))
    | .ok g =>
      match job.input.offers.findIdx? (·.candidateId == g.chosen.offer.candidateId) with
      | none => .error "the chosen offer is not among the input's offers"
      | some i =>
        .ok (i, { key := g.chosen.offer.candidateId.encode, label := g.chosen.offer.label
                  text := g.code.print, digest := Offer.textRef g.code.print
                  outsideInventory := job.submission.inventory.isSome })

/-- **What the one evaluation returns is the generation's**: a submission whose inventory is
not missing; the derivation `d` of the job; a generation `g` that `Offer.generateDerived`
returns under every report that passes; the label, the text and the digest of `g`'s code; and,
at the returned position, the encoding (`Job.keyAt`) and the printed text (`Job.textAt`) that
the kernel compares are the returned ones. -/
theorem Job.choose_ok {job : Job m need conv} {i : Nat} {a : Accepted}
    (h : job.choose = .ok (i, a)) :
    job.submission.inventoryMissing = false ∧
    ∃ d g, derive job.input job.submission.references job.submission.environments
        job.submission.runs = .ok d ∧
      (∀ r : AxiomReport job.input, r.passed = true →
        Offer.generateDerived d r (job.submission.inventoryFor d.claims) job.submission.refuted =
          .ok ⟨g, d.claims, r⟩) ∧
      a.label = g.chosen.offer.label ∧ a.text = g.code.print ∧ a.digest = Offer.textRef a.text ∧
      a.key = g.chosen.offer.candidateId.encode ∧
      job.keyAt i = some a.key ∧ job.textAt i = some a.text := by
  unfold Job.choose at h
  split at h
  · cases h
  · next hinv =>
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
          obtain ⟨-, hgen, -, -⟩ := checked_ok hg
          obtain ⟨-, -, -, -, -, -, -, hck, -⟩ := Offer.generate_ok hgen
          have hcode : g.chosen.offer.code? job.input.name = .ok g.code :=
            (Plan.check_ok_iff.1 hck).1
          refine ⟨by simpa using hinv, d, g, hd, fun r hr => ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · simp [Offer.generateDerived, hr, hg]; rfl
          · simp [Job.keyAt, List.getElem?_eq_getElem hlt, hid]
          · simp [Job.textAt, List.getElem?_eq_getElem hlt,
              (Offer.code?_of_candidateId hid job.input.name).1, hcode]

/-- **A missing inventory refuses**, before anything is derived. -/
theorem Job.choose_inventoryMissing {job : Job m need conv}
    (h : job.submission.inventoryMissing = true) : job.choose = .error inventoryRequired := by
  simp [Job.choose, h]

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

/-- The axioms a gated constant may depend on: Lean's three standard axioms. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `axs` outside the standard ones, in the order of their names. -/
def outsideStandard (axs : Array Name) : List Name :=
  (axs.toList.filter fun a => !standardAxioms.contains a).mergeSort fun a b =>
    a.toString ≤ b.toString

/-- A verdict as a term. -/
def GateVerdict.toExpr : GateVerdict → Expr
  | .pass => mkConst ``GateVerdict.pass
  | .fail w => mkApp (mkConst ``GateVerdict.fail) (Lean.toExpr w)
  | .unchecked w => mkApp (mkConst ``GateVerdict.unchecked) (Lean.toExpr w)

/-- Every constant reached from `roots` through the types and values of constants. -/
def reached (env : Environment) (roots : List Name) : Option (Array Name) := Id.run do
  let csimp := Compiler.CSimp.ext.getState env
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut out := #[]
  let mut fuel := 1000000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => return some out
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      out := out.push n
      if let some info := env.find? n then
        let used := info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
        todo := used.toList ++ todo
      -- What compiled code runs in place of `n`: the constants of its csimp theorem's type,
      -- and its `@[implemented_by]` target (so a generated `ctorIdx._impl` is scanned too).
      if let some e := csimp.map.find? n then
        if let some thm := env.find? e.thmName then
          todo := thm.type.getUsedConstants.toList ++ todo
      if let some target := Compiler.implementedByAttr.getParam? env n then
        todo := target :: todo
  -- The limit was reached before the walk ended: no partial closure is returned.
  return none

/-- **The modules of the core library**, among the modules of `names`: a module under `Init`,
`Std` or `Lean` whose `.olean`, found on the search path as an import finds it, lies under the
toolchain's own library directory. A module whose file is not found there, or whose path
cannot be read, is not in the set, and is scanned. -/
def coreModules (env : Environment) (names : Array Name) : IO (Std.HashSet Nat) := do
  let lib ← IO.FS.realPath (← getLibDir (← getBuildDir))
  let sp ← searchPathRef.get
  let mut seen : Std.HashSet Nat := {}
  let mut core : Std.HashSet Nat := {}
  for n in names do
    let some idx := env.getModuleIdxFor? n | continue
    if seen.contains idx.toNat then continue
    seen := seen.insert idx.toNat
    let m := env.header.moduleNames[idx.toNat]!
    let root := m.getRoot
    unless root == `Init || root == `Std || root == `Lean do continue
    try
      let some p ← sp.findWithExt "olean" m | continue
      let rp ← IO.FS.realPath p
      if rp.toString.startsWith (lib.toString ++ "/") then core := core.insert idx.toNat
    catch _ => pure ()
  return core

/-- A constant whose substitution marks are scanned: every constant except those declared in a
module of `core`, whichever module declares it, with or without a declaration range. -/
def scanned (env : Environment) (core : Std.HashSet Nat) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => !core.contains idx.toNat

/-- The type, the value and the `_impl` value Lean's `mkCtorIdx` builds for an inductive with
more than one constructor (`Lean/Meta/Constructions/CtorIdx.lean` of the toolchain, rebuilt
step by step without adding a declaration). -/
def expectedCtorIdx (indName : Name) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (.inductInfo info) := (← getEnv).find? indName | return none
  unless info.numCtors > 1 do return none
  let casesOnName := mkCasesOnName indName
  let us := info.levelParams.map mkLevelParam
  forallBoundedTelescope info.type (info.numParams + info.numIndices) fun xs _ => do
  withImplicitBinderInfos xs do
    let params : Array Expr := xs[:info.numParams]
    let indices : Array Expr := xs[info.numParams:]
    let indType := mkAppN (Lean.mkConst indName us) xs
    let natType := Lean.mkConst ``Nat
    let declType ← mkForallFVars xs (← mkArrow indType natType)
    let declValue ← withLocalDeclD `x indType fun x => do
      let motive ← mkLambdaFVars (indices.push x) natType
      let mut value := Lean.mkConst casesOnName (Level.one :: us)
      value := mkAppN value params
      value := mkApp value motive
      value := mkAppN value indices
      value := mkApp value x
      for c in info.ctors do
        let cInfo ← getConstInfoCtor c
        let cType ← instantiateForall cInfo.type params
        let alt ← forallBoundedTelescope cType cInfo.numFields fun ys _ =>
          mkLambdaFVars ys <| mkRawNatLit cInfo.cidx
        value := mkApp value alt
      mkLambdaFVars (xs.push x) value
    let implValue ← forallTelescope declType fun args _ => do
      let discr := args[args.size - 1]!
      let ty ← inferType discr
      mkLambdaFVars args (mkApp2 (Lean.mkConst ``getObjTagNat [← getLevel ty]) ty discr)
    return some (declType, declValue, implValue)

/-- **The `ctorIdx` Lean generates for an inductive `T`**: `n` is `T.ctorIdx`, its type and
value are equal (`==` on `Expr`) to what `mkCtorIdx` builds for `T` (`expectedCtorIdx`), its
`@[implemented_by]` target is `n._impl`, and `n._impl` is an unsafe definition of the same type
whose value is equal to the one `mkCtorIdx` builds (`getObjTagNat` of the argument) and which
carries no `@[implemented_by]`, `@[extern]` or `@[csimp]`, as the environment holds them when the
command runs (so one attached later by `attribute [...]` counts). A definition with the same
terms written by hand under `set_option genCtorIdx false` is the same function, so it is
accepted alike. -/
def generatedCtorIdx (n : Name) : MetaM Bool := do
  let env ← getEnv
  let .str t "ctorIdx" := n | return false
  let some (.inductInfo ind) := env.find? t | return false
  let some (.defnInfo d) := env.find? n | return false
  unless d.levelParams == ind.levelParams do return false
  unless Compiler.implementedByAttr.getParam? env n == some (n ++ `_impl) do return false
  let some (.defnInfo im) := env.find? (n ++ `_impl) | return false
  unless im.safety == .unsafe && im.levelParams == ind.levelParams do return false
  -- `_impl` itself carries no substitution, whenever it was attached.
  if (Compiler.implementedByAttr.getParam? env (n ++ `_impl)).isSome ||
      isExtern env (n ++ `_impl) ||
      ((Compiler.CSimp.ext.getState env).map.find? (n ++ `_impl)).isSome then
    return false
  let some (ty, value, implValue) ← expectedCtorIdx t | return false
  return d.type == ty && d.value == value && im.type == ty && im.value == implValue

/-- **An opaque that `partial def` produced, in an imported module of the library**: the
opaque is safe, and Lean's `n._unsafe_rec` (a definition of safety `partial` in the same
module, the body that compiled code runs) exists beside it; and the module is imported (not
the one being elaborated) and under the root `Evidentc`. -/
def trustedPartial (env : Environment) (n : Name) : Bool :=
  let fromPartial := match env.find? n, env.find? (n ++ `_unsafe_rec) with
    | some (.opaqueInfo o), some (.defnInfo d) =>
      !o.isUnsafe && d.safety == .partial &&
        env.getModuleIdxFor? n == env.getModuleIdxFor? (n ++ `_unsafe_rec)
    | _, _ => false
  fromPartial && match env.getModuleIdxFor? n with
    | none => false
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `Evidentc

/-- The substitution marks of the constants scanned: `implemented_by`, `extern` and an `opaque`
other than a trusted partial (each a mark); the trusted partials; and the `csimp` replacements
with the theorems behind them, which the command judges by their axioms. -/
def substitutionMarks (env : Environment) (core : Std.HashSet Nat) (generated : Std.HashSet Name)
    (names : Array Name) : List String × List String × List (Name × Name) := Id.run do
  let csimp := Compiler.CSimp.ext.getState env
  let mut bad := []
  let mut partials := []
  let mut csimps := []
  for n in names do
    unless scanned env core n do continue
    if (Compiler.implementedByAttr.getParam? env n).isSome && !generated.contains n then
      bad := s!"implemented_by {n}" :: bad
    if isExtern env n then bad := s!"extern {n}" :: bad
    if let some e := csimp.map.find? n then csimps := (n, e.thmName) :: csimps
    if let some (.opaqueInfo _) := env.find? n then
      if trustedPartial env n then partials := s!"trusted partial: {n}" :: partials
      else bad := s!"opaque {n}" :: bad
  return (bad.reverse, partials.reverse, csimps.reverse)

/-- What `#generate_with_evidence job as name` records on acceptance: the constant's name, the
digest it holds and the job. -/
structure GeneratedRecord where
  name : Name
  digest : String
  job : Name
  deriving Inhabited

/-- **The record of generated constants**, persistent across imports and written by
`#generate_with_evidence … as name` alone in this library. -/
initialize generatedExt :
    SimplePersistentEnvExtension GeneratedRecord (NameMap GeneratedRecord) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.name r
    addImportedFn := fun as =>
      as.foldl (fun m a => a.foldl (fun m r => m.insert r.name r) m) {} }

/-- **Whether a `GeneratedText` constant came from the command**: `n` is recorded in
`generatedExt`, its type is `GeneratedText` of the recorded job's input, the kernel finds its
digest equal to the recorded one, and the text the kernel finds in it is a literal whose digest
(`Offer.textRef`) is that digest. Returns the record; throws otherwise. -/
def verifyGenerated (n : Name) : MetaM GeneratedRecord := do
  let env ← getEnv
  let some r := (generatedExt.getState env).find? n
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
def elabVerifyGenerated : CommandElab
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
unsafe def elabGenerateWithEvidence : CommandElab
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
    -- 4. the mark scan, over the closure of the roots (the printer included). A `csimp`
    -- replacement is accepted only when its theorem passes the axiom allowlist.
    let scan : Option (List String × List String) ←
      try
        let some closure := reached env roots | throwError "the walk reached its limit"
        let core ← coreModules env closure
        let mut generated : Std.HashSet Name := {}
        for n in closure do
          if scanned env core n && (Compiler.implementedByAttr.getParam? env n).isSome then
            if ← liftTermElabM (generatedCtorIdx n) then generated := generated.insert n
        let (bad, partials, csimps) := substitutionMarks env core generated closure
        let mut bad := bad
        let mut accepted := []
        for (f, thm) in csimps do
          match outsideStandard (← collectAxioms thm) with
          | [] => accepted := accepted ++ [s!"accepted csimp: {f} by {thm}"]
          | out => bad := bad ++ [s!"csimp {f} (its theorem {thm} depends on {out})"]
        pure (some (bad, partials ++ accepted))
      catch _ => pure none
    let scanResult := scan.map (·.1)
    let trusted := (scan.map (·.2)).getD []
    -- 1. axioms.
    let axiomsV ←
      try
        let mut out : List Name := []
        for c in roots do
          out := out ++ outsideStandard (← collectAxioms c)
        pure (if out.isEmpty then GateVerdict.pass
          else .fail s!"depends on {out.eraseDups}")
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
    let textE : Expr := match textV with
      | .kernel => Lean.mkConst ``TextCheck.kernel
      | .markScan => Lean.mkConst ``TextCheck.markScan
      | .unchecked w => mkApp (Lean.mkConst ``TextCheck.unchecked) (toExpr w)
    let reportE := mkAppN (Lean.mkConst ``AxiomReport.mk) ((args.push inputE) ++
      #[toExpr name, axiomsV.toExpr, candV.toExpr, textE, toExpr (scanResult.getD []),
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
        modifyEnv (generatedExt.addEntry · { name := outName, digest := a.digest, job := name })
      logInfo m!"accept {name}: {escapeControl msg}"
    | _, _ =>
      logErrorAt i m!"refuse {name}: {escapeControl (EvidenceRefusal.unverified failing).text}"
  | _ => throwUnsupportedSyntax

end Evidentc.Realization.Evidence

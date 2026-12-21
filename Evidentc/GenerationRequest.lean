import Lean

/-!
# Generation requests and their consistency check

This module checks that a generation request agrees with the Lean environment and with a file
tree, and derives the files written by hand; it stops there: it generates nothing, selects,
prunes, places, names or renders nothing, and reads no file contents.

A generation request (`GenerationRequest`) is plain Lean data that a consumer of the library
writes about its own generator:

* each generated file, by its path in the consumer's tree (`File`); a file with no exports is a
  data file, such as test vectors;
* for each generated file, the items it exports (`Export`): the emitted name, where the item
  comes from (`Source`: a Lean definition that the generator lowers, or contract glue, generator
  text that enforces part of a named contract on the host side, such as a parameter type that
  excludes a value), its role (`Role`: part of the supported API, or kept for tests only), and
  the contract-glue items that enforce its precondition for its callers (`Export.enforcedBy`),
  named by their emitted names, which are unique among the contract glue of an output target;
* the files of the tree that are written by hand.

Output targets. A file's output target is the extension of its path (`File.target`: `rs`,
`wgsl`, `wesl`), so the target is stated once, by the path that the generator writes. It names
the language of the file, not where its code runs: Rust host code may drive a shader's execution.
One logical export, identified by its emitted name and its source, may be emitted to several
targets, as one `Export` in a file of each, with its role stated per file and therefore per
target. Contract-glue names are unique per target. A name in `enforcedBy` of an export of a file
of target `t` binds to the contract glue of that name in files of `t` when there is any, and
otherwise to the contract glue of that name in the other targets (`boundGlue`), such as a Rust
buffer builder that enforces the precondition of a shader item. Contract glue of a name in the
export's own target therefore shadows glue of that name in every other target. A name that binds
across targets must find its glue in one other target only: glue of that name in files of two or
more other targets is rejected (`ambiguousEnforcer`), since the link would not say which of them
enforces the precondition. This holds by design even when every such glue names the same
contract: roles may differ per target, so it is still not decided which glue guards the
precondition. To state such a link, emit the glue in the export's own target, or rename it.
The precondition of a logical export is its source's, which does not depend on the target; so
when two emissions of one logical export in files of two different targets both bind enforcers,
the contracts of those enforcers must be the same (otherwise `enforcerMismatch`). An emission
that binds no enforcer is not compared with one that does: its enforcer is missing from the
request, not mismatched, and nothing requires it to be stated.
Emissions in files of one target are not compared, so a request whose files all have one target
is judged as when contract-glue names were unique request-wide.

What a request states, and what it does not. Five things are kept apart, and a request states,
and this check reads, only the first and the last: the output target (the language of a file,
from its path);
where code executes (host or device), which a request does not state; dependencies between
generated items, which it does not state; data flow between them, which it does not state; and
enforcement, which contract glue a request names as enforcing an export's precondition
(`enforcedBy`). The check is about the request as stated. It does not show that the glue runs
before the export, that it stands between the export and its callers, or that the contract is
enforced when the code runs: a cross-target link is accepted in either direction (glue of a shader
target named as the enforcer of a Rust export is accepted like a Rust buffer builder named for a
shader item), and the choice is the author's. The identity of a contract and the identity of the
glue that enforces it are kept apart: two glue items of one contract in two other targets are two
enforcers, and naming them by one name is ambiguous (`ambiguousEnforcer`). Nor is the extension
checked against a list of languages: a mistyped or unknown extension (`.RS`, `.wgls`, `.txt`, or
none) is an output target of its own.

`check has tree r` lists every violation (`Error`): a path generated twice or listed twice as
hand-written, a name exported twice by one file, a contract-glue name used twice in one output
target, a declaration or contract for which `has` answers `false`, a generated or hand-written
file missing from the tree, a file claimed by both owners, a file of the tree that no owner
claims, an enforcer named by `enforcedBy` that binds to no contract-glue export, an `api` export
whose enforcer binds only to test-only glue, a contract-glue export that names itself as its
enforcer, two emissions of one logical export in different targets whose enforcers enforce
different contracts, and an enforcer name that binds across targets to glue in two or more of
them. A violation rejects the whole request: `check` never narrows it, and
nothing here repairs it. An element that occurs `k` times is reported `k` times.

Paths are compared as strings and not normalised (`src/a.rs`, `./src/a.rs` and `src//a.rs` are
three paths). A mismatch of spellings between the request and the tree therefore falls on the
reject side, as a generated file missing from the tree and a file of the tree that no owner
claims, provided that the tree lists each file once, in one spelling.

`checkEnv env` is `check` with `exportable env` as `has`. A name is exportable when the
environment holds it as a definition (`ConstantInfo.defnInfo`) and it is not a declaration that
Lean generates for its own use: an internal or private name (a private declaration is not
visible to a generator outside its module), a matcher, an auxiliary recursor (`casesOn`,
`recOn`, `brecOn`, `below`), `noConfusion` or `noConfusionType`. A theorem, an axiom, a
recursor, a constructor, an inductive type and an `opaque` constant are not definitions and are
rejected: an `opaque` constant has no value that a generator could unfold and lower. A
`partial def` is an `opaque` constant (its Lean body is not its value in the environment), and so is
an `@[extern]` `opaque`: both are rejected. A `def` keeps its value, its Lean body, when it
also carries `@[implemented_by]` or `@[extern]`, and at this stage the declaration check accepts
it because it has that body. How a generator realizes such a definition (from its Lean body, or
otherwise) is a separate responsibility, the generator's, and this module does not decide or
check it. A definition by well-founded recursion, an instance and a structure
projection are definitions and are accepted. The same test applies to the contract that contract
glue names: a contract is expected to be a definition, and a contract written as an inductive
`Prop` is rejected.

Enforcement links are checked one by one: contract glue that names itself is rejected
(`selfEnforcer`), but a longer cycle among contract-glue items (`g` enforced by `h` and `h` by
`g`) is accepted. Only self-reference is rejected for now: whether longer cycles are rejected,
and whether `enforcedBy` is derived from the contracts instead of stated, are a separate design
question, not decided here.

What is proven:

* `check_eq_nil_iff`: `check has tree r` is `[]` exactly when the request satisfies
  `Valid has tree r`, the conditions that `check` decides, each as a proposition. It is close to
  a restatement of `check`'s clauses: what it adds is that each clause, a filter over lists,
  means the condition its field states. `checkEnv_eq_nil_iff` is the same for `exportable env`;
* `handWrittenOf_partition` and `handWrittenOf_disjoint`: the derived hand-written list
  (`handWrittenOf`, the files of the tree that the request does not generate) gives every file
  of the tree exactly one owner;
* `check_derived`: with the derived hand-written list, no violation of ownership is left (a file
  of both owners, an unowned file, a missing hand-written file);
* `boundGlue_spec` and `boundGlue_sameTarget`: an enforcer name binds only to contract glue of
  that name, and only to glue of the export's own target when that target has glue of that name.

What is not proven, and stays with the consumer: that `exportable` is the right notion of a
declaration a generator may lower (it is tested on the examples below, not proven); that a
generated file contains the items the request states (no file content is read); that an
`enforcedBy` link is right (it is stated, not derived from the contract), in particular that
glue of another target really stands between the export and its callers; and that the extension
of a path is the language of the file (`.WESL` and `.wesl` are two targets).

This module depends on Lean core only.
-/

namespace Evidentc.GenerationRequest

/-- Why an item is exported: part of the supported API, or kept for tests only (for example as
an oracle that a hand-written test of the generated library calls). A test-only item may not be
the enforcer of an `api` item. -/
inductive Role where
  | api
  | testOnly
  deriving Repr, BEq, DecidableEq

/-- Where an emitted item comes from: a Lean definition that the generator lowers, or contract
glue, generator text that enforces (part of) the named contract on the host side, such as a
typed wrapper or a buffer builder. -/
inductive Source where
  | decl (name : Lean.Name)
  | contractGlue (contract : Lean.Name)
  deriving Repr, BEq, DecidableEq

/-- The declaration a source names: the lowered definition, or the contract. -/
def Source.name : Source → Lean.Name
  | .decl n | .contractGlue n => n

/-- Whether the source is contract glue. -/
def Source.isGlue : Source → Bool
  | .decl _ => false
  | .contractGlue _ => true

/-- One exported item of a generated file. -/
structure Export where
  name : String
  source : Source
  role : Role := .api
  /-- The contract-glue exports, by name, that enforce this item's precondition for its
  callers. -/
  enforcedBy : List String := []
  deriving Repr, BEq, DecidableEq

/-- One generated file. A file with no exports is a data file (vectors, a manifest). Its output
target is the suffix of its path (`File.target`). -/
structure File where
  path : String
  exports : List Export := []
  deriving Repr, BEq, DecidableEq

/-- The output target of a file: the extension of its path (`rs`, `wgsl`, `wesl`), or `""` when
the path has none. It names the language the file is written in, not where its code runs. -/
def File.target (f : File) : String := (System.FilePath.mk f.path).extension.getD ""

end Evidentc.GenerationRequest

namespace Evidentc

open GenerationRequest in
/-- What a generator writes (`generated`) and which files of the tree are written by hand
(`handWritten`), as plain data. -/
structure GenerationRequest where
  generated : List File
  handWritten : List String
  deriving Repr

end Evidentc

namespace Evidentc.GenerationRequest

/-- The paths of the generated files. -/
def paths (r : GenerationRequest) : List String := r.generated.map (·.path)

/-- Every export of every generated file. -/
def exports (r : GenerationRequest) : List Export := r.generated.flatMap (·.exports)

/-- Every declaration the request names: the lowered definitions and the contracts that glue
enforces. -/
def decls (r : GenerationRequest) : List Lean.Name := r.exports.map (·.source.name)

/-- The names of the contract-glue exports. -/
def glueNames (r : GenerationRequest) : List String :=
  (r.exports.filter (·.source.isGlue)).map (·.name)

/-- The names of the contract-glue exports of role `api`. -/
def apiGlueNames (r : GenerationRequest) : List String :=
  (r.exports.filter fun e => e.source.isGlue ∧ e.role = .api).map (·.name)

/-- The output targets of the generated files, each once, in order of first occurrence. -/
def targets (r : GenerationRequest) : List String := (r.generated.map (·.target)).eraseDups

/-- The contract-glue exports of the files of target `t`. -/
def glueIn (r : GenerationRequest) (t : String) : List Export :=
  (r.generated.filter (·.target = t)).flatMap fun f => f.exports.filter (·.source.isGlue)

/-- The names of the contract-glue exports of the files of target `t`. -/
def glueNamesIn (r : GenerationRequest) (t : String) : List String := (r.glueIn t).map (·.name)

/-- The contract-glue exports that the enforcer name `g` of an export of a file of target `t`
binds to: the contract glue named `g` in files of `t` when there is any, and otherwise the
contract glue named `g` in the other targets (host-side glue, such as a buffer builder for a
shader item). -/
def boundGlue (r : GenerationRequest) (t g : String) : List Export :=
  if ((r.glueIn t).filter (·.name = g)).isEmpty then
    r.exports.filter fun e => e.source.isGlue ∧ e.name = g
  else (r.glueIn t).filter (·.name = g)

/-- The contracts of the contract glue that the enforcers of `e`, an export of `f`, bind to. -/
def contractsOf (r : GenerationRequest) (f : File) (e : Export) : List Lean.Name :=
  e.enforcedBy.flatMap fun g => (r.boundGlue f.target g).map (·.source.name)

/-- The elements of `l` that occur more than once, each as often as it occurs. -/
def dups (l : List String) : List String := l.filter fun x => l.count x > 1

/-- A violation of a request. -/
inductive Error where
  /-- Two generated files have this path. -/
  | duplicatePath (path : String)
  /-- The hand-written list names this path twice. -/
  | duplicateHand (path : String)
  /-- The file exports this name twice. -/
  | duplicateName (file name : String)
  /-- Two contract-glue exports in files of the output target `target` have this name. -/
  | duplicateGlue (target name : String)
  /-- The name is not exportable: not in the environment, not a definition, or a declaration
  that Lean generates for its own use (`exportable`). -/
  | notExportable (name : Lean.Name)
  /-- A generated file is not in the tree. -/
  | missingFile (path : String)
  /-- The path is both generated and written by hand. -/
  | bothOwners (path : String)
  /-- A file of the tree is neither generated nor written by hand. -/
  | unowned (path : String)
  /-- A hand-written file is not in the tree. -/
  | missingHand (path : String)
  /-- The export `name` of `file` names `enforcer` in `enforcedBy`, and it binds to no
  contract-glue export (`boundGlue`): no contract-glue export of the request has that name. -/
  | missingEnforcer (file name enforcer : String)
  /-- The `api` export `name` of `file` names `enforcer`, and every contract-glue export it
  binds to is test-only. -/
  | testOnlyEnforcer (file name enforcer : String)
  /-- The contract-glue export `name` of `file` names itself in `enforcedBy`. Only this
  self-loop is rejected: a cycle through two or more contract-glue items is accepted. -/
  | selfEnforcer (file name : String)
  /-- The export `name` of `file` and an export of the same name and source in a file of
  another output target both bind enforcers, and the contracts of those enforcers differ. -/
  | enforcerMismatch (file name : String)
  /-- The export `name` of `file` names `enforcer`, its own output target has no contract glue
  of that name, and contract glue of that name is in files of two or more other targets. -/
  | ambiguousEnforcer (file name enforcer : String)
  deriving Repr, BEq, DecidableEq

/-- Whether the error is about who owns a file of the tree. -/
def Error.isOwnership : Error → Bool
  | .bothOwners _ | .unowned _ | .missingHand _ => true
  | _ => false

/-- The contract-glue names used twice within one output target. -/
def duplicateGlues (r : GenerationRequest) : List Error :=
  r.targets.flatMap fun t => (dups (r.glueNamesIn t)).map (.duplicateGlue t)

/-- The enforcers that `enforcedBy` names and that bind to no contract-glue export. -/
def missingEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f => f.exports.flatMap fun e =>
    (e.enforcedBy.filter (r.boundGlue f.target · = [])).map (.missingEnforcer f.path e.name)

/-- The enforcers of `api` exports that bind only to test-only contract glue. -/
def testOnlyEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f => f.exports.flatMap fun e =>
    (e.enforcedBy.filter fun g => e.role = .api ∧ r.boundGlue f.target g ≠ [] ∧
      ∀ b ∈ r.boundGlue f.target g, b.role ≠ .api).map (.testOnlyEnforcer f.path e.name)

/-- The contract-glue exports that name themselves as their enforcer. -/
def selfEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f =>
    (f.exports.filter fun e => e.source.isGlue ∧ e.name ∈ e.enforcedBy).map
      fun e => .selfEnforcer f.path e.name

/-- Whether two lists of contracts hold the same elements. -/
abbrev sameContracts (a b : List Lean.Name) : Prop := (∀ c ∈ a, c ∈ b) ∧ ∀ c ∈ b, c ∈ a

/-- The exports whose bound enforcers' contracts differ from those of the same logical export
(the same name and source) in a file of another output target, each reported once. -/
def enforcerMismatches (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f =>
    (f.exports.filter fun e => r.contractsOf f e ≠ [] ∧
      ∃ f' ∈ r.generated, ∃ e' ∈ f'.exports, f'.target ≠ f.target ∧ e'.name = e.name ∧
        e'.source = e.source ∧ r.contractsOf f' e' ≠ [] ∧
        ¬ sameContracts (r.contractsOf f e) (r.contractsOf f' e')).map
      fun e => .enforcerMismatch f.path e.name

/-- Whether the file exports contract glue named `g`. -/
abbrev hasGlue (f : File) (g : String) : Prop := ∃ b ∈ f.exports, b.source.isGlue ∧ b.name = g

/-- The enforcer names that bind across targets to contract glue in files of two or more
targets. -/
def ambiguousEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f => f.exports.flatMap fun e =>
    (e.enforcedBy.filter fun g => (∀ b ∈ r.glueIn f.target, b.name ≠ g) ∧
      ∃ f₁ ∈ r.generated, ∃ f₂ ∈ r.generated, hasGlue f₁ g ∧ hasGlue f₂ g ∧
        f₁.target ≠ f₂.target).map (.ambiguousEnforcer f.path e.name)

/-- Every violation of `r` against the declarations for which `has` answers `true` and the
files of `tree`; `[]` means the request agrees with both (`check_eq_nil_iff`). -/
def check (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) : List Error :=
  (dups r.paths).map .duplicatePath ++
  (dups r.handWritten).map .duplicateHand ++
  r.generated.flatMap (fun f => (dups (f.exports.map (·.name))).map (.duplicateName f.path)) ++
  duplicateGlues r ++
  (r.decls.filter (! has ·)).map .notExportable ++
  (r.paths.filter (· ∉ tree)).map .missingFile ++
  (r.paths.filter (· ∈ r.handWritten)).map .bothOwners ++
  (tree.filter fun p => p ∉ r.paths ∧ p ∉ r.handWritten).map .unowned ++
  (r.handWritten.filter (· ∉ tree)).map .missingHand ++
  missingEnforcers r ++
  testOnlyEnforcers r ++
  selfEnforcers r ++
  enforcerMismatches r ++
  ambiguousEnforcers r

/-- The conditions that `check` decides, each as a proposition, in the order of its clauses. -/
structure Valid (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) : Prop where
  pathsNodup : r.paths.Nodup
  handNodup : r.handWritten.Nodup
  namesNodup : ∀ f ∈ r.generated, (f.exports.map (·.name)).Nodup
  glueNodup : ∀ f ∈ r.generated, (r.glueNamesIn f.target).Nodup
  declsExportable : ∀ n ∈ r.decls, has n = true
  generatedPresent : ∀ p ∈ r.paths, p ∈ tree
  disjoint : ∀ p ∈ r.paths, p ∉ r.handWritten
  covered : ∀ p ∈ tree, p ∈ r.paths ∨ p ∈ r.handWritten
  handPresent : ∀ p ∈ r.handWritten, p ∈ tree
  enforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
    r.boundGlue f.target g ≠ []
  apiEnforcedByApi : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
    e.role = .api → r.boundGlue f.target g ≠ [] → ∃ b ∈ r.boundGlue f.target g, b.role = .api
  notSelfEnforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, e.source.isGlue → e.name ∉ e.enforcedBy
  enforcersAgree : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ f' ∈ r.generated, ∀ e' ∈ f'.exports,
    f'.target ≠ f.target → e'.name = e.name → e'.source = e.source →
    r.contractsOf f e ≠ [] → r.contractsOf f' e' ≠ [] →
    sameContracts (r.contractsOf f e) (r.contractsOf f' e')
  enforcerUnambiguous : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
    (∀ b ∈ r.glueIn f.target, b.name ≠ g) →
    ∀ f₁ ∈ r.generated, ∀ f₂ ∈ r.generated, hasGlue f₁ g → hasGlue f₂ g →
      f₁.target = f₂.target

theorem dups_eq_nil_iff (l : List String) : dups l = [] ↔ l.Nodup := by
  unfold dups
  rw [List.filter_eq_nil_iff, List.nodup_iff_count_of_mem]
  constructor
  · intro h a ha
    have h1 := h a ha
    have h2 := List.count_pos_iff.mpr ha
    simp at h1; omega
  · intro h a ha; simp [h a ha]

theorem duplicateGlues_eq_nil_iff (r : GenerationRequest) : duplicateGlues r = [] ↔
    ∀ f ∈ r.generated, (r.glueNamesIn f.target).Nodup := by
  simp only [duplicateGlues, targets, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    dups_eq_nil_iff, List.mem_eraseDups, List.mem_map]
  constructor
  · intro h f hf; exact h _ ⟨f, hf, rfl⟩
  · rintro h _ ⟨f, hf, rfl⟩; exact h f hf

theorem missingEnforcers_eq_nil_iff (r : GenerationRequest) : missingEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy, r.boundGlue f.target g ≠ [] := by
  simp only [missingEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]

theorem testOnlyEnforcers_eq_nil_iff (r : GenerationRequest) : testOnlyEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
      e.role = .api → r.boundGlue f.target g ≠ [] →
        ∃ b ∈ r.boundGlue f.target g, b.role = .api := by
  simp only [testOnlyEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he g hg ha hn
    exact Classical.byContradiction fun hc =>
      h f hf e he g hg ⟨ha, hn, fun b hb hr => hc ⟨b, hb, hr⟩⟩
  · intro h f hf e he g hg ⟨ha, hn, hc⟩
    obtain ⟨b, hb, hr⟩ := h f hf e he g hg ha hn
    exact hc b hb hr

theorem selfEnforcers_eq_nil_iff (r : GenerationRequest) : selfEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, e.source.isGlue → e.name ∉ e.enforcedBy := by
  simp only [selfEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he hg hm
    exact h f hf e he ⟨hg, hm⟩
  · intro h f hf e he ⟨hg, hm⟩
    exact h f hf e he hg hm

theorem enforcerMismatches_eq_nil_iff (r : GenerationRequest) : enforcerMismatches r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ f' ∈ r.generated, ∀ e' ∈ f'.exports,
      f'.target ≠ f.target → e'.name = e.name → e'.source = e.source →
      r.contractsOf f e ≠ [] → r.contractsOf f' e' ≠ [] →
      sameContracts (r.contractsOf f e) (r.contractsOf f' e') := by
  simp only [enforcerMismatches, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he f' hf' e' he' ht hn hs hc hc'
    exact Classical.byContradiction fun hm => h f hf e he ⟨hc, f', hf', e', he', ht, hn, hs, hc', hm⟩
  · intro h f hf e he ⟨hc, f', hf', e', he', ht, hn, hs, hc', hm⟩
    exact hm (h f hf e he f' hf' e' he' ht hn hs hc hc')

theorem ambiguousEnforcers_eq_nil_iff (r : GenerationRequest) : ambiguousEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
      (∀ b ∈ r.glueIn f.target, b.name ≠ g) →
      ∀ f₁ ∈ r.generated, ∀ f₂ ∈ r.generated, hasGlue f₁ g → hasGlue f₂ g →
        f₁.target = f₂.target := by
  simp only [ambiguousEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he g hg hn f₁ h₁ f₂ h₂ hg₁ hg₂
    exact Classical.byContradiction fun ht => h f hf e he g hg ⟨hn, f₁, h₁, f₂, h₂, hg₁, hg₂, ht⟩
  · intro h f hf e he g hg ⟨hn, f₁, h₁, f₂, h₂, hg₁, hg₂, ht⟩
    exact ht (h f hf e he g hg hn f₁ h₁ f₂ h₂ hg₁ hg₂)

theorem check_eq_nil_iff (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) :
    check has tree r = [] ↔ Valid has tree r := by
  simp only [check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.filter_eq_nil_iff, dups_eq_nil_iff, decide_eq_true_eq, Bool.not_eq_true',
    Bool.not_eq_false, duplicateGlues_eq_nil_iff, missingEnforcers_eq_nil_iff,
    testOnlyEnforcers_eq_nil_iff, selfEnforcers_eq_nil_iff, enforcerMismatches_eq_nil_iff,
    ambiguousEnforcers_eq_nil_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨h1, h2, h3, h4, h5, fun p hp => by simpa using h6 p hp, h7, fun p hp => ?_,
      fun p hp => by simpa using h9 p hp, h10, h11, h12, h13, h14⟩
    have := h8 p hp
    by_cases hg : p ∈ r.paths
    · exact .inl hg
    · exact .inr (Classical.byContradiction fun hh => this ⟨hg, hh⟩)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    refine ⟨h1, h2, h3, h4, h5, fun p hp => by simpa using h6 p hp, h7, ?_,
      fun p hp => by simpa using h9 p hp, h10, h11, h12, h13, h14⟩
    intro p hp ⟨hg, hh⟩
    rcases h8 p hp with h | h
    · exact hg h
    · exact hh h

/-- Every export that an enforcer name binds to is contract glue of that name. -/
theorem boundGlue_spec (r : GenerationRequest) (t g : String) :
    ∀ b ∈ r.boundGlue t g, b.source.isGlue ∧ b.name = g := by
  intro b hb
  unfold boundGlue at hb
  split at hb
  · simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2
  · simp only [glueIn, List.mem_filter, List.mem_flatMap, decide_eq_true_eq] at hb
    obtain ⟨⟨_, _, _, hg⟩, hn⟩ := hb
    exact ⟨hg, hn⟩

/-- An enforcer name binds within its target when the target has contract glue of that name:
every export it binds to is then contract glue of a file of that target. -/
theorem boundGlue_sameTarget (r : GenerationRequest) (t g : String)
    (h : ∃ b ∈ r.glueIn t, b.name = g) : ∀ b ∈ r.boundGlue t g, b ∈ r.glueIn t := by
  intro b hb
  unfold boundGlue at hb
  split at hb
  · rename_i hs
    obtain ⟨c, hc, hn⟩ := h
    have : c ∈ (r.glueIn t).filter (·.name = g) := by simp [hc, hn]
    simp only [List.isEmpty_iff] at hs
    simp [hs] at this
  · exact (List.mem_filter.mp hb).1

/-- The hand-written files a tree implies: every file of the tree that the request does not
generate. -/
def handWrittenOf (tree : List String) (r : GenerationRequest) : List String :=
  tree.filter (· ∉ r.paths)

/-- The derived hand-written list gives every file of the tree exactly one owner. -/
theorem handWrittenOf_partition (tree : List String) (r : GenerationRequest) (p : String)
    (hp : p ∈ tree) :
    (p ∈ r.paths ∨ p ∈ handWrittenOf tree r) ∧ ¬ (p ∈ r.paths ∧ p ∈ handWrittenOf tree r) := by
  unfold handWrittenOf
  by_cases h : p ∈ r.paths <;> simp [h, hp]

/-- The derived hand-written list never claims a generated path, whatever the tree. -/
theorem handWrittenOf_disjoint (tree : List String) (r : GenerationRequest) :
    ∀ p ∈ r.paths, p ∉ handWrittenOf tree r := by
  intro p hp; unfold handWrittenOf; simp [hp]

/-- With the derived hand-written list, `check` reports no violation of ownership: what can be
left is duplicates, names that are not exportable, generated files missing from the tree, and
violations of enforcement. -/
theorem check_derived (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) :
    ∀ e ∈ check has tree { r with handWritten := handWrittenOf tree r },
      e.isOwnership = false := by
  intro e he
  simp only [check, List.mem_append] at he
  rcases he with
    ((((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl)
    | (obtain ⟨_, _, h⟩ := List.mem_flatMap.mp he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
    | (obtain ⟨_, _, h⟩ := List.mem_flatMap.mp he; obtain ⟨_, _, h'⟩ := List.mem_flatMap.mp h
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'; rfl)
    | skip
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact absurd hp.2 (handWrittenOf_disjoint tree r p hp.1)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_filter, decide_eq_true_eq] at hp
    exact absurd ((handWrittenOf_partition tree r p hp.1).1) (by
      rintro (h | h)
      · exact hp.2.1 h
      · exact hp.2.2 h)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_filter, decide_eq_true_eq, handWrittenOf] at hp
    exact absurd hp.1.1 hp.2

/-- Whether `n` names a declaration the request may export: a definition of the environment that
Lean does not generate for its own use (see the module documentation). `partial def` and
`opaque` constants are rejected; a `def` with `@[implemented_by]` or `@[extern]`, a definition by
well-founded recursion, an instance and a structure projection are accepted. -/
def exportable (env : Lean.Environment) (n : Lean.Name) : Bool :=
  !n.isInternal && !Lean.isPrivateName n && !Lean.Meta.isMatcherCore env n &&
  !Lean.isAuxRecursor env n && !Lean.isNoConfusion env n && !isNoConfusionType &&
  match env.find? n with
  | some (.defnInfo _) => true
  | _ => false
where
  isNoConfusionType : Bool :=
    match n with
    | .str ind "noConfusionType" => (env.find? ind matches some (.inductInfo _))
    | _ => false

/-- `check` with `exportable env` as `has`. -/
def checkEnv (env : Lean.Environment) (tree : List String) (r : GenerationRequest) :
    List Error :=
  check (exportable env) tree r

theorem checkEnv_eq_nil_iff (env : Lean.Environment) (tree : List String)
    (r : GenerationRequest) : checkEnv env tree r = [] ↔ Valid (exportable env) tree r :=
  check_eq_nil_iff _ _ _

/-- `checkEnv` with the environment of the current elaboration. -/
def checkInEnv (tree : List String) (r : GenerationRequest) : Lean.CoreM (List Error) := do
  pure (checkEnv (← Lean.getEnv) tree r)

/-! ## Examples: one accepted request, and each kind of violation -/

section Examples

private def exHas (n : Lean.Name) : Bool := n == `M.step || n == `M.contract

/-- `step` is lowered from `M.step` and enforced by the contract glue `seed`. -/
private def exOk : GenerationRequest where
  generated := [
    { path := "gen.rs", exports := [
        { name := "step", source := .decl `M.step, enforcedBy := ["seed"] },
        { name := "seed", source := .contractGlue `M.contract }] },
    { path := "vectors.txt" }]
  handWritten := ["lib.rs"]

private def exTree : List String := ["gen.rs", "vectors.txt", "lib.rs"]

private def exWith (exports : List Export) : GenerationRequest :=
  { exOk with generated := [{ path := "gen.rs", exports }, { path := "vectors.txt" }] }

#guard check exHas exTree exOk == []
#guard handWrittenOf exTree exOk == ["lib.rs"]

-- duplicatePath: a second file at a generated path
#guard check exHas exTree { exOk with generated := exOk.generated ++ [{ path := "gen.rs" }] } ==
  [.duplicatePath "gen.rs", .duplicatePath "gen.rs"]

-- duplicateHand: a hand-written path listed twice
#guard check exHas exTree { exOk with handWritten := ["lib.rs", "lib.rs"] } ==
  [.duplicateHand "lib.rs", .duplicateHand "lib.rs"]

-- duplicateName: one file exports a name twice
#guard check exHas exTree (exWith [{ name := "step", source := .decl `M.step },
    { name := "step", source := .decl `M.step }]) ==
  [.duplicateName "gen.rs" "step", .duplicateName "gen.rs" "step"]

-- duplicateGlue: two contract-glue exports of one name, in different files of one target
#guard check exHas (exTree ++ ["host.rs"]) { exOk with generated := exOk.generated ++
    [{ path := "host.rs", exports := [{ name := "seed", source := .contractGlue `M.contract }] }] } ==
  [.duplicateGlue "rs" "seed", .duplicateGlue "rs" "seed"]

-- notExportable: a lowered declaration, and a contract, for which `has` answers `false`
#guard check (fun n => n == `M.step) exTree exOk == [.notExportable `M.contract]
#guard check (fun n => n == `M.contract) exTree exOk == [.notExportable `M.step]

-- missingFile: a generated file that is not in the tree
#guard check exHas ["gen.rs", "lib.rs"] exOk == [.missingFile "vectors.txt"]

-- bothOwners: a generated path is also listed as hand-written
#guard check exHas exTree { exOk with handWritten := ["lib.rs", "gen.rs"] } ==
  [.bothOwners "gen.rs"]

-- unowned: a file of the tree that neither owner claims; a path spelt differently is both
-- missing and unowned, never accepted
#guard check exHas (exTree ++ ["stray.rs"]) exOk == [.unowned "stray.rs"]
#guard check exHas ["./gen.rs", "vectors.txt", "lib.rs"] exOk ==
  [.missingFile "gen.rs", .unowned "./gen.rs"]

-- missingHand: a hand-written file that is not in the tree
#guard check exHas exTree { exOk with handWritten := ["lib.rs", "gone.rs"] } ==
  [.missingHand "gone.rs"]

/-- `step`, lowered from `M.step` and enforced by `seed`, with the given role. -/
private def exStep (role : Role := .api) : Export :=
  { name := "step", source := .decl `M.step, role, enforcedBy := ["seed"] }

/-- `seed`, contract glue for `M.contract`, with the given role and enforcers. -/
private def exSeed (role : Role := .api) (enforcedBy : List String := []) : Export :=
  { name := "seed", source := .contractGlue `M.contract, role, enforcedBy }

-- missingEnforcer: the glue that `step` names is not exported, or is not contract glue
#guard check exHas exTree (exWith [exStep]) == [.missingEnforcer "gen.rs" "step" "seed"]
#guard check exHas exTree (exWith [exStep, { name := "seed", source := .decl `M.step }]) ==
  [.missingEnforcer "gen.rs" "step" "seed"]

-- testOnlyEnforcer: an `api` export enforced by test-only glue; a test-only export may be
#guard check exHas exTree (exWith [exStep, exSeed .testOnly]) ==
  [.testOnlyEnforcer "gen.rs" "step" "seed"]
#guard check exHas exTree (exWith [exStep .testOnly, exSeed .testOnly]) == []

-- selfEnforcer: contract glue that names itself as its enforcer
#guard check exHas exTree (exWith [exStep, exSeed .api ["seed"]]) ==
  [.selfEnforcer "gen.rs" "seed"]

/-- `exOk` with a shader file `gen.wesl` (output target `wesl`) that exports `exports`. -/
private def exShader (exports : List Export) : GenerationRequest :=
  { exOk with generated := exOk.generated ++ [{ path := "gen.wesl", exports }] }

private def exShaderTree : List String := exTree ++ ["gen.wesl"]

#guard (exShader []).targets == ["rs", "txt", "wesl"]

-- Per target: the same `step` and `seed` emitted to a second target are accepted, the roles of
-- one name may differ between targets, and a shader `step` with no shader `seed` binds the Rust
-- one (host-side glue)
#guard check exHas exShaderTree (exShader [exStep, exSeed]) == []
#guard check exHas exShaderTree (exShader [exStep .testOnly, exSeed .testOnly]) == []
#guard check exHas exShaderTree (exShader [exStep]) == []

-- An enforcer binds within its target first: the shader `step` binds the shader `seed`, which is
-- test-only, although the Rust `seed` is `api`
#guard check exHas exShaderTree (exShader [exStep, exSeed .testOnly]) ==
  [.testOnlyEnforcer "gen.wesl" "step" "seed"]

-- enforcerMismatch: the shader `step` is enforced by glue for another contract than the Rust one
#guard check (fun _ => true) exShaderTree
    (exShader [exStep, { name := "seed", source := .contractGlue `M.other }]) ==
  [.enforcerMismatch "gen.rs" "step", .enforcerMismatch "gen.wesl" "step"]

-- ambiguousEnforcer: a WGSL `step` has no WGSL `seed`, and `seed` is glue in two other targets
#guard check exHas (exShaderTree ++ ["gen.wgsl"])
    { exShader [exSeed] with generated := (exShader [exSeed]).generated ++
      [{ path := "gen.wgsl", exports := [exStep] }] } ==
  [.ambiguousEnforcer "gen.wgsl" "step" "seed"]

/-- Fails unless every name is in the environment and `exportable` answers `expected` for it. -/
private def guardExportable (cases : List (Lean.Name × Bool)) :
    Lean.Elab.Command.CommandElabM Unit := do
  let env ← Lean.getEnv
  for (n, expected) in cases do
    unless env.contains n do throwError "{n} is not in the environment"
    unless exportable env n == expected do
      throwError "exportable {n} is {!expected}, expected {expected}"

-- A definition is exportable. A theorem, a recursor, a matcher, an auxiliary recursor,
-- `noConfusion`, `noConfusionType`, a constructor, an inductive type and a private definition
-- are not. The matcher is public and a definition, so only the matcher test rejects it.
#eval guardExportable [
  (``check, true),
  (``check_eq_nil_iff, false),
  (``Error.rec, false),
  (`Evidentc.GenerationRequest.Error.isOwnership.match_1, false),
  (``Error.casesOn, false),
  (``Error.noConfusion, false),
  (``Error.noConfusionType, false),
  (``Error.unowned, false),
  (``Error, false),
  (``exHas, false)]

end Examples

end Evidentc.GenerationRequest

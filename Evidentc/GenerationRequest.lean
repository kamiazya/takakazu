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
  named by their emitted names, which are unique among the contract glue of a request;
* the files of the tree that are written by hand.

`check has tree r` lists every violation (`Error`): a path generated twice or listed twice as
hand-written, a name exported twice by one file, a contract-glue name used twice in the request,
a declaration or contract for which `has` answers `false`, a generated or hand-written file
missing from the tree, a file claimed by both owners, a file of the tree that no owner claims,
an enforcer named by `enforcedBy` that is not a contract-glue export of the request, a
test-only enforcer of an `api` export, and a contract-glue export that names itself as its
enforcer. A violation rejects the whole request: `check` never narrows it, and nothing here
repairs it. An element that occurs `k` times is reported `k` times.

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
  of both owners, an unowned file, a missing hand-written file).

What is not proven, and stays with the consumer: that `exportable` is the right notion of a
declaration a generator may lower (it is tested on the examples below, not proven); that a
generated file contains the items the request states (no file content is read); and that an
`enforcedBy` link is right (it is stated, not derived from the contract).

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

/-- One generated file. A file with no exports is a data file (vectors, a manifest). -/
structure File where
  path : String
  exports : List Export := []
  deriving Repr, BEq, DecidableEq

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
  /-- Two contract-glue exports of the request have this name. -/
  | duplicateGlue (name : String)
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
  /-- The export `name` of `file` names `enforcer` in `enforcedBy`, and no contract-glue export
  of the request has that name. -/
  | missingEnforcer (file name enforcer : String)
  /-- The `api` export `name` of `file` names `enforcer`, a test-only contract-glue export. -/
  | testOnlyEnforcer (file name enforcer : String)
  /-- The contract-glue export `name` of `file` names itself in `enforcedBy`. Only this
  self-loop is rejected: a cycle through two or more contract-glue items is accepted. -/
  | selfEnforcer (file name : String)
  deriving Repr, BEq, DecidableEq

/-- Whether the error is about who owns a file of the tree. -/
def Error.isOwnership : Error → Bool
  | .bothOwners _ | .unowned _ | .missingHand _ => true
  | _ => false

/-- The enforcers that `enforcedBy` names and that are not contract-glue exports. -/
def missingEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f => f.exports.flatMap fun e =>
    (e.enforcedBy.filter (· ∉ r.glueNames)).map (.missingEnforcer f.path e.name)

/-- The test-only contract-glue enforcers of `api` exports. -/
def testOnlyEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f => f.exports.flatMap fun e =>
    (e.enforcedBy.filter fun g => e.role = .api ∧ g ∈ r.glueNames ∧ g ∉ r.apiGlueNames).map
      (.testOnlyEnforcer f.path e.name)

/-- The contract-glue exports that name themselves as their enforcer. -/
def selfEnforcers (r : GenerationRequest) : List Error :=
  r.generated.flatMap fun f =>
    (f.exports.filter fun e => e.source.isGlue ∧ e.name ∈ e.enforcedBy).map
      fun e => .selfEnforcer f.path e.name

/-- Every violation of `r` against the declarations for which `has` answers `true` and the
files of `tree`; `[]` means the request agrees with both (`check_eq_nil_iff`). -/
def check (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) : List Error :=
  (dups r.paths).map .duplicatePath ++
  (dups r.handWritten).map .duplicateHand ++
  r.generated.flatMap (fun f => (dups (f.exports.map (·.name))).map (.duplicateName f.path)) ++
  (dups r.glueNames).map .duplicateGlue ++
  (r.decls.filter (! has ·)).map .notExportable ++
  (r.paths.filter (· ∉ tree)).map .missingFile ++
  (r.paths.filter (· ∈ r.handWritten)).map .bothOwners ++
  (tree.filter fun p => p ∉ r.paths ∧ p ∉ r.handWritten).map .unowned ++
  (r.handWritten.filter (· ∉ tree)).map .missingHand ++
  missingEnforcers r ++
  testOnlyEnforcers r ++
  selfEnforcers r

/-- The conditions that `check` decides, each as a proposition, in the order of its clauses. -/
structure Valid (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) : Prop where
  pathsNodup : r.paths.Nodup
  handNodup : r.handWritten.Nodup
  namesNodup : ∀ f ∈ r.generated, (f.exports.map (·.name)).Nodup
  glueNodup : r.glueNames.Nodup
  declsExportable : ∀ n ∈ r.decls, has n = true
  generatedPresent : ∀ p ∈ r.paths, p ∈ tree
  disjoint : ∀ p ∈ r.paths, p ∉ r.handWritten
  covered : ∀ p ∈ tree, p ∈ r.paths ∨ p ∈ r.handWritten
  handPresent : ∀ p ∈ r.handWritten, p ∈ tree
  enforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy, g ∈ r.glueNames
  apiEnforcedByApi : ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
    e.role = .api → g ∈ r.glueNames → g ∈ r.apiGlueNames
  notSelfEnforced : ∀ f ∈ r.generated, ∀ e ∈ f.exports, e.source.isGlue → e.name ∉ e.enforcedBy

theorem dups_eq_nil_iff (l : List String) : dups l = [] ↔ l.Nodup := by
  unfold dups
  rw [List.filter_eq_nil_iff, List.nodup_iff_count_of_mem]
  constructor
  · intro h a ha
    have h1 := h a ha
    have h2 := List.count_pos_iff.mpr ha
    simp at h1; omega
  · intro h a ha; simp [h a ha]

theorem missingEnforcers_eq_nil_iff (r : GenerationRequest) : missingEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy, g ∈ r.glueNames := by
  simp only [missingEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq, Classical.not_not]

theorem testOnlyEnforcers_eq_nil_iff (r : GenerationRequest) : testOnlyEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, ∀ g ∈ e.enforcedBy,
      e.role = .api → g ∈ r.glueNames → g ∈ r.apiGlueNames := by
  simp only [testOnlyEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he g hg ha hn
    exact Classical.byContradiction fun hc => h f hf e he g hg ⟨ha, hn, hc⟩
  · intro h f hf e he g hg ⟨ha, hn, hc⟩
    exact hc (h f hf e he g hg ha hn)

theorem selfEnforcers_eq_nil_iff (r : GenerationRequest) : selfEnforcers r = [] ↔
    ∀ f ∈ r.generated, ∀ e ∈ f.exports, e.source.isGlue → e.name ∉ e.enforcedBy := by
  simp only [selfEnforcers, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
    List.filter_eq_nil_iff, decide_eq_true_eq]
  constructor
  · intro h f hf e he hg hm
    exact h f hf e he ⟨hg, hm⟩
  · intro h f hf e he ⟨hg, hm⟩
    exact h f hf e he hg hm

theorem check_eq_nil_iff (has : Lean.Name → Bool) (tree : List String) (r : GenerationRequest) :
    check has tree r = [] ↔ Valid has tree r := by
  simp only [check, List.append_eq_nil_iff, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
    List.filter_eq_nil_iff, dups_eq_nil_iff, decide_eq_true_eq, Bool.not_eq_true',
    Bool.not_eq_false, missingEnforcers_eq_nil_iff, testOnlyEnforcers_eq_nil_iff,
    selfEnforcers_eq_nil_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, fun p hp => by simpa using h6 p hp, h7, fun p hp => ?_,
      fun p hp => by simpa using h9 p hp, h10, h11, h12⟩
    have := h8 p hp
    by_cases hg : p ∈ r.paths
    · exact .inl hg
    · exact .inr (Classical.byContradiction fun hh => this ⟨hg, hh⟩)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨h1, h2, h3, h4, h5, fun p hp => by simpa using h6 p hp, h7, ?_,
      fun p hp => by simpa using h9 p hp, h10, h11, h12⟩
    intro p hp ⟨hg, hh⟩
    rcases h8 p hp with h | h
    · exact hg h
    · exact hh h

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
  rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he) | he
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

-- duplicateGlue: two contract-glue exports of one name, in different files
#guard check exHas (exTree ++ ["host.rs"]) { exOk with generated := exOk.generated ++
    [{ path := "host.rs", exports := [{ name := "seed", source := .contractGlue `M.contract }] }] } ==
  [.duplicateGlue "seed", .duplicateGlue "seed"]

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

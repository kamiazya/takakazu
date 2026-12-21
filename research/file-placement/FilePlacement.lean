import Evidentc.GenerationRequest

/-!
# Deriving a `GenerationRequest` from an Export and a Layout (research, not placed)

The Export (roots keyed by emitted name, each with per-target placements) is an input. The Layout
says where things go: output targets with path templates, unit rules keyed by a Lean name prefix
(the prefix default), unit-level explicit paths, extra data files, and per-item overrides keyed by
(emitted name, target). `derive` assigns every placement to a file, lists the files in a fixed
order, and returns the errors it finds beside the request.

This is a scratch scheme for a study. It is not a proposed DSL or public API. The fixtures in
`ShapeA.lean` and `ShapeB.lean` test it on two shapes; `Independent.lean` tests the checks added
for the follow-up (`audit`, `manifestCheck`, relational paths). Proven: resolution copies the
Export (`resolveOne_export`, `resolve_exports`), and what `manifestCheck` reports and does not
(`misplaced_mem`, `manifestCheck_realize`). The file-assembly step of `derive` has no theorem.
-/

namespace FilePlacement

open Evidentc Evidentc.GenerationRequest

/-- An output target: its id, a path template over `{dir}` and `{stem}`, and whether its files
carry exports (a data target, such as test vectors, does not). -/
structure Target where
  id : String
  template : String
  carriesExports : Bool := true
  /-- How many leading path segments name the namespace of an item (a crate); 0: the target is
  one namespace. -/
  nsDepth : Nat := 0
  deriving Repr

/-- A path stated relative to the unit's default file of a target: `under f` inside the directory
named by that file without its extension, `beside f` in the same directory. -/
inductive Rel where
  | under (file : String)
  | beside (file : String)
  deriving Repr, BEq

def Rel.file : Rel → String
  | .under f | .beside f => f

/-- The prefix default: the declarations under `pfx` form one unit, generated for `targets` in
order. `paths` overrides the template for one target of this unit; `extra` lists data files with no
declaration, appended after the unit's files, then `extraRel` (target, relation). A rule accepts
only declarations directly in its namespace unless `catchAll` (checked by `audit`, not `derive`). -/
structure UnitRule where
  pfx : Lean.Name
  stem : String
  dir : String := ""
  targets : List String
  paths : List (String × String) := []
  extra : List String := []
  extraRel : List (String × Rel) := []
  catchAll : Bool := false
  deriving Repr

/-- A per-item override: the placement of emitted name `name` on `target` goes to `path`, or, when
`rel` is given, to that path relative to the unit's default file of `target`. With both, `derive`
uses `rel` and `audit` reports `overrideRelAndPath`. -/
structure Override where
  name : String
  target : String
  path : String := ""
  rel : Option Rel := none
  deriving Repr

structure Layout where
  targets : List Target
  units : List UnitRule
  overrides : List Override := []
  deriving Repr

/-- One placement of a root on one target. `source` replaces the root's source on this target. -/
structure Placement where
  target : String
  role : Role := .api
  enforcedBy : List String := []
  source : Option Source := none
  deriving Repr

/-- One root of the Export, keyed by its emitted name. -/
structure Root where
  name : String
  source : Source
  places : List Placement
  deriving Repr

inductive DeriveError where
  | noUnit (name : String) (decl : Lean.Name)
  | unknownTarget (name target : String)
  | targetNotInUnit (name target : String) (unit : Lean.Name)
  | exportOnDataTarget (name target : String)
  | unusedOverride (name target : String)
  | duplicateOverride (name target : String)
  | duplicatePrefix (pfx : Lean.Name)
  deriving Repr, BEq

/-- The unit rule with the longest prefix of `n`. -/
def unitOf (l : Layout) (n : Lean.Name) : Option UnitRule :=
  (l.units.filter (·.pfx.isPrefixOf n)).foldl (fun acc u => match acc with
    | none => some u
    | some v => if u.pfx.getNumParts > v.pfx.getNumParts then some u else some v) none

def fill (template : String) (u : UnitRule) : String :=
  (template.replace "{dir}" u.dir).replace "{stem}" u.stem

/-- The default path of unit `u` for target `t`: the unit's explicit path, else the template. -/
def pathOf (l : Layout) (u : UnitRule) (t : String) : Option String :=
  match u.paths.lookup t with
  | some p => some p
  | none => (l.targets.find? (·.id == t)).map (fill ·.template u)

/-- The directory part of a path, with its trailing `/` (`""` for a bare file name). -/
def dirOf (p : String) : String :=
  match (p.splitOn "/").dropLast with
  | [] => ""
  | ds => "/".intercalate ds ++ "/"

/-- The last segment of a path. -/
def baseName (p : String) : String := ((p.splitOn "/").getLast?).getD ""

/-- The extension of a path's last segment (`""` if it has none). -/
def extOf (p : String) : String :=
  match (baseName p).splitOn "." with
  | [_] => ""
  | xs => xs.getLast?.getD ""

/-- A path without the extension of its last segment. -/
def stripExt (p : String) : String :=
  dirOf p ++ match (baseName p).splitOn "." with
    | [x] => x
    | xs => ".".intercalate xs.dropLast

/-- A relational path, given the default file it is relative to. -/
def relPath (base : String) : Rel → String
  | .under f => stripExt base ++ "/" ++ f
  | .beside f => dirOf base ++ f

/-- The path an override sends its placement to, for unit `u`. -/
def overridePath (l : Layout) (u : UnitRule) (o : Override) : String :=
  match o.rel with
  | some r => relPath ((pathOf l u o.target).getD "") r
  | none => o.path

/-- One resolved placement: unit prefix, target, path, export. -/
structure Placed where
  pfx : Lean.Name
  target : String
  path : String
  export_ : Export

def dupsBy {α} [BEq α] (l : List α) : List α :=
  (l.filter fun x => l.count x > 1).eraseDups

/-- The export a placement means: the Export's data, unchanged by any Layout. -/
def exportOf (r : Root) (p : Placement) : Export :=
  { name := r.name, source := p.source.getD r.source, role := p.role, enforcedBy := p.enforcedBy }

/-- Resolve one placement of root `r`. -/
def resolveOne (l : Layout) (r : Root) (p : Placement) : Except DeriveError Placed :=
  match unitOf l r.source.name with
  | none => .error (.noUnit r.name r.source.name)
  | some u =>
    match l.targets.find? (·.id == p.target) with
    | none => .error (.unknownTarget r.name p.target)
    | some t =>
      if !t.carriesExports then .error (.exportOnDataTarget r.name p.target)
      else if p.target ∉ u.targets then .error (.targetNotInUnit r.name p.target u.pfx)
      else
        let path : String :=
          ((l.overrides.find? fun o => o.name == r.name && o.target == p.target).map
            (overridePath l u)).getD ((pathOf l u p.target).getD "")
        .ok { pfx := u.pfx, target := p.target, path := path, export_ := exportOf r p }

def errOf : Except DeriveError Placed → Option DeriveError
  | .error e => some e
  | .ok _ => none

def okOf : Except DeriveError Placed → Option Placed
  | .ok x => some x
  | .error _ => none

/-- Resolve every placement, in root order; errors for placements that cannot be resolved. -/
def resolve (l : Layout) (roots : List Root) : List DeriveError × List Placed :=
  let rs := roots.flatMap fun r => r.places.map (resolveOne l r)
  (rs.filterMap errOf, rs.filterMap okOf)

/-- A resolved placement carries exactly the Export's data for it. -/
theorem resolveOne_export (l : Layout) (r : Root) (p : Placement) (x : Placed)
    (h : resolveOne l r p = .ok x) : x.export_ = exportOf r p := by
  unfold resolveOne at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

theorem resolve_places (l : Layout) (r : Root) (ps : List Placement)
    (h : (ps.map (resolveOne l r)).filterMap errOf = []) :
    ((ps.map (resolveOne l r)).filterMap okOf).map (·.export_) = ps.map (exportOf r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases hx : resolveOne l r p with
    | error e => simp [hx, errOf] at h
    | ok x =>
      simp only [List.map_cons, hx, List.filterMap_cons, errOf, okOf] at h ⊢
      simp only [resolveOne_export l r p x hx, ih h]

/-- With no derivation error, the resolved exports are exactly the Export's, in root order: the
Layout decides where an item goes and nothing about what it is. -/
theorem resolve_exports (l : Layout) (roots : List Root) (h : (resolve l roots).1 = []) :
    (resolve l roots).2.map (·.export_) = roots.flatMap fun r => r.places.map (exportOf r) := by
  simp only [resolve] at h ⊢
  induction roots with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.map_append,
      List.append_eq_nil_iff] at h ⊢
    rw [resolve_places l r r.places h.1, ih h.2]

/-- Derive the request. Errors in the layout or the roots are returned beside it; a request with
errors is not to be trusted. -/
def derive (l : Layout) (roots : List Root) (hand : List String := []) :
    List DeriveError × GenerationRequest := Id.run do
  let (rerrs, placed) := resolve l roots
  let mut errs := rerrs
  errs := errs ++ (dupsBy (l.units.map (·.pfx))).map .duplicatePrefix
  errs := errs ++ (dupsBy (l.overrides.map fun o => (o.name, o.target))).map
    fun (n, t) => .duplicateOverride n t
  for o in l.overrides do
    unless roots.any (fun r => r.name == o.name && r.places.any (·.target == o.target)) do
      errs := errs ++ [.unusedOverride o.name o.target]
  let mut files : Array File := #[]
  for u in l.units do
    for t in u.targets do
      let here := placed.filter fun p => p.pfx == u.pfx && p.target == t
      let d := (pathOf l u t).getD ""
      files := files.push { path := d, exports := (here.filter (·.path == d)).map (·.export_) }
      let others := ((here.filter (·.path != d)).map (·.path)).eraseDups
      for o in others do
        files := files.push { path := o, exports := (here.filter (·.path == o)).map (·.export_) }
    for x in u.extra ++ u.extraRel.map fun (t, r) => relPath ((pathOf l u t).getD "") r do
      files := files.push { path := x }
  pure (errs, { generated := files.toList, handWritten := hand })

/-- The number of placements of the Export. -/
def placementCount (roots : List Root) : Nat := (roots.map (·.places.length)).foldl (· + ·) 0

/-- The layout entries a user states: targets, unit rules, unit-level explicit paths, extra data
files, item overrides. -/
def layoutEntries (l : Layout) : Nat × Nat × Nat × Nat × Nat :=
  (l.targets.length, l.units.length, (l.units.map (·.paths.length)).foldl (· + ·) 0,
   (l.units.map (·.extra.length)).foldl (· + ·) 0, l.overrides.length)

/-- The request's `Repr` text, for a byte-for-byte comparison. -/
def reqText (r : GenerationRequest) : String := toString (repr r)

/-- Each file as (path, export names). -/
def shape (r : GenerationRequest) : List (String × List String) :=
  r.generated.map fun f => (f.path, f.exports.map (·.name))

/-! ## Logical checks: the Layout and the Export alone, before generation -/

inductive AuditError where
  /-- Two roots with the same (source name, emitted name). -/
  | duplicateRoot (source : Lean.Name) (name : String)
  /-- A target a unit lists (in `targets` or `extraRel`), or an override names, that the Layout
  does not declare; an override belongs to no unit and is reported with the anonymous name. -/
  | undeclaredTarget (unit : Lean.Name) (target : String)
  /-- An override with both `rel` and `path`; `derive` would use `rel` and ignore `path`. -/
  | overrideRelAndPath (name target : String)
  /-- A key of a unit's explicit paths that is not one of the unit's targets. -/
  | unknownPathKey (unit : Lean.Name) (key : String)
  /-- The root's declaration is below, not directly in, its unit's namespace, and the unit is not
  marked catch-all. -/
  | nestedUnderUnit (name : String) (decl unit : Lean.Name)
  /-- A path bound to a target whose extension is not the target template's. -/
  | extensionMismatch (path target : String)
  /-- An extra data file whose extension is no target template's. -/
  | unknownExtension (path : String)
  /-- The default file of an exporting target of a unit receives no export. -/
  | emptyCodeFile (path : String)
  | duplicateInNamespace (target ns name : String)
  /-- `enforcedBy` names a contract-glue item that no placement of the same namespace has. -/
  | missingEnforcerInNamespace (ns name enforcer : String)
  deriving Repr, BEq

/-- The namespace of a path of target `t`: its first `t.nsDepth` segments. -/
def nsOf (t : Target) (path : String) : String :=
  "/".intercalate ((path.splitOn "/").take t.nsDepth)

/-- Checks that read the Layout and the Export only. -/
def audit (l : Layout) (roots : List Root) : List AuditError :=
  let placed := (resolve l roots).2
  let tgt := fun (id : String) => l.targets.find? (·.id == id)
  let exts := l.targets.map (extOf ·.template)
  let ns := fun (x : Placed) => ((tgt x.target).map (nsOf · x.path)).getD ""
  let extErr := fun (path target : String) => match tgt target with
    | some t => if extOf path != extOf t.template then [AuditError.extensionMismatch path target]
                else []
    | none => []
  (dupsBy (roots.map fun r => (r.source.name, r.name))).map (fun (s, n) => .duplicateRoot s n) ++
  l.units.flatMap (fun u => ((u.targets ++ u.extraRel.map (·.1)).filter fun t => (tgt t).isNone).map
    (.undeclaredTarget u.pfx)) ++
  ((l.overrides.map (·.target)).filter fun t => (tgt t).isNone).map
    (.undeclaredTarget .anonymous) ++
  l.units.flatMap (fun u => ((u.paths.map (·.1)).filter (· ∉ u.targets)).map
    (.unknownPathKey u.pfx)) ++
  (l.overrides.filter fun o => o.rel.isSome && o.path != "").map
    (fun o => .overrideRelAndPath o.name o.target) ++
  roots.filterMap (fun r => match unitOf l r.source.name with
    | some u => if !u.catchAll && r.source.name.getPrefix != u.pfx then
        some (.nestedUnderUnit r.name r.source.name u.pfx) else none
    | none => none) ++
  l.overrides.flatMap (fun o => extErr ((o.rel.map (·.file)).getD o.path) o.target) ++
  l.units.flatMap (fun u => u.paths.flatMap fun (k, p) => extErr p k) ++
  l.units.flatMap (fun u => u.extraRel.flatMap fun (t, r) => extErr r.file t) ++
  l.units.flatMap (fun u => (u.extra.filter fun x => extOf x ∉ exts).map .unknownExtension) ++
  l.units.flatMap (fun u => u.targets.filterMap fun t => match tgt t with
    | some tt =>
      let d := (pathOf l u t).getD ""
      if tt.carriesExports && !placed.any (fun x => x.pfx == u.pfx && x.target == t && x.path == d)
      then some (.emptyCodeFile d) else none
    | none => none) ++
  (dupsBy (placed.map fun x => (x.target, ns x, x.export_.name))).map
    (fun (t, s, n) => .duplicateInNamespace t s n) ++
  placed.flatMap fun x => (x.export_.enforcedBy.filter fun g => !placed.any fun y =>
    y.export_.name == g && y.export_.source.isGlue && ns y == ns x).map
    (.missingEnforcerInNamespace (ns x) x.export_.name)

/-- The literal paths of a Layout: non-relational overrides, explicit unit paths, extra files. -/
def literalPaths (l : Layout) : Nat :=
  (l.overrides.filter (·.rel.isNone)).length +
  (l.units.map fun u => u.paths.length + u.extra.length).foldl (· + ·) 0

/-! ## The Export across placement -/

/-- The exports the Export means, in root order. -/
def intended (roots : List Root) : List Export := roots.flatMap fun r => r.places.map (exportOf r)

/-- Equality as multisets. -/
def sameMultiset (a b : List Export) : Bool :=
  a.length == b.length && a.all fun e => a.count e == b.count e

/-! ## Physical checks: what a generated file contains, known only after lowering -/

/-- Per generated file, the item names it prints (helpers included). -/
abbrev Manifest := List (String × List String)

inductive ManifestError where
  | notWritten (path : String)
  | notDerived (path : String)
  /-- An export derived into the file and not printed in it. -/
  | notPrinted (path name : String)
  /-- A name of the Export printed in a file the derivation does not put it in. -/
  | misplaced (path name : String)
  deriving Repr, BEq

def printed (m : Manifest) (p : String) : List String := (m.filter (·.1 == p)).flatMap (·.2)

def derivedNames (r : GenerationRequest) (p : String) : List String :=
  (r.generated.filter (·.path == p)).flatMap fun f => f.exports.map (·.name)

/-- Compare a derived request with a manifest, on the names of the Export (`names`) only. -/
def manifestCheck (names : List String) (r : GenerationRequest) (m : Manifest) :
    List ManifestError :=
  (r.paths.filter (· ∉ m.map (·.1))).map .notWritten ++
  ((m.map (·.1)).filter (· ∉ r.paths)).map .notDerived ++
  r.generated.flatMap (fun f => ((f.exports.map (·.name)).filter (· ∉ printed m f.path)).map
    (.notPrinted f.path)) ++
  m.flatMap fun e => (e.2.filter fun n => n ∈ names ∧ n ∉ derivedNames r e.1).map (.misplaced e.1)

/-- A name of the Export printed in a file the derivation does not put it in is reported. -/
theorem misplaced_mem (names : List String) (r : GenerationRequest) (m : Manifest) (p n : String)
    (ns : List String) (hm : (p, ns) ∈ m) (hn : n ∈ ns) (hx : n ∈ names)
    (hd : n ∉ derivedNames r p) : ManifestError.misplaced p n ∈ manifestCheck names r m := by
  simp only [manifestCheck, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  exact .inr ⟨(p, ns), hm, n, ⟨hn, by simp [hx, hd]⟩, rfl⟩

/-- What a generator that follows `r` prints: the derived names, then its own helpers. -/
def realize (r : GenerationRequest) (helpers : String → List String) : Manifest :=
  r.generated.map fun f => (f.path, f.exports.map (·.name) ++ helpers f.path)

/-- A manifest of a generator that follows the derived request agrees with it whatever the
Layout, provided no helper has a name of the Export: such a manifest checks realization, not
intent. -/
theorem manifestCheck_realize (names : List String) (r : GenerationRequest)
    (helpers : String → List String) (hh : ∀ p, ∀ h ∈ helpers p, h ∉ names) :
    manifestCheck names r (realize r helpers) = [] := by
  have hpaths : (realize r helpers).map (·.1) = r.paths := by
    simp [realize, paths, Function.comp_def]
  simp only [manifestCheck, hpaths, List.append_eq_nil_iff, List.map_eq_nil_iff,
    List.flatMap_eq_nil_iff, List.filter_eq_nil_iff]
  refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, ?_⟩
  · intro f hf n hn
    simp only [decide_eq_true_eq, Classical.not_not]
    simp only [printed, realize, List.mem_flatMap, List.mem_filter, List.mem_map]
    exact ⟨_, ⟨⟨f, hf, rfl⟩, by simp⟩, List.mem_append_left _ hn⟩
  · intro e he n hn
    simp only [realize, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    simp only [decide_eq_true_eq, not_and, Classical.not_not]
    intro hx
    rcases List.mem_append.mp hn with hn | hn
    · simp only [derivedNames, List.mem_flatMap, List.mem_filter]
      exact ⟨f, ⟨hf, by simp⟩, hn⟩
    · exact absurd hx (hh _ _ hn)

/-- A content digest per file (a lock). -/
def digestOf (m : Manifest) : List (String × UInt64) := m.map fun (p, ns) => (p, hash ns)

/-- The paths whose digest changed, was removed (from `old`), or is new (in `new`). -/
def lockDiff (old new : List (String × UInt64)) : List String :=
  (old.filter fun (p, h) => new.lookup p != some h).map (·.1) ++
  (new.filter fun (p, _) => (old.lookup p).isNone).map (·.1)

/-- A manifest restricted to the names of the Export. -/
def project (names : List String) (m : Manifest) : Manifest :=
  m.map fun (p, ns) => (p, ns.filter (· ∈ names))

end FilePlacement

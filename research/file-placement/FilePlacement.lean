import Evidentc.GenerationRequest

/-!
# Deriving a `GenerationRequest` from an Export and a Layout (research, not placed)

The Export (roots keyed by emitted name, each with per-target placements) is an input. The Layout
says where things go: output targets with path templates, unit rules keyed by a Lean name prefix
(the prefix default), unit-level explicit paths, extra data files, and per-item overrides keyed by
(emitted name, target). `derive` assigns every placement to a file, lists the files in a fixed
order, and returns the errors it finds beside the request.

This is a scratch scheme for a study. It is not a proposed DSL or public API, and nothing is proven
about it; the fixtures in `ShapeA.lean` and `ShapeB.lean` test it on two shapes.
-/

namespace FilePlacement

open Evidentc Evidentc.GenerationRequest

/-- An output target: its id, a path template over `{dir}` and `{stem}`, and whether its files
carry exports (a data target, such as test vectors, does not). -/
structure Target where
  id : String
  template : String
  carriesExports : Bool := true
  deriving Repr

/-- The prefix default: the declarations under `pfx` form one unit, generated for `targets` in
order. `paths` overrides the template for one target of this unit; `extra` lists data files with no
declaration, appended after the unit's files. -/
structure UnitRule where
  pfx : Lean.Name
  stem : String
  dir : String := ""
  targets : List String
  paths : List (String × String) := []
  extra : List String := []
  deriving Repr

/-- A per-item override: the placement of emitted name `name` on `target` goes to `path`. -/
structure Override where
  name : String
  target : String
  path : String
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

/-- One resolved placement: unit prefix, target, path, export. -/
structure Placed where
  pfx : Lean.Name
  target : String
  path : String
  export_ : Export

def dupsBy {α} [BEq α] (l : List α) : List α :=
  (l.filter fun x => l.count x > 1).eraseDups

/-- Resolve every placement; errors for placements that cannot be resolved. -/
def resolve (l : Layout) (roots : List Root) : List DeriveError × List Placed := Id.run do
  let mut errs : Array DeriveError := #[]
  let mut out : Array Placed := #[]
  for r in roots do
    for p in r.places do
      match unitOf l r.source.name with
      | none => errs := errs.push (.noUnit r.name r.source.name)
      | some u =>
        match l.targets.find? (·.id == p.target) with
        | none => errs := errs.push (.unknownTarget r.name p.target)
        | some t =>
          if !t.carriesExports then errs := errs.push (.exportOnDataTarget r.name p.target)
          else if p.target ∉ u.targets then
            errs := errs.push (.targetNotInUnit r.name p.target u.pfx)
          else
            let path : String :=
              ((l.overrides.find? fun o => o.name == r.name && o.target == p.target).map
                (·.path)).getD ((pathOf l u p.target).getD "")
            let e : Export := { name := r.name, source := p.source.getD r.source, role := p.role,
                                enforcedBy := p.enforcedBy }
            out := out.push { pfx := u.pfx, target := p.target, path := path, export_ := e }
  pure (errs.toList, out.toList)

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
    for x in u.extra do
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

end FilePlacement

import Lean

/-!
# Meta tools for the checks of F3 (new; trusted, not kernel-checked)

* `mentions c prefixes`: walks the definitional closure of `c` (values and types), expanding only
  declarations of this package (modules `F3.*`), and lists every reached constant whose name
  starts with one of `prefixes`.
* `duplicates ps`: among the declarations of the modules whose name starts with one of `ps`, lists the
  groups of definitions with the same type and value, and the groups of theorems with the same
  statement, and (v2) inductives by their constructor types, with universe parameters renamed by
  position (v3) and auxiliary proofs replaced by a placeholder (v4). Only compiler- and elaborator-generated auxiliaries are skipped (v3; see `skip`);
  private names are reported as written. A verbatim copy of a model, type, realization or proof
  under another name shows up
  as a group; a copy rewritten into a different term (e.g. with commuted summands) does not.
* `countDecls p`: the number of definitions, theorems and other declarations in those modules.
-/

namespace F3.Tools

open Lean

/-- The module of a declaration; the current module for a declaration of this file. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some i => some env.header.moduleNames[i.toNat]!
  | none => if env.contains n then some env.mainModule else none

def isLocal (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => (`F3).isPrefixOf m
  | none => true

def mentions (c : Name) (prefixes : List Name) : CoreM String := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[c]
  let mut hits : Array Name := #[]
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if prefixes.any (·.isPrefixOf n) then hits := hits.push n
    if !isLocal env n then continue
    let some ci := env.find? n | continue
    let cs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants) |>.getD #[])
    todo := todo ++ cs
  let counts := prefixes.map fun p => s!"{p}: {(hits.filter (p.isPrefixOf ·)).size}"
  return s!"{c} reaches {seen.size} constants; {", ".intercalate counts}"

/-- Compiler- and elaborator-generated auxiliaries only (v3, post hoc, after the re-review). Skipped:
`casesOn`, `recOn`, `brecOn`, `below`, … (`isAuxRecursor`), matchers (`isMatcherCore`), and an internal
name (`Name.isInternal`: a `_`-prefixed component, including the `_private` prefix) for which the
elaborator recorded no declaration range, e.g. `_sizeOf_1`, `_unsafe_rec`, `_proof_1`, `mk._flat_ctor`
and the private `match_1.eq_1` and `match_1.splitter`. A declaration written in the source has a range, so a
`private` one or one named like `_lumaU` is compared. v2 skipped every internal name, which drops both
(re-review); v1 also skipped any name whose last component started with `rec`, `inj`, `mk`, … (review
R3). Names that are not internal are treated as in v2 (so `eq_1`, `mk.injEq` and the like are compared). -/
def skip (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || Meta.isMatcherCore env n ||
    (n.isInternal && (declRangeExt.find? (level := .exported) env n).isNone &&
      (declRangeExt.find? (level := .server) env n).isNone)

/-- The name to report: a private name as written in the source. -/
def userName (n : Name) : Name := (privateToUserName? n).getD n

/-- What two declarations are compared by: definitions by type and value, theorems by statement,
inductives (v2) by their parameters, type and constructor types, with the inductive's own name
replaced by a placeholder. Universe parameters are renamed by position first (v3), so that `idA.{u}`
and a copy `idB.{v}` compare equal. A constant that `skip` drops and that is a theorem (an auxiliary
proof such as `idxA._proof_1`) is replaced by the placeholder `_proof` (v4), so that copies whose values
contain a `by` proof compare equal across modules; by proof irrelevance two terms that differ only in
proofs are definitionally equal, so this hides no difference in what a definition computes. -/
def shape (env : Environment) (n : Name) (ci : ConstantInfo) : Option (Nat × List Expr) :=
  let us := ci.levelParams
  let auxProof (c : Name) := skip env c && (env.find? c matches some (.thmInfo _))
  let pos (e : Expr) := (e.instantiateLevelParams us (us.mapIdx fun i _ => mkLevelParam (.mkNum `u i))).replace
    fun x => if x.isConst && auxProof x.constName! then some (mkConst `_proof) else none
  let raw : Option (Nat × List Expr) := match ci with
    | .defnInfo a => some (0, [a.type, a.value])
    | .thmInfo a => some (1, [a.type])
    | .inductInfo a =>
      let self (e : Expr) := e.replace fun x => if x.isConstOf n then some (mkConst `_self x.constLevels!) else none
      some (2 + a.numParams, a.type :: a.ctors.filterMap fun c => (env.find? c).map (self ·.type))
    | _ => none
  raw.map fun (k, es) => (k, es.map pos)

def localDecls (ps : List Name) : CoreM (Array (Name × ConstantInfo)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    let some m := moduleOf env n | continue
    unless ps.any (·.isPrefixOf m) do continue
    if skip env n then continue
    out := out.push (n, ci)
  return out.qsort (·.1.toString < ·.1.toString)

def duplicates (ps : List Name) : CoreM String := do
  let ds ← localDecls ps
  let env ← getEnv
  let mut groups : Array (List Name) := #[]
  let mut done : NameSet := {}
  for (n, ci) in ds do
    if done.contains n then continue
    let some sh := shape env n ci | continue
    let same := ds.filter fun (m, cj) => m != n && !done.contains m && shape env m cj == some sh
    if same.size > 0 then
      groups := groups.push ((n :: same.toList.map (·.1)).map userName)
      for (m, _) in same do done := done.insert m
    done := done.insert n
  return s!"{ps}: {ds.size} declarations, {groups.size} duplicate groups {groups.toList}"

def countDecls (ps : List Name) : CoreM String := do
  let ds ← localDecls ps
  let d := ds.filter fun (_, ci) => ci matches .defnInfo _
  let t := ds.filter fun (_, ci) => ci matches .thmInfo _
  return s!"{ps}: {d.size} definitions, {t.size} theorems, {ds.size - d.size - t.size} other"

end F3.Tools

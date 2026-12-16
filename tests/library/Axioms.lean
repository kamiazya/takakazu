import Evidentc
import Evident
import EvidentStd
import Lean

/-!
# The axioms of every theorem of the libraries

Prints `#print axioms` for every theorem declared in a module of `Evidentc`, `Evident` or
`EvidentStd` (the deprecated aliases), in the order of their names. The list is not written by hand: it is every theorem that has a
declaration range in those modules, so a theorem that is added, renamed or removed changes
the output, and `check.sh` compares the output with the shards `axioms/<module>.txt`. Theorems that Lean
generates (equation lemmas, `injEq`, `sizeOf_spec`) have no declaration range and are not
listed. Private theorems are listed under the name Lean gives them (`_private.<module>.0.<name>`).
-/

open Lean Elab Command

/-- The theorems to report: declared in a module whose first component is `Evidentc`,
`Evident` or `EvidentStd`, with a declaration range, and not an internal detail (a private
theorem is judged by the name it was declared with). -/
def libraryTheorems (env : Environment) : Array Name := Id.run do
  let roots := [`Evidentc, `Evident, `EvidentStd]
  let mut found := #[]
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx.toNat]!
    unless roots.contains module.getRoot do continue
    unless info matches .thmInfo _ do continue
    if (privateToUserName? name).getD name |>.isInternalDetail then continue
    unless (declRangeExt.find? env name).isSome do continue
    found := found.push name
  return found.qsort (fun a b => a.toString < b.toString)

/-- The module that declares `name`, as `axioms_shards.py` names its shard
(`axioms/<module>.txt`). -/
def declaringModule (env : Environment) (name : Name) : Name :=
  match env.getModuleIdxFor? name with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => .anonymous

/-- Before each report, a marker line `@@module<TAB><module><TAB><name>` tells
`axioms_shards.py` which module declares the theorem, so that it splits the output into shards
without reading the name out of the report (a report may be wrapped over several lines, and a
name may contain `'`).
`axioms_shards.py` removes the markers; what remains is the aggregate `axioms.txt`. -/
elab "#print_library_axioms" : command => do
  let env ← getEnv
  for name in libraryTheorems env do
    logInfo m!"@@module\t{declaringModule env name}\t{name}"
    elabCommand (← `(#print axioms $(mkIdent name)))

-- The deprecated aliases are reported like any theorem, without a deprecation warning.
set_option linter.deprecated false in
#print_library_axioms

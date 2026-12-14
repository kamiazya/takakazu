import Evidentc
import Evident
import EvidentStd
import Lean

/-!
# The axioms of every theorem of the libraries

Prints `#print axioms` for every theorem declared in a module of `Evidentc`, `Evident` or
`EvidentStd` (the deprecated aliases), in the order of their names. The list is not written by hand: it is every theorem that has a
declaration range in those modules, so a theorem that is added, renamed or removed changes
the output, and `check.sh` compares the output with `axioms.txt`. Theorems that Lean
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

elab "#print_library_axioms" : command => do
  for name in libraryTheorems (← getEnv) do
    elabCommand (← `(#print axioms $(mkIdent name)))

-- The deprecated aliases are reported like any theorem, without a deprecation warning.
set_option linter.deprecated false in
#print_library_axioms

import OfferTrial.T6

/-!
# F: the post-run check of the four-line fix (CONFIRMATION.md, "The four-line fix")

Run after `run.sh` only, by `confirmation/postrun.sh`, with `lake env lean` from the trial package
assembled from R on E′. For each of the three declarations that gained
`set_option maxRecDepth 8192 in` (`P50_T3m_P3a`, `P50_T8_P8c`, `NK1_T4a`) it prints:

- `F1 <name>: PASS|FAIL`: the stored type is `Expr.equal` to the declaration's statement,
  elaborated here as a `Prop` under the default options, outside any `set_option … in`. The
  statement texts below are checked against `OfferTrial/T6.lean` by `confirmation/prerun.sh`.
- `F2 <name>: PASS|FAIL`: its axioms are among `propext`, `Classical.choice` and `Quot.sound`.
- `F3 <name>: …` (descriptive): the kernel alone re-checks the stored type and value under a
  fresh name at the default `maxRecDepth`. The proofs without the option are run as `example`s
  inside `#guard_msgs` (descriptive: they add nothing to the environment).

Adapted from the analysis's `confirmation/lean/MaxRec.lean` (its checks 1, 2, 4 and 5).
-/

namespace OfferTrial
open Lean Meta Elab Command
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate retarget)

def ty_P50_T3m_P3a : Prop := ((x3 [r3] [k3split]).facts p0).assurance = .met
def ty_P50_T8_P8c : Prop :=
    Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met
def ty_NK1_T4a : Prop := ¬ Stmt4a (factsVia profileK1)

def checkF (orig tyDef fresh : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? orig | logInfo m!"F1 {orig}: FAIL (not a theorem)"
  let some (.defnInfo d) := env.find? tyDef | logInfo m!"F1 {orig}: FAIL ({tyDef} missing)"
  let f1 := t.type.equal d.value
  logInfo m!"F1 {orig}: {if f1 then "PASS" else "FAIL"} (stored type Expr.equal to the \
    default-option statement: {f1}; hashes {t.type.hash} {d.value.hash})"
  let axs ← liftCoreM (collectAxioms orig)
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let f2 := axs.all (std.contains ·)
  logInfo m!"F2 {orig}: {if f2 then "PASS" else "FAIL"} (axioms {axs.toList})"
  let opts ← getOptions
  let decl : TheoremVal := { name := fresh, levelParams := [], type := t.type, value := t.value }
  match Kernel.Environment.addDecl env.toKernelEnv opts (.thmDecl decl) with
  | .ok _ => logInfo m!"F3 {orig}: kernel re-check at maxRecDepth {maxRecDepth.get opts}: accepted"
  | .error e => logInfo m!"F3 {orig}: kernel re-check at maxRecDepth {maxRecDepth.get opts}: \
      rejected: {e.toMessageData opts}"

#eval checkF ``P50_T3m_P3a ``ty_P50_T3m_P3a `OfferTrial.fresh_P50_T3m_P3a
#eval checkF ``P50_T8_P8c ``ty_P50_T8_P8c `OfferTrial.fresh_P50_T8_P8c
#eval checkF ``NK1_T4a ``ty_NK1_T4a `OfferTrial.fresh_NK1_T4a

/-! ## F3 (descriptive): without the option the elaborator stops, as in run 1 -/

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ((x3 [r3] [k3split]).facts p0).assurance = .met :=
  Evidentc.Realization.Candidate.assurance_met_of_satisfied (p := p0) (c := x3 [r3] [k3split])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met :=
  Evidentc.Realization.Candidate.own_met_of_exclusions_nil (q := QA) (p := p0)
    (c := x3 [r3] [k3split]) (by decide)

/--
error: maximum recursion depth has been reached
use `set_option maxRecDepth <num>` to increase limit
use `set_option diagnostics true` to get diagnostic information
-/
#guard_msgs in
example : ¬ Stmt4a (factsVia profileK1) := fun h => by
  have h1 := h (p := p0) (c := x3 [r4, r3] []) (f := [r3, r4]) (by decide)
  exact absurd h1 (by decide)

end OfferTrial

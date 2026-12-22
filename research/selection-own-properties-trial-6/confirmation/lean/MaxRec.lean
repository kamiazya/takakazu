import OfferTrial.T6

/-!
# What `set_option maxRecDepth 8192 in` changes on the three declarations of run 2

Run against the trial package assembled from the trial commit `ad89026` (T6.lean blob
`e50cbd43…`) on top of E′ (`b64ae72`). Checks:

1. the axioms of the three declarations;
2. their types are equal (`Expr.equal`, and equal hashes) to the same statements elaborated
   under the default options, outside `set_option … in`;
3. the proofs re-elaborated under other limits (2048 … 65536) give the same proof term
   (`Expr.equal` on the values);
4. the stored proof terms are re-checked by the kernel alone (`addDecl` of a fresh theorem with
   the stored type and value), under the default options (`maxRecDepth` 512);
5. under the default option the elaborator fails as in run 1 (captured with `#guard_msgs`, on
   `example`, which adds nothing to the environment).
-/

namespace OfferTrial
open Lean Meta Elab Command
open Evident.Computation Evident.Verification Evidentc Evidentc.Realization
open Evidentc.Realization.Selection (Candidate retarget)

#print axioms P50_T3m_P3a
#print axioms P50_T8_P8c
#print axioms NK1_T4a

/-! ## 2. The statements under the default options -/

def ty_P50_T3m_P3a : Prop := ((x3 [r3] [k3split]).facts p0).assurance = .met
def ty_P50_T8_P8c : Prop :=
  Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met
def ty_NK1_T4a : Prop := ¬ Stmt4a (factsVia profileK1)

/-! ## 3. The same proofs under other limits -/

set_option maxRecDepth 2048 in
theorem P50_T3m_P3a_2048 : ((x3 [r3] [k3split]).facts p0).assurance = .met :=
  Evidentc.Realization.Candidate.assurance_met_of_satisfied (p := p0) (c := x3 [r3] [k3split])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)

set_option maxRecDepth 65536 in
theorem P50_T3m_P3a_65536 : ((x3 [r3] [k3split]).facts p0).assurance = .met :=
  Evidentc.Realization.Candidate.assurance_met_of_satisfied (p := p0) (c := x3 [r3] [k3split])
    (fun r hr => by
      obtain rfl := List.mem_singleton.1 hr
      decide)
    (fun _ hr => (List.not_mem_nil hr).elim)

set_option maxRecDepth 2048 in
theorem P50_T8_P8c_2048 :
    Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met :=
  Evidentc.Realization.Candidate.own_met_of_exclusions_nil (q := QA) (p := p0)
    (c := x3 [r3] [k3split]) (by decide)

set_option maxRecDepth 65536 in
theorem P50_T8_P8c_65536 :
    Assurance.check (x3 [r3] [k3split]).claims (x3 [r3] [k3split]).own = .met :=
  Evidentc.Realization.Candidate.own_met_of_exclusions_nil (q := QA) (p := p0)
    (c := x3 [r3] [k3split]) (by decide)

set_option maxRecDepth 2048 in
theorem NK1_T4a_2048 : ¬ Stmt4a (factsVia profileK1) := fun h => by
  have h1 := h (p := p0) (c := x3 [r4, r3] []) (f := [r3, r4]) (by decide)
  exact absurd h1 (by decide)

set_option maxRecDepth 65536 in
theorem NK1_T4a_65536 : ¬ Stmt4a (factsVia profileK1) := fun h => by
  have h1 := h (p := p0) (c := x3 [r4, r3] []) (f := [r3, r4]) (by decide)
  exact absurd h1 (by decide)

/-! ## 2, 3 and 4, compared -/

def report (orig tyDef : Name) (copies : List Name) (fresh : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? orig | throwError "{orig}: not a theorem"
  let some (.defnInfo d) := env.find? tyDef | throwError "{tyDef}: not a definition"
  logInfo m!"{orig}: type == default-option statement: {t.type.equal d.value}; \
    hashes {t.type.hash} {d.value.hash}"
  for c in copies do
    let some (.thmInfo t') := env.find? c | throwError "{c}: not a theorem"
    logInfo m!"{orig} vs {c}: type equal {t.type.equal t'.type}, value equal \
      {t.value.equal t'.value}, value eqv {t.value.eqv t'.value}; value hashes {t.value.hash} \
      {t'.value.hash}; constants of the value equal \
      {t.value.getUsedConstants.toList == t'.value.getUsedConstants.toList}"
    unless t.value.equal t'.value do
      logInfo m!"  constants of {orig}: {t.value.getUsedConstants.toList.filter (·.isInternal)}; \
        of {c}: {t'.value.getUsedConstants.toList.filter (·.isInternal)}"
  -- 4. the kernel alone (`Kernel.Environment.addDecl`, which passes `maxRecDepth` of the
  -- options to the kernel), at the default limit of this scope and at lower limits
  let opts ← getOptions
  logInfo m!"{orig}: maxRecDepth in this scope = {maxRecDepth.get opts}, \
    debug.skipKernelTC = {debug.skipKernelTC.get opts}"
  let decl : TheoremVal := { name := fresh, levelParams := [], type := t.type, value := t.value }
  for depth in [maxRecDepth.get opts, 128, 32, 8] do
    let o := maxRecDepth.set opts depth
    match Kernel.Environment.addDecl env.toKernelEnv o (.thmDecl decl) with
    | .ok _ => logInfo m!"{orig}: kernel re-check of the stored term, maxRecDepth {depth}: accepted"
    | .error e => logInfo m!"{orig}: kernel re-check, maxRecDepth {depth}: REJECTED: \
        {e.toMessageData o}"

#eval report ``P50_T3m_P3a ``ty_P50_T3m_P3a [``P50_T3m_P3a_2048, ``P50_T3m_P3a_65536]
  `OfferTrial.kernel_P50_T3m_P3a
#eval report ``P50_T8_P8c ``ty_P50_T8_P8c [``P50_T8_P8c_2048, ``P50_T8_P8c_65536]
  `OfferTrial.kernel_P50_T8_P8c
#eval report ``NK1_T4a ``ty_NK1_T4a [``NK1_T4a_2048, ``NK1_T4a_65536]
  `OfferTrial.kernel_NK1_T4a

/-! ## 5. Under the default option the elaborator stops, as in run 1 (nothing is added) -/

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

import StatefulLifecycle
import HeatGrid
import Evidentc

/-!
Generator. `rust` prints the Rust function `heat_advance` that the checked lowering of the
evidentc library produces from `HeatGrid.loopProgram HeatGrid.defaultParams` (the function of
`experiments/heat-grid`, whose AST `HeatGrid.advanceRust_run` proves to leave `HeatGrid.next` in
the array). `trace` prints pseudo-random sequences of operations, each run from the empty
component on the Lean model (`StatefulLifecycle.apply`, compiled), with the expected result of
every operation; `host.rs` runs the same operations and compares. `coverage` prints how often each
operation, observation and failure occurs in the trace. `manifest` prints the claims.

Usage: `lake exe generate (rust | trace | coverage | manifest)`.

Trace format, one line each:

```
seq K
<operation> => <result>
```

Operations: `init c0 c1 …`, `submit ID`, `complete ID T OK` (`OK` 1 or 0), `commit ID T`,
`discard ID T`, `query ID V`, `reset ID`, `dispose ID`. Results: `ok created ID`,
`ok submitted T`, `ok completed T`, `ok faulted T`, `ok committed V`, `ok discarded T`,
`ok state V c0 c1 …`, `ok reset`, `ok disposed`, or `err <failure>`, with the names of section 3
of PREREGISTRATION.md. Cells are decimal.
-/

open StatefulLifecycle HeatGrid Evidentc

/-- The parameters of the trace and of the emitted `heat_advance`. -/
def params : Params := defaultParams

/-- The fixed seed, the number of sequences and the length of each (PREREGISTRATION.md, 5.3). -/
def seed : UInt64 := 0x5EED5EED2026
def sequenceCount : Nat := 1000
def sequenceLength : Nat := 64
/-- The largest number of instances created in one sequence. -/
def maxInstances : Nat := 4

/-! ## Text -/

def cellsText (u : Cells) : String := " ".intercalate (u.map (toString ·.toNat))

def opText : Op → String
  | .init u => "init " ++ cellsText u
  | .submit id => s!"submit {id}"
  | .complete id t ok => s!"complete {id} {t} {if ok then 1 else 0}"
  | .commit id t => s!"commit {id} {t}"
  | .discard id t => s!"discard {id} {t}"
  | .query id v => s!"query {id} {v}"
  | .reset id => s!"reset {id}"
  | .dispose id => s!"dispose {id}"

def opKind : Op → String
  | .init _ => "init" | .submit _ => "submit" | .complete .. => "complete" | .commit .. => "commit"
  | .discard .. => "discard" | .query .. => "query" | .reset _ => "reset" | .dispose _ => "dispose"

def failureText : Failure → String
  | .uninitialized => "uninitialized" | .disposed => "disposed" | .badInit => "bad_init"
  | .busy => "busy" | .idle => "idle" | .staleTicket => "stale_ticket"
  | .alreadyCompleted => "already_completed" | .notCompleted => "not_completed"
  | .stepFailed => "step_failed" | .notCommitted => "not_committed"
  | .staleVersion => "stale_version"

def obsText : Obs → String
  | .created id => s!"created {id}"
  | .submitted t => s!"submitted {t}"
  | .completed t => s!"completed {t}"
  | .faulted t => s!"faulted {t}"
  | .committed v => s!"committed {v}"
  | .discarded t => s!"discarded {t}"
  | .state v u => s!"state {v} " ++ cellsText u
  | .reset => "reset"
  | .disposed => "disposed"

def resultText : Except Failure Obs → String
  | .ok o => "ok " ++ obsText o
  | .error e => "err " ++ failureText e

/-- The kind of a result, for the coverage: `ok <observation>` or `err <failure>`. -/
def resultKind (r : Except Failure Obs) : String :=
  match (resultText r).splitOn " " with
  | a :: b :: _ => a ++ " " ++ b
  | _ => resultText r

/-- Every kind that the trace must contain (PREREGISTRATION.md, 5.3). -/
def allKinds : List String :=
  ["init", "submit", "complete", "commit", "discard", "query", "reset", "dispose"].map ("op " ++ ·) ++
  ["created", "submitted", "completed", "faulted", "committed", "discarded", "state", "reset",
    "disposed"].map ("ok " ++ ·) ++
  ["uninitialized", "disposed", "bad_init", "busy", "idle", "stale_ticket", "already_completed",
    "not_completed", "step_failed", "not_committed", "stale_version"].map ("err " ++ ·)

/-! ## Pseudo-random operations

SplitMix64, used only to spread the choices. The choices read the component (which instances
exist, their pending tickets and versions) so that valid operations are frequent; invalid ones
(other instances, other tickets, other versions, other lengths) are mixed in. -/

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A number below `n` (`n > 0`) and the next state. -/
def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  (z.toNat % n, s)

def randomCells (s : UInt64) : Cells × UInt64 := Id.run do
  let (lenPick, s) := below s 10
  let len := if lenPick = 0 then params.n - 1 else if lenPick = 1 then params.n + 1 else params.n
  let (mode, s) := below s 2
  let mut s := s
  let mut u : Cells := []
  for _ in [0:len] do
    let (z, s') := splitmix s
    s := s'
    let w := if mode = 0 then z.toNat % 2 ^ 24 else z.toNat % 2 ^ 32
    u := u ++ [BitVec.ofNat 32 w]
  (u, s)

def liveInst (c : Comp) (id : Nat) : Option Inst :=
  match c.slots id with
  | .live i => some i
  | _ => none

/-- A ticket for an operation on `id`: mostly its pending ticket, otherwise any number up to the
next ticket and one beyond. -/
def chooseTicket (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  match (liveInst c id).bind (·.pending.ticket) with
  | some t => if k < 7 then (t, s) else below s (c.nextTicket + 2)
  | none => below s (c.nextTicket + 2)

def chooseVersion (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  match liveInst c id with
  | some i => if k < 6 then (i.version, s) else if k < 8 then (i.version + 1, s) else below s (i.version + 3)
  | none => below s 3

/-- The instance an operation names: mostly a live one, otherwise any number up to one beyond the
instances created (never created, or disposed of). -/
def chooseId (c : Comp) (s : UInt64) : Nat × UInt64 :=
  let live := (List.range c.count).filter fun id => (liveInst c id).isSome
  let (k, s) := below s 10
  if k < 8 ∧ !live.isEmpty then
    let (j, s) := below s live.length
    (live.getD j 0, s)
  else below s (c.count + 2)

def chooseOp (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 100
  let (id, s) := chooseId c s
  let noneLive := (List.range c.count).all fun id => (liveInst c id).isNone
  if (k < 8 ∨ (noneLive ∧ k < 50)) ∧ c.count < maxInstances then
    let (u, s) := randomCells s
    (.init u, s)
  else if k < 26 then (.submit id, s)
  else if k < 46 then
    let (t, s) := chooseTicket c id s
    let (okPick, s) := below s 5
    (.complete id t (okPick ≠ 0), s)
  else if k < 66 then
    let (t, s) := chooseTicket c id s
    (.commit id t, s)
  else if k < 70 then
    let (t, s) := chooseTicket c id s
    (.discard id t, s)
  else if k < 88 then
    let (v, s) := chooseVersion c id s
    (.query id v, s)
  else if k < 95 then (.reset id, s)
  else (.dispose id, s)

/-- One sequence: its operations and their results on the model. -/
def sequence (s : UInt64) : List (Op × Except Failure Obs) × UInt64 := Id.run do
  let mut c := Comp.empty
  let mut s := s
  let mut out := #[]
  for _ in [0:sequenceLength] do
    let (op, s') := chooseOp c s
    s := s'
    let (c', r) := apply params c op
    c := c'
    out := out.push (op, r)
  (out.toList, s)

def allSequences : List (List (Op × Except Failure Obs)) := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:sequenceCount] do
    let (q, s') := sequence s
    s := s'
    out := out.push q
  out.toList

/-- How often each kind of `allKinds` occurs in the trace. -/
def coverage : List (String × Nat) :=
  let rows := allSequences.flatten
  let kinds := rows.map fun (op, r) => ("op " ++ opKind op, resultKind r)
  allKinds.map fun k => (k, (kinds.filter fun (a, b) => a == k || b == k).length)

/-! ## Rust -/

def rustText (adv : Rust.IndexedFnDef) : String :=
  "//! One explicit step of the 1-D heat equation on a grid of " ++ toString params.n ++ " u32 cells, in fixed\n" ++
  "//! point (the parameters HeatGrid.defaultParams of experiments/heat-grid: p = " ++ toString params.p ++
  ", s = " ++ toString params.s ++ ",\n//! held ends). Generated by takakazu; do not edit.\n\n" ++
  "/// Replaces the cells in `state` by the cells after one step. Lean theorem\n" ++
  "/// HeatGrid.advanceRust_run: the Rust AST of this function leaves HeatGrid.next in the array,\n" ++
  "/// on every state, and no index is out of range.\n" ++
  adv.print ++ "\n"

/-! ## Manifest -/

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @empty_inv
example := @transition_inv
example := @apply_inv
example := @final_inv
example := @prefix_inv
example := @observed_state_sound
example := @query_sound
example := @query_unchanged
example := @state_of_query
example := @results_getElem?
example := @three_points_distinct
example := @apply_error
example := @fresh_fails
example := @disposed_fails
example := @disposed_stays
example := @init_bad
example := @submit_busy
example := @submitted_busy
example := @commit_submitted
example := @commit_faulted
example := @complete_twice
example := @ticket_fails
example := @foreign_ticket_fails
example := @query_uncommitted
example := @advance_only_by_commit_or_reset
example := @incomplete_no_advance
example := @frame
example := @init_frame
example := @reset_restores
example := @HeatGrid.advanceRust_run
example := @HeatGrid.default_rewrites_checked
example := @Evidentc.Ir.IndexedProgram.toRust?_run
example := @Evidentc.Ir.IndexedProgram.rewrite_toRust?_run

/-- The number of sequences in which each variant of `host.rs` (PREREGISTRATION.md, section 6)
differs from the trace, as `host.rs --mutant` reported it; check.sh verifies these numbers. -/
def mutantDetections : List (String × Nat) := [
  ("stale-state", 89), ("wrong-instance", 291), ("uninitialized-buffer", 962),
  ("overlapping-step", 987), ("missing-completion", 933), ("failed-commit", 250),
  ("reset-keeps-state", 147), ("use-after-dispose", 669)]

def operationCount : Nat := sequenceCount * sequenceLength

def coverageText : String :=
  ", ".intercalate (coverage.map fun (k, n) => s!"{k} {n}")

def claims : List Claim := [
  ⟨"lifecycle_invariant", .proven,
    "StatefulLifecycle.prefix_inv, StatefulLifecycle.final_inv, StatefulLifecycle.apply_inv, StatefulLifecycle.transition_inv, StatefulLifecycle.empty_inv",
    "for every parameters P of heat-grid and every sequence of operations (init, submit, complete, commit, discard, query, reset, dispose, valid or not, queries interleaved anywhere), the invariant Comp.Inv P holds after every prefix from the empty component: every live instance has an initial state of P.n cells and committed cells equal to HeatGrid.steps P version init (the reference step applied once per committed step since creation or the last reset), a completed step's result is HeatGrid.next P of the committed cells, every pending ticket is below the next ticket and the pending tickets of two instances differ, and the slots never created are exactly those numbered count or more"⟩,
  ⟨"observations_committed_only", .proven,
    "StatefulLifecycle.observed_state_sound (through StatefulLifecycle.results_getElem?, StatefulLifecycle.state_of_query, StatefulLifecycle.query_sound), StatefulLifecycle.query_unchanged",
    "in every sequence of operations from the empty component, every observed state is the answer of a query of the version v of a live instance, and equals HeatGrid.steps P v of its initial cells: a submitted or completed step that is not committed is never observed; a query changes nothing"⟩,
  ⟨"three_points_distinct", .proven, "StatefulLifecycle.three_points_distinct (rfl, decided by the kernel)",
    "for HeatGrid.defaultParams and the initial cells [0, 0, 0, 256, 0, 0, 0, 0]: create, submit, query of version 1 (not_committed), complete, query of version 1 (not_committed), commit, query of version 1, which returns [0, 0, 64, 128, 64, 0, 0, 0]"⟩,
  ⟨"failures_explicit", .proven,
    "StatefulLifecycle.apply_error, StatefulLifecycle.fresh_fails, StatefulLifecycle.disposed_fails, StatefulLifecycle.disposed_stays, StatefulLifecycle.init_bad, StatefulLifecycle.submit_busy, StatefulLifecycle.submitted_busy, StatefulLifecycle.commit_submitted, StatefulLifecycle.commit_faulted, StatefulLifecycle.complete_twice, StatefulLifecycle.ticket_fails, StatefulLifecycle.query_uncommitted",
    "every failure leaves the component unchanged (by the construction of apply); an operation on an instance never created fails with uninitialized and on one disposed of with disposed, and a disposed instance stays disposed under every operation; an initial state of another length fails with bad_init; submit while a step is pending, and reset, dispose and discard of a submitted step, fail with busy; commit of a submitted step fails with not_completed and of a faulted step with step_failed; a second complete fails with already_completed; a ticket other than the pending one fails complete, commit and discard with idle or stale_ticket; a query of a version above the committed one fails with not_committed, below it with stale_version"⟩,
  ⟨"no_advance_without_completion", .proven,
    "StatefulLifecycle.advance_only_by_commit_or_reset, StatefulLifecycle.incomplete_no_advance, StatefulLifecycle.commit_faulted",
    "under Comp.Inv P, an operation changes the committed cells or the version of a live instance only if it commits that instance's completed step (the cells become its result, the version grows by one) or resets it (the initial cells, version 0); while its step is submitted or faulted no operation advances its version, and while it is submitted none changes its committed cells or version"⟩,
  ⟨"instance_identity", .proven, "StatefulLifecycle.frame, StatefulLifecycle.init_frame, StatefulLifecycle.foreign_ticket_fails",
    "an operation that names instance a leaves every other slot unchanged, init changes only the slot of the instance it creates, and under Comp.Inv P the ticket pending at one instance fails complete, commit and discard at every other live instance"⟩,
  ⟨"reset_restores", .proven, "StatefulLifecycle.reset_restores",
    "after a successful reset, the instance holds its initial cells at version 0 with no pending step, and a query of version 0 returns the initial cells"⟩,
  ⟨"rust_ast_denotes_model", .proven,
    "HeatGrid.advanceRust_run (experiments/heat-grid; through Evidentc.Ir.IndexedProgram.rewrite_toRust?_run and Evidentc.Ir.IndexedProgram.toRust?_run), HeatGrid.default_rewrites_checked",
    "the Rust AST of heat_advance, lowered from the rewritten HeatGrid.loopProgram HeatGrid.defaultParams, leaves HeatGrid.next in the array on every state of 8 cells under the semantics Evidentc.Rust.IndexedFnDef.run, with no index out of range; this is the step of the transition complete. The lifecycle around it (host.rs) is not covered by this theorem"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the Rust reference and the documentation of the u32 methods of the Rust standard library, as in experiments/heat-grid",
    "Evidentc.Rust.IndexedFnDef.run agrees with rustc on the subset emitted for heat_advance"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.IndexedFnDef.print is not proven to print text that parses back to the same AST",
    "the printed heat_advance is the AST that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted heat_advance parses and type-checks without warnings on the rustc used"⟩,
  ⟨"cpu_host_matches_model", .tested,
    "check.sh: host.rs (hand-written from section 3 of PREREGISTRATION.md, not generated, not from the Lean code; each instance in two buffers, a completed step computed into the second by the emitted heat_advance and a commit swapping them), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace` (the Lean model StatefulLifecycle.apply, compiled)",
    s!"on {sequenceCount} pseudo-random sequences of {sequenceLength} operations ({operationCount} operations, SplitMix64 from a fixed seed, at most {maxInstances} instances per sequence, valid and invalid operations mixed, initial states of 7, 8 and 9 cells), host.rs gave the same observation or failure as the model on every operation (0 mismatched). The trace covers all {allKinds.length} kinds of operation, observation and failure: {coverageText}. A copy of the trace with one result changed is rejected. This tests the host on these sequences only; nothing about the host is proven"⟩,
  ⟨"cpu_host_negative_controls", .tested,
    "check.sh: host.rs --mutant VARIANT (section 6 of PREREGISTRATION.md), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace`",
    s!"each variant differs from the model in at least one sequence of the trace; the number of sequences (of {sequenceCount}) in which it differs: " ++
      ", ".intercalate (mutantDetections.map fun (m, n) => s!"{m} {n}")⟩,
  ⟨"host_contract_all_sequences", .unknown, "none: host.rs is written by hand and is not proven",
    "that host.rs realizes the contract on every sequence of operations, beyond the tested ones"⟩,
  ⟨"gpu_resident_lifecycle", .unknown, "none: not run",
    "a host that keeps the state resident in GPU buffers (allocation, binding, ping-pong or in-place updates, synchronization of a queue submission with its completion, disposal), its negative controls (an uninitialized device buffer, a submission taken as its completion, overlapping writes of two submissions, outstanding readers, another instance's buffer, device loss, allocation failure) and its measurements on Mesa lavapipe (software Vulkan) or on a physical GPU"⟩
]

/-- The target and the layer of the claims that the shared table `Report.place` does not place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "lifecycle_invariant" | "observations_committed_only" | "three_points_distinct"
  | "failures_explicit" | "no_advance_without_completion" | "instance_identity"
  | "reset_restores" => some (.shared, .model)
  | "cpu_host_matches_model" | "cpu_host_negative_controls" | "host_contract_all_sequences" =>
    some (.rust, .execution)
  | "gpu_resident_lifecycle" => some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "the lifecycle of a stateful component (create, submit, complete, commit, discard, query, reset, dispose) whose step is the explicit step of the 1-D heat equation of experiments/heat-grid, with instance identity, tickets, and submitted, completed and committed steps distinct"),
    ("parameters", Json.inlineObject [
      ("cells", toString params.n), ("p", toString params.p), ("s", toString params.s),
      ("boundary", Json.str params.boundary.text)]),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] =>
    let lowered := ((loopProgram params).rewrite stateName).1.toRust? advanceFnName stateName
    match lowered with
    | .ok adv => IO.print (rustText adv); pure 0
    | .error e => IO.eprintln s!"the checked lowering refused the program: {e}"; pure 1
  | ["trace"] =>
    let out ← IO.getStdout
    for (q, k) in allSequences.zipIdx do
      out.putStrLn s!"seq {k}"
      for (op, r) in q do
        out.putStrLn (opText op ++ " => " ++ resultText r)
    pure 0
  | ["coverage"] =>
    for (k, n) in coverage do IO.println s!"{k}: {n}"
    if coverage.any (·.2 == 0) then
      IO.eprintln "some kind does not occur in the trace"
      return 1
    pure 0
  | ["manifest"] => IO.println (← IO.ofExcept manifest); pure 0
  | _ =>
    IO.eprintln "usage: generate (rust | trace | coverage | manifest)"
    pure 2

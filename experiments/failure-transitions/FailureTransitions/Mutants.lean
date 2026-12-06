import FailureTransitions.Retry

/-!
# Mutant models refuted (H14)

Two variants of the layer, each `transition` except in one branch, are refuted by a concrete
sequence decided by the kernel: the variant and the contract give different results.
The variants of the CPU host (`host.rs --mutant`) are written independently of these.
-/

namespace FailureTransitions

inductive Variant where
  /-- A commit of a job that failed in mode `all` (or after 0 steps) applies its `k` steps. -/
  | commitOnFailure
  /-- A lost heat instance answers `queryState`. -/
  | lossRecoverable
  deriving Repr, DecidableEq

def transitionV (cfg : Cfg) (m : Variant) (c : Comp) (op : Op) : Except Failure (Eff × Obs) :=
  match m, op with
  | .commitOnFailure, .commit id t => c.heatLive id fun i =>
    match c.jobs id with
    | none => .error (.heat .idle)
    | some j =>
      if j.ticket ≠ t then .error (.heat .staleTicket)
      else match j.phase with
        | .submitted => .error (.heat .notCompleted)
        | _ =>
          let n := j.commitSteps.getD j.k
          .ok ({ c.eff (cycles id c.heat.nextTicket n) [] with jobs := upd c.jobs id none },
            .committed (i.version + n))
  | .lossRecoverable, .queryState id v => c.heatAny id fun _ =>
    fwdHeat cfg.P c (.query id v) (c.eff [.query id v] [])
  | _, op => transition cfg c op

def applyV (cfg : Cfg) (m : Variant) (c : Comp) (op : Op) : Comp × Except Failure Obs :=
  match transitionV cfg m c op with
  | .ok (e, o) => (c.run cfg.P e, .ok o)
  | .error f => (c, .error f)

def resultsV (cfg : Cfg) (m : Variant) : Comp → List Op → List (Except Failure Obs)
  | _, [] => []
  | c, op :: ops => (applyV cfg m c op).2 :: resultsV cfg m (applyV cfg m c op).1 ops

/-- The heat-grid parameters of the trace, `R = 2`, `K = 3`. -/
def cfgM : Cfg := ⟨HeatGrid.defaultParams, 2, 3⟩

/-- One hot cell. -/
def cellsM : Cells := [0, 0, 0, 4096, 0, 0, 0, 0]

/-- A job of 2 steps in mode `all` that faults at step 1, a commit, then a query of version 2. -/
def commitSeq : List Op :=
  [.initHeat cellsM .ok, .submitStep 0 2 .all .ok, .completeStep 0 0 (.fault 1), .commit 0 0,
    .queryState 0 2]

/-- An instance, a loss, then a query of version 0. -/
def lossSeq : List Op := [.initHeat cellsM .ok, .lose, .queryState 0 0]

/-- The variant commits the 2 steps of the faulted job and answers version 2; the contract fails
with `step_failed`, and version 2 was never committed. -/
theorem commitOnFailure_refuted :
    resultsV cfgM .commitOnFailure Comp.empty commitSeq =
      [.ok (.heat (.created 0)), .ok (.submitted 0), .ok (.failed 0 1 .deviceFault), .ok (.committed 2),
        .ok (.heat (.state 2 [0, 0x100, 0x400, 0x600, 0x400, 0x100, 0, 0]))] ∧
    results cfgM Comp.empty commitSeq =
      [.ok (.heat (.created 0)), .ok (.submitted 0), .ok (.failed 0 1 .deviceFault),
        .error (.heat .stepFailed), .error (.heat .notCommitted)] :=
  ⟨rfl, rfl⟩

/-- The variant answers the state of a lost instance; the contract fails with `device_lost`. -/
theorem lossRecoverable_refuted :
    resultsV cfgM .lossRecoverable Comp.empty lossSeq =
      [.ok (.heat (.created 0)), .ok .lost, .ok (.heat (.state 0 cellsM))] ∧
    results cfgM Comp.empty lossSeq = [.ok (.heat (.created 0)), .ok .lost, .error .deviceLost] :=
  ⟨rfl, rfl⟩

end FailureTransitions

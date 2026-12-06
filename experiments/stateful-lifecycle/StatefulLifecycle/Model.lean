import HeatGrid.Model

/-!
# The lifecycle of a stateful component over the heat step

A component holds instances of a stateful computation whose step is `HeatGrid.next P`, the
explicit step of the 1-D heat equation of `experiments/heat-grid`, which is reused here and not
redefined. The operations (`Op`) create an instance (`init`), split a step into three points
(`submit`, `complete`, `commit`; `discard` drops a completed or faulted step), observe the
committed state (`query`), and `reset` or `dispose` of an instance.

* An instance is named by its number (`Op.target`), given in the order of creation. A slot of
  the component is `fresh` (never created), `live` or `disposed`.
* A live instance (`Inst`) keeps its initial cells, its committed cells, its version (the number
  of steps committed since creation or the last reset) and at most one pending step (`Pending`):
  `submitted t`, `completed t r` with the result `r`, or `faulted t`. Tickets `t` are numbered
  across the whole component.
* `transition` is the contract: an observation (`Obs`) and the next component, or a typed
  failure (`Failure`). `apply` keeps the component unchanged on a failure, so no failure can
  change it.
* `complete` is the report of the device (or of the CPU standing in for it) that the submitted
  work finished, with success (`ok = true`, the result is `HeatGrid.next P` of the committed
  cells) or with a fault (`ok = false`, no result).

The invariant (`Comp.Inv`) and the theorems about it are in `StatefulLifecycle.Theorems`.
-/

namespace StatefulLifecycle

open HeatGrid

/-- The cells of a state. -/
abbrev Cells := List (BitVec 32)

/-- The step of an instance that is not yet committed, if any. -/
inductive Pending where
  | none
  /-- Submitted with ticket `t`; its work has not completed. -/
  | submitted (t : Nat)
  /-- Completed with ticket `t` and the result `r`; not yet committed. -/
  | completed (t : Nat) (r : Cells)
  /-- Completed with ticket `t` and a fault: there is no result. -/
  | faulted (t : Nat)
  deriving Repr, DecidableEq

/-- A live instance. -/
structure Inst where
  init : Cells
  committed : Cells
  version : Nat
  pending : Pending
  deriving Repr, DecidableEq

/-- A slot of the component, by instance number. -/
inductive Slot where
  | fresh
  | live (i : Inst)
  | disposed
  deriving Repr, DecidableEq

/-- A component: its slots, the number of instances created, and the next ticket. -/
structure Comp where
  slots : Nat → Slot
  count : Nat
  nextTicket : Nat

/-- The component with no instance. -/
def Comp.empty : Comp := ⟨fun _ => .fresh, 0, 0⟩

/-- The component with slot `id` replaced by `s`. -/
def Comp.set (c : Comp) (id : Nat) (s : Slot) : Comp :=
  { c with slots := fun j => if j = id then s else c.slots j }

inductive Op where
  | init (u : Cells)
  | submit (id : Nat)
  | complete (id t : Nat) (ok : Bool)
  | commit (id t : Nat)
  | discard (id t : Nat)
  | query (id v : Nat)
  | reset (id : Nat)
  | dispose (id : Nat)
  deriving Repr, DecidableEq

/-- The instance that an operation names; `init` names none. -/
def Op.target : Op → Option Nat
  | .init _ => none
  | .submit id | .complete id _ _ | .commit id _ | .discard id _ | .query id _ | .reset id
  | .dispose id => some id

inductive Failure where
  /-- The instance was never created. -/
  | uninitialized
  /-- The instance was disposed of. -/
  | disposed
  /-- The initial state does not have `n` cells. -/
  | badInit
  /-- A step is pending (`submit`) or submitted and not completed (`reset`, `dispose`,
  `discard`). -/
  | busy
  /-- No step is pending. -/
  | idle
  /-- The ticket is not the pending step's. -/
  | staleTicket
  /-- The step has already completed. -/
  | alreadyCompleted
  /-- The step has not completed. -/
  | notCompleted
  /-- The step completed with a fault. -/
  | stepFailed
  /-- The version queried is above the committed version. -/
  | notCommitted
  /-- The version queried is below the committed version, which is the only one kept. -/
  | staleVersion
  deriving Repr, DecidableEq

inductive Obs where
  | created (id : Nat)
  | submitted (t : Nat)
  | completed (t : Nat)
  | faulted (t : Nat)
  | committed (v : Nat)
  | discarded (t : Nat)
  | state (v : Nat) (u : Cells)
  | reset
  | disposed
  deriving Repr, DecidableEq

/-- `f` applied to the live instance `id`, or why there is none. -/
def Comp.withLive (c : Comp) (id : Nat) (f : Inst → Except Failure (Comp × Obs)) :
    Except Failure (Comp × Obs) :=
  match c.slots id with
  | .fresh => .error .uninitialized
  | .disposed => .error .disposed
  | .live i => f i

/-- The failure of an operation with ticket `t` on the pending step `p`, if `t` is not its ticket
or there is none. -/
def ticketFailure (p : Pending) (t : Nat) : Option Failure :=
  match p with
  | .none => some .idle
  | .submitted t' | .completed t' _ | .faulted t' => if t = t' then none else some .staleTicket

/-- `k`, if `t` is the ticket of the pending step `p`; otherwise the failure. -/
def withTicket (p : Pending) (t : Nat) (k : Except Failure (Comp × Obs)) : Except Failure (Comp × Obs) :=
  match ticketFailure p t with
  | some e => .error e
  | none => k

/-- The contract: the observation and the next component, or the failure. -/
def transition (P : Params) (c : Comp) : Op → Except Failure (Comp × Obs)
  | .init u =>
    if u.length = P.n then
      .ok ({ c.set c.count (.live ⟨u, u, 0, .none⟩) with count := c.count + 1 }, .created c.count)
    else .error .badInit
  | .submit id => c.withLive id fun i =>
    match i.pending with
    | .none =>
      .ok ({ c.set id (.live { i with pending := .submitted c.nextTicket }) with
        nextTicket := c.nextTicket + 1 }, .submitted c.nextTicket)
    | _ => .error .busy
  | .complete id t ok => c.withLive id fun i => withTicket i.pending t <|
    match i.pending with
    | .submitted _ =>
      if ok then .ok (c.set id (.live { i with pending := .completed t (next P i.committed) }), .completed t)
      else .ok (c.set id (.live { i with pending := .faulted t }), .faulted t)
    | _ => .error .alreadyCompleted
  | .commit id t => c.withLive id fun i => withTicket i.pending t <|
    match i.pending with
    | .completed _ r => .ok (c.set id (.live ⟨i.init, r, i.version + 1, .none⟩), .committed (i.version + 1))
    | .faulted _ => .error .stepFailed
    | _ => .error .notCompleted
  | .discard id t => c.withLive id fun i => withTicket i.pending t <|
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id (.live { i with pending := .none }), .discarded t)
  | .query id v => c.withLive id fun i =>
    if v = i.version then .ok (c, .state v i.committed)
    else if v < i.version then .error .staleVersion
    else .error .notCommitted
  | .reset id => c.withLive id fun i =>
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id (.live ⟨i.init, i.init, 0, .none⟩), .reset)
  | .dispose id => c.withLive id fun i =>
    match i.pending with
    | .submitted _ => .error .busy
    | _ => .ok (c.set id .disposed, .disposed)

/-- One operation: the next component and the result. A failure leaves the component as it was. -/
def apply (P : Params) (c : Comp) (op : Op) : Comp × Except Failure Obs :=
  match transition P c op with
  | .ok (c', o) => (c', .ok o)
  | .error e => (c, .error e)

/-- The component after a sequence of operations. -/
def final (P : Params) (c : Comp) (ops : List Op) : Comp :=
  ops.foldl (fun c op => (apply P c op).1) c

/-- The results of a sequence of operations, in order. -/
def results (P : Params) : Comp → List Op → List (Except Failure Obs)
  | _, [] => []
  | c, op :: ops => (apply P c op).2 :: results P (apply P c op).1 ops

end StatefulLifecycle

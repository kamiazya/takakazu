import StatefulLifecycle
import DerivedReuse
import Evidentc.Outcomes

/-!
# Failure-dependent transitions of a stateful component

The component has two parts, which are the components of two earlier experiments, reused and not
redefined:

* the **heat part** (`Comp.heat`) is a `StatefulLifecycle.Comp`: instances whose semantic state is
  the cells of the heat step `HeatGrid.next P`, advanced by committed steps;
* the **pattern part** (`Comp.pat`) is a `DerivedReuse.Comp`: instances whose values (the tile
  pattern of `experiments/tile-pattern`) a cache keeps, published by completed computations.

Each part changes only through its own `apply`: a transition here returns, besides its
observation, the lists of operations of the two parts that it applies (`Eff.hops`, `Eff.pops`), and
`Comp.run` applies them with `StatefulLifecycle.final` and `DerivedReuse.final`. So the invariants
and theorems of the two experiments hold for the two parts (`FailureTransitions.Compose`).

This layer adds what those experiments do not have:

* **heat jobs** (`Comp.jobs`): a job of `k` steps, submitted, then `completed`, or `failed` after
  `j` steps with a `Cause`, with a commit mode (`all`, or `pfx`: a declared partial commit of the
  steps that completed). A commit applies `j` cycles `submit`, `complete true`, `commit` of
  stateful-lifecycle to the heat part (`cycles`);
* **outcomes**: a declared failure of the step, decided from the state by an
  `Evidentc.Outcomes.Decl` (`stepDecl`, the failure `range` of kind `realization`); and injected
  outcomes (`Inj`: success, a retry within or beyond the bound `R`, a device fault; `Alloc`: an
  allocation refused); a device loss (`Op.lose`);
* **lost instances** (`Comp.lostH`, `Comp.lostP`): after a loss, every operation on a lost
  instance but `reinit` and `dispose` fails with `deviceLost`.

`transition` is the table of section 3 of PREREGISTRATION.md; `apply` keeps the component unchanged
on a failure.
-/

namespace FailureTransitions

open HeatGrid Evidentc.Outcomes

/-- The cells of a heat state. -/
abbrev Cells := StatefulLifecycle.Cells

/-- The parameters of a component: those of the heat step, the retry bound `R` and the largest
number of steps of a job `K`. -/
structure Cfg where
  P : Params
  R : Nat
  K : Nat

/-! ## The declared failure of the step -/

/-- The bound of a cell below which heat-grid proves the step exact: `2^(32 - s)`. -/
def bound (P : Params) : Nat := 2 ^ (32 - P.s)

/-- The index of the first cell at or above `b`, if any. -/
def firstHigh (b : Nat) : Cells → Option Nat
  | [] => none
  | x :: xs => if b ≤ x.toNat then some 0 else (firstHigh b xs).map (· + 1)

/-- Every cell is below the bound. -/
def InRange (P : Params) (u : Cells) : Prop := ∀ x ∈ u, x.toNat < bound P

/-- The declaration of the step `HeatGrid.next P` over states of `n` cells: one failure, `range`
(kind `realization`: the exact step exists, the `u32` step may wrap), when some cell is at or
above `2^(32 - s)`, with the index of the first such cell as payload. -/
def stepDecl (P : Params) : Decl Cells Cells Nat where
  space u := u.length == P.n
  failures := [⟨"range", .realization, fun u => (firstHigh (bound P) u).isSome,
    fun u => (firstHigh (bound P) u).getD 0, List.replicate P.n (BitVec.ofNat 32 (bound P))⟩]
  success u v := v == next P u
  successWitness := some (List.replicate P.n 0, next P (List.replicate P.n 0))

/-- What the step is required to declare: the states of `n` cells, the failure `range` of kind
`realization` and nothing else, and success reachable. -/
def stepReq (P : Params) : Requirement Cells :=
  ⟨fun u => u.length == P.n, [("range", .realization)], true⟩

/-- The implementation of the step with its declared failure: the failure `range` at the first
cell at or above the bound, else `next`. -/
def stepOutcome (P : Params) (u : Cells) : Outcome Cells Nat :=
  match firstHigh (bound P) u with
  | some i => .err "range" i
  | none => .ok (next P u)

/-! ## Outcomes -/

/-- The cause of a failed job. -/
inductive Cause where
  /-- A failure declared by the `Decl` of the step: its name, payload and kind. -/
  | declared (name : String) (payload : Nat) (kind : FailureKind)
  /-- The retry budget `R` was exceeded (a handled resource failure). -/
  | retryExhausted
  /-- The device reported a fault (external). -/
  | deviceFault
  deriving DecidableEq, Repr

/-- The declared failure of the step on the state `u`, if any: the first failure case of
`stepDecl` that applies. -/
def declFail (P : Params) (u : Cells) : Option Cause :=
  (firstCase (stepDecl P).failures u).map fun c => .declared c.name (c.payload u) c.kind

/-- The first step `i` (from `i₀`, among `n`) whose input `steps P i u` has a declared failure. -/
def declScan (P : Params) (u : Cells) : Nat → Nat → Option (Nat × Cause)
  | _, 0 => none
  | i, n + 1 =>
    match declFail P (steps P i u) with
    | some c => some (i, c)
    | none => declScan P u (i + 1) n

/-- The declared position of a job of `k` steps from the committed cells `u`. -/
def declPos (P : Params) (u : Cells) (k : Nat) : Option (Nat × Cause) := declScan P u 0 k

/-- What the device reports at the completion of a job. -/
inductive Inj where
  | ok
  /-- `r` attempts failed transiently, then one succeeded. -/
  | retry (r : Nat)
  /-- The device faulted while running step `j` (counted from 0). -/
  | fault (j : Nat)
  deriving DecidableEq, Repr

/-- The outcome of an allocation. -/
inductive Alloc where
  | ok
  | resource
  deriving DecidableEq, Repr

/-- The policy of a query that finds a stale entry. -/
inductive Policy where
  | recompute
  | fail
  deriving DecidableEq, Repr

/-- The commit mode of a job. -/
inductive Mode where
  /-- Commit only a job whose `k` steps completed. -/
  | all
  /-- A declared partial commit: commit the steps that completed before the failing one. -/
  | pfx
  deriving DecidableEq, Repr

/-- The phase of a heat job. -/
inductive Phase where
  | submitted
  | completed
  /-- Failed at step `j` (the steps before `j` completed), with its cause. -/
  | failed (j : Nat) (cause : Cause)
  deriving DecidableEq, Repr

/-- A heat job: its ticket, number of steps, commit mode and phase. -/
structure Job where
  ticket : Nat
  k : Nat
  mode : Mode
  phase : Phase
  deriving DecidableEq, Repr

/-- The injection succeeds (`ok`, or a retry within the bound). -/
def Inj.good (R : Nat) : Inj → Bool
  | .ok => true
  | .retry r => decide (r ≤ R)
  | .fault _ => false

/-- The phase of a heat job of `k` steps from the committed cells `u` after the injection. -/
def heatPhase (cfg : Cfg) (u : Cells) (k : Nat) : Inj → Phase
  | .fault j =>
    let j' := min j (k - 1)
    match declPos cfg.P u k with
    | some (d, c) => if d ≤ j' then .failed d c else .failed j' .deviceFault
    | none => .failed j' .deviceFault
  | inj =>
    if inj.good cfg.R then
      match declPos cfg.P u k with
      | some (d, c) => .failed d c
      | none => .completed
    else .failed 0 .retryExhausted

/-! ## The component -/

/-- A component: the two parts, the heat jobs, the lost instances of each part, and the next
ticket of heat jobs. -/
structure Comp where
  heat : StatefulLifecycle.Comp
  pat : DerivedReuse.Comp
  jobs : Nat → Option Job
  lostH : Nat → Bool
  lostP : Nat → Bool
  nextTicket : Nat

def Comp.empty : Comp :=
  ⟨StatefulLifecycle.Comp.empty, DerivedReuse.Comp.empty, fun _ => none, fun _ => false,
    fun _ => false, 0⟩

/-- `f` with the value at `a` replaced by `v`. -/
def upd {α : Type} (f : Nat → α) (a : Nat) (v : α) : Nat → α := fun b => if b = a then v else f b

/-- The effect of a successful operation: the operations applied to each part, and the new
fields of the layer. -/
structure Eff where
  hops : List StatefulLifecycle.Op
  pops : List DerivedReuse.Op
  jobs : Nat → Option Job
  lostH : Nat → Bool
  lostP : Nat → Bool
  nextTicket : Nat

/-- The effect that applies `hs` and `ps` and keeps the layer's fields. -/
def Comp.eff (c : Comp) (hs : List StatefulLifecycle.Op) (ps : List DerivedReuse.Op) : Eff :=
  ⟨hs, ps, c.jobs, c.lostH, c.lostP, c.nextTicket⟩

/-- The component after an effect: each part changed by its own `final`. -/
def Comp.run (P : Params) (c : Comp) (e : Eff) : Comp :=
  ⟨StatefulLifecycle.final P c.heat e.hops, DerivedReuse.final c.pat e.pops, e.jobs, e.lostH,
    e.lostP, e.nextTicket⟩

inductive Op where
  | initHeat (u : Cells) (a : Alloc)
  | submitStep (id k : Nat) (m : Mode) (a : Alloc)
  | completeStep (id t : Nat) (inj : Inj)
  | commit (id t : Nat)
  | discardStep (id t : Nat)
  | queryState (id v : Nat)
  | resetHeat (id : Nat)
  | reinitHeat (id : Nat) (a : Alloc)
  | disposeHeat (id : Nat)
  | initPattern (w h : Nat) (vs : List Nat) (a : Alloc)
  | set (id : Nat) (p : DerivedReuse.Param) (v : Nat)
  | write (id x y v : Nat)
  | invalidate (id x y : Nat)
  | queryValue (id x y : Nat) (p : DerivedReuse.Prof) (pol : Policy) (a : Alloc)
  | submitValue (id x y : Nat) (p : DerivedReuse.Prof) (a : Alloc)
  | completeValue (id t : Nat) (inj : Inj)
  | publish (id t : Nat)
  | discardValue (id t : Nat)
  | evict (id x y : Nat) (p : DerivedReuse.Prof)
  | resetPattern (id : Nat)
  | reinitPattern (id : Nat) (a : Alloc)
  | disposePattern (id : Nat)
  | lose
  deriving DecidableEq, Repr

/-- The heat instance an operation names, if any. -/
def Op.heatTarget : Op → Option Nat
  | .submitStep id .. | .completeStep id .. | .commit id _ | .discardStep id _ | .queryState id _
  | .resetHeat id | .reinitHeat id _ | .disposeHeat id => some id
  | _ => none

/-- The pattern instance an operation names, if any (`evict` names a key, not an instance). -/
def Op.patTarget : Op → Option Nat
  | .set id .. | .write id .. | .invalidate id .. | .queryValue id .. | .submitValue id ..
  | .completeValue id .. | .publish id _ | .discardValue id _ | .resetPattern id
  | .reinitPattern id _ | .disposePattern id => some id
  | _ => none

inductive Failure where
  /-- A failure of the heat part, with the name of stateful-lifecycle. -/
  | heat (e : StatefulLifecycle.Failure)
  /-- A failure of the pattern part, with the name of derived-reuse. -/
  | pattern (e : DerivedReuse.Failure)
  /-- An allocation was refused. -/
  | outOfMemory
  /-- A job of `0` steps or more than `K`. -/
  | unsupported
  /-- The instance was lost with its device. -/
  | deviceLost
  /-- `reinit` of an instance that is not lost. -/
  | notLost
  /-- Under the policy `fail`, the cache holds a stale entry of the key. -/
  | staleCache
  deriving DecidableEq, Repr

inductive Obs where
  /-- An observation of the heat part (`created`, `state`, `reset`, `disposed`). -/
  | heat (o : StatefulLifecycle.Obs)
  /-- An observation of the pattern part. -/
  | pattern (o : DerivedReuse.Obs)
  | submitted (t : Nat)
  | completed (t : Nat)
  | failed (t j : Nat) (cause : Cause)
  | committed (v : Nat)
  | discarded (t : Nat)
  | reinitialized
  | lost
  deriving DecidableEq, Repr

/-! ## Helpers -/

/-- One cycle of stateful-lifecycle that commits one step of instance `id` with ticket `t`. -/
def cycle (id t : Nat) : List StatefulLifecycle.Op := [.submit id, .complete id t true, .commit id t]

/-- `n` cycles, with the tickets `t, t + 1, …`. -/
def cycles (id t : Nat) : Nat → List StatefulLifecycle.Op
  | 0 => []
  | n + 1 => cycle id t ++ cycles id (t + 1) n

/-- The number of steps that a commit of the job `j` applies, if it may be committed. -/
def Job.commitSteps (j : Job) : Option Nat :=
  match j.phase, j.mode with
  | .completed, _ => some j.k
  | .failed n _, .pfx => if 1 ≤ n then some n else none
  | _, _ => none

/-- A heat operation forwarded to the heat part, with its observation. -/
def fwdHeat (P : Params) (c : Comp) (op : StatefulLifecycle.Op) (e : Eff) :
    Except Failure (Eff × Obs) :=
  match StatefulLifecycle.transition P c.heat op with
  | .ok (_, o) => .ok (e, .heat o)
  | .error f => .error (.heat f)

/-- A pattern operation forwarded to the pattern part, with its observation. -/
def fwdPat (c : Comp) (op : DerivedReuse.Op) : Except Failure (Eff × Obs) :=
  match DerivedReuse.transition c.pat op with
  | .ok (_, o) => .ok (c.eff [] [op], .pattern o)
  | .error f => .error (.pattern f)

/-- `k` applied to the live heat instance `id` that is not lost. -/
def Comp.heatLive (c : Comp) (id : Nat) (k : StatefulLifecycle.Inst → Except Failure (Eff × Obs)) :
    Except Failure (Eff × Obs) :=
  match c.heat.slots id with
  | .fresh => .error (.heat .uninitialized)
  | .disposed => .error (.heat .disposed)
  | .live i => if c.lostH id then .error .deviceLost else k i

/-- `k` applied to the live heat instance `id`, lost or not. -/
def Comp.heatAny (c : Comp) (id : Nat) (k : StatefulLifecycle.Inst → Except Failure (Eff × Obs)) :
    Except Failure (Eff × Obs) :=
  match c.heat.slots id with
  | .fresh => .error (.heat .uninitialized)
  | .disposed => .error (.heat .disposed)
  | .live i => k i

/-- `k` applied to the live pattern instance `id` that is not lost. -/
def Comp.patLive (c : Comp) (id : Nat) (k : DerivedReuse.Inst → Except Failure (Eff × Obs)) :
    Except Failure (Eff × Obs) :=
  match c.pat.slots id with
  | .fresh => .error (.pattern .uninitialized)
  | .disposed => .error (.pattern .disposed)
  | .live i => if c.lostP id then .error .deviceLost else k i

/-- `k` applied to the live pattern instance `id`, lost or not. -/
def Comp.patAny (c : Comp) (id : Nat) (k : DerivedReuse.Inst → Except Failure (Eff × Obs)) :
    Except Failure (Eff × Obs) :=
  match c.pat.slots id with
  | .fresh => .error (.pattern .uninitialized)
  | .disposed => .error (.pattern .disposed)
  | .live i => k i

/-- The cache holds an entry of the key `(id, x, y, p)` whose stamps are not `st`. -/
def staleEntry (cache : List DerivedReuse.Entry) (id x y : Nat) (p : DerivedReuse.Prof)
    (st : List Nat) : Bool :=
  cache.any fun e => e.hasKey id x y p && !decide (e.stamps = st)

/-- The operations that end every submitted computation of a pattern instance as a fault. -/
def drain (id : Nat) (i : DerivedReuse.Inst) : List DerivedReuse.Op :=
  (i.jobs.filter fun j => decide (j.phase = .submitted)).map fun j => .complete id j.ticket false

/-- The cause of a pattern computation that did not succeed. -/
def failCause : Inj → Cause
  | .retry _ => .retryExhausted
  | _ => .deviceFault

/-- The operations of a reinitialization or disposal of a lost pattern instance: its submitted
computations end as faults, then `last` (`reset` or `dispose`). -/
def endLost (c : Comp) (id : Nat) (i : DerivedReuse.Inst) (last : DerivedReuse.Op) (lp : Nat → Bool)
    (o : Obs) : Except Failure (Eff × Obs) :=
  match DerivedReuse.transition (DerivedReuse.final c.pat (drain id i)) last with
  | .ok _ => .ok ({ c.eff [] (drain id i ++ [last]) with lostP := lp }, o)
  | .error f => .error (.pattern f)

/-- The observation of a completed heat job with ticket `t` and phase `ph`. -/
def phaseObs (t : Nat) : Phase → Obs
  | .failed n cause => .failed t n cause
  | _ => .completed t

/-- The heat slot `id` is live. -/
def liveH (slots : Nat → StatefulLifecycle.Slot) (id : Nat) : Bool :=
  match slots id with
  | .live _ => true
  | _ => false

/-- The pattern slot `id` is live. -/
def liveP (slots : Nat → DerivedReuse.Slot) (id : Nat) : Bool :=
  match slots id with
  | .live _ => true
  | _ => false

/-! ## The contract -/

/-- The contract (section 3 of PREREGISTRATION.md): the effect and the observation, or the
failure. -/
def transition (cfg : Cfg) (c : Comp) : Op → Except Failure (Eff × Obs)
  | .initHeat u a =>
    match a with
    | .resource => .error .outOfMemory
    | .ok =>
      let e : Eff := { c.eff [.init u] [] with
        jobs := upd c.jobs c.heat.count none
        lostH := upd c.lostH c.heat.count false }
      fwdHeat cfg.P c (.init u) e
  | .submitStep id k m a => c.heatLive id fun _ =>
    if k = 0 ∨ cfg.K < k then .error .unsupported
    else match c.jobs id with
      | some _ => .error (.heat .busy)
      | none =>
        match a with
        | .resource => .error .outOfMemory
        | .ok =>
          let e : Eff := { c.eff [] [] with
            jobs := upd c.jobs id (some ⟨c.nextTicket, k, m, .submitted⟩)
            nextTicket := c.nextTicket + 1 }
          .ok (e, .submitted c.nextTicket)
  | .completeStep id t inj => c.heatLive id fun i =>
    match c.jobs id with
    | none => .error (.heat .idle)
    | some j =>
      if j.ticket ≠ t then .error (.heat .staleTicket)
      else match j.phase with
        | .submitted =>
          let ph := heatPhase cfg i.committed j.k inj
          .ok ({ c.eff [] [] with jobs := upd c.jobs id (some { j with phase := ph }) }, phaseObs t ph)
        | _ => .error (.heat .alreadyCompleted)
  | .commit id t => c.heatLive id fun i =>
    match c.jobs id with
    | none => .error (.heat .idle)
    | some j =>
      if j.ticket ≠ t then .error (.heat .staleTicket)
      else match j.phase with
        | .submitted => .error (.heat .notCompleted)
        | _ =>
          match j.commitSteps with
          | some n => .ok ({ c.eff (cycles id c.heat.nextTicket n) [] with jobs := upd c.jobs id none },
              .committed (i.version + n))
          | none => .error (.heat .stepFailed)
  | .discardStep id t => c.heatLive id fun _ =>
    match c.jobs id with
    | none => .error (.heat .idle)
    | some j =>
      if j.ticket ≠ t then .error (.heat .staleTicket)
      else match j.phase with
        | .submitted => .error (.heat .busy)
        | _ => .ok ({ c.eff [] [] with jobs := upd c.jobs id none }, .discarded t)
  | .queryState id v => c.heatLive id fun _ => fwdHeat cfg.P c (.query id v) (c.eff [.query id v] [])
  | .resetHeat id => c.heatLive id fun _ =>
    match c.jobs id with
    | some ⟨_, _, _, .submitted⟩ => .error (.heat .busy)
    | _ => fwdHeat cfg.P c (.reset id) { c.eff [.reset id] [] with jobs := upd c.jobs id none }
  | .reinitHeat id a => c.heatAny id fun _ =>
    if !c.lostH id then .error .notLost
    else match a with
      | .resource => .error .outOfMemory
      | .ok =>
        match StatefulLifecycle.transition cfg.P c.heat (.reset id) with
        | .ok _ =>
          let e : Eff := { c.eff [.reset id] [] with
            jobs := upd c.jobs id none
            lostH := upd c.lostH id false }
          .ok (e, .reinitialized)
        | .error f => .error (.heat f)
  | .disposeHeat id => c.heatAny id fun _ =>
    match c.lostH id, c.jobs id with
    | false, some ⟨_, _, _, .submitted⟩ => .error (.heat .busy)
    | _, _ =>
      let e : Eff := { c.eff [.dispose id] [] with
        jobs := upd c.jobs id none
        lostH := upd c.lostH id false }
      fwdHeat cfg.P c (.dispose id) e
  | .initPattern w h vs a =>
    match a with
    | .resource => .error .outOfMemory
    | .ok =>
      match DerivedReuse.transition c.pat (.init w h vs) with
      | .ok (_, o) => .ok ({ c.eff [] [.init w h vs] with lostP := upd c.lostP c.pat.count false },
          .pattern o)
      | .error f => .error (.pattern f)
  | .set id p v => c.patLive id fun _ => fwdPat c (.set id p v)
  | .write id x y v => c.patLive id fun _ => fwdPat c (.write id x y v)
  | .invalidate id x y => c.patLive id fun _ => fwdPat c (.invalidate id x y)
  | .queryValue id x y p pol a => c.patLive id fun i =>
    if pol = .fail ∧ staleEntry c.pat.cache id x y p (i.cur x y) then .error .staleCache
    else match DerivedReuse.transition c.pat (.query id x y p) with
      | .error f => .error (.pattern f)
      | .ok (_, o) =>
        match o, a with
        | .value _ false, .resource => .ok (c.eff [] [.query id x y p, .evict id x y p], .pattern o)
        | _, _ => .ok (c.eff [] [.query id x y p], .pattern o)
  | .submitValue id x y p a => c.patLive id fun i =>
    match a with
    | .resource => if i.inRange x y then .error .outOfMemory else .error (.pattern .outOfRange)
    | .ok => fwdPat c (.submit id x y p)
  | .completeValue id t inj => c.patLive id fun _ =>
    match DerivedReuse.transition c.pat (.complete id t (inj.good cfg.R)) with
    | .error f => .error (.pattern f)
    | .ok _ => .ok (c.eff [] [.complete id t (inj.good cfg.R)],
        if inj.good cfg.R then .completed t else .failed t 0 (failCause inj))
  | .publish id t => c.patLive id fun _ => fwdPat c (.publish id t)
  | .discardValue id t => c.patLive id fun _ => fwdPat c (.discard id t)
  | .evict id x y p => fwdPat c (.evict id x y p)
  | .resetPattern id => c.patLive id fun _ => fwdPat c (.reset id)
  | .reinitPattern id a => c.patAny id fun i =>
    if !c.lostP id then .error .notLost
    else match a with
      | .resource => .error .outOfMemory
      | .ok => endLost c id i (.reset id) (upd c.lostP id false) .reinitialized
  | .disposePattern id => c.patAny id fun i =>
    if c.lostP id then endLost c id i (.dispose id) (upd c.lostP id false) (.pattern .disposed)
    else fwdPat c (.dispose id)
  | .lose =>
    let e : Eff := { c.eff [] [] with
      jobs := fun _ => none
      lostH := fun id => c.lostH id || liveH c.heat.slots id
      lostP := fun id => c.lostP id || liveP c.pat.slots id }
    .ok (e, .lost)

/-- One operation: the next component and the result. A failure leaves the component as it was. -/
def apply (cfg : Cfg) (c : Comp) (op : Op) : Comp × Except Failure Obs :=
  match transition cfg c op with
  | .ok (e, o) => (c.run cfg.P e, .ok o)
  | .error f => (c, .error f)

/-- The component after a sequence of operations. -/
def final (cfg : Cfg) (c : Comp) (ops : List Op) : Comp :=
  ops.foldl (fun c op => (apply cfg c op).1) c

/-- The results of a sequence of operations, in order. -/
def results (cfg : Cfg) : Comp → List Op → List (Except Failure Obs)
  | _, [] => []
  | c, op :: ops => (apply cfg c op).2 :: results cfg (apply cfg c op).1 ops

/-- The operations of the heat part that an operation applies (none on a failure). -/
def fwdH (cfg : Cfg) (c : Comp) (op : Op) : List StatefulLifecycle.Op :=
  match transition cfg c op with
  | .ok (e, _) => e.hops
  | .error _ => []

/-- The operations of the pattern part that an operation applies (none on a failure). -/
def fwdP (cfg : Cfg) (c : Comp) (op : Op) : List DerivedReuse.Op :=
  match transition cfg c op with
  | .ok (e, _) => e.pops
  | .error _ => []

/-- The operations of the heat part that a sequence applies. -/
def hopsOf (cfg : Cfg) : Comp → List Op → List StatefulLifecycle.Op
  | _, [] => []
  | c, op :: ops => fwdH cfg c op ++ hopsOf cfg (apply cfg c op).1 ops

/-- The operations of the pattern part that a sequence applies. -/
def popsOf (cfg : Cfg) : Comp → List Op → List DerivedReuse.Op
  | _, [] => []
  | c, op :: ops => fwdP cfg c op ++ popsOf cfg (apply cfg c op).1 ops

end FailureTransitions

import TilePattern.Pixel

/-!
# A cache of derived values attached to a stateful component

The component holds instances numbered in the order of creation, as the component of
`experiments/stateful-lifecycle` does, and mirrors its vocabulary: slots `fresh`, `live` and
`disposed`, tickets numbered across the component, computations that are `submitted`, then
`completed` (with a result) or `faulted`, typed failures that leave the component unchanged, and
`reset` and `dispose`. The definitions are mirrored, not imported, because those of
stateful-lifecycle are fixed to the heat cells and `HeatGrid.next`.

A live instance (`Inst`) holds **semantic state**: the dependencies of the derived values,
numbered `d` (`0` to `4` the pattern parameters `g0`, `g1`, `mask`, `scale`, `amp`; `5 + y * w + x`
the input pixel at column `x` and row `y` of an image of width `w`), their initial and current
values, and a **stamp** for each, drawn from one counter of the component (`Comp.nextStamp`) at
its last write, creation or reset. It also holds **lifecycle state**: the pending computations
(`Job`), each with the stamps and the values of its six dependencies as they were at submission.

The **cache** (`Comp.cache`) is not part of any instance: a list of entries, one per key
`(id, x, y, prof)`, each with the stamps of its six dependencies and a value. A query is answered
from an entry of its key whose stamps are the current stamps of the instance (a hit), and
otherwise by the reference `ref`, which is then inserted (a miss). `publish` inserts the result of
a completed computation whose stamps are still current. `evict` removes the entry of a key.

The **profile** (`Prof`) is the requested precision: `exact` is `TilePattern.referencePixel` of
the current parameters and pixel; `preview` the same with the amplitude rounded down to a multiple
of 16.

`transition` is the contract (the table of section 3 of PREREGISTRATION.md); `apply` keeps the
component unchanged on a failure. The invariant and the theorems are in `DerivedReuse.Theorems`
and `DerivedReuse.Contract`.
-/

namespace DerivedReuse

/-- The requested precision of a value. -/
inductive Prof where
  | exact
  | preview
  deriving Repr, DecidableEq

/-- The pattern parameters, in the order of `TilePattern.referencePixel` without `x` and `y`. -/
inductive Param where
  | g0 | g1 | mask | scale | amp
  deriving Repr, DecidableEq

/-- The dependency number of a parameter. -/
def Param.dep : Param → Nat
  | .g0 => 0 | .g1 => 1 | .mask => 2 | .scale => 3 | .amp => 4

/-- The dependency number of the pixel at column `x` and row `y` of an image of width `w`. -/
def pixelDep (w x y : Nat) : Nat := 5 + (y * w + x)

/-- The six dependencies of the value at `(x, y)`: the five parameters and the pixel. -/
def depsOf (w x y : Nat) : List Nat := [0, 1, 2, 3, 4, pixelDep w x y]

/-- The amplitude that the profile passes to the pixel function. -/
def Prof.amp : Prof → Nat → Nat
  | .exact, a => a
  | .preview, a => a / 16 * 16

/-- The value of the profile at `(x, y)`, from the values of the six dependencies in the order of
`depsOf`: the pixel function of tile-pattern, its reference `TilePattern.referencePixel`. -/
def eval (p : Prof) (x y : Nat) (vs : List Nat) : Nat :=
  TilePattern.referencePixel (vs.getD 0 0) (vs.getD 1 0) x y (vs.getD 2 0) (vs.getD 3 0)
    (p.amp (vs.getD 4 0)) (vs.getD 5 0)

/-- `f` with the value at `d` replaced by `v`. -/
def upd (f : Nat → Nat) (d v : Nat) : Nat → Nat := fun k => if k = d then v else f k

/-- The phase of a pending computation. -/
inductive Phase where
  | submitted
  | completed (r : Nat)
  | faulted
  deriving Repr, DecidableEq

/-- A pending computation of the value at `(x, y)` in the profile `prof`, with the stamps and the
values of its dependencies at submission. -/
structure Job where
  ticket : Nat
  x : Nat
  y : Nat
  prof : Prof
  stamps : List Nat
  vals : List Nat
  phase : Phase
  deriving Repr, DecidableEq

/-- A live instance: the image size, the initial and current values and the stamps of the
dependencies (semantic state), and the pending computations (lifecycle state). -/
structure Inst where
  w : Nat
  h : Nat
  init : Nat → Nat
  val : Nat → Nat
  stamp : Nat → Nat
  jobs : List Job

/-- The current stamps of the six dependencies of `(x, y)`. -/
def Inst.cur (i : Inst) (x y : Nat) : List Nat := (depsOf i.w x y).map i.stamp

/-- The current values of the six dependencies of `(x, y)`. -/
def Inst.vals (i : Inst) (x y : Nat) : List Nat := (depsOf i.w x y).map i.val

/-- The reference: the value that recomputation gives for `(x, y)` in profile `p`. -/
def ref (i : Inst) (x y : Nat) (p : Prof) : Nat := eval p x y (i.vals x y)

/-- `(x, y)` is in the image. -/
def Inst.inRange (i : Inst) (x y : Nat) : Prop := x < i.w ∧ y < i.h

instance (i : Inst) (x y : Nat) : Decidable (i.inRange x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- A slot of the component, by instance number. -/
inductive Slot where
  | fresh
  | live (i : Inst)
  | disposed

/-- A cache entry: its key `(id, x, y, prof)`, the stamps of its six dependencies and its value. -/
structure Entry where
  id : Nat
  x : Nat
  y : Nat
  prof : Prof
  stamps : List Nat
  value : Nat
  deriving Repr, DecidableEq

/-- The entry has the key `(id, x, y, p)`. -/
def Entry.hasKey (e : Entry) (id x y : Nat) (p : Prof) : Bool :=
  decide (e.id = id ∧ e.x = x ∧ e.y = y ∧ e.prof = p)

/-- A component: its slots, the number of instances created, the next ticket, the next stamp, and
the cache. -/
structure Comp where
  slots : Nat → Slot
  count : Nat
  nextTicket : Nat
  nextStamp : Nat
  cache : List Entry

/-- The component with no instance and an empty cache. -/
def Comp.empty : Comp := ⟨fun _ => .fresh, 0, 0, 0, []⟩

/-- The component with slot `id` replaced by `s`. -/
def Comp.set (c : Comp) (id : Nat) (s : Slot) : Comp :=
  { c with slots := fun j => if j = id then s else c.slots j }

/-- The component with the cache emptied. -/
def Comp.dropCache (c : Comp) : Comp := { c with cache := [] }

/-- The entry of the key `(id, x, y, p)` whose stamps are `st`, if any. -/
def lookup (cache : List Entry) (id x y : Nat) (p : Prof) (st : List Nat) : Option Entry :=
  cache.find? fun e => e.hasKey id x y p && decide (e.stamps = st)

/-- The cache without the entry of the key `(id, x, y, p)`. -/
def evictKey (cache : List Entry) (id x y : Nat) (p : Prof) : List Entry :=
  cache.filter fun e => !e.hasKey id x y p

/-- The cache with `e` in place of the entry of its key. -/
def insert (cache : List Entry) (e : Entry) : List Entry := e :: evictKey cache e.id e.x e.y e.prof

inductive Op where
  | init (w h : Nat) (vs : List Nat)
  | set (id : Nat) (p : Param) (v : Nat)
  | write (id x y v : Nat)
  | invalidate (id x y : Nat)
  | query (id x y : Nat) (p : Prof)
  | submit (id x y : Nat) (p : Prof)
  | complete (id t : Nat) (ok : Bool)
  | publish (id t : Nat)
  | discard (id t : Nat)
  | evict (id x y : Nat) (p : Prof)
  | reset (id : Nat)
  | dispose (id : Nat)
  deriving Repr, DecidableEq

/-- The instance whose state an operation reads or changes; `init` and `evict` name none (`evict`
names a key of the cache). -/
def Op.target : Op → Option Nat
  | .init .. | .evict .. => none
  | .set id .. | .write id .. | .invalidate id .. | .query id .. | .submit id .. | .complete id ..
  | .publish id _ | .discard id _ | .reset id | .dispose id => some id

inductive Failure where
  /-- The instance was never created. -/
  | uninitialized
  /-- The instance was disposed of. -/
  | disposed
  /-- The image size is zero, or the values are not the five parameters and `w * h` pixels. -/
  | badInit
  /-- `(x, y)` is outside the image. -/
  | outOfRange
  /-- A computation is submitted (`reset`, `dispose`) or the one named is (`discard`). -/
  | busy
  /-- The ticket is not that of a pending computation of the instance. -/
  | staleTicket
  /-- The computation has already completed. -/
  | alreadyCompleted
  /-- The computation has not completed. -/
  | notCompleted
  /-- The computation completed with a fault. -/
  | stepFailed
  /-- A dependency of the computation changed since its submission. -/
  | staleVersion
  deriving Repr, DecidableEq

inductive Obs where
  | created (id : Nat)
  | updated
  | invalidated
  /-- The value of a query, and whether it was answered from the cache. -/
  | value (v : Nat) (hit : Bool)
  | submitted (t : Nat)
  | completed (t : Nat)
  | faulted (t : Nat)
  | published (t : Nat)
  | discarded (t : Nat)
  | evicted
  | reset
  | disposed
  deriving Repr, DecidableEq

/-- The observation without the hit flag, which is not part of the requested observation. -/
def Obs.erase : Obs → Obs
  | .value v _ => .value v false
  | o => o

/-- `f` applied to the live instance `id`, or why there is none. -/
def Comp.withLive (c : Comp) (id : Nat) (f : Inst → Except Failure (Comp × Obs)) :
    Except Failure (Comp × Obs) :=
  match c.slots id with
  | .fresh => .error .uninitialized
  | .disposed => .error .disposed
  | .live i => f i

/-- `k` applied to the pending computation of `i` with ticket `t`, or `stale_ticket`. -/
def withJob (i : Inst) (t : Nat) (k : Job → Except Failure (Comp × Obs)) :
    Except Failure (Comp × Obs) :=
  match i.jobs.find? (fun j => decide (j.ticket = t)) with
  | none => .error .staleTicket
  | some j => k j

/-- The pending computations of `i` with the one of ticket `t` replaced by `j`. -/
def replaceJob (jobs : List Job) (t : Nat) (j : Job) : List Job :=
  jobs.map fun j' => if j'.ticket = t then j else j'

/-- The pending computations without the one of ticket `t`. -/
def dropJob (jobs : List Job) (t : Nat) : List Job := jobs.filter fun j => !decide (j.ticket = t)

/-- A computation of `i` is submitted and not completed. -/
def Inst.busy (i : Inst) : Bool := i.jobs.any fun j => decide (j.phase = .submitted)

/-- The instance with dependency `d` set to `v` under the stamp `s`. -/
def Inst.write (i : Inst) (d v s : Nat) : Inst := { i with val := upd i.val d v, stamp := upd i.stamp d s }

/-- The component with the live instance `id` replaced by `i'` and one stamp drawn. -/
def Comp.stamped (c : Comp) (id : Nat) (i' : Inst) : Comp :=
  { c.set id (.live i') with nextStamp := c.nextStamp + 1 }

/-- The contract: the observation and the next component, or the failure. -/
def transition (c : Comp) : Op → Except Failure (Comp × Obs)
  | .init w h vs =>
    if 0 < w ∧ 0 < h ∧ vs.length = 5 + w * h then
      let i : Inst := ⟨w, h, fun d => vs.getD d 0, fun d => vs.getD d 0, fun _ => c.nextStamp, []⟩
      .ok ({ c.set c.count (.live i) with count := c.count + 1, nextStamp := c.nextStamp + 1 },
        .created c.count)
    else .error .badInit
  | .set id p v => c.withLive id fun i =>
    .ok (c.stamped id (i.write p.dep v c.nextStamp), .updated)
  | .write id x y v => c.withLive id fun i =>
    if i.inRange x y then .ok (c.stamped id (i.write (pixelDep i.w x y) v c.nextStamp), .updated)
    else .error .outOfRange
  | .invalidate id x y => c.withLive id fun i =>
    if i.inRange x y then
      .ok (c.stamped id { i with stamp := upd i.stamp (pixelDep i.w x y) c.nextStamp }, .invalidated)
    else .error .outOfRange
  | .query id x y p => c.withLive id fun i =>
    if i.inRange x y then
      match lookup c.cache id x y p (i.cur x y) with
      | some e => .ok (c, .value e.value true)
      | none => .ok ({ c with cache := insert c.cache ⟨id, x, y, p, i.cur x y, ref i x y p⟩ },
          .value (ref i x y p) false)
    else .error .outOfRange
  | .submit id x y p => c.withLive id fun i =>
    if i.inRange x y then
      let j : Job := ⟨c.nextTicket, x, y, p, i.cur x y, i.vals x y, .submitted⟩
      .ok ({ c.set id (.live { i with jobs := j :: i.jobs }) with nextTicket := c.nextTicket + 1 },
        .submitted c.nextTicket)
    else .error .outOfRange
  | .complete id t ok => c.withLive id fun i => withJob i t fun j =>
    match j.phase with
    | .submitted =>
      if ok then
        .ok (c.set id (.live { i with
          jobs := replaceJob i.jobs t (Job.mk j.ticket j.x j.y j.prof j.stamps j.vals
            (.completed (eval j.prof j.x j.y j.vals))) }), .completed t)
      else .ok (c.set id (.live { i with
          jobs := replaceJob i.jobs t (Job.mk j.ticket j.x j.y j.prof j.stamps j.vals .faulted) }),
        .faulted t)
    | _ => .error .alreadyCompleted
  | .publish id t => c.withLive id fun i => withJob i t fun j =>
    match j.phase with
    | .completed r =>
      if j.stamps = i.cur j.x j.y then
        .ok ({ c.set id (.live { i with jobs := dropJob i.jobs t }) with
          cache := insert c.cache ⟨id, j.x, j.y, j.prof, j.stamps, r⟩ }, .published t)
      else .error .staleVersion
    | .submitted => .error .notCompleted
    | .faulted => .error .stepFailed
  | .discard id t => c.withLive id fun i => withJob i t fun j =>
    match j.phase with
    | .submitted => .error .busy
    | _ => .ok (c.set id (.live { i with jobs := dropJob i.jobs t }), .discarded t)
  | .evict id x y p => .ok ({ c with cache := evictKey c.cache id x y p }, .evicted)
  | .reset id => c.withLive id fun i =>
    if i.busy then .error .busy
    else .ok (c.stamped id { i with val := i.init, stamp := fun _ => c.nextStamp, jobs := [] }, .reset)
  | .dispose id => c.withLive id fun i =>
    if i.busy then .error .busy
    else .ok (c.set id .disposed, .disposed)

/-- One operation: the next component and the result. A failure leaves the component as it was. -/
def apply (c : Comp) (op : Op) : Comp × Except Failure Obs :=
  match transition c op with
  | .ok (c', o) => (c', .ok o)
  | .error e => (c, .error e)

/-- The component after a sequence of operations. -/
def final (c : Comp) (ops : List Op) : Comp :=
  ops.foldl (fun c op => (apply c op).1) c

/-- The results of a sequence of operations, in order. -/
def results : Comp → List Op → List (Except Failure Obs)
  | _, [] => []
  | c, op :: ops => (apply c op).2 :: results (apply c op).1 ops

end DerivedReuse

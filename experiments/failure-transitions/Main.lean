import FailureTransitions
import HeatGrid
import TilePattern
import Evidentc

/-!
Generator. `rust-heat` prints the Rust function `heat_advance` that the checked lowering of the
evidentc library produces from `HeatGrid.loopProgram HeatGrid.defaultParams` (as in
`experiments/stateful-lifecycle`); `rust-pixel` prints `tile_pattern_masked_pixel` from
`TilePattern.programPixel` (as in `experiments/derived-reuse`). `trace` prints pseudo-random
sequences of operations, each run from the empty component on the Lean model
(`FailureTransitions.apply`, compiled), with the expected result of every operation; `host.rs`
runs the same operations and compares. `coverage` prints how often each kind occurs in the trace.
`manifest` prints the claims.

Usage: `lake exe generate (rust-heat | rust-pixel | trace | coverage | manifest)`.

Trace format, one line each:

```
seq K
<operation> => <result>
```

Operations (`ALLOC` is `ok` or `resource`, `INJ` is `ok`, `retry R` or `fault J`, `MODE` is
`all` or `prefix`, `PROF` is `exact` or `preview`, `POLICY` is `recompute` or `fail`):
`init_heat ALLOC c0 c1 …`, `submit_step ID K MODE ALLOC`, `complete_step ID T INJ`,
`commit ID T`, `discard_step ID T`, `query_state ID V`, `reset_heat ID`, `reinit_heat ID ALLOC`,
`dispose_heat ID`, `init_pattern ALLOC W H v0 v1 …`, `set ID PARAM V`, `write ID X Y V`,
`invalidate ID X Y`, `query_value ID X Y PROF POLICY ALLOC`, `submit_value ID X Y PROF ALLOC`,
`complete_value ID T INJ`, `publish ID T`, `discard_value ID T`, `evict ID X Y PROF`,
`reset_pattern ID`, `reinit_pattern ID ALLOC`, `dispose_pattern ID`, `lose`.

Results: `ok heat.created ID`, `ok heat.state V c0 c1 …`, `ok heat.reset`, `ok heat.disposed`,
`ok pattern.created ID`, `ok pattern.updated`, `ok pattern.invalidated`,
`ok pattern.value V hit` or `… miss`, `ok pattern.submitted T`, `ok pattern.published T`,
`ok pattern.discarded T`, `ok pattern.evicted`, `ok pattern.reset`, `ok pattern.disposed`,
`ok submitted T`, `ok completed T`, `ok failed T J CAUSE` (`CAUSE` is
`declared range I realization`, `retry_exhausted` or `device_fault`), `ok committed V`,
`ok discarded T`, `ok reinitialized`, `ok lost`; or `err heat.<failure>`, `err pattern.<failure>`
(the names of stateful-lifecycle and derived-reuse), `err out_of_memory`, `err unsupported`,
`err device_lost`, `err not_lost`, `err stale_cache`. Numbers are decimal.
-/

open FailureTransitions HeatGrid Evidentc

/-- The parameters of the trace: those of the emitted `heat_advance`, `R = 2`, `K = 3`. -/
def cfg : Cfg := ⟨defaultParams, 2, 3⟩

/-- The fixed seed, the number of sequences and the length of each (PREREGISTRATION.md, 5.2). -/
def seed : UInt64 := 0xFA11ED2026
def sequenceCount : Nat := 1000
def sequenceLength : Nat := 64
/-- The largest number of instances of each part created in one sequence. -/
def maxInstances : Nat := 3
/-- The largest width and height of an image. -/
def maxSide : Nat := 3

/-! ## Text -/

def cellsText (u : Cells) : String := " ".intercalate (u.map (toString ·.toNat))

def allocText : Alloc → String
  | .ok => "ok"
  | .resource => "resource"

def injText : Inj → String
  | .ok => "ok"
  | .retry r => s!"retry {r}"
  | .fault j => s!"fault {j}"

def modeText : Mode → String
  | .all => "all"
  | .pfx => "prefix"

def profText : DerivedReuse.Prof → String
  | .exact => "exact"
  | .preview => "preview"

def policyText : Policy → String
  | .recompute => "recompute"
  | .fail => "fail"

def paramText : DerivedReuse.Param → String
  | .g0 => "g0" | .g1 => "g1" | .mask => "mask" | .scale => "scale" | .amp => "amp"

def opText : Op → String
  | .initHeat u a => s!"init_heat {allocText a} " ++ cellsText u
  | .submitStep id k m a => s!"submit_step {id} {k} {modeText m} {allocText a}"
  | .completeStep id t inj => s!"complete_step {id} {t} {injText inj}"
  | .commit id t => s!"commit {id} {t}"
  | .discardStep id t => s!"discard_step {id} {t}"
  | .queryState id v => s!"query_state {id} {v}"
  | .resetHeat id => s!"reset_heat {id}"
  | .reinitHeat id a => s!"reinit_heat {id} {allocText a}"
  | .disposeHeat id => s!"dispose_heat {id}"
  | .initPattern w h vs a => s!"init_pattern {allocText a} {w} {h} " ++ " ".intercalate (vs.map toString)
  | .set id p v => s!"set {id} {paramText p} {v}"
  | .write id x y v => s!"write {id} {x} {y} {v}"
  | .invalidate id x y => s!"invalidate {id} {x} {y}"
  | .queryValue id x y p pol a => s!"query_value {id} {x} {y} {profText p} {policyText pol} {allocText a}"
  | .submitValue id x y p a => s!"submit_value {id} {x} {y} {profText p} {allocText a}"
  | .completeValue id t inj => s!"complete_value {id} {t} {injText inj}"
  | .publish id t => s!"publish {id} {t}"
  | .discardValue id t => s!"discard_value {id} {t}"
  | .evict id x y p => s!"evict {id} {x} {y} {profText p}"
  | .resetPattern id => s!"reset_pattern {id}"
  | .reinitPattern id a => s!"reinit_pattern {id} {allocText a}"
  | .disposePattern id => s!"dispose_pattern {id}"
  | .lose => "lose"

def opKind (op : Op) : String := ((opText op).splitOn " ").headD ""

def heatFailureText : StatefulLifecycle.Failure → String
  | .uninitialized => "uninitialized" | .disposed => "disposed" | .badInit => "bad_init"
  | .busy => "busy" | .idle => "idle" | .staleTicket => "stale_ticket"
  | .alreadyCompleted => "already_completed" | .notCompleted => "not_completed"
  | .stepFailed => "step_failed" | .notCommitted => "not_committed"
  | .staleVersion => "stale_version"

def patFailureText : DerivedReuse.Failure → String
  | .uninitialized => "uninitialized" | .disposed => "disposed" | .badInit => "bad_init"
  | .outOfRange => "out_of_range" | .busy => "busy" | .staleTicket => "stale_ticket"
  | .alreadyCompleted => "already_completed" | .notCompleted => "not_completed"
  | .stepFailed => "step_failed" | .staleVersion => "stale_version"

def failureText : Failure → String
  | .heat e => "heat." ++ heatFailureText e
  | .pattern e => "pattern." ++ patFailureText e
  | .outOfMemory => "out_of_memory"
  | .unsupported => "unsupported"
  | .deviceLost => "device_lost"
  | .notLost => "not_lost"
  | .staleCache => "stale_cache"

def heatObsText : StatefulLifecycle.Obs → String
  | .created id => s!"created {id}"
  | .submitted t => s!"submitted {t}"
  | .completed t => s!"completed {t}"
  | .faulted t => s!"faulted {t}"
  | .committed v => s!"committed {v}"
  | .discarded t => s!"discarded {t}"
  | .state v u => s!"state {v} " ++ cellsText u
  | .reset => "reset"
  | .disposed => "disposed"

def patObsText : DerivedReuse.Obs → String
  | .created id => s!"created {id}"
  | .updated => "updated"
  | .invalidated => "invalidated"
  | .value v hit => s!"value {v} {if hit then "hit" else "miss"}"
  | .submitted t => s!"submitted {t}"
  | .completed t => s!"completed {t}"
  | .faulted t => s!"faulted {t}"
  | .published t => s!"published {t}"
  | .discarded t => s!"discarded {t}"
  | .evicted => "evicted"
  | .reset => "reset"
  | .disposed => "disposed"

def causeText : Cause → String
  | .declared n p k => s!"declared {n} {p} " ++ (match k with
    | .mathematical => "mathematical" | .realization => "realization" | .resource => "resource")
  | .retryExhausted => "retry_exhausted"
  | .deviceFault => "device_fault"

def obsText : Obs → String
  | .heat o => "heat." ++ heatObsText o
  | .pattern o => "pattern." ++ patObsText o
  | .submitted t => s!"submitted {t}"
  | .completed t => s!"completed {t}"
  | .failed t j c => s!"failed {t} {j} " ++ causeText c
  | .committed v => s!"committed {v}"
  | .discarded t => s!"discarded {t}"
  | .reinitialized => "reinitialized"
  | .lost => "lost"

def resultText : Except Failure Obs → String
  | .ok o => "ok " ++ obsText o
  | .error e => "err " ++ failureText e

/-! ## Kinds

The kinds of the coverage, each counted once per operation that has it: the operation, its
injection, allocation, policy or mode, the result (an observation, with the hit flag of a value,
or a failure), the cause of a failed job, and two situations of section 5.2: a commit of a
declared prefix, and a `query_value` miss whose key has an entry stored before the last
`reinit_pattern` of its instance (a cache without stamps would serve it). -/

def resultKind : Except Failure Obs → String
  | .ok (.pattern (.value _ hit)) => if hit then "ok pattern.value-hit" else "ok pattern.value-miss"
  | r => match (resultText r).splitOn " " with
    | a :: b :: _ => a ++ " " ++ b
    | _ => resultText r

def injKind : Inj → String
  | .ok => "inj ok"
  | .retry r => if r ≤ cfg.R then "inj retry-within" else "inj retry-beyond"
  | .fault _ => "inj fault"

def inputKinds : Op → List String
  | .initHeat _ a | .reinitHeat _ a | .initPattern _ _ _ a | .submitValue _ _ _ _ a
  | .reinitPattern _ a => ["alloc " ++ allocText a]
  | .submitStep _ _ m a => ["alloc " ++ allocText a, "mode " ++ modeText m]
  | .completeStep _ _ inj | .completeValue _ _ inj => [injKind inj]
  | .queryValue _ _ _ _ pol a => ["alloc " ++ allocText a, "policy " ++ policyText pol]
  | _ => []

def causeKind : Except Failure Obs → List String
  | .ok (.failed _ _ (.declared n _ _)) => ["cause " ++ n]
  | .ok (.failed _ _ .retryExhausted) => ["cause retry_exhausted"]
  | .ok (.failed _ _ .deviceFault) => ["cause device_fault"]
  | _ => []

/-- Every kind that the trace must contain (PREREGISTRATION.md, 5.2). -/
def allKinds : List String :=
  ["init_heat", "submit_step", "complete_step", "commit", "discard_step", "query_state",
    "reset_heat", "reinit_heat", "dispose_heat", "init_pattern", "set", "write", "invalidate",
    "query_value", "submit_value", "complete_value", "publish", "discard_value", "evict",
    "reset_pattern", "reinit_pattern", "dispose_pattern", "lose"].map ("op " ++ ·) ++
  ["inj ok", "inj retry-within", "inj retry-beyond", "inj fault", "alloc ok", "alloc resource",
    "policy recompute", "policy fail", "mode all", "mode prefix"] ++
  ["cause range", "cause retry_exhausted", "cause device_fault"] ++
  ["heat.created", "heat.state", "heat.reset", "heat.disposed", "pattern.created", "pattern.updated",
    "pattern.invalidated", "pattern.value-hit", "pattern.value-miss", "pattern.submitted",
    "pattern.published", "pattern.discarded", "pattern.evicted", "pattern.reset", "pattern.disposed",
    "submitted", "completed", "failed", "committed", "discarded", "reinitialized",
    "lost"].map ("ok " ++ ·) ++
  (["uninitialized", "disposed", "bad_init", "busy", "idle", "stale_ticket", "already_completed",
    "not_completed", "step_failed", "not_committed", "stale_version"].map ("heat." ++ ·) ++
   ["uninitialized", "disposed", "bad_init", "out_of_range", "busy", "stale_ticket",
    "already_completed", "not_completed", "step_failed", "stale_version"].map ("pattern." ++ ·) ++
   ["out_of_memory", "unsupported", "device_lost", "not_lost", "stale_cache"]).map ("err " ++ ·) ++
  ["special commit-prefix", "special reinit-key-miss"]

/-! ## Pseudo-random operations

SplitMix64, used only to spread the choices. The choices read the component (the live
instances of each part, their jobs, the keys in the cache, the lost instances) so that valid
operations are frequent; invalid ones (other instances, tickets, versions, coordinates, sizes)
are mixed in. -/

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A number below `n` (`n > 0`) and the next state. -/
def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  (z.toNat % n, s)

def choose {α : Type} (s : UInt64) (xs : List α) (d : α) : α × UInt64 :=
  let (j, s) := below s xs.length.succ
  (xs.getD (j % max xs.length 1) d, s)

/-- Cells: small, and in one state of four one cell at or above `2^24`, the bound of `s = 8`. -/
def cellChoices : List Nat := [0, 0, 1, 255, 4096, 65535, 1000000, 16777215]
def highChoices : List Nat := [16777216, 16777221, 2147483648, 4294967295]

def randomCells (s : UInt64) : Cells × UInt64 := Id.run do
  let (k, s) := below s 8
  let n := if k = 0 then cfg.P.n - 1 else if k = 1 then cfg.P.n + 1 else cfg.P.n
  let (hi, s) := below s 4
  let (pos, s) := below s n
  let mut s := s
  let mut u : Cells := []
  for i in [0:n] do
    let (v, s') := if hi = 0 ∧ i = pos then choose s highChoices 0 else choose s cellChoices 0
    s := s'
    u := u ++ [BitVec.ofNat 32 v]
  (u, s)

def paramChoices : DerivedReuse.Param → List Nat
  | .g0 => [0, 0x80000000, 0xF0F0F0F0, 0xAAAAAAAA]
  | .g1 => [0, 0x00000001, 0x0F0F0F0F]
  | .mask => [0, 1, 7, 15]
  | .scale => [0, 1, 2]
  | .amp => [0, 20, 255, 300]

def pixelChoices : List Nat := [0, 0x10101010, 0x80808080, 0xFFFFFFFF]

def allParams : List DerivedReuse.Param := [.g0, .g1, .mask, .scale, .amp]

def randomAlloc (s : UInt64) : Alloc × UInt64 :=
  let (k, s) := below s 8
  (if k = 0 then .resource else .ok, s)

def randomInj (s : UInt64) : Inj × UInt64 :=
  let (k, s) := below s 8
  let (r, s) := below s 4
  if k < 4 then (.ok, s) else if k < 6 then (.retry (r + 1), s) else (.fault r, s)

/-- The number of steps of a job: 1 to `K`, and in one draw of eight 0 or `K + 1`. -/
def randomSteps (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 8
  let (n, s) := below s cfg.K
  if k = 0 then (if n = 0 then 0 else cfg.K + 1, s) else (n + 1, s)

def randomProf (s : UInt64) : DerivedReuse.Prof × UInt64 :=
  let (k, s) := below s 2
  (if k = 0 then .exact else .preview, s)

def randomPattern (s : UInt64) : Op × UInt64 := Id.run do
  let (w, s) := below s maxSide
  let (h, s) := below s maxSide
  let (bad, s) := below s 12
  let (a, s) := randomAlloc s
  let w := if bad = 0 then 0 else w + 1
  let h := h + 1
  let mut s := s
  let mut vs : List Nat := []
  for p in allParams do
    let (v, s') := choose s (paramChoices p) 0
    s := s'
    vs := vs ++ [v]
  let n := if bad = 1 then w * h + 1 else w * h
  for _ in [0:n] do
    let (v, s') := choose s pixelChoices 0
    s := s'
    vs := vs ++ [v]
  (.initPattern w h vs a, s)

def heatLiveIds (c : Comp) : List Nat :=
  (List.range c.heat.count).filter fun id => liveH c.heat.slots id

def patLiveIds (c : Comp) : List Nat :=
  (List.range c.pat.count).filter fun id => liveP c.pat.slots id

/-- Mostly one of `ids`, otherwise any number up to one beyond `count`. -/
def chooseIn (ids : List Nat) (count : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  if k < 9 ∧ !ids.isEmpty then
    let (j, s) := below s ids.length
    (ids.getD j 0, s)
  else below s (count + 2)

def patInst (c : Comp) (id : Nat) : Option DerivedReuse.Inst :=
  match c.pat.slots id with
  | .live i => some i
  | _ => none

def heatInst (c : Comp) (id : Nat) : Option StatefulLifecycle.Inst :=
  match c.heat.slots id with
  | .live i => some i
  | _ => none

def chooseXY (c : Comp) (id : Nat) (s : UInt64) : (Nat × Nat) × UInt64 :=
  let (w, h) := match patInst c id with
    | some i => (i.w, i.h)
    | none => (1, 1)
  let (k, s) := below s 16
  let (x, s) := below s w
  let (y, s) := below s h
  if k = 0 then ((w, y), s) else if k = 1 then ((x, h), s) else ((x, y), s)

def heatTicket (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  match c.jobs id with
  | some j => if k < 8 then (j.ticket, s) else below s (c.nextTicket + 2)
  | none => below s (c.nextTicket + 2)

def patTicket (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  let jobs := (patInst c id).map (·.jobs) |>.getD []
  if k < 8 ∧ !jobs.isEmpty then
    let (j, s) := below s jobs.length
    ((jobs.getD j ⟨0, 0, 0, .exact, [], [], .submitted⟩).ticket, s)
  else below s (c.pat.nextTicket + 2)

def heatVersion (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let v := (heatInst c id).map (·.version) |>.getD 0
  let (k, s) := below s 8
  if k = 0 then (v + 1, s) else if k = 1 ∧ 0 < v then (v - 1, s) else (v, s)

def chooseEvict (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 4
  if k < 3 ∧ !c.pat.cache.isEmpty then
    let (j, s) := below s c.pat.cache.length
    let e := c.pat.cache.getD j ⟨0, 0, 0, .exact, [], 0⟩
    (.evict e.id e.x e.y e.prof, s)
  else
    let (id, s) := chooseIn (patLiveIds c) c.pat.count s
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    (.evict id x y p, s)

def heatOp (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 100
  let lost := (heatLiveIds c).filter fun id => c.lostH id
  let (id, s) := chooseIn (if k < 90 ∨ lost.isEmpty then heatLiveIds c else lost) c.heat.count s
  if (k < 6 ∨ (heatLiveIds c).isEmpty) ∧ c.heat.count < maxInstances then
    let (u, s) := randomCells s
    let (a, s) := randomAlloc s
    (.initHeat u a, s)
  else if k < 26 then
    let (n, s) := randomSteps s
    let (m, s) := below s 2
    let (a, s) := randomAlloc s
    (.submitStep id n (if m = 0 then .all else .pfx) a, s)
  else if k < 46 then
    let (t, s) := heatTicket c id s
    let (inj, s) := randomInj s
    (.completeStep id t inj, s)
  else if k < 62 then
    let (t, s) := heatTicket c id s
    (.commit id t, s)
  else if k < 70 then
    let (t, s) := heatTicket c id s
    (.discardStep id t, s)
  else if k < 84 then
    let (v, s) := heatVersion c id s
    (.queryState id v, s)
  else if k < 88 then (.resetHeat id, s)
  else if k < 97 then
    let (a, s) := randomAlloc s
    (.reinitHeat id a, s)
  else (.disposeHeat id, s)

def patOp (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 100
  let lost := (patLiveIds c).filter fun id => c.lostP id
  let (id, s) := chooseIn (if k < 88 ∨ lost.isEmpty then patLiveIds c else lost) c.pat.count s
  if (k < 5 ∨ (patLiveIds c).isEmpty) ∧ c.pat.count < maxInstances then randomPattern s
  else if k < 10 then
    let (j, s) := below s 5
    let p := allParams.getD j .g0
    let (v, s) := choose s (paramChoices p) 0
    (.set id p v, s)
  else if k < 18 then
    let ((x, y), s) := chooseXY c id s
    let (v, s) := choose s pixelChoices 0
    (.write id x y v, s)
  else if k < 21 then
    let ((x, y), s) := chooseXY c id s
    (.invalidate id x y, s)
  else if k < 45 then
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    let (pol, s) := below s 3
    let (a, s) := randomAlloc s
    (.queryValue id x y p (if pol = 0 then .fail else .recompute) a, s)
  else if k < 55 then
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    let (a, s) := randomAlloc s
    (.submitValue id x y p a, s)
  else if k < 66 then
    let (t, s) := patTicket c id s
    let (inj, s) := randomInj s
    (.completeValue id t inj, s)
  else if k < 76 then
    let (t, s) := patTicket c id s
    (.publish id t, s)
  else if k < 79 then
    let (t, s) := patTicket c id s
    (.discardValue id t, s)
  else if k < 84 then chooseEvict c s
  else if k < 88 then (.resetPattern id, s)
  else if k < 97 then
    let (a, s) := randomAlloc s
    (.reinitPattern id a, s)
  else (.disposePattern id, s)

/-- Mostly an operation of one part; one in a hundred a loss; after a loss, often a `reinit` of a
lost instance (with the allocation drawn). -/
def chooseOp (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 100
  let lostH := (heatLiveIds c).filter fun id => c.lostH id
  let lostP := (patLiveIds c).filter fun id => c.lostP id
  if k < 1 then (.lose, s)
  else if k < 8 ∧ !lostH.isEmpty then
    let (id, s) := choose s lostH 0
    let (a, s) := randomAlloc s
    (.reinitHeat id a, s)
  else if k < 15 ∧ !lostP.isEmpty then
    let (id, s) := choose s lostP 0
    let (a, s) := randomAlloc s
    (.reinitPattern id a, s)
  else if k < 57 then heatOp c s else patOp c s

/-! ## Sequences and the two situations of section 5.2 -/

/-- A row of the trace: the operation, its result, and its special kinds. -/
abbrev Row := Op × Except Failure Obs × List String

/-- The cache entries with the index of the operation that stored them. -/
abbrev Stored := List (DerivedReuse.Entry × Nat)

def restamp (old : Stored) (cache : List DerivedReuse.Entry) (k : Nat) : Stored :=
  cache.map fun e => (e, ((old.find? (·.1 == e)).map (·.2)).getD k)

def specials (c : Comp) (stored : Stored) (reinit : Nat → Option Nat) (op : Op)
    (r : Except Failure Obs) : List String :=
  let prefixCommit := match op, r with
    | .commit id _, .ok _ => match c.jobs id with
      | some ⟨_, _, .pfx, .failed _ _⟩ => ["special commit-prefix"]
      | _ => []
    | _, _ => []
  let keyMiss := match op, r with
    | .queryValue id x y p _ _, .ok (.pattern (.value _ false)) =>
      match reinit id with
      | some k => if stored.any (fun (e, t) => e.hasKey id x y p && decide (t < k))
          then ["special reinit-key-miss"] else []
      | none => []
    | _, _ => []
  prefixCommit ++ keyMiss

/-- One sequence: its rows. -/
def sequence (s : UInt64) : List Row × UInt64 := Id.run do
  let mut c := Comp.empty
  let mut s := s
  let mut stored : Stored := []
  let mut reinit : Nat → Option Nat := fun _ => none
  let mut out := #[]
  for k in [0:sequenceLength] do
    let (op, s') := chooseOp c s
    s := s'
    let (c', r) := apply cfg c op
    out := out.push (op, r, specials c stored reinit op r)
    match op, r with
    | .reinitPattern id _, .ok _ => reinit := fun i => if i = id then some k else reinit i
    | _, _ => pure ()
    stored := restamp stored c'.pat.cache k
    c := c'
  (out.toList, s)

def allSequences : List (List Row) := Id.run do
  let mut s := seed
  let mut out := #[]
  for _ in [0:sequenceCount] do
    let (q, s') := sequence s
    s := s'
    out := out.push q
  out.toList

def rowKinds : Row → List String
  | (op, r, sp) => ["op " ++ opKind op] ++ inputKinds op ++ [resultKind r] ++ causeKind r ++ sp

/-- How often each kind of `allKinds` occurs in the trace. -/
def coverage : List (String × Nat) :=
  let kinds := allSequences.flatten.map rowKinds
  allKinds.map fun k => (k, (kinds.filter (·.contains k)).length)

/-! ## Rust -/

def rustHeat (adv : Rust.IndexedFnDef) : String :=
  "//! One explicit step of the 1-D heat equation on a grid of " ++ toString cfg.P.n ++ " u32 cells, in fixed\n" ++
  "//! point (the parameters HeatGrid.defaultParams of experiments/heat-grid: p = " ++ toString cfg.P.p ++
  ", s = " ++ toString cfg.P.s ++ ",\n//! held ends). Generated by takakazu; do not edit.\n\n" ++
  "/// Replaces the cells in `state` by the cells after one step. Lean theorem\n" ++
  "/// HeatGrid.advanceRust_run: the Rust AST of this function leaves HeatGrid.next in the array,\n" ++
  "/// on every state, and no index is out of range.\n" ++
  adv.print ++ "\n"

def rustPixel : String :=
  "//! tile_pattern_masked_pixel of experiments/tile-pattern, emitted from\n" ++
  "//! TilePattern.programPixel by the checked lowering of the evidentc library.\n" ++
  "//! Generated by takakazu; do not edit.\n\n" ++
  "/// The new value of the pixel at column x and row y (lanes 0 to 3 little-endian). Lean theorem\n" ++
  "/// TilePattern.pixelRust_eval: the Rust AST of this function returns the model\n" ++
  "/// TilePattern.referencePixel on every input.\n" ++
  TilePattern.pixelRust.print ++ "\n"

/-! ## Manifest -/

-- Evidence names below must exist; the build fails if a theorem is renamed or removed.
example := @empty_inv
example := @transition_inv
example := @apply_inv
example := @final_inv
example := @prefix_inv
example := @empty_fullInv
example := @transition_fullInv
example := @apply_fullInv
example := @final_fullInv
example := @prefix_fullInv
example := @completed_only_good
example := @complete_true_only
example := @dr_completed_only
example := @heat_reachable
example := @pat_reachable
example := @heat_inv
example := @pat_inv
example := @observed_state_sound
example := @observed_value_sound
example := @StatefulLifecycle.query_sound
example := @StatefulLifecycle.final_inv
example := @DerivedReuse.query_value
example := @DerivedReuse.final_inv
example := @heat_step
example := @advance_only
example := @incomplete_no_advance
example := @commitSteps_spec
example := @commit_prefix
example := @commit_failed
example := @declScan_spec
example := @fault_position
example := @new_entry
example := @DerivedReuse.new_entry
example := @publish_after_failure
example := @DerivedReuse.publish_faulted
example := @transition_norm
example := @retry_eq
example := @stale_fails
example := @query_ref
example := @stale_not_served
example := @DerivedReuse.stale_not_served
example := @refused_unchanged
example := @query_resource
example := @lost_heat_fails
example := @lost_pat_fails
example := @lose_heat
example := @lose_pat
example := @lost_heat_seq
example := @lost_pat_seq
example := @reinit_not_served
example := @DerivedReuse.stale_never_served_after_update
example := @reset_restores
example := @reinit_restores
example := @reset_restores_pat
example := @reinit_restores_pat
example := @step_satisfies
example := @committed_exact
example := @HeatGrid.maxPrinciple_steps
example := @apply_error
example := @heat_frame
example := @pat_frame
example := @example_decided
example := @commitOnFailure_refuted
example := @lossRecoverable_refuted
example := @HeatGrid.advanceRust_run
example := @TilePattern.pixelRust_eval

/-- For each variant of `host.rs` (PREREGISTRATION.md, section 6), as `host.rs --mutant` reported
it: the number of sequences in which it differs from the trace, and the number of operations by
channel: result, value, hit, direct. check.sh verifies these numbers. -/
def mutantDetections : List (String × Nat × Nat × Nat × Nat × Nat) := [
  ("commit-on-failure", 276, 1634, 1, 0, 0), ("publish-on-failure", 45, 77, 3, 3, 3),
  ("retry-double-apply", 52, 128, 26, 0, 0), ("stale-served", 152, 110, 21, 65, 48),
  ("loss-recoverable", 435, 5305, 69, 28, 0), ("prefix-overcommit", 28, 81, 7, 0, 0),
  ("recovery-keeps-faulted-state", 293, 218, 749, 0, 0), ("fallback-in-place", 279, 1679, 87, 0, 0)]

def operationCount : Nat := sequenceCount * sequenceLength

def coverageText : String :=
  ", ".intercalate (coverage.map fun (k, n) => s!"{k} {n}")

def claims : List Claim := [
  ⟨"layer_invariant", .proven,
    "FailureTransitions.prefix_inv, FailureTransitions.final_inv, FailureTransitions.apply_inv, FailureTransitions.transition_inv, FailureTransitions.empty_inv, FailureTransitions.prefix_fullInv, FailureTransitions.final_fullInv, FailureTransitions.apply_fullInv, FailureTransitions.transition_fullInv, FailureTransitions.empty_fullInv",
    "for every heat-grid parameters, R and K, and every sequence of the 23 operations of section 3 of PREREGISTRATION.md (valid or not, in any order), the invariant FullInv holds after every prefix from the empty component: Inv (the invariants of the two parts StatefulLifecycle.Comp.Inv and DerivedReuse.Comp.Inv, no pending step of stateful-lifecycle in the heat part, heat jobs of at least 1 step with tickets below the ticket counter, the committed cells of a job that may be committed below 2^(32 - s), and the initial cells of an instance of version at least 1 below 2^(32 - s)), and in addition heat jobs of at most K steps, heat jobs only on live heat instances, and lost flags of each part only on live instances of that part"⟩,
  ⟨"composition", .proven,
    "FailureTransitions.heat_reachable, FailureTransitions.pat_reachable, FailureTransitions.heat_inv, FailureTransitions.pat_inv, FailureTransitions.observed_state_sound, FailureTransitions.observed_value_sound (through StatefulLifecycle.final_inv, StatefulLifecycle.query_sound, DerivedReuse.final_inv, DerivedReuse.query_value)",
    "for every sequence from the empty component, the heat part is StatefulLifecycle.final of the empty component under the operations hopsOf of the sequence, and the pattern part is DerivedReuse.final under popsOf; so the invariants of both experiments hold for the parts by their own proofs, every heat state observed is HeatGrid.steps P v of the initial cells of its instance, and every pattern value observed is DerivedReuse.ref of the current state of its instance. Not proven: a refinement between the jobs of this layer and the single pending step of stateful-lifecycle, and a cache of values derived from the heat part"⟩,
  ⟨"no_advance_outside_declared", .proven,
    "FailureTransitions.heat_step, FailureTransitions.advance_only, FailureTransitions.incomplete_no_advance, FailureTransitions.commitSteps_spec, FailureTransitions.commit_prefix, FailureTransitions.commit_failed, FailureTransitions.declScan_spec, FailureTransitions.fault_position",
    "under Inv, an operation changes the committed cells or the version of a heat instance only by a commit of a job that completed (k steps) or failed in mode prefix after j >= 1 steps (then the committed cells become steps j of those before and the version v + j), a reset, or a reinit of a lost instance; a commit of a failed job in mode all or after 0 steps fails with step_failed; a submitted job never advances the state; the failing position reported is the earliest of the declared position and the fault (fault_position closes by rfl: nearly by definition of the model)"⟩,
  ⟨"no_publication_from_failure", .proven,
    "FailureTransitions.new_entry, FailureTransitions.publish_after_failure, FailureTransitions.completed_only_good (through DerivedReuse.new_entry, DerivedReuse.publish_faulted, FailureTransitions.complete_true_only, FailureTransitions.dr_completed_only)",
    "under Inv, an operation adds a cache entry only by a publish of a computation that completed in derived-reuse with the current stamps, or by a query_value miss with the allocation ok; after an operation, a pattern computation is completed in derived-reuse only if it was completed before or the operation is completeValue of its instance with ok or retry r <= R; a pattern computation completed with retry r > R or fault j is faulted in derived-reuse and its publish fails with step_failed. The step lemma is not composed into one theorem over sequences"⟩,
  ⟨"retry_one_attempt", .proven, "FailureTransitions.transition_norm, FailureTransitions.retry_eq",
    "for every sequence, replacing every retry r with r <= R by ok gives the same results and the same component after every prefix. This holds almost by the definition of the model; that a host realizes it is tested (the control retry-double-apply)"⟩,
  ⟨"stale_cache_policy", .proven,
    "FailureTransitions.stale_fails, FailureTransitions.query_ref, FailureTransitions.stale_not_served (through DerivedReuse.stale_not_served, DerivedReuse.query_value)",
    "under the policy fail, a query_value that finds an entry of its key with stamps other than the current ones fails with stale_cache; under both policies and allocations, a query_value that succeeds answers DerivedReuse.ref of the current state, and a hit never serves a stale entry"⟩,
  ⟨"resource_failure", .proven, "FailureTransitions.refused_unchanged, FailureTransitions.query_resource, FailureTransitions.apply_error",
    "an init, submit or reinit whose allocation is refused fails and leaves the component unchanged; a query_value with the allocation resource gives the same result as with ok and the same component but the cache, and keeps no new entry"⟩,
  ⟨"device_loss", .proven,
    "FailureTransitions.lose_heat, FailureTransitions.lose_pat, FailureTransitions.lost_heat_fails, FailureTransitions.lost_pat_fails, FailureTransitions.lost_heat_seq, FailureTransitions.lost_pat_seq, FailureTransitions.reinit_not_served (through DerivedReuse.stale_never_served_after_update)",
    "after lose, every live instance of both parts is lost and every heat job is dropped; for every later sequence in which every reinit or dispose of a lost instance fails, it stays lost and every other operation that names it fails with device_lost, so no job of it is committed or published; after a successful reinit_pattern, no later query_value hit, after any later sequence, serves an entry stored before it. Deviations: lose does not apply complete id t false to the submitted pattern computations of a lost instance; the model (and the host) do it when the instance is reinitialized or disposed of, and that this gives the same observations as doing it at lose is not proven"⟩,
  ⟨"reset_and_recovery", .proven,
    "FailureTransitions.reset_restores, FailureTransitions.reinit_restores, FailureTransitions.reset_restores_pat, FailureTransitions.reinit_restores_pat",
    "after a successful reset or reinit of a heat instance, it has no job, holds its initial cells at version 0, and query_state id 0 returns them; after a successful reset or reinit of a pattern instance, it has no computation, holds its initial values, and every query_value of it answers DerivedReuse.ref of that state. Not proven: that a reinit of a lost pattern instance always succeeds (the model reports the result of the reset of derived-reuse after its submitted computations are ended)"⟩,
  ⟨"declared_failure", .proven,
    "FailureTransitions.step_satisfies, FailureTransitions.committed_exact (through HeatGrid.maxPrinciple_steps)",
    "the Decl of the step (one failure range of kind realization: a cell at or above 2^(32 - s), with the first such cell as payload) and stepOutcome satisfy Evidentc.Outcomes.Satisfies for the requirement that allows exactly range, over states of n cells, for n >= 1 and 1 <= s < 32 (nearly by definition; transition does not call stepOutcome; it finds the declared failure with declPos); under P.stable and s < 32, every heat instance of version at least 1 has initial cells below 2^(32 - s), and its committed cells are the exact steps over Nat. Decl.Justified is not claimed"⟩,
  ⟨"failures_explicit_identity", .proven, "FailureTransitions.apply_error, FailureTransitions.heat_frame, FailureTransitions.pat_frame",
    "every failure leaves the component unchanged; an operation that names a heat instance leaves every other heat instance, its job and loss flag, and the pattern part unchanged; an operation that names a pattern instance leaves every other pattern slot and loss flag, and the heat part, unchanged (the shared cache changes only in entries of its own key)"⟩,
  ⟨"example_decided", .proven, "FailureTransitions.example_decided (rfl, decided by the kernel)",
    "with defaultParams, R = 2, K = 3: a job of 2 steps in mode prefix with fault 1 commits 1 step; in mode all, step_failed; retry 2 completes and retry 3 fails with retry_exhausted; an initial cell 2^24 gives the declared failure range at cell 0; after lose, query_state and query_value fail with device_lost; after reinit, version 0 holds the initial cells and the pattern query misses; stale_cache under fail, the new value under recompute"⟩,
  ⟨"model_variants_refuted", .proven, "FailureTransitions.commitOnFailure_refuted, FailureTransitions.lossRecoverable_refuted (rfl, decided by the kernel)",
    "a variant whose commit of a job failed in mode all applies its k steps commits version 2 and answers it, where the contract fails with step_failed and not_committed; a variant whose lost instance answers query_state answers the initial cells, where the contract fails with device_lost"⟩,
  ⟨"rust_ast_denotes_model", .proven,
    "HeatGrid.advanceRust_run (experiments/heat-grid), TilePattern.pixelRust_eval (experiments/tile-pattern)",
    "the Rust AST of heat_advance leaves HeatGrid.next in the array on every state of 8 cells, and that of tile_pattern_masked_pixel returns TilePattern.referencePixel on every input, under the semantics of the evidentc library; the host around them (host.rs) is not covered"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the Rust reference and the documentation of the u32 methods of the Rust standard library, as in experiments/heat-grid and experiments/tile-pattern",
    "the Rust semantics of the evidentc library agree with rustc on the subsets emitted for heat_advance and tile_pattern_masked_pixel"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: the printers of the evidentc library are not proven to print text that parses back to the same AST",
    "the printed heat_advance and tile_pattern_masked_pixel are the ASTs that the proofs are about; check.sh only checks that rustc parses and type-checks them"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings on `generate rust-heat` and `generate rust-pixel`",
    "the emitted heat_advance and tile_pattern_masked_pixel parse and type-check without warnings on the rustc used"⟩,
  ⟨"cpu_host_matches_model", .tested,
    "check.sh: host.rs (hand-written from section 3 of PREREGISTRATION.md, not from the Lean code; ping-pong buffers and a checkpoint per heat instance, a capped allocator, a hash-map cache, the emitted heat_advance and tile_pattern_masked_pixel), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace` (the Lean model FailureTransitions.apply, compiled)",
    s!"on {sequenceCount} pseudo-random sequences of {sequenceLength} operations ({operationCount} operations, SplitMix64 from a fixed seed, at most {maxInstances} instances of each part per sequence, heat states of 7, 8 and 9 cells with some cells at or above 2^24, images of 1 to {maxSide} pixels on a side, valid and invalid operations mixed), host.rs realized each injection (retry attempts that write the scratch buffer and are rejected, faults that overwrite part of it, refusals of its capped allocator, a loss that poisons every buffer, a reinit that writes the initial data into new buffers) and gave the same observation, hit flag or failure as the model on every operation (0 mismatched), and on every query_value its value equalled a direct call of the emitted function on its own semantic state (0 direct mismatches). The trace covers all {allKinds.length} kinds: {coverageText}. A copy of the trace with one heat state changed and a copy with one cause changed are each rejected with one mismatched operation. This tests the host on these sequences only; nothing about the host is proven"⟩,
  ⟨"cpu_host_negative_controls", .tested,
    "check.sh: host.rs --mutant VARIANT (section 6 of PREREGISTRATION.md), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace`",
    s!"each variant differs from the model in at least one sequence of the trace; the number of sequences (of {sequenceCount}) in which it differs, and the operations by channel: " ++
      ", ".intercalate (mutantDetections.map fun (m, n, r, v, h, d) =>
        s!"{m} {n} (result {r}, value {v}, hit {h}, direct {d})") ++
      ". result is another observation or failure than the trace's, value another heat state or pattern value, hit the same value with another hit flag, direct a pattern value other than a direct call on the host's own semantic state. Expected by section 6 and not observed: recovery-keeps-faulted-state is detected by value and result but not by direct, because the host's own pattern state keeps the poisoned values, so a direct call on it agrees with the host's answer; retry-double-apply is detected only on the heat part, as section 6 expects"⟩,
  ⟨"host_contract_all_sequences", .unknown, "none: host.rs is written by hand and is not proven",
    "that host.rs realizes the contract on every sequence of operations, beyond the tested ones"⟩,
  ⟨"gpu_failure_transitions", .unknown, "none: not run",
    "the failure transitions on a GPU: an allocation refused by a device, a device fault, or a device loss, on Mesa lavapipe or a physical GPU; left to a later pre-registration"⟩
]

/-- The target and the layer of the claims that the shared table `Report.place` does not place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "layer_invariant" | "composition" | "no_advance_outside_declared" | "no_publication_from_failure"
  | "retry_one_attempt" | "stale_cache_policy" | "resource_failure" | "device_loss"
  | "reset_and_recovery" | "declared_failure" | "failures_explicit_identity" | "example_decided"
  | "model_variants_refuted" => some (.shared, .model)
  | "cpu_host_matches_model" | "cpu_host_negative_controls" | "host_contract_all_sequences" =>
    some (.rust, .execution)
  | "gpu_failure_transitions" => some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "failure-dependent transitions of a stateful component composed of the heat part of stateful-lifecycle and the pattern part of derived-reuse: heat jobs of k steps with a declared failure of the step (Evidentc.Outcomes.Decl), injected retries, resource failures and device faults, a declared partial commit, a stale-cache policy, and a device loss after which lost instances fail until reinitialized or disposed of"),
    ("trace", Json.inlineObject [
      ("sequences", toString sequenceCount), ("length", toString sequenceLength),
      ("instances", toString maxInstances), ("side", toString maxSide),
      ("R", toString cfg.R), ("K", toString cfg.K)]),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust-heat"] =>
    let lowered := ((loopProgram cfg.P).rewrite stateName).1.toRust? advanceFnName stateName
    match lowered with
    | .ok adv => IO.print (rustHeat adv); pure 0
    | .error e => IO.eprintln s!"the checked lowering refused the program: {e}"; pure 1
  | ["rust-pixel"] => IO.print rustPixel; pure 0
  | ["trace"] =>
    let out ← IO.getStdout
    for (q, k) in allSequences.zipIdx do
      out.putStrLn s!"seq {k}"
      for (op, r, _) in q do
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
    IO.eprintln "usage: generate (rust-heat | rust-pixel | trace | coverage | manifest)"
    pure 2

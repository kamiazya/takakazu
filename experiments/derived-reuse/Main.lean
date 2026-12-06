import DerivedReuse
import TilePattern
import Evidentc

/-!
Generator. `rust` prints the Rust function `tile_pattern_masked_pixel` that the checked lowering
of the evidentc library produces from `TilePattern.programPixel` (the function of
`experiments/tile-pattern`, whose AST `TilePattern.pixelRust_eval` proves to return
`TilePattern.referencePixel`). `trace` prints pseudo-random sequences of operations, each run from
the empty component on the Lean model (`DerivedReuse.apply`, compiled), with the expected result
of every operation; `host.rs` runs the same operations and compares. `coverage` prints how often
each operation, observation and failure occurs in the trace. `manifest` prints the claims.

Usage: `lake exe generate (rust | trace | coverage | manifest)`.

Trace format, one line each:

```
seq K
<operation> => <result>
```

Operations: `init W H v0 v1 …` (the five parameters `g0 g1 mask scale amp`, then the pixels row
by row), `set ID PARAM V` (`PARAM` one of `g0 g1 mask scale amp`), `write ID X Y V`,
`invalidate ID X Y`, `query ID X Y PROF` (`PROF` `exact` or `preview`), `submit ID X Y PROF`,
`complete ID T OK` (`OK` 1 or 0), `publish ID T`, `discard ID T`, `evict ID X Y PROF`,
`reset ID`, `dispose ID`. Results: `ok created ID`, `ok updated`, `ok invalidated`,
`ok value V hit` or `ok value V miss`, `ok submitted T`, `ok completed T`, `ok faulted T`,
`ok published T`, `ok discarded T`, `ok evicted`, `ok reset`, `ok disposed`, or
`err <failure>`, with the names of section 3 of PREREGISTRATION.md. Numbers are decimal.
-/

open DerivedReuse Evidentc

/-- The fixed seed, the number of sequences and the length of each (PREREGISTRATION.md, 5.2). -/
def seed : UInt64 := 0xDE21FED2026
def sequenceCount : Nat := 1000
def sequenceLength : Nat := 64
/-- The largest number of instances created in one sequence. -/
def maxInstances : Nat := 3
/-- The largest width and height of an image. -/
def maxSide : Nat := 4

/-! ## Text -/

def profText : Prof → String
  | .exact => "exact"
  | .preview => "preview"

def paramText : Param → String
  | .g0 => "g0" | .g1 => "g1" | .mask => "mask" | .scale => "scale" | .amp => "amp"

def opText : Op → String
  | .init w h vs => s!"init {w} {h} " ++ " ".intercalate (vs.map toString)
  | .set id p v => s!"set {id} {paramText p} {v}"
  | .write id x y v => s!"write {id} {x} {y} {v}"
  | .invalidate id x y => s!"invalidate {id} {x} {y}"
  | .query id x y p => s!"query {id} {x} {y} {profText p}"
  | .submit id x y p => s!"submit {id} {x} {y} {profText p}"
  | .complete id t ok => s!"complete {id} {t} {if ok then 1 else 0}"
  | .publish id t => s!"publish {id} {t}"
  | .discard id t => s!"discard {id} {t}"
  | .evict id x y p => s!"evict {id} {x} {y} {profText p}"
  | .reset id => s!"reset {id}"
  | .dispose id => s!"dispose {id}"

def opKind : Op → String
  | .init .. => "init" | .set .. => "set" | .write .. => "write" | .invalidate .. => "invalidate"
  | .query .. => "query" | .submit .. => "submit" | .complete .. => "complete"
  | .publish .. => "publish" | .discard .. => "discard" | .evict .. => "evict"
  | .reset _ => "reset" | .dispose _ => "dispose"

def failureText : Failure → String
  | .uninitialized => "uninitialized" | .disposed => "disposed" | .badInit => "bad_init"
  | .outOfRange => "out_of_range" | .busy => "busy" | .staleTicket => "stale_ticket"
  | .alreadyCompleted => "already_completed" | .notCompleted => "not_completed"
  | .stepFailed => "step_failed" | .staleVersion => "stale_version"

def obsText : Obs → String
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

def resultText : Except Failure Obs → String
  | .ok o => "ok " ++ obsText o
  | .error e => "err " ++ failureText e

/-- The kind of a result, for the coverage: `ok <observation>` (a value with its hit flag) or
`err <failure>`. -/
def resultKind : Except Failure Obs → String
  | .ok (.value _ hit) => if hit then "ok value-hit" else "ok value-miss"
  | r => match (resultText r).splitOn " " with
    | a :: b :: _ => a ++ " " ++ b
    | _ => resultText r

/-- Every kind that the trace must contain (PREREGISTRATION.md, 5.2). -/
def allKinds : List String :=
  ["init", "set", "write", "invalidate", "query", "submit", "complete", "publish", "discard",
    "evict", "reset", "dispose"].map ("op " ++ ·) ++
  ["created", "updated", "invalidated", "value-hit", "value-miss", "submitted", "completed",
    "faulted", "published", "discarded", "evicted", "reset", "disposed"].map ("ok " ++ ·) ++
  ["uninitialized", "disposed", "bad_init", "out_of_range", "busy", "stale_ticket",
    "already_completed", "not_completed", "step_failed", "stale_version"].map ("err " ++ ·)

/-! ## Pseudo-random operations

SplitMix64, used only to spread the choices. The choices read the component (which instances
exist, their sizes, their pending computations and the keys in the cache) so that valid
operations, hits and stale entries are frequent; invalid ones (other instances, tickets and
coordinates, bad sizes) are mixed in. The values are drawn from small sets, so that they collide
and differ. -/

def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)

/-- A number below `n` (`n > 0`) and the next state. -/
def below (s : UInt64) (n : Nat) : Nat × UInt64 :=
  let (z, s) := splitmix s
  (z.toNat % n, s)

/-- One of `xs` for most draws, any 32-bit word for one in eight. -/
def pick (s : UInt64) (xs : List Nat) : Nat × UInt64 :=
  let (k, s) := below s 8
  if k = 0 then
    let (z, s) := splitmix s
    (z.toNat % 2 ^ 32, s)
  else
    let (j, s) := below s xs.length
    (xs.getD j 0, s)

def paramChoices : Param → List Nat
  | .g0 => [0, 0x80000000, 0xF0F0F0F0, 0xAAAAAAAA]
  | .g1 => [0, 0x00000001, 0x0F0F0F0F]
  | .mask => [0, 1, 7, 15]
  | .scale => [0, 1, 2]
  | .amp => [0, 20, 255, 300]

def pixelChoices : List Nat := [0, 0x10101010, 0x80808080, 0xFFFFFFFF]

def allParams : List Param := [.g0, .g1, .mask, .scale, .amp]

def randomParam (s : UInt64) : Param × UInt64 :=
  let (k, s) := below s 5
  (allParams.getD k .g0, s)

def randomProf (s : UInt64) : Prof × UInt64 :=
  let (k, s) := below s 2
  (if k = 0 then .exact else .preview, s)

/-- An `init`: mostly a valid image, sometimes a zero side or a wrong number of values. -/
def randomInit (s : UInt64) : Op × UInt64 := Id.run do
  let (w, s) := below s maxSide
  let (h, s) := below s maxSide
  let (bad, s) := below s 12
  let w := if bad = 0 then 0 else w + 1
  let h := h + 1
  let mut s := s
  let mut vs : List Nat := []
  for p in allParams do
    let (v, s') := pick s (paramChoices p)
    s := s'
    vs := vs ++ [v]
  let n := if bad = 1 then w * h + 1 else w * h
  for _ in [0:n] do
    let (v, s') := pick s pixelChoices
    s := s'
    vs := vs ++ [v]
  (.init w h vs, s)

def liveInst (c : Comp) (id : Nat) : Option Inst :=
  match c.slots id with
  | .live i => some i
  | _ => none

/-- The instance an operation names: mostly a live one, otherwise any number up to one beyond the
instances created (never created, or disposed of). -/
def chooseId (c : Comp) (s : UInt64) : Nat × UInt64 :=
  let live := (List.range c.count).filter fun id => (liveInst c id).isSome
  let (k, s) := below s 10
  if k < 9 ∧ !live.isEmpty then
    let (j, s) := below s live.length
    (live.getD j 0, s)
  else below s (c.count + 2)

/-- Coordinates in the image of `id` for most draws, one beyond a side otherwise. -/
def chooseXY (c : Comp) (id : Nat) (s : UInt64) : (Nat × Nat) × UInt64 :=
  let (w, h) := match liveInst c id with
    | some i => (i.w, i.h)
    | none => (1, 1)
  let (k, s) := below s 16
  let (x, s) := below s w
  let (y, s) := below s h
  if k = 0 then ((w, y), s) else if k = 1 then ((x, h), s) else ((x, y), s)

/-- A ticket for an operation on `id`: mostly one of its pending computations, otherwise any number
up to one beyond the next ticket. -/
def chooseTicket (c : Comp) (id : Nat) (s : UInt64) : Nat × UInt64 :=
  let (k, s) := below s 10
  let jobs := (liveInst c id).map (·.jobs) |>.getD []
  if k < 8 ∧ !jobs.isEmpty then
    let (j, s) := below s jobs.length
    ((jobs.getD j ⟨0, 0, 0, .exact, [], [], .submitted⟩).ticket, s)
  else below s (c.nextTicket + 2)

/-- A key to evict: mostly one in the cache, otherwise a random one. -/
def chooseEvict (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 4
  if k < 3 ∧ !c.cache.isEmpty then
    let (j, s) := below s c.cache.length
    let e := c.cache.getD j ⟨0, 0, 0, .exact, [], 0⟩
    (.evict e.id e.x e.y e.prof, s)
  else
    let (id, s) := chooseId c s
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    (.evict id x y p, s)

def chooseOp (c : Comp) (s : UInt64) : Op × UInt64 :=
  let (k, s) := below s 100
  let (id, s) := chooseId c s
  let noneLive := (List.range c.count).all fun id => (liveInst c id).isNone
  if (k < 5 ∨ (noneLive ∧ k < 50)) ∧ c.count < maxInstances then randomInit s
  else if k < 12 then
    let (p, s) := randomParam s
    let (v, s) := pick s (paramChoices p)
    (.set id p v, s)
  else if k < 21 then
    let ((x, y), s) := chooseXY c id s
    let (v, s) := pick s pixelChoices
    (.write id x y v, s)
  else if k < 25 then
    let ((x, y), s) := chooseXY c id s
    (.invalidate id x y, s)
  else if k < 55 then
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    (.query id x y p, s)
  else if k < 65 then
    let ((x, y), s) := chooseXY c id s
    let (p, s) := randomProf s
    (.submit id x y p, s)
  else if k < 75 then
    let (t, s) := chooseTicket c id s
    let (okPick, s) := below s 5
    (.complete id t (okPick ≠ 0), s)
  else if k < 85 then
    let (t, s) := chooseTicket c id s
    (.publish id t, s)
  else if k < 89 then
    let (t, s) := chooseTicket c id s
    (.discard id t, s)
  else if k < 94 then chooseEvict c s
  else if k < 98 then (.reset id, s)
  else (.dispose id, s)

/-- One sequence: its operations and their results on the model. -/
def sequence (s : UInt64) : List (Op × Except Failure Obs) × UInt64 := Id.run do
  let mut c := Comp.empty
  let mut s := s
  let mut out := #[]
  for _ in [0:sequenceLength] do
    let (op, s') := chooseOp c s
    s := s'
    let (c', r) := apply c op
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

def rustText : String :=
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
example := @evolve_cur
example := @query_value
example := @value_of_query
example := @observed_value_sound
example := @results_getElem?
example := @transition_dropCache
example := @apply_dropCache
example := @transition_dropCache_rest
example := @apply_dropCache_rest
example := @results_dropCache
example := @evict_any_safe
example := @evict_all_safe
example := @evict_only_cache
example := @cache_ops_keep_semantic
example := @query_hit_valid
example := @stale_not_served
example := @slots_evolve
example := @stale_step
example := @stale_final
example := @stale_after_update
example := @stale_never_served_after_update
example := @new_entry
example := @publish_submitted
example := @publish_faulted
example := @publish_stale
example := @apply_error
example := @transition_slots_ne
example := @frame
example := @example_decided
example := @ignoresDependency_refuted
example := @publishStale_refuted
example := @TilePattern.pixelRust_eval
example := @TilePattern.programPixel_eval

/-- For each variant of `host.rs` (PREREGISTRATION.md, section 6), as `host.rs --mutant` reported
it: the number of sequences in which it differs from the trace, and the number of operations by
check: a value other than the trace's, the same value with another hit flag, another result
(another observation or a failure), and a value other than a direct call of the emitted function
on the host's own semantic state. check.sh verifies these numbers. -/
def mutantDetections : List (String × Nat × Nat × Nat × Nat × Nat) := [
  ("ignores-dependency", 121, 75, 92, 0, 75), ("ignores-version", 818, 1233, 1157, 0, 1233),
  ("version-reuse", 100, 4, 122, 0, 4), ("ignores-profile", 756, 549, 977, 0, 549),
  ("wrong-instance", 78, 0, 91, 0, 0), ("serves-after-invalidate", 83, 0, 95, 17, 0),
  ("publish-incomplete", 812, 279, 36, 5226, 146), ("publish-failed", 116, 6, 1, 229, 6),
  ("publish-stale", 297, 37, 20, 656, 37), ("evicts-semantic-state", 520, 1162, 0, 0, 55)]

/-- What `host.rs --measure` reported (PREREGISTRATION.md, section 4; information only): the
queries, and for recomputation, the unbounded cache and a cache of 4096 entries evicting the oldest
key first: the calls of the emitted function, hits, misses, peak entries and entries evicted. -/
def measuredQueries : Nat := 10813440
def measured : List (String × Nat × Nat × Nat × Nat × Nat) := [
  ("recompute", 10813440, 0, 0, 0, 0), ("cache-unbounded", 579218, 10234222, 579218, 32768, 0),
  ("cache-4096", 10813440, 0, 10813440, 4096, 10809344)]

def operationCount : Nat := sequenceCount * sequenceLength

def coverageText : String :=
  ", ".intercalate (coverage.map fun (k, n) => s!"{k} {n}")

def claims : List Claim := [
  ⟨"cache_invariant", .proven,
    "DerivedReuse.prefix_inv, DerivedReuse.final_inv, DerivedReuse.apply_inv, DerivedReuse.transition_inv, DerivedReuse.empty_inv",
    "for every sequence of operations (init, set, write, invalidate, query, submit, complete, publish, discard, evict, reset, dispose, valid or not, in any order), the invariant Comp.Inv holds after every prefix from the empty component: the slots never created are exactly those numbered count or more; every stamp of a live instance, of a pending computation and of a cache entry is below the stamp counter, every ticket below the ticket counter; a pending computation whose stamps are current holds the current values of its dependencies, and a completed one holds eval of its values; a cache entry whose instance is live and whose stamps are the current stamps of its six dependencies holds the reference ref of the current state"⟩,
  ⟨"observational_transparency", .proven,
    "DerivedReuse.observed_value_sound (through DerivedReuse.results_getElem?, DerivedReuse.value_of_query, DerivedReuse.query_value)",
    "in every sequence of operations from the empty component, every value observed is the answer of a query of a live instance and equals ref of its semantic state at that point (TilePattern.referencePixel of the current parameters and pixel, with the amplitude rounded down to a multiple of 16 for the profile preview), whether the query was answered from the cache (hit) or not (miss)"⟩,
  ⟨"eviction_safe", .proven,
    "DerivedReuse.transition_dropCache_rest, DerivedReuse.apply_dropCache_rest, DerivedReuse.transition_dropCache, DerivedReuse.apply_dropCache, DerivedReuse.results_dropCache, DerivedReuse.evict_any_safe, DerivedReuse.evict_all_safe, DerivedReuse.evict_only_cache, DerivedReuse.cache_ops_keep_semantic",
    "for every component, whether an operation fails and what it does to the component other than its cache are what it does with an empty cache; under Comp.Inv, its result with the hit flag cleared is too; hence two components that satisfy the invariant and differ only in their caches give the same results up to hit flags on every sequence of operations and end alike but for their caches, and removing any entries at any point changes no observed value and no failure; evict changes only the cache and never fails, and query, publish and evict change no semantic state (sizes, initial and current values, stamps) of any instance"⟩,
  ⟨"stale_never_served", .proven,
    "DerivedReuse.stale_never_served_after_update, DerivedReuse.query_hit_valid, DerivedReuse.stale_not_served, DerivedReuse.stale_after_update, DerivedReuse.stale_step, DerivedReuse.stale_final, DerivedReuse.slots_evolve, DerivedReuse.evolve_cur",
    "a hit answers from an entry of the cache of the same instance, coordinates and profile whose stamps are the current stamps of all six dependencies; after a set, write or invalidate of a dependency of an entry, or a reset of its instance, the entry is stale; and an entry stale at some point (its instance not live, or its stamps not current), with stamps below the stamp counter, stays stale under every later sequence of operations, so it is never served again; together, under Comp.Inv, after such an update no later sequence of operations serves an entry stored before it: stamps are drawn from one counter of the component and never reused, so neither a reset nor a new instance makes them current again"⟩,
  ⟨"publish_only_completed", .proven,
    "DerivedReuse.new_entry, DerivedReuse.publish_submitted, DerivedReuse.publish_faulted, DerivedReuse.publish_stale",
    "under Comp.Inv, an operation adds an entry to the cache only if it publishes a completed computation of a live instance whose stamps are current (the entry holds its result, which equals ref of the current state), or if it is a query that missed (the entry holds ref of the current state); publish of a submitted computation fails with not_completed, of a faulted one with step_failed, and of a completed one with a dependency changed since submission with stale_version"⟩,
  ⟨"failures_explicit_identity", .proven, "DerivedReuse.apply_error, DerivedReuse.transition_slots_ne, DerivedReuse.frame",
    "every failure leaves the component unchanged (by the construction of apply), and an operation that names instance a leaves the slot of every other instance unchanged"⟩,
  ⟨"example_decided", .proven, "DerivedReuse.example_decided (rfl, decided by the kernel)",
    "on an image of one pixel 0x10101010 with g0 = 0x80000000, g1 = 0, mask = 15, scale = 1, amp = 20: a miss then a hit of 0x24242424; the profile preview answers 0x20202020; after a write the same query misses with the new value; after a reset and a write the entry from before the reset is not served; publish fails with not_completed before completion and succeeds after, and the entry then answers a hit; a faulted computation fails publish with step_failed; after evict the query misses with the same value"⟩,
  ⟨"model_variants_refuted", .proven, "DerivedReuse.ignoresDependency_refuted, DerivedReuse.publishStale_refuted (rfl, decided by the kernel)",
    "a variant of the contract whose lookup leaves the stamp of mask out serves 0x24242424 after mask is set to 0 where the contract answers 0x10101010; a variant whose publish records the stamps current at publication publishes a result computed before a write and serves it, where the contract fails with stale_version and answers the recomputed value"⟩,
  ⟨"rust_ast_denotes_model", .proven,
    "TilePattern.pixelRust_eval (experiments/tile-pattern; through TilePattern.programPixel_eval)",
    "the Rust AST of tile_pattern_masked_pixel returns TilePattern.referencePixel on every eight u32 words under the semantics of the evidentc library; this is the function that the host calls for each computed value. The cache around it (host.rs) is not covered by this theorem"⟩,
  ⟨"rust_semantics_faithful", .assumed, "the Rust reference and the documentation of the u32 methods of the Rust standard library, as in experiments/tile-pattern",
    "Evidentc.Rust.U32FnDef.eval agrees with rustc on the subset emitted for tile_pattern_masked_pixel"⟩,
  ⟨"rust_printer_faithful", .assumed, "none: Evidentc.Rust.U32FnDef.print is not proven to print text that parses back to the same AST",
    "the printed tile_pattern_masked_pixel is the AST that the proofs are about; check.sh only checks that rustc parses and type-checks the printed file"⟩,
  ⟨"rust_output_parses", .tested, "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted tile_pattern_masked_pixel parses and type-checks without warnings on the rustc used"⟩,
  ⟨"cpu_host_matches_model", .tested,
    "check.sh: host.rs (hand-written from section 3 of PREREGISTRATION.md, not generated, not from the Lean code; a hash map from (instance, x, y, profile) to the stamps and the value, values computed by the emitted tile_pattern_masked_pixel), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace` (the Lean model DerivedReuse.apply, compiled)",
    s!"on {sequenceCount} pseudo-random sequences of {sequenceLength} operations ({operationCount} operations, SplitMix64 from a fixed seed, at most {maxInstances} instances per sequence, images of 1 to {maxSide} pixels on a side, values from small sets, valid and invalid operations mixed), host.rs gave the same observation, hit flag or failure as the model on every operation (0 mismatched), and on every query its value equalled a direct call of the emitted function on its own semantic state (0 direct mismatches). The trace covers all {allKinds.length} kinds of operation, observation and failure: {coverageText}. A copy of the trace with one value changed and a copy with one hit flag changed are each rejected with one mismatched operation. This tests the host on these sequences only; nothing about the host is proven"⟩,
  ⟨"cpu_host_negative_controls", .tested,
    "check.sh: host.rs --mutant VARIANT (section 6 of PREREGISTRATION.md), compiled with rustc 1.97.1 on x86_64 Linux, against `generate trace`",
    s!"each variant differs from the model in at least one sequence of the trace; the number of sequences (of {sequenceCount}) in which it differs: " ++
      ", ".intercalate (mutantDetections.map fun (m, n, v, h, r, d) =>
        s!"{m} {n} (value {v}, hit {h}, result {r}, direct {d})") ++
      ". Operations by check: value is a value other than the trace's, hit the same value with another hit flag, result another observation or a failure, direct a value other than a direct call of the emitted function on the host's own semantic state. wrong-instance is detected by hit flags only: the stamps are unique across the component, so an entry of another instance never has the current stamps, and the variant only replaces another instance's entry of the same coordinates and profile. serves-after-invalidate is detected by hit flags and by publish results only: invalidate does not change the value"⟩,
  ⟨"cpu_cache_work", .tested,
    "check.sh: host.rs --measure, compiled with rustc 1.97.1 (-O, the emitted function compiled with -O) on x86_64 Linux",
    s!"on an image of 128 x 128 pixels over 600 frames (about 1% of the pixels written per frame, a parameter set every 50 frames, every pixel queried in the profile exact every frame and in preview every tenth frame; {measuredQueries} queries), the number of calls of the emitted function, hits, misses, peak entries and entries evicted: " ++
      "; ".intercalate (measured.map fun (m, c, h, mi, p, e) =>
        s!"{m}: calls {c}, hits {h}, misses {mi}, peak entries {p}, evicted {e}") ++
      ". Every answer equalled a direct call of the emitted function (0 mismatches). The cache of 4096 entries, smaller than the 16384 pixels and evicting the oldest key first, never hits on this scan order. Wall-clock times are recorded in the README, not claimed"⟩,
  ⟨"host_contract_all_sequences", .unknown, "none: host.rs is written by hand and is not proven",
    "that host.rs realizes the contract on every sequence of operations, beyond the tested ones"⟩,
  ⟨"gpu_derived_buffer", .unknown, "none: not run",
    "a reusable derived buffer resident on a GPU (the values of the WGSL tile_pattern_masked_pixel kept in a device buffer across frames, with validity over dependencies, stamps and the profile), on Mesa lavapipe (software Vulkan) or a physical GPU"⟩
]

/-- The target and the layer of the claims that the shared table `Report.place` does not place. -/
def places : String → Option (Report.Target × Report.Layer)
  | "cache_invariant" | "observational_transparency" | "eviction_safe" | "stale_never_served"
  | "publish_only_completed" | "failures_explicit_identity" | "example_decided"
  | "model_variants_refuted" => some (.shared, .model)
  | "cpu_host_matches_model" | "cpu_host_negative_controls" | "host_contract_all_sequences"
  | "cpu_cache_work" =>
    some (.rust, .execution)
  | "gpu_derived_buffer" => some (.wesl, .execution)
  | _ => none

#guard Report.allPlaced places claims

def manifest : Except String String := do
  return Json.objectLines 0 [
    ("model", Json.str "a cache of derived values (TilePattern.referencePixel of experiments/tile-pattern, per pixel and profile) attached to a stateful component (create, set, write, invalidate, query, submit, complete, publish, discard, evict, reset, dispose), with validity over the six dependencies of a value, their stamps from one counter of the component, the profile (exact or preview) and the instance"),
    ("trace", Json.inlineObject [
      ("sequences", toString sequenceCount), ("length", toString sequenceLength),
      ("instances", toString maxInstances), ("side", toString maxSide)]),
    ("claims", (← Report.placedClaimsJson 1 places claims))]

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rust"] => IO.print rustText; pure 0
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

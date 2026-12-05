import BatchFailures
import Evidentc.Claim
import Evidentc.Json

/-!
Generator of the second phase (PREREGISTRATION.md, addendum B). The Rust and WGSL functions
are printed from the ASTs that the checked lowerings of the evidentc library
(`Evidentc.Ir.IndexedProgram.toRust?`, `toWgsl?`) produce from `BatchFailures.Layout.program`
for both orders of `BatchFailures.Layout.variants`, and from
`BatchFailures.Layout.Controls.controlProgram` for every control of
`BatchFailures.Layout.Controls.variants`, with `N = 8` and the bound `1000`. The vectors are
computed from the reference (`BatchFailures.Layout.expected`), not from the program.

Usage: `generate (rust | wgsl | vectors | manifest)`
-/

open Evidentc BatchFailures BatchFailures.Layout

/-- xorshift32, for the pseudo-random operands of the vectors. -/
def next32 (x : BitVec 32) : BitVec 32 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); x ^^^ (x <<< 5)

/-- `k` pseudo-random words after `x`, and the last one. -/
def words : Nat → BitVec 32 → List (BitVec 32) × BitVec 32
  | 0, x => ([], x)
  | k + 1, x => let y := next32 x; let (ws, z) := words k y; (y :: ws, z)

/-- An operand pair from two pseudo-random words that succeeds or overflows, never exceeds the
bound without wrapping: by `u mod 4`, a sum below the bound (0, 1), a wrapped sum that is mostly
above the bound (2), or a wrapped sum below the bound (3). -/
def overflowPair (u v : BitVec 32) : BitVec 32 × BitVec 32 :=
  match u.toNat % 4 with
  | 2 => (u ||| BitVec.ofNat 32 0x80000000, v ||| BitVec.ofNat 32 0x80000000)
  | 3 =>
    let d := v.toNat % 1000
    (BitVec.ofNat 32 (0xFFFFFFFF - d), BitVec.ofNat 32 (d + 1 + (u.toNat / 4) % 500))
  | _ => (BitVec.ofNat 32 (u.toNat % 500), BitVec.ofNat 32 (v.toNat % 500))

/-- `k` pseudo-random batches whose elements succeed or overflow (`overflowPair`), so that most
have the mask `1` (overflow only). -/
def overflowOnly : Nat → BitVec 32 → List (List (BitVec 32))
  | 0, _ => []
  | k + 1, x =>
    let n := defaultN
    let (ws, z) := words (2 * n) x
    let ps := (List.range n).map fun j => overflowPair (ws.getD j 0) (ws.getD (n + j) 0)
    (ps.map (·.1) ++ ps.map (·.2)) :: overflowOnly k z

/-- The operand words of the batches of the vectors (first operands, then second operands):
edge cases, then pseudo-random batches, half with operands below 600 (sums around the bound)
and half with arbitrary words (most sums overflow or exceed the bound), then pseudo-random
batches whose elements succeed or overflow (`overflowOnly`). -/
def batches : List (List (BitVec 32)) :=
  let n := defaultN
  let ops (as bs : List Nat) : List (BitVec 32) := (as ++ bs).map (BitVec.ofNat 32)
  let zeros := List.replicate n 0
  let lastLimit := ops zeros (List.replicate (n - 1) 0 ++ [1001])
  let lastOverflow := ops (List.replicate (n - 1) 0 ++ [0xFFFFFFFF]) (List.replicate (n - 1) 0 ++ [1])
  let firstOverflowLastLimit :=
    ops ([0xFFFFFFFF] ++ List.replicate (n - 1) 0) ([1] ++ List.replicate (n - 2) 0 ++ [1001])
  let firstLimitLastOverflow :=
    ops ([1001] ++ List.replicate (n - 2) 0 ++ [0xFFFFFFFF]) (List.replicate (n - 1) 0 ++ [1])
  let allOverflow := ops (List.replicate n 0xFFFFFFFF) (List.replicate n 2)
  let allLimit := ops (List.replicate n 2000) zeros
  let atBound := ops (List.replicate n 999) (List.replicate (n - 1) 1 ++ [2])
  let maxNoWrap := ops (List.replicate n 0xFFFFFFFF) zeros
  let edges := [ops zeros zeros, lastLimit, lastOverflow, firstOverflowLastLimit,
    firstLimitLastOverflow, allOverflow, allLimit, atBound, maxNoWrap]
  let rec go : Nat → Bool → BitVec 32 → List (List (BitVec 32))
    | 0, _, _ => []
    | k + 1, small, x =>
      let (ws, z) := words (2 * n) x
      (if small then ws.map (fun w => BitVec.ofNat 32 (w.toNat % 600)) else ws) :: go k (!small) z
  edges ++ go 1000 true 0x2545F491 ++ overflowOnly 300 0x1B873593

/-- The array a batch is held in: the operands, then `2N + 2` words that the program writes. -/
def initial (ops : List (BitVec 32)) : List (BitVec 32) :=
  ops ++ List.replicate (2 * defaultN + 2) 0

/-- How many batches of the vectors have the mask word `k` in the reference. -/
def maskCount (k : Nat) : Nat :=
  (batches.filter fun ops => (cell (expected defaultN defaultLim (initial ops)) (4 * defaultN)).toNat = k).length

def claims : List Claim :=
  let n := defaultN
  let nb := batches.length
  [
  ⟨"lowered_observation", .proven,
    "BatchFailures.Layout.run_batch, BatchFailures.Layout.readCells_expected, BatchFailures.Layout.run_observe (with BatchFailures.observe_run)",
    "for every N with 4N + 2 < 2^32 (N = 0 included), every bound and every array of 4N + 2 u32 words, the indexed program leaves the 2N operand words unchanged and status and value words that decode to the reference over the N pairs of operands, whatever the array held before in the words it writes; for every schedule that covers the batch, the decoded cells are the per-element observation of the first phase"⟩,
  ⟨"lowered_aggregates", .proven,
    "BatchFailures.Layout.run_batch, BatchFailures.Layout.run_mask_bit (with BatchFailures.failureSet_bit), BatchFailures.Layout.run_sentinel_decode (with BatchFailures.minSentinel_decode), BatchFailures.Layout.aggFold_eq_failureSet, BatchFailures.Layout.minFold_eq_minSentinel",
    "in the words that the program leaves, word 4N is failureSet of the reference for the identities [overflow, limit] (bit k set exactly when some element failed with the identity at position k), and word 4N + 1 is minSentinel N of the reference, which decodes to minFailingIndex"⟩,
  ⟨"reverse_order", .proven,
    "BatchFailures.Layout.run_batchReverse (with BatchFailures.foldl_perm)",
    "the program whose aggregation loop visits the elements in reverse order leaves the same words, for every N and array"⟩,
  ⟨"rust_wgsl_lowering", .proven,
    "BatchFailures.Layout.rust_run, BatchFailures.Layout.wgsl_run, BatchFailures.Layout.lowered_batch, BatchFailures.Layout.Controls.rust_run_control, BatchFailures.Layout.Controls.wgsl_run_control (from Evidentc.Ir.IndexedProgram.toRust?_run and toWgsl?_run)",
    "whenever the checked lowerings succeed, the Rust AST (Evidentc.Rust.IndexedFnDef.run) and the WGSL AST (Evidentc.Wgsl.IndexedFnDef.run, for every outcome of an out-of-bounds access) of every variant leave the words of the IR program: for batch and batch_reverse, those of the reference; for the controls, those of BatchFailures.Layout.Controls.result"⟩,
  ⟨"lowerings_succeed", .proven, "BatchFailures.Layout.lowerings_ok, BatchFailures.Layout.Controls.lowerings_ok_control (decide)",
    s!"the checked Rust and WGSL lowerings accept every variant for N = {n} and the bound {defaultLim.toNat}: every index is below the length of the array"⟩,
  ⟨"controls_refuted", .proven,
    "BatchFailures.Layout.Controls.lost_misses, BatchFailures.Layout.Controls.firstVisited_order_dependent, BatchFailures.Layout.Controls.sentinel_collides (decide, with BatchFailures.Layout.Controls.run_control)",
    "on batches of two elements with the bound 10: an aggregation loop that skips the last element reports no failure for a batch whose only failure is the last; keeping the first failure visited gives overflow in input order and limit in reverse order; the sentinel N - 1 gives the same word for a batch with no failure and one whose only failure is the last element"⟩,
  ⟨"rust_output_parses", .tested,
    "check.sh, through scripts/check-generated.sh rust: rustc --edition=2021 --crate-type lib -Dwarnings (full library build) on `generate rust`",
    "the emitted Rust file of the six functions parses and type-checks without warnings on the rustc used"⟩,
  ⟨"wgsl_output_validates", .tested,
    "check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on `generate wgsl`",
    "the emitted WGSL of the six functions parses and validates as a WGSL module with the naga version used. The WGSL is not executed"⟩,
  ⟨"reference_matches_python", .tested,
    "check_vectors.py: a Python implementation written from the layout and the scalar computation, against `generate vectors`",
    s!"the expected words of the reference equal the Python implementation on the {nb} batches of `generate vectors`, of which {maskCount 0} have the mask word 0 (no failure), {maskCount 1} the mask word 1 (overflow only), {maskCount 2} the mask word 2 (limit only) and {maskCount 3} the mask word 3 (both)"⟩,
  ⟨"rust_matches_reference", .tested,
    "driver.rs (this experiment) compiled with rustc -Dwarnings -O against the emitted Rust, on `generate vectors`, with the words that the program writes set to 0xA5A5A5A5 before each call",
    s!"batch and batch_reverse leave the expected words on the {nb} batches of `generate vectors`: verdict pass; first_forward leaves the identity of the failure at the minimum failing index (or 0) in word 4N: verdict pass, on the {nb} batches"⟩,
  ⟨"controls_fail_in_rust", .tested,
    "driver.rs on the same vectors, run on the Rust of the control variants: batch_lost and batch_sentinel against the expected words, first_reverse against the identity at the minimum failing index",
    "batch_lost gives the verdict fail; batch_sentinel gives the verdict fail; first_reverse gives the verdict fail"⟩,
  ⟨"printers_trusted", .assumed, "none",
    "the printed Rust and WGSL are the ASTs that the proofs are about; the printers of evidentc are not proven, and check.sh checks only that rustc and naga accept the printed files and that the Rust agrees with the reference on the vectors"⟩,
  ⟨"concurrent_execution", .unknown, "none",
    "the program runs sequentially in one invocation; nothing is claimed about an invocation per element, storage buffers, workgroups, atomics or a GPU"⟩
  ]

def rustText (fs : List Rust.IndexedFnDef) : String :=
  "//! A batch of " ++ toString defaultN ++ " u32 sums with the declared failures overflow and limit (bound " ++
  toString defaultLim.toNat ++ "),\n//! the per-element results, a bit mask of the failure identities and the minimum failing index,\n" ++
  "//! in one array of " ++ toString (4 * defaultN + 2) ++ " words. Generated by takakazu; do not edit.\n" ++
  "//! Lean theorems BatchFailures.Layout.rust_run and BatchFailures.Layout.lowered_batch.\n\n" ++
  "\n\n".intercalate (fs.map (·.print)) ++ "\n"

def wgslText (fs : List Wgsl.IndexedFnDef) : String :=
  "// A batch of " ++ toString defaultN ++ " u32 sums with the declared failures overflow and limit (bound " ++
  toString defaultLim.toNat ++ "),\n// the per-element results, a bit mask of the failure identities and the minimum failing index,\n" ++
  "// in one array of " ++ toString (4 * defaultN + 2) ++ " words. Generated by takakazu; do not edit.\n" ++
  "// Lean theorems BatchFailures.Layout.wgsl_run and BatchFailures.Layout.lowered_batch.\n\n" ++
  "\n\n".intercalate (fs.map (·.print)) ++ "\n"

def manifest : String :=
  Json.objectLines 0 [
    ("model", Json.str "a batch of u32 sums with declared failures, its per-element observation and two aggregates, lowered to one array of u32 words"),
    ("parameters", Json.inlineObject [("elements", toString defaultN), ("bound", toString defaultLim.toNat),
      ("words", toString (4 * defaultN + 2))]),
    ("functions", Json.inlineObject ((variants.map (·.1) ++ Layout.Controls.variants.map (·.1)).map fun name =>
      (name, Json.str name))),
    ("claims", claimsJson 1 claims)]

def main (args : List String) : IO UInt32 := do
  let lowered : Except String (List Rust.IndexedFnDef × List Wgsl.IndexedFnDef) := do
    let progs := variants.map (fun (name, o) => (name, program defaultN defaultLim o)) ++
      Layout.Controls.variants.map fun (name, v) => (name, Layout.Controls.controlProgram defaultN defaultLim v)
    let rs ← progs.mapM fun (name, p) => p.toRust? name stateName
    let ws ← progs.mapM fun (name, p) => p.toWgsl? name stateName
    pure (rs, ws)
  let (rs, ws) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln s!"the checked lowering refused a program: {e}"; return 1
  match args with
  | ["rust"] => IO.print (rustText rs); pure 0
  | ["wgsl"] => IO.print (wgslText ws); pure 0
  | ["vectors"] =>
    IO.println s!"params {defaultN} {defaultLim.toNat}"
    for ops in batches do
      IO.println (" ".intercalate ((ops ++ expected defaultN defaultLim (initial ops)).map (toString ·.toNat)))
    pure 0
  | ["manifest"] => IO.println manifest; pure 0
  | _ => IO.eprintln "usage: generate (rust | wgsl | vectors | manifest)"; pure 2

import ConformanceHarness

/-!
`lake exe table` prints the decisions of the Lean definitions on fixed inputs, one per line,
for the Rust runner (`runner/harness.rs`, `self-test`) to compare with its own:

* `word CONTRACT A B D`: `Contract.word` on two words (hexadecimal), `D` 1 or 0;
* `obs CONTRACT WANT GOT D`: `Contract.accepts`; an observation is `fail` or `v:` followed by
  words separated by commas;
* `classify AVAILABLE SUPPORTED SELECTED CONTRACT WANT GOT OUTCOME`: `classify`, with `GOT`
  `none` for a case that was not executed;
* `verdict REQUIRED RESULTS VERDICT`: `verdict`, with operations separated by commas and results
  `op:outcome` separated by commas, `-` for an empty list.
-/

open ConformanceHarness

def hex (w : UInt32) : String :=
  let s := (Nat.toDigits 16 w.toNat).asString
  "0x" ++ "".pushn '0' (8 - s.length) ++ s

def ConformanceHarness.Contract.name : Contract → String
  | .exactBits => "exact-bits"
  | .nanEqual => "nan-equal"
  | .ulps k => s!"ulps:{k}"
  | .declaredFailure => "declared-failure"

def ConformanceHarness.Obs.name : Obs → String
  | .failure => "fail"
  | .value ws => "v:" ++ ",".intercalate (ws.map hex)

def ConformanceHarness.Outcome.name : Outcome → String
  | .passed => "passed"
  | .failed => "failed"
  | .unsupported => "unsupported"
  | .skipped => "skipped"
  | .unavailable => "unavailable"

def ConformanceHarness.Verdict.name : Verdict → String
  | .pass => "pass"
  | .fail => "fail"
  | .incomplete => "incomplete"

def bit (b : Bool) : String := if b then "1" else "0"

def list (xs : List String) : String := if xs.isEmpty then "-" else ",".intercalate xs

def contracts : List Contract :=
  [.exactBits, .nanEqual, .ulps 0, .ulps 1, .ulps 4, .declaredFailure]

/-- The boundary patterns of the self-test of `scripts/f32_results.rs`, and pairs around zero,
the subnormals and infinity for the tolerance. -/
def wordPairs : List (UInt32 × UInt32) :=
  [(0x7fc00000, 0x7fc00000), (0x7fc00000, 0xffc00001), (0x7f800001, 0x7fc00000),
   (0x7fc00000, 0x7f800000), (0x7f800000, 0x7fc00000), (0x7fc00000, 0x00000000),
   (0x3f800000, 0xffc00000), (0x00000000, 0x80000000), (0x7f800000, 0x7f800000),
   (0x00000001, 0x00000001), (0x3f800000, 0x3f800001), (0x7f7fffff, 0x7f800000),
   (0x80000001, 0x00000001), (0x80000001, 0x00000000), (0x3f800000, 0x3f800005),
   (0x3f800004, 0x3f800000), (0xbf800000, 0x3f800000), (0xff800000, 0x7f800000),
   (0x80000000, 0x80000000), (0x00000005, 0x80000000)]

def observations : List (Obs × Obs) :=
  [(.value [1, 2], .value [1, 2]), (.value [1, 2], .value [1, 3]), (.value [1, 2], .value [1]),
   (.value [1], .value [1, 2]), (.value [], .value []), (.value [0x7fc00000], .value [0xffc00001]),
   (.value [1], .failure), (.failure, .value [1]), (.failure, .failure), (.failure, .value [])]

def classifyRows : List (Bool × Bool × Bool × Contract × Obs × Option Obs) :=
  let w := Obs.value [0x3f800000]
  let x := Obs.value [0x3f800001]
  [(false, true, true, .exactBits, w, some w), (true, false, true, .exactBits, w, some w),
   (true, true, false, .exactBits, w, some w), (true, true, true, .exactBits, w, none),
   (true, true, true, .exactBits, w, some w), (true, true, true, .exactBits, w, some x),
   (true, true, true, .ulps 1, w, some x), (true, true, true, .declaredFailure, .failure, some .failure),
   (true, true, true, .declaredFailure, .failure, some w), (false, false, false, .nanEqual, w, none)]

def verdictRows : List (List String × List Result) :=
  let r (op : String) (o : Outcome) : Result := ⟨op, o⟩
  [([], []), (["a"], []), ([], [r "a" .passed]), (["a"], [r "a" .passed]),
   (["a", "b"], [r "a" .passed]), (["a", "b"], [r "a" .passed, r "b" .passed]),
   (["a"], [r "a" .passed, r "a" .failed]), (["a"], [r "a" .passed, r "a" .skipped]),
   (["a"], [r "a" .passed, r "a" .unavailable]), (["a"], [r "a" .passed, r "b" .unsupported]),
   (["a"], [r "a" .passed, r "a" .unsupported]), (["a"], [r "a" .skipped, r "b" .failed]),
   (["a"], [r "a" .unsupported]), (["a", "b"], [r "b" .passed, r "a" .passed, r "c" .passed])]

def main : IO Unit := do
  for c in contracts do
    for (a, b) in wordPairs do
      IO.println s!"word {c.name} {hex a} {hex b} {bit (c.word a b)}"
  for c in contracts do
    for (e, g) in observations do
      IO.println s!"obs {c.name} {e.name} {g.name} {bit (c.accepts e g)}"
  for (av, su, se, c, e, g) in classifyRows do
    let gs := match g with | none => "none" | some o => o.name
    IO.println s!"classify {bit av} {bit su} {bit se} {c.name} {e.name} {gs} {(classify av su se c e g).name}"
  for (req, rs) in verdictRows do
    let results := rs.map fun r => s!"{r.op}:{r.outcome.name}"
    IO.println s!"verdict {list req} {list results} {(verdict req rs).name}"

import Evidentc.Realization.Generate

/-!
# Evidence, stage 3: the result file of one run, and its reading

A test runner writes one result file for one run: one offer, one entry of it, at the offer's
site, in one execution environment. `Result.read` reads it into a `Result.Reading`:

1. **A failure first** (`reportsFailure`, `read_failed_iff`). When any line reports a failure
   the reading is `failed`, whatever else the file holds: a file that also does not parse, or
   that is about another code, is still a failure. Keys and values are `normalized` for this one
   test: ASCII white space and the Unicode spaces and format characters of `ignorable` removed,
   ASCII case-folded. A failure is a `differ` line whose value is anything but `0` (`3`,
   `3 of 1000`, `+3`, a full-width digit, `00`, an empty value), a `first` line, whatever its
   value, and any other key that contains `differ` or `first` (`Differ`, `DIFFER`, `differ`
   with a zero-width space, `first_input`), `control_differ` excepted. Several `differ` lines
   (`0`, then `5`) are a failure.
2. **Then the grammar** (`Result.parse`). A file that does not read is `unreadable`, with the
   reason; it is never dropped. The grammar: **no control character but TAB, LF and CR, and
   no line or paragraph separator** (`refusedChar`: every other C0 and C1 control character,
   DEL, U+2028 and U+2029 make the file `unreadable`, so a reader that splits at one cannot see
   a line this reading does not). A failure line that only such a reader would see (`differ=3`
   after a VT inside a value) is not a failure line here: the file is `unreadable`, so its
   claims are `unknown`, not refuted, and never `tested`. Lines split at `\n` and at `\r`,
   blank lines skipped; **the last line is exactly `end=ok`** (`endLine`), given once: a file
   without it (truncated, also one cut in the middle of a line), with a line after it, or with
   it twice is `unreadable`, never `tested` and never refuted unless a failure line (1) is
   already present; each other line `KEY=VALUE`, split at the first `=`, key and value without
   ASCII white space at either end; **a key is ASCII only**, of `a`–`z`, `0`–`9` and `_`;
   every key is one of `knownKeys`, given once; every required key is present with a value that is not empty;
   a number is ASCII decimal digits without a leading zero (`naturalOf?`: no sign, no `_`, no
   other digits); `differ` is `0`; `coverage` is `sampled` or `exhaustive`, and `exhaustive`
   needs `distinct`.
3. Only a `Result` that parsed goes on to the correspondence checks (stage 4,
   `Evidentc.Realization.Evidence.Correspond`).

**Public guarantees**, each a theorem stated over public names only: `read_failed_iff` (a file
reads `failed` exactly when it reports a failure), `read_ok` and `read_unreadable` (what the
other two readings imply), and `Result.parse_complete` (a file that parses holds no
`refusedChar`, its last non-blank line is `endLine`, and no other non-blank line is). The rest
of the grammar of 2 (the keys, `knownKeys` and `noteKeys`, given once, the required values,
the numbers, the coverage) is this documentation and the definition `Result.parse`, with the
controls of `Examples`; no theorem states it. What a `failed` reading carries
(`Internal.firstOf`, `Internal.failureText`, `Internal.read_failure`) is rendering for the
evidence text.

A look-alike key (a key with a non-ASCII character that is not a spelling of `differ` or
`first`) makes the file `unreadable`; the next stage turns that into an `unknown` claim, kept
with the others, so a file cannot be made to vanish by breaking it.

What this module does not know: which offer, entry, site and environment the file is for. The
reading is about the text alone; stage 4 compares it with what is recomputed from the offer.

**Trusted, not checked here.** That the file is the runner's. **A result file written by hand,
with the right digests and counts, reads `ok` and derives `tested`; only a re-run of the audit,
or provenance of the file from the runner established outside this library, tells it apart.**
In particular, forged counts with matching `planned` and `samples`, another device written in
`environment`, and rewritten `tool`, `against` or `program_sha256` notes are not caught.
Re-running the test is the only remedy, and the file's `seed`, `tool` and `program_sha256`
notes are what a re-run reads.

**Recorded, compared to nothing.** `program_sha256`, `tool` and `seed` are required, and kept as
text in the evidence, but nothing compares them: the library holds no reference for them. They
are recorded for the audit re-run only, so a change of the tool (or of the program it built)
does not make a result stale. A result file carries no date, so its age is not a condition of
staleness either: what makes a result stale is stage 4's comparison (`check_stale`).
-/

namespace Evidentc.Realization.Evidence

/-! ## Lines and fields -/

/-- The lines of a file, split at `\n` and at `\r` (so LF, CRLF and CR line endings read
alike), blank lines skipped. -/
private def lines (file : String) : List String :=
  ((file.splitOn "\n").flatMap (·.splitOn "\r")).filter (!·.isEmpty)

/-- A `KEY=VALUE` line, split at the first `=`, key and value without ASCII white space at
either end. -/
private def field (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | key :: v :: vs => some (key.trimAscii.copy, ("=".intercalate (v :: vs)).trimAscii.copy)
  | _ => none

/-- The fields of the file, in order; a line that is not `KEY=VALUE` is skipped here and
refused by `Result.parse`. -/
private def fields (file : String) : List (String × String) := (lines file).filterMap field

/-- A key of the grammar: not empty, and only `a`–`z`, `0`–`9` and `_`. -/
private def asciiKey (k : String) : Bool :=
  !k.isEmpty && k.all fun c => ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '_'

/-- **A number of the grammar**: ASCII decimal digits, no leading zero except `0` itself, no
sign and no separator. -/
private def naturalOf? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit || (s.length > 1 && s.front == '0') then none
  else some (s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)

/-! ## Failures -/

/-- A character that reading a failure ignores: ASCII white space, and the Unicode spaces and
format characters NBSP U+00A0, SOFT HYPHEN U+00AD, COMBINING GRAPHEME JOINER U+034F, U+1680,
U+180E, U+2000–U+200F, U+2028–U+202F, U+205F–U+2069 (the invisible operators and the
directional isolates), U+3000 and U+FEFF. -/
private def ignorable (c : Char) : Bool :=
  c.isWhitespace || [0xA0, 0xAD, 0x34F, 0x1680, 0x180E, 0x205F, 0x3000, 0xFEFF].contains c.val ||
    (0x2000 ≤ c.val && c.val ≤ 0x200F) || (0x2028 ≤ c.val && c.val ≤ 0x202F) ||
    (0x2060 ≤ c.val && c.val ≤ 0x2069)

/-- A key or value as a failure is read: ignorable characters removed, ASCII case-folded. -/
private def normalized (s : String) : String :=
  String.ofList ((s.toList.filter (!ignorable ·)).map Char.toLower)

/-- Whether one field reports a failure (see the module documentation). -/
private def failureField (kv : String × String) : Bool :=
  let k := normalized kv.1
  (k == "differ" && normalized kv.2 != "0") || k == "first" ||
    (k != "differ" && k != "control_differ" &&
      ((k.splitOn "differ").length > 1 || (k.splitOn "first").length > 1))

/-- **Whether the file reports a failure**, read fail-closed over every field. -/
def reportsFailure (file : String) : Bool := (fields file).any failureField

namespace Internal

/-- The value of the first `first` line (normalized key), as the runner wrote it. -/
def firstOf (file : String) : Option String :=
  ((fields file).find? fun kv => normalized kv.1 == "first").map (·.2)

/-- What a failing file says: its failure fields, as written. -/
def failureText (file : String) : String :=
  "; ".intercalate (((fields file).filter failureField).map fun (k, v) => s!"{k}: {v}")

end Internal

/-! ## The grammar -/

/-- The notes a passing file must carry, kept as text in the evidence: how the inputs were
chosen, the seed, what the text was run against, the digest of the program that ran, the tool,
what is trusted, and the broken copy used as the negative control. -/
def noteKeys : List String :=
  ["inputs", "seed", "against", "program_sha256", "tool", "trusted", "control"]

/-- Every key a result file may hold. -/
def knownKeys : List String :=
  ["subject", "entry", "environment", "range", "reference_sha256", "control_differ", "planned",
    "samples", "differ", "first", "coverage", "distinct"] ++ noteKeys

/-- **How much of the range a run states it ran**: a sample, with the number of distinct inputs
when the runner states it, or every input, with that number. -/
inductive Result.Coverage where
  | sampled (distinct : Option Nat)
  | exhaustive (distinct : Nat)
  deriving DecidableEq, Repr

/-- **A result file that parsed and reports no failure.** Its fields are as written; stage 4
compares them with what is recomputed from the offer. -/
structure Result where
  /-- The site and the digest of the printed text that ran (`Offer.subjectRef`). -/
  subject : String
  /-- The claim id of the entry the run is for. -/
  entry : String
  /-- The execution environment the run was in. -/
  environment : String
  /-- The range as the runner states it back (`rangeText`). -/
  range : String
  /-- The SHA-256 of the reference the text was compared with. -/
  reference : String
  /-- The inputs at which the broken copy differed from the reference. -/
  controlDiffer : Nat
  /-- The inputs planned. -/
  planned : Nat
  /-- The inputs that ran. -/
  samples : Nat
  coverage : Result.Coverage
  /-- The values of `noteKeys`, in that order. -/
  notes : List (String × String)
  deriving DecidableEq, Repr

/-- **The reading of a result file.** -/
inductive Result.Reading where
  /-- It parsed and reports no failure. -/
  | ok (r : Result)
  /-- It reports a failure: the value of its `first` line, and its failure fields. -/
  | failed (first : Option String) (said : String)
  /-- It reports no failure and does not parse: why. -/
  | unreadable (why : String)
  deriving DecidableEq, Repr

/-- The line that ends a complete result file, the last of its non-blank lines. -/
def endLine : String := "end=ok"

/-- A character a result file may not hold: a C0 control character (U+0000–U+001F) other than
TAB, LF and CR, DEL U+007F, a C1 control character (U+0080–U+009F, NEL among them), LINE
SEPARATOR U+2028 and PARAGRAPH SEPARATOR U+2029. A file that holds one is refused rather than
split at it. -/
def refusedChar (c : Char) : Bool :=
  (c.val < 0x20 && ![0x09, 0x0A, 0x0D].contains c.val) || (0x7F ≤ c.val && c.val ≤ 0x9F) ||
    c.val == 0x2028 || c.val == 0x2029

/-- **The lines of a complete file before `endLine`**, or why the file is not complete: a
character it may not hold (`refusedChar`), no `endLine` (truncated), a line after it,
or `endLine` twice. -/
private def body (file : String) : Except String (List String) :=
  let ls := lines file
  if file.any refusedChar then
    .error "a control character other than TAB, LF and CR, or a line or paragraph separator"
  else if ls.getLast? != some endLine then
    if ls.contains endLine then .error "a line follows end=ok"
    else .error "no end=ok: the file is truncated"
  else if ls.dropLast.contains endLine then .error "end=ok is given twice"
  else .ok ls.dropLast

/-- **The grammar of a result file** (see the module documentation). -/
def Result.parse (file : String) : Except String Result := do
  let ls ← body file
  let fs := ls.filterMap field
  for line in ls do
    let some (key, _) := field line | throw "a line is not KEY=VALUE"
    unless asciiKey key do throw "a key is not ASCII a-z, 0-9 or _"
    unless knownKeys.contains key do throw s!"unknown key {key}"
    unless (fs.filter (·.1 == key)).length == 1 do throw s!"{key} is given twice"
  let get (key : String) : Except String String :=
    match fs.lookup key with
    | some v => if v.isEmpty then .error s!"{key} is empty" else .ok v
    | none => .error s!"{key} is missing"
  let nat (key : String) : Except String Nat := do
    let some n := naturalOf? (← get key) | .error s!"{key} is not a number"
    return n
  unless (← get "differ") == "0" do throw "differ is not 0"
  let coverage ← match ← get "coverage" with
    | "exhaustive" => pure (Result.Coverage.exhaustive (← nat "distinct"))
    | "sampled" =>
      if (fs.lookup "distinct").isSome then pure (.sampled (some (← nat "distinct")))
      else pure (.sampled none)
    | _ => throw "coverage is neither exhaustive nor sampled"
  let notes ← noteKeys.mapM fun key => return (key, ← get key)
  return { subject := ← get "subject", entry := ← get "entry"
           environment := ← get "environment", range := ← get "range"
           reference := ← get "reference_sha256", controlDiffer := ← nat "control_differ"
           planned := ← nat "planned", samples := ← nat "samples", coverage, notes }

/-- **Read a result file**: a failure first, whatever else it holds; then the grammar, and a
file that does not parse is `unreadable`, not dropped. -/
def Result.read (file : String) : Result.Reading :=
  if reportsFailure file then .failed (Internal.firstOf file) (Internal.failureText file)
  else
    match Result.parse file with
    | .ok r => .ok r
    | .error why => .unreadable why

/-! ## Theorems -/

/-- **A failure is read first**: a file that reports a failure reads as `failed`, whatever
else it holds, with the internal renderings of its `first` value and its failure fields. -/
theorem Internal.read_failure {file : String} (h : reportsFailure file = true) :
    Result.read file = .failed (Internal.firstOf file) (Internal.failureText file) := by
  simp [Result.read, h]

private theorem body_ok {file : String} {ls : List String} (h : body file = .ok ls) :
    file.any refusedChar = false ∧ (lines file).getLast? = some endLine ∧
      endLine ∉ (lines file).dropLast := by
  unfold body at h
  dsimp only at h
  split at h
  · cases h
  · next hc =>
    split at h
    · split at h <;> cases h
    · next hl =>
      split at h
      · cases h
      · next hd =>
        refine ⟨by simpa using hc, by simpa using hl, by simpa using hd⟩

private theorem parse_body {file : String} {r : Result} (h : Result.parse file = .ok r) :
    ∃ ls, body file = .ok ls := by
  cases hb : body file with
  | ok ls => exact ⟨ls, rfl⟩
  | error e =>
    unfold Result.parse at h
    rw [hb] at h
    cases h

/-- **A file that parses is complete**: it holds no character `refusedChar` refuses, its last
non-blank line (lines split at `\n` and at `\r`) is `endLine`, and no other non-blank line is.
The rest of the grammar (each other line a `KEY=VALUE` of `knownKeys`, given once, the required
keys present, the numbers) is stated in the module documentation and checked by `Result.parse`,
not by a theorem. -/
theorem Result.parse_complete {file : String} {r : Result} (h : Result.parse file = .ok r) :
    file.any refusedChar = false ∧
      (((file.splitOn "\n").flatMap (·.splitOn "\r")).filter (!·.isEmpty)).getLast? =
        some endLine ∧
      endLine ∉ (((file.splitOn "\n").flatMap (·.splitOn "\r")).filter (!·.isEmpty)).dropLast := by
  obtain ⟨ls, hb⟩ := parse_body h
  exact body_ok hb

/-- A file that reads `ok` reports no failure and parsed. -/
theorem read_ok {file : String} {r : Result} (h : Result.read file = .ok r) :
    reportsFailure file = false ∧ Result.parse file = .ok r := by
  unfold Result.read at h
  cases hf : reportsFailure file with
  | true => simp [hf] at h
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at h
    refine ⟨rfl, ?_⟩
    cases hp : Result.parse file with
    | ok r' => rw [hp] at h; cases h; rfl
    | error w => rw [hp] at h; cases h

/-- A file that reads `unreadable` reports no failure and did not parse. -/
theorem read_unreadable {file why : String} (h : Result.read file = .unreadable why) :
    reportsFailure file = false ∧ Result.parse file = .error why := by
  unfold Result.read at h
  cases hf : reportsFailure file with
  | true => simp [hf] at h
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at h
    refine ⟨rfl, ?_⟩
    cases hp : Result.parse file with
    | ok r' => rw [hp] at h; cases h
    | error w => rw [hp] at h; cases h; rfl

/-- A file reads `failed` exactly when it reports a failure. -/
theorem read_failed_iff {file : String} :
    (∃ f s, Result.read file = .failed f s) ↔ reportsFailure file = true := by
  constructor
  · rintro ⟨f, s, h⟩
    cases hf : reportsFailure file with
    | true => rfl
    | false =>
      unfold Result.read at h
      simp only [hf, Bool.false_eq_true, ite_false] at h
      cases hp : Result.parse file <;> rw [hp] at h <;> cases h
  · intro h
    exact ⟨_, _, Internal.read_failure h⟩

end Evidentc.Realization.Evidence

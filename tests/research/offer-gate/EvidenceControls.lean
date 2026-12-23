import Evidence

/-!
# Research: negative controls of deriving claims from a result file

Controls of `Evidence.lean` on the toy fixture of `direct` in Rust (`OfferExamples.directAt`),
over `x = 0..65535`, at a request for `tested`. Compile the three imports to
`.lake/build/research/offer-gate` with `LEAN_PATH` set to that directory, as the recipe in
`Evidence.lean` does, then:

    LEAN_PATH=.lake/build/research/offer-gate lake env lean tests/research/offer-gate/EvidenceControls.lean

The result files are written here as the runner would write them; nothing is run. Each `#guard`
is evaluated by compiled code: a test of these inputs, not a theorem, sharing the gap of
compiled code stated in `OfferAxiomGate.lean`. No `check.sh` and no CI job runs this file.

The mutations adapt one-field mutations of result files and of records from an earlier study on
a larger example; each control names the outcome: `ok`, `evidence` (the derivation refused the
file), `audit` (the claims passed are not the derived ones) or `generation`.
-/

open Evidentc Evidentc.Realization Evident.Computation Evident.Verification
  Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples Evidence

namespace Evidence.Controls

/-! ## The fixture -/

/-- A request for `tested` evidence. -/
def askTested : Request := { evidence := .tested, further := [] }

/-- `direct` in Rust, asked at `tested`, with the claims `cs`. -/
def inputWith (cs : List Assurance.Claim) : GenerationInput scale needSmall wordConvention :=
  { input [directAt .rust] cs with request := askTested }

/-- The digest of the reviewed reference. -/
def ref : String := Sha256.hex "reviewed reference: scale x = 7 * x / 10 on u32 below 65536"

/-- A reference reviewed for another contract. -/
def refOther : String := Sha256.hex "reviewed reference of some other function"

/-- The reviewed references, by claim id: `ref` for the entry's claim `direct`, `refOther` for
another claim. -/
def refs : References := [("direct", [ref]), ("other", [refOther])]

/-- A result file from its fields. -/
def fileOf (fs : List (String × String)) : String :=
  "\n".intercalate (fs.map fun (k, v) => k ++ "=" ++ v)

/-- The fields of a correct sampled run: 1000 of the 65536 inputs, none differing. -/
def good : List (String × String) :=
  [("subject", Offer.subjectRef (subject .rust directRust)), ("range", "x=0..65535"),
    ("reference_sha256", ref), ("control_differ", "12"), ("planned", "1000"),
    ("samples", "1000"), ("differ", "0"), ("coverage", "sampled"),
    ("inputs", "uniform over the range"), ("seed", "7"),
    ("against", "the reference"), ("program_sha256", "0f"), ("tool", "runner 0.1"),
    ("device_type", "cpu"), ("trusted", "the runner and the Rust compiler"),
    ("control", "x * 7 / 11")]

/-- A field set to `v`. -/
def put (k v : String) (fs : List (String × String)) : List (String × String) :=
  fs.map fun (k', v') => if k' == k then (k, v) else (k', v')

/-- A field removed. -/
def without (k : String) (fs : List (String × String)) : List (String × String) :=
  fs.filter (·.1 != k)

def goodFile : String := fileOf good
def failFile : String := fileOf (put "differ" "3" good ++ [("first", "70")])

/-- What the derivation gives for a file (claims of the input ignored). -/
def derived (file : String) : Except String (List Assurance.Claim) :=
  derive (inputWith []) refs file

def derivedOr (file : String) : List Assurance.Claim := (derived file).toOption.getD []

/-- The outcome of generation from a file with the claims `cs`. -/
def outcome (cs : List Assurance.Claim) (file : String) : String :=
  match generateWithEvidence (inputWith cs) refs file with
  | .ok _ => "ok"
  | .error (.evidence _) => "evidence"
  | .error (.audit _ _) => "audit"
  | .error (.generation _) => "generation"

/-- Generation with the claims derived from the file itself. -/
def self (file : String) : String := outcome (derivedOr file) file

def statuses (file : String) : List Assurance.Status := (derivedOr file).map (·.status)

/-- Both files derive, to the same claims. -/
def sameAs (file file' : String) : Bool :=
  match derived file, derived file' with
  | .ok cs, .ok cs' => cs == cs'
  | _, _ => false

def refusedWith (file : String) (why : String) : Bool :=
  match derived file with
  | .error w => w == why
  | .ok _ => false

/-! ## Controls that pass -/

-- The range computed from the lowering, and its size.
#guard (match keys (inputWith []) with
  | .ok k => rangeText k.range == "x=0..65535" && rangeSize k.range == 65536
  | .error _ => false)
-- C0: the keys are the code link then the entry's claim, about the Rust text, over the range.
#guard (derivedOr goodFile).map (fun c => (c.id, c.subject, c.domain, c.status)) ==
  [(codeLinkClaim, some (subject .rust directRust), some (inputs 0 65535), .tested),
   ("direct", some (subject .rust directRust), some (inputs 0 65535), .tested)]
-- C0 (R1): the scope begins with the counts and says it is a sample.
#guard (derivedOr goodFile).all fun c =>
  c.scope.startsWith "sampled: 1000 of 65536 inputs, not all inputs; 1000 planned"
#guard self goodFile == "ok"
-- C1 (R1): an exhaustive run says so: the runner states it, with 65536 distinct inputs, and
-- 65536 is the size of the range.
def full : List (String × String) := put "planned" "65536" (put "samples" "65536" good)
def exhaustiveFile : String :=
  fileOf (put "coverage" "exhaustive" full ++ [("distinct", "65536")])
#guard (derivedOr exhaustiveFile).all fun c =>
  c.scope.startsWith "exhaustive: all 65536 inputs of the range ran" && c.status == .tested
#guard self exhaustiveFile == "ok"
-- P5: 65536 samples drawn with replacement, stated as sampled: a sample, not exhaustive.
#guard (derivedOr (fileOf (put "inputs" "uniform with replacement" full))).all fun c =>
  c.scope.startsWith "sampled: 65536 of 65536 inputs, not all inputs"
-- Exhaustive stated with fewer distinct inputs, or without `distinct`: refused.
#guard refusedWith (fileOf (put "coverage" "exhaustive" full ++ [("distinct", "60000")]))
  "coverage says exhaustive, but the samples or the distinct inputs are not the range"
#guard refusedWith (fileOf (put "coverage" "exhaustive" full)) "distinct is missing"
-- Exhaustive stated for 1000 samples: refused.
#guard refusedWith (fileOf (put "coverage" "exhaustive" good ++ [("distinct", "1000")]))
  "coverage says exhaustive, but the samples or the distinct inputs are not the range"
-- No coverage field, or another value: refused.
#guard refusedWith (fileOf (without "coverage" good)) "coverage is missing"
#guard refusedWith (fileOf (put "coverage" "full" good))
  "coverage is neither exhaustive nor sampled: full"
-- 65535 of 65536 is a sample, not exhaustive.
#guard (derivedOr (fileOf (put "planned" "65535" (put "samples" "65535" good)))).all fun c =>
  c.scope.startsWith "sampled: 65535 of 65536 inputs"
-- C2: the claims in another order pass (multiset).
#guard outcome (derivedOr goodFile).reverse goodFile == "ok"
-- F5: CRLF line endings read as LF.
#guard sameAs ("\r\n".intercalate (good.map fun (k, v) => k ++ "=" ++ v)) goodFile
-- F6: a trailing newline is a blank line.
#guard sameAs (goodFile ++ "\n") goodFile

/-! ## Failures become refutations (R5) -/

-- F1: differ > 0 gives two refuted claims under the built keys, at the reported point.
#guard (derivedOr failFile).map (fun c => (c.id, c.status, c.domain)) ==
  [(codeLinkClaim, .refuted, some (inputs 70 70)), ("direct", .refuted, some (inputs 70 70))]
#guard self failFile == "generation"
-- F2: the failing input written as -1 is not a point of the range: the whole range is refuted.
def minusOne : String := fileOf (put "differ" "1" good ++ [("first", "-1")])
#guard (derivedOr minusOne).map (fun c => (c.status, c.domain)) ==
  [(.refuted, some (inputs 0 65535)), (.refuted, some (inputs 0 65535))]
#guard self minusOne == "generation"
-- F3: a failure with a wrong subject digest, no reference and no control is still refuted.
def failBad : String :=
  fileOf (put "subject" "rust: sha256:00" (without "reference_sha256"
    (put "control_differ" "0" (put "differ" "3" good))))
#guard statuses failBad == [.refuted, .refuted]
#guard self failBad == "generation"
-- F4: differ = 0 with a failing input (a failure written as unknown) is refuted.
def firstOnly : String := fileOf (put "samples" "10" good ++ [("first", "7")])
#guard statuses firstOnly == [.refuted, .refuted]
-- F20: two differ lines, 0 then 5: refuted.
#guard statuses (goodFile ++ "\ndiffer=5") == [.refuted, .refuted]
-- A failure with CRLF and surrounding blanks still reads as one.
#guard statuses ("\r\n".intercalate ((put "differ" " 2 " good).map fun (k, v) => k ++ "=" ++ v))
  == [.refuted, .refuted]

/-! ## Files refused by the derivation -/

-- F7: subject digest of the code with a trailing newline.
#guard refusedWith (fileOf (put "subject" (Offer.subjectRef (subject .rust (directRust ++ "\n")))
  good)) "the run was of another text or site"
-- F8: subject digest of the code with CRLF.
#guard refusedWith (fileOf (put "subject"
  (Offer.subjectRef (subject .rust (directRust.replace "\n" "\r\n"))) good))
  "the run was of another text or site"
-- The subject of WGSL text, or the digest without the site.
#guard refusedWith (fileOf (put "subject" (Offer.subjectRef (subject .wgsl directRust)) good))
  "the run was of another text or site"
#guard refusedWith (fileOf (put "subject" (Offer.textRef directRust) good))
  "the run was of another text or site"
-- F9, F10, F11, F12: range empty, missing, widened, without the parameter name.
#guard refusedWith (fileOf (put "range" "" good)) "range is empty"
#guard refusedWith (fileOf (without "range" good)) "range is missing"
#guard refusedWith (fileOf (put "range" "x=0..100000" good)) "the run was for another range"
#guard refusedWith (fileOf (put "range" "0..65535" good)) "the run was for another range"
-- F14, F15, F16, F17: control not found, no inputs, reference not reviewed or the code itself.
#guard refusedWith (fileOf (put "control_differ" "0" good)) "the broken copy was not found"
#guard refusedWith (fileOf (put "planned" "0" (put "samples" "0" good))) "no inputs"
#guard refusedWith (fileOf (put "reference_sha256" (Sha256.hex "another") good))
  "the reference is not one reviewed for the claim direct"
-- P4: a reference reviewed for another claim is not one for `direct`.
#guard refusedWith (fileOf (put "reference_sha256" refOther good))
  "the reference is not one reviewed for the claim direct"
#guard (match derive (inputWith []) [("direct", [ref, Sha256.hex directRust])]
    (fileOf (put "reference_sha256" (Sha256.hex directRust) good)) with
  | .error w => w == "the reference is the generated code"
  | .ok _ => false)
-- F18 and P1, P2, P8 (fail-closed): any differ other than exactly 0 is a refutation.
#guard [ "-1", "3 of 1000", "+3", "３", "00", "0_0", "", "99999999999999999999999999"].all
  fun v => statuses (fileOf (put "differ" v good)) == [.refuted, .refuted]
-- P3: a `first` line present with a blank value is a refutation.
#guard statuses (goodFile ++ "\nfirst=   ") == [.refuted, .refuted]
#guard self (goodFile ++ "\nfirst=   ") == "generation"
-- P6: a key with surrounding blanks is read: refuted.
#guard statuses (goodFile ++ "\n differ =3") == [.refuted, .refuted]
-- P9: CR-only line endings read as lines: the correct file derives, and a failure is refuted.
#guard sameAs ("\r".intercalate (good.map fun (k, v) => k ++ "=" ++ v)) goodFile
#guard statuses ("\r".intercalate ((put "differ" "3" good).map fun (k, v) => k ++ "=" ++ v))
  == [.refuted, .refuted]
-- F19: the key spelled another way, alone or beside differ = 0, is a refutation: case,
-- a zero-width space, a leading NBSP, a BOM, a key that contains the word.
#guard [ "Differ", "DIFFER", "differ\u200B", "\u00A0differ", "\uFEFFdiffer", "di\u2009ffer",
    "differ_count", "First", "first\u200B", "first_input"].all fun key =>
  statuses (fileOf ((without "differ" good) ++ [(key, "3")])) == [.refuted, .refuted] &&
    statuses (goodFile ++ "\n" ++ key ++ "=3") == [.refuted, .refuted]
-- `control_differ` is not a spelling of `differ`: the correct file is not refuted.
#guard statuses goodFile == [.tested, .tested]
-- Fix 2: blanks (also NBSP) around 0 read as 0.
#guard sameAs (fileOf (put "differ" " 0 " good)) goodFile
#guard sameAs (fileOf (put "differ" "\u00A00\u200B" good)) goodFile
-- Fix 3: under coverage=sampled, a distinct above the samples refuses; one within them does not.
#guard refusedWith (fileOf (good ++ [("distinct", "1001")])) "distinct exceeds the samples"
#guard refusedWith (fileOf (put "samples" "50" good ++ [("distinct", "99")]))
  "distinct exceeds the samples"
#guard statuses (fileOf (good ++ [("distinct", "999")])) == [.tested, .tested]
-- F21: more samples than the range has.
#guard refusedWith (fileOf (put "planned" "70000" (put "samples" "70000" good)))
  "the counts exceed the plan or the range"
-- A line that is not KEY=VALUE, a key given twice, a missing note.
#guard refusedWith (goodFile ++ "\ndiffer 3") "a line is not KEY=VALUE: differ 3"
#guard refusedWith (goodFile ++ "\nseed=8") "seed is given twice"
#guard refusedWith (fileOf (without "trusted" good)) "trusted is missing"
-- Each refused file refuses generation.
#guard outcome [] (fileOf (put "range" "x=0..100000" good)) == "evidence"
-- F13: fewer samples than planned: unknown, and the tested ask refuses.
def short : String := fileOf (put "samples" "500" good)
#guard statuses short == [.unknown, .unknown]
#guard self short == "generation"

/-! ## Records not derived: the two-way audit (R2) -/

def dg : List Assurance.Claim := derivedOr goodFile
def df : List Assurance.Claim := derivedOr failFile

/-- The first claim changed by `f`. -/
def first (f : Assurance.Claim → Assurance.Claim) (cs : List Assurance.Claim) :
    List Assurance.Claim :=
  match cs with
  | c :: rest => f c :: rest
  | [] => []

-- R1: the refutations deleted and the tested records of an earlier run passed instead.
#guard outcome dg failFile == "audit"
-- R1': one refutation deleted.
#guard outcome df.tail failFile == "audit"
-- R2: a hand-written proven claim added; without the audit the generation would accept it.
def extra : Assurance.Claim := provenAbout "direct" .rust directRust 0 65535
#guard outcome (dg ++ [extra]) goodFile == "audit"
#guard OfferGate.Complete.isOk (Offer.generate (inputWith (dg ++ [extra])))
-- R3: a derived claim duplicated; R4: one dropped.
#guard outcome (dg ++ dg.take 1) goodFile == "audit"
#guard outcome dg.tail goodFile == "audit"
-- R5: the refutations written as unknown.
#guard outcome (df.map fun c => { c with status := .unknown }) failFile == "audit"
-- R6: another id.
#guard outcome (first (fun c => { c with id := "crc/counterexample" }) df) failFile == "audit"
-- R7, R8: an empty range (every input) and no range.
#guard outcome (dg.map fun c => { c with domain := some ⟨[]⟩ }) goodFile == "audit"
#guard outcome (dg.map fun c => { c with domain := none }) goodFile == "audit"
-- R9: a premise naming a refuted claim.
#guard outcome (first (fun c => { c with premises := ["direct"] }) dg) goodFile == "audit"
-- R10: a widened range.
#guard outcome (dg.map fun c => { c with domain := some (inputs 0 100000) }) goodFile == "audit"
-- R11: the subject with a trailing newline.
#guard outcome (first (fun c => { c with subject := some (subject .rust (directRust ++ "\n")) })
  df) failFile == "audit"
-- A count-preserving replacement (the residual of the count inventory) fails the audit.
#guard outcome (first (fun c => { c with status := .tested, domain := some (inputs 0 65535) })
  df) failFile == "audit"
-- The inventory alone misses that replacement: the audit is what refuses it.
#guard OfferGate.Complete.isOk (OfferGate.Complete.generateComplete
  (OfferGate.Complete.inventoryOf df) (inputWith dg))

-- An independent issuer's inventory (R6 made meaningful): the issuer also issued a refutation
-- of `direct` from another run, which neither the caller nor this derivation holds. With the
-- inventory counted from the derivation, generation accepts; against the issuer's, it refuses.
def issued : List Assurance.Claim := dg ++ df.drop 1
#guard self goodFile == "ok"
#guard (match generateAgainst (fun _ => OfferGate.Complete.inventoryOf issued) (inputWith dg)
    refs goodFile with
  | .error (.generation true) => true
  | _ => false)

/-! ## The axiom verdict on the constant generated from (R3) -/

def goodInput : GenerationInput scale needSmall wordConvention := inputWith dg

def sorryEvInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [OfferGate.Controls.sorryOffer] }

def nativeEvInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [OfferGate.Controls.nativeOffer] }

def failInput : GenerationInput scale needSmall wordConvention := inputWith df

-- The `sorry` and `native_decide` offers generate when called directly (compiled code).
#guard (match generateWithEvidence sorryEvInput refs goodFile with | .ok _ => true | _ => false)
#guard (match generateWithEvidence nativeEvInput refs goodFile with | .ok _ => true | _ => false)

-- The digest is the one `sha256sum` gives for exactly the printed text of `directRust`.
/--
info: accept Evidence.Controls.goodInput: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6
-/
#guard_msgs in
#generate_with_evidence goodInput refs goodFile

/--
error: refuse Evidence.Controls.sorryEvInput: depends on [sorryAx]
-/
#guard_msgs in
#generate_with_evidence sorryEvInput refs goodFile

/--
error: refuse Evidence.Controls.nativeEvInput: depends on [OfferGate.Controls.nativeEntry._native.native_decide.ax_2]
-/
#guard_msgs in
#generate_with_evidence nativeEvInput refs goodFile

/--
error: refuse Evidence.Controls.failInput: generation refused
-/
#guard_msgs in
#generate_with_evidence failInput refs failFile

/--
error: refuse Evidence.Controls.goodInput: the claims passed (2) are not the derived claims (2)
-/
#guard_msgs in
#generate_with_evidence goodInput refs failFile

end Evidence.Controls

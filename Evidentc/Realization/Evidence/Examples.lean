import Evidentc.Realization.Evidence.Gate
import Evidentc.Realization.GenerateExamples

/-!
# Examples of deriving claims from result files

Controls of `Result`, `Correspond`, `Derive` and `Gate` on the toy fixture of
`direct` in Rust (`OfferExamples.directAt`) over `x = 0..65535`, at a request for `tested`, with
one environment `cpu` asked in Rust and `vulkan-sw` in WGSL, and `split` in Rust for two offers.

**The result files here are fixtures**, written as a runner would write them for runs that did
not happen; nothing is run. A file that derives `tested` here shows what the library accepts
from such a file. It is the trusted boundary of `Derive` made visible (a hand-written file with
the right digests and counts passes), not evidence about `direct`. No claim passed to a
generation is written by hand: every claim passed is one the derivation produced.

Each `#guard` runs compiled code: a test of these inputs, not a theorem. The judgement before
generation is exercised through `judge`, which returns no code. `#generate_with_evidence` asks
the kernel to compare the running candidate; the kernel does not reduce the printers in this
toolchain, so the printed text falls to the mark scan (`markScan`, which trusts the compiler).
The good job generates, and its record lists what the scan accepted under `Gate`'s design
judgement: the library's `partial` `Template.fill` and the `@[csimp]` of `Target.codeMem`. The
controls pin that each of these substitutions is refused and named: `@[implemented_by]` on the
job, on a helper the printer reads, on a constant without a declaration range, and on the
replacement of a `@[csimp]`; a hand-written `ctorIdx` whose terms are not those Lean
generates (an over-applied `casesOn`, or an `_impl` that is not the tag), while a generated
`ctorIdx` is accepted; a `@[csimp]` whose equation rests on `sorryAx`; and a
`partial def` of this module (`ExamplesImportedGate` adds a job of an imported module). These
are the substitutions tried here, not every one the scan finds or misses. Further controls pin
the constant `as name` adds (and that a refused job adds none), `#verify_generated` accepting
it and refusing a `GeneratedText` a metaprogram declared through the private constructors'
names, also one it recorded with the good digest and another text, the escaping of a file's
control characters and of a mark's name in a refusal, a job typed through an `abbrev`, a job
without an outside inventory, an environment dropped from both the environments and the runs
(refused without an outside inventory when two remain, and against one that disagrees), the
reasons given when nothing is chosen, an outside refutation matched by its id alone, and a
device type in the environment value. `ExamplesEvaluated` adds the control of a substitution
of `Job.choose`, the constant the command evaluates.

Controls, by what they show:

1. a reference to a theorem that does not exist: the elaboration error, and the offer built on
   it refused by the gate (the error leaves `sorryAx`);
2. an axiom outside the standard ones (`native_decide`) refused by the gate; and an offer whose
   compiled code is replaced (`@[implemented_by]`) caught by the kernel's comparison of the
   candidate encoding, with the substitution mark listed;
3. a missing failure record: a run without its file, a run's environment dropped against the
   issuer's inventory, refuted claims dropped from the claims passed;
4. contradictory results (`differ=0` then `differ=5`; one environment failing, one passing);
5. evidence of another artefact: other code, digest, site, language, entry, reference;
6. evidence of another environment, and a file for an environment not asked;
7. range mismatches: narrow, wide, empty, missing, the parameter name dropped;
8. wrong counts: more samples than the range, planned and samples differing, exhaustive
   without `distinct` or without every input; and the residual `planned=1` accepted;
9. judgement after removing a refutation: refused by the audit, the outside refutations or the
   outside inventory, where `Offer.generate` alone accepts;
10. stale evidence: the code (another name), the offer, the reference or the environment
    changed, each after the file was written.
-/

namespace Evidentc.Realization.Evidence.Examples

open Evidentc Evident.Computation Evident.Verification Evidentc.Realization
  Evidentc.Realization.Examples Evidentc.Realization.RangeExamples
  Evidentc.Realization.OfferExamples Evidentc.Realization.FeasibleExamples
  Evidentc.Realization.Evidence

/-! ## The fixture -/

/-- A request for `tested` evidence. -/
def askTested : Request := { evidence := .tested, further := [] }

/-- The input with the offers `os`, asked at `tested`, with the claims `cs`. -/
def inputOf (os : List (Offer scale needSmall wordConvention)) (cs : List Assurance.Claim) :
    GenerationInput scale needSmall wordConvention :=
  { input os cs with request := askTested }

/-- `direct` in Rust, asked at `tested`, with the claims `cs`. -/
def inputWith (cs : List Assurance.Claim) : GenerationInput scale needSmall wordConvention :=
  inputOf [directAt .rust] cs

/-- The digest of the reviewed reference. -/
def ref : String := Sha256.hex "reviewed reference: scale x = 7 * x / 10 on u32 below 65536"

/-- A reference reviewed for another contract. -/
def refOther : String := Sha256.hex "reviewed reference of some other function"

/-- The reviewed references, by claim id. -/
def refs : References := [("direct", [ref]), ("split", [ref]), ("other", [refOther])]

/-- The environments asked: `cpu` in Rust, `vulkan-sw` in WGSL. -/
def envs : Environments
  | .rust => ["cpu"]
  | .wgsl => ["vulkan-sw"]

/-- Two environments in Rust. -/
def envs2 : Environments
  | .rust => ["cpu", "cpu-o3"]
  | .wgsl => ["vulkan-sw"]

/-- The lines of a result file from its fields, without its last line `end=ok`. -/
def bodyOf (fs : List (String × String)) : String :=
  "\n".intercalate (fs.map fun (k, v) => k ++ "=" ++ v)

/-- A complete result file from its fields: their lines, then `end=ok`. -/
def fileOf (fs : List (String × String)) : String := bodyOf fs ++ "\n" ++ endLine

/-- The fields of a sampled run of `direct` in `cpu`: 1000 of the 65536 inputs, none differing. -/
def good : List (String × String) :=
  [("subject", Offer.subjectRef (subject .rust directRust)), ("entry", "direct"),
    ("environment", "cpu"), ("range", "x=0..65535"), ("reference_sha256", ref),
    ("control_differ", "12"), ("planned", "1000"), ("samples", "1000"), ("differ", "0"),
    ("coverage", "sampled"), ("inputs", "uniform over the range"), ("seed", "7"),
    ("against", "the reference"), ("program_sha256", "0f"), ("tool", "runner 0.1"),
    ("trusted", "the runner and the Rust compiler"), ("control", "x * 7 / 11")]

/-- A field set to `v`. -/
def put (k v : String) (fs : List (String × String)) : List (String × String) :=
  fs.map fun (k', v') => if k' == k then (k, v) else (k', v')

/-- A field removed. -/
def without (k : String) (fs : List (String × String)) : List (String × String) :=
  fs.filter (·.1 != k)

def goodFile : String := fileOf good
/-- The good file with the line `extra` before its `end=ok`. -/
def goodWith (extra : String) : String := bodyOf good ++ "\n" ++ extra ++ "\n" ++ endLine
def failFile : String := fileOf (put "differ" "3" good ++ [("first", "70")])

/-- The run of `direct` in Rust, in the environment `env`, with the file `file`. -/
def runOf (file : String) (env : String := "cpu") : Run :=
  { offer := (directAt .rust).candidateId, entry := "direct", environment := env, file }

/-- The derivation for `direct` from one run. -/
def derivedOf (runs : List Run) (e : Environments := envs) :
    Except (List DeriveRefusal) (Derived (inputWith [])) :=
  deriveClaims (inputWith []) refs e runs

/-- The claims derived from one file, or none. -/
def claimsOf (file : String) : List Assurance.Claim :=
  match derivedOf [runOf file] with
  | .ok d => d.claims
  | .error _ => []

def statuses (file : String) : List Assurance.Status := (claimsOf file).map (·.status)

/-- The evidence of the first claim derived from a file. -/
def said (file : String) : String := ((claimsOf file).head?.map (·.evidence)).getD ""

/-- The reasons a derivation refuses, as text. -/
def refusedWith (runs : List Run) (e : Environments := envs) : List String :=
  match derivedOf runs e with
  | .ok _ => []
  | .error rs => rs.map (·.text)

/-- An issuer's inventory that says `n` records for every id and subject. -/
def issued (n : Nat) : Assurance.ClaimInventory := fun _ _ => n

/-- The outcome of the judgement before generation (`judge`), for the offers `os` with the
claims `cs`. -/
def genIn (os : List (Offer scale needSmall wordConvention)) (cs : List Assurance.Claim)
    (runs : List Run) (e : Environments := envs)
    (inv : Option Assurance.ClaimInventory := some (issued 1))
    (refuted : List Assurance.Claim := []) : String :=
  match deriveClaims (inputOf os cs) refs e runs with
  | .error _ => "derivation"
  | .ok d =>
    match judge d inv refuted with
    | .ok _ => "ok"
    | .error (.derivation _) => "derivation"
    | .error (.unverified _) => "unverified"
    | .error .inventoryRequired => "inventoryRequired"
    | .error (.audit _ _) => "audit"
    | .error (.generation _) => "generation"
    | .error (.refutedOutside _) => "refutedOutside"
    | .error (.incomplete _) => "incomplete"

/-- The outcome for `direct` with the claims `cs` from the runs `runs`. -/
def gen (cs : List Assurance.Claim) (runs : List Run) (e : Environments := envs)
    (inv : Option Assurance.ClaimInventory := some (issued 1))
    (refuted : List Assurance.Claim := []) : String :=
  genIn [directAt .rust] cs runs e inv refuted

/-- Generation with the claims derived from the file itself. -/
def self (file : String) : String := gen (claimsOf file) [runOf file]

/-! ## Accepted, and its keys -/

-- The range computed from the lowering, and its size.
#guard rangeText ((directAt .rust).lowering.range smallRange.bounds.intervals) == "x=0..65535" &&
  rangeSize ((directAt .rust).lowering.range smallRange.bounds.intervals) == 65536
-- The keys are the code link then the entry's claim, about the Rust text, over the range.
#guard (claimsOf goodFile).map (fun c => (c.id, c.subject, c.domain, c.status)) ==
  [(codeLinkClaim, some (subject .rust directRust), some (inputs 0 65535), .tested),
   ("direct", some (subject .rust directRust), some (inputs 0 65535), .tested)]
-- The scope begins with the counts, says it is a sample and names the environment.
#guard (claimsOf goodFile).all fun c =>
  c.scope.startsWith "sampled: 1000 of 65536 inputs, not all inputs; 1000 planned; in cpu"
#guard self goodFile == "ok"
-- The claims in another order pass the audit (multiset).
#guard gen (claimsOf goodFile).reverse [runOf goodFile] == "ok"
-- An exhaustive run says so.
def full : List (String × String) := put "planned" "65536" (put "samples" "65536" good)
def exhaustiveFile : String := fileOf (put "coverage" "exhaustive" full ++ [("distinct", "65536")])
#guard (claimsOf exhaustiveFile).all fun c =>
  c.scope.startsWith "exhaustive: all 65536 inputs of the range ran" && c.status == .tested
#guard self exhaustiveFile == "ok"
-- CRLF and CR line endings and a trailing newline read alike.
#guard claimsOf ("\r\n".intercalate (good.map (fun (k, v) => k ++ "=" ++ v) ++ [endLine])) ==
  claimsOf goodFile
#guard claimsOf ("\r".intercalate (good.map (fun (k, v) => k ++ "=" ++ v) ++ [endLine])) ==
  claimsOf goodFile
#guard claimsOf (goodFile ++ "\n") == claimsOf goodFile
-- A truncated file is unreadable: no `end=ok`, a line after it, `end=ok` twice, or a file cut
-- in the middle of a line; never tested and, without a failure line, never refuted.
#guard said (bodyOf good) == "unreadable: no end=ok: the file is truncated"
#guard said (bodyOf good ++ "\nend=ok\nseed=7") == "unreadable: a line follows end=ok"
#guard said (goodFile ++ "\nend=ok") == "unreadable: end=ok is given twice"
#guard said (goodWith "end=ok") == "unreadable: end=ok is given twice"
#guard said (bodyOf (good.takeWhile (·.1 != "samples")) ++ "\nsamples=655") ==
  "unreadable: no end=ok: the file is truncated"
#guard statuses (bodyOf good) == [.unknown, .unknown]
#guard said (goodFile ++ "\nend=ok ") == "unreadable: a line follows end=ok"
#guard said (bodyOf good ++ "\nend=OK") == "unreadable: no end=ok: the file is truncated"
-- A truncated file that already shows a failure is a refutation (failure first).
#guard statuses (bodyOf (put "differ" "3" good)) == [.refuted, .refuted]
#guard statuses (bodyOf (good.takeWhile (·.1 != "differ")) ++ "\nfirst=70") ==
  [.refuted, .refuted]
-- Blanks around `0` read as `0`.
#guard claimsOf (fileOf (put "differ" " 0 " good)) == claimsOf goodFile

/-! ## The derived claims: not written by hand -/

/-- error: Unknown constant `Evidentc.Realization.Evidence.Derived.mk` -/
#guard_msgs in
example : Derived (inputWith []) := Derived.mk refs envs [] rfl

-- A further requirement refuses the derivation.
def askFurther : Request where
  evidence := .tested
  further := [{ requirement := { claim := "other", required := .tested }, level := .tested }]
#guard (match deriveClaims { inputWith [] with request := askFurther } refs envs [runOf goodFile] with
  | .error rs => rs == [.further]
  | .ok _ => false)

-- Two offers: one file and one claim set per offer and entry, four claims, and a generation.
def splitFile : String :=
  fileOf (put "entry" "split" (put "subject" (Offer.subjectRef (subject .rust Evidentc.Realization.Examples.splitRust)) good))
def splitRun : Run :=
  { offer := OfferExamples.splitRust.candidateId, entry := "split", environment := "cpu",
    file := splitFile }
def twoClaims : List Assurance.Claim :=
  match deriveClaims (inputOf [directAt .rust, OfferExamples.splitRust] []) refs envs
      [runOf goodFile, splitRun] with
  | .ok d => d.claims
  | .error _ => []
#guard twoClaims.map (·.id) == [codeLinkClaim, "direct", codeLinkClaim, "split"]
#guard genIn [directAt .rust, OfferExamples.splitRust] twoClaims [runOf goodFile, splitRun]
  == "ok"
-- Without the run of `split`, the derivation refuses.
#guard (match deriveClaims (inputOf [directAt .rust, OfferExamples.splitRust] []) refs envs
    [runOf goodFile] with
  | .error rs => rs.map (·.text) == ["the run of split in cpu has 0 files, not one"]
  | .ok _ => false)

/-! ## 1. A reference to a theorem that does not exist -/

/-- error: Unknown identifier `noSuchTheorem` -/
#guard_msgs in
/-- The entry of `direct` with a proof that names a theorem that does not exist. -/
def brokenEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with proof := some ⟨noSuchTheorem⟩ }

/-- `direct` in Rust with the broken entry. -/
def brokenOffer : Offer scale needSmall wordConvention :=
  { directAt .rust with entries := [brokenEntry] }

def goodInput : GenerationInput scale needSmall wordConvention := inputWith (claimsOf goodFile)

def brokenInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [brokenOffer] }

/-- What is handed in for `direct`: the run of the good file, an inventory of one record per
id and subject, no outside refutation. -/
def goodSub : Submission :=
  { references := refs, environments := envs, runs := [runOf goodFile],
    inventory := some (issued 1), refuted := [] }

def goodJob : Job scale needSmall wordConvention := { input := goodInput, submission := goodSub }
def brokenJob : Job scale needSmall wordConvention :=
  { input := brokenInput, submission := goodSub }

-- The broken offer passes the judgement (compiled code): the hole the axiom verdict closes.
#guard (match deriveClaims brokenInput refs envs [runOf goodFile] with
  | .ok d => match judge d (some (issued 1)) [] with | .ok _ => true | _ => false
  | .error _ => false)

/--
error: refuse Evidentc.Realization.Evidence.Examples.brokenJob: not verified: axioms fail: depends on [sorryAx]
-/
#guard_msgs in
#generate_with_evidence brokenJob

/-- error: Unknown constant `noSuchJob` -/
#guard_msgs in
#generate_with_evidence noSuchJob

-- The good job generates: the axioms pass, the candidate is compared by the kernel, and the
-- printed text, which the kernel does not reduce, is checked by the mark scan; the record lists
-- the library's trusted partial and its accepted `@[csimp]`. The digest is that of exactly the
-- printed text of `directRust`.
/--
info: accept Evidentc.Realization.Evidence.Examples.goodJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence goodJob

-- A constant that is not a `Job`.
/-- error: Evidentc.Realization.Evidence.Examples.goodInput is not a Job -/
#guard_msgs in
#generate_with_evidence goodInput

/-! ## 2. An axiom outside the standard ones -/

/-- The entry of `direct` with its fit proved by native evaluation. -/
def nativeEntry : Entry scale needSmall direct.impl .rust :=
  { directEntry .rust with
    fit := .fits ⟨fun a (h : a < 65536) =>
      Nat.lt_of_le_of_lt (by omega : 7 * a ≤ 7 * 65535) (by native_decide : 7 * 65535 < 2 ^ 32),
      rfl, rfl⟩ }

def nativeInput : GenerationInput scale needSmall wordConvention :=
  { goodInput with offers := [{ directAt .rust with entries := [nativeEntry] }] }

def nativeJob : Job scale needSmall wordConvention :=
  { input := nativeInput, submission := goodSub }

/--
error: refuse Evidentc.Realization.Evidence.Examples.nativeJob: not verified: axioms fail: depends on [Evidentc.Realization.Evidence.Examples.nativeEntry._native.native_decide.ax_2]
-/
#guard_msgs in
#generate_with_evidence nativeJob

/-! ## The running candidate against the kernel's -/

/-- The offer compiled code runs in place of `disguised`. -/
def swapped : Offer scale needSmall wordConvention := OfferExamples.splitRust

/-- The kernel sees `direct`; compiled code runs `split`. -/
@[implemented_by swapped]
def disguised : Offer scale needSmall wordConvention := directAt .rust

/-- The claims compiled code derives for the disguised offer, from the run of `split`. -/
def disguisedClaims : List Assurance.Claim :=
  match deriveClaims (inputOf [disguised] []) refs envs [splitRun] with
  | .ok d => d.claims
  | .error _ => []

def disguisedJob : Job scale needSmall wordConvention :=
  { input := inputOf [disguised] disguisedClaims, submission := { goodSub with runs := [splitRun] } }

-- Compiled code judges the disguised input as `split`, and accepts it.
#guard (match deriveClaims (inputOf [disguised] disguisedClaims) refs envs [splitRun] with
  | .ok d => match judge d (some (issued 1)) [] with
    | .ok k => k == OfferExamples.splitRust.candidateId
    | .error _ => false
  | .error _ => false)

-- The kernel's encoding of the offer is that of `direct`: the candidate verdict fails, and the
-- substitution mark is listed.
/--
error: refuse Evidentc.Realization.Evidence.Examples.disguisedJob: not verified: candidate fail: the kernel's encoding of the chosen offer is not the running one; printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.disguised
-/
#guard_msgs in
#generate_with_evidence disguisedJob

/-! ## What the printer reads, substituted -/

/-- The job itself, substituted in compiled code: a mark on the root of the printer's closure. -/
@[implemented_by goodJob]
def swappedJob : Job scale needSmall wordConvention := goodJob

/--
error: refuse Evidentc.Realization.Evidence.Examples.swappedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.swappedJob
-/
#guard_msgs in
#generate_with_evidence swappedJob

/-- The name compiled code prints in place of `shownName`. -/
def otherName : String := "scale"

/-- A helper the printer reads (the input's name), substituted in compiled code. -/
@[implemented_by otherName]
def shownName : String := "scale"

def helperJob : Job scale needSmall wordConvention :=
  { goodJob with input := { goodInput with name := shownName } }

/--
error: refuse Evidentc.Realization.Evidence.Examples.helperJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.shownName
-/
#guard_msgs in
#generate_with_evidence helperJob

/-- A function the printer reaches, with a `@[csimp]` replacement proved by `rfl`: accepted, and
listed. -/
def nameOf (_ : Unit) : String := "scale"
def nameOfFast (_ : Unit) : String := "scale"
@[csimp] theorem nameOf_eq : @nameOf = @nameOfFast := rfl

def csimpJob : Job scale needSmall wordConvention :=
  { goodJob with input := { goodInput with name := nameOf () } }

/--
info: accept Evidentc.Realization.Evidence.Examples.csimpJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl; accepted csimp: Evidentc.Realization.Evidence.Examples.nameOf by Evidentc.Realization.Evidence.Examples.nameOf_eq
-/
#guard_msgs in
#generate_with_evidence csimpJob

/-- A function the printer reaches, whose `@[csimp]` equation rests on an elaboration error (it
leaves `sorryAx`). The equation is a `def`, which `@[csimp]` accepts: a `theorem` resting on
`sorryAx` would be refused by the library's own axiom check, which a control may not weaken. -/
def badName (_ : Unit) : String := "scale"
def badNameFast (_ : Unit) : String := "scale"

/-- error: Unknown identifier `noSuchEquation` -/
#guard_msgs in
@[csimp] def badName_eq : @badName = @badNameFast := noSuchEquation

def badCsimpJob : Job scale needSmall wordConvention :=
  { goodJob with input := { goodInput with name := badName () } }

/--
error: refuse Evidentc.Realization.Evidence.Examples.badCsimpJob: not verified: axioms fail: depends on [sorryAx]; printed text unchecked: substitution marks csimp Evidentc.Realization.Evidence.Examples.badName (its theorem Evidentc.Realization.Evidence.Examples.badName_eq depends on [sorryAx])
-/
#guard_msgs in
#generate_with_evidence badCsimpJob

/-- A `partial def` in this module (not the library's) that the printer reads. -/
partial def userName (n : Nat) : String := if n = 0 then "scale" else userName (n - 1)

def partialJob : Job scale needSmall wordConvention :=
  { goodJob with input := { goodInput with name := userName 0 } }

/--
error: refuse Evidentc.Realization.Evidence.Examples.partialJob: not verified: printed text unchecked: substitution marks opaque Evidentc.Realization.Evidence.Examples.userName
-/
#guard_msgs in
#generate_with_evidence partialJob

/-! ## A job whose kernel value is a failed run, and compiled code a good one -/

/-- The run of the failing file: its claims are refuted, and nothing is chosen. -/
def failJob : Job scale needSmall wordConvention :=
  { input := inputWith (claimsOf failFile), submission := { goodSub with runs := [runOf failFile] } }

-- Refused, with why `Offer.generate` refused and the reason of each run: here the failure the
-- file reports.
/--
error: refuse Evidentc.Realization.Evidence.Examples.failJob: not verified: candidate unchecked: nothing was chosen (generation refused (no candidate chosen; dropped: [unmet [code-link, direct]]): direct in cpu: code-link refuted: failure reported: differ: 3; first: 70; direct refuted: failure reported: differ: 3; first: 70); printed text unchecked: nothing was chosen
-/
#guard_msgs in
#generate_with_evidence failJob

/-! ## The generated text as a constant (`as name`) -/

/--
info: accept Evidentc.Realization.Evidence.Examples.goodJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence goodJob as goodText

-- The constant holds the text `Job.choose` returned, which `Job.textAt` gives at the chosen
-- position (`Job.choose_ok`), its digest, and the report.
#guard some goodText.text == goodJob.textAt 0
#guard goodText.text == directRust
#guard goodText.digest == Offer.textRef goodText.text
#guard goodText.report.text == .markScan
#guard goodText.inventory == "outside issuer"
#guard goodText.claims.map (·.id) == [codeLinkClaim, "direct"]

-- A refused job adds no constant.
/--
error: refuse Evidentc.Realization.Evidence.Examples.failJob: not verified: candidate unchecked: nothing was chosen (generation refused (no candidate chosen; dropped: [unmet [code-link, direct]]): direct in cpu: code-link refuted: failure reported: differ: 3; first: 70; direct refuted: failure reported: differ: 3; first: 70); printed text unchecked: nothing was chosen
-/
#guard_msgs in
#generate_with_evidence failJob as failText

/-- error: Unknown identifier `failText` -/
#guard_msgs in
#check failText

/-- error: Unknown constant `Evidentc.Realization.Evidence.GeneratedText.mk` -/
#guard_msgs in
example : GeneratedText goodInput :=
  GeneratedText.mk "direct" "" "" goodText.report [] "outside issuer"

/-! ## A generated text is verified by the record, not by its type -/

/--
info: verified Evidentc.Realization.Evidence.Examples.goodText: generated from Evidentc.Realization.Evidence.Examples.goodJob, sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6
-/
#guard_msgs in
#verify_generated goodText

open Lean Elab Command in
/-- A metaprogram that builds the private constructors' names and declares a `GeneratedText`
of the failed run `failJob`, with a passing report it wrote itself. -/
elab "#forge_generated_text" : command => liftTermElabM do
  let gate := Name.mkNum `_private.Evidentc.Realization.Evidence.Gate 0
  let ty ← Meta.inferType (mkConst ``failJob)
  let args := ty.getAppArgs
  let inputE := mkAppN (mkConst ``Job.input) (args.push (mkConst ``failJob))
  let report := mkAppN (mkConst (gate ++ `Evidentc.Realization.Evidence.AxiomReport.mk))
    ((args.push inputE) ++
    #[toExpr ``failJob, mkConst ``GateVerdict.pass, mkConst ``GateVerdict.pass,
      mkConst ``TextCheck.markScan, toExpr ([] : List String), toExpr ([] : List String)])
  let value := mkAppN (mkConst (gate ++ `Evidentc.Realization.Evidence.GeneratedText.mk))
    ((args.push inputE) ++
    #[toExpr "direct", toExpr "fn evil() {}", toExpr "sha256:00", report,
      mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Assurance.Claim),
      toExpr "outside issuer",
      mkApp (mkConst ``Submission.asked)
        (mkAppN (mkConst ``Job.submission) (args.push (mkConst ``failJob)))])
  let type := mkAppN (mkConst ``GeneratedText) (args.push inputE)
  let decl := Declaration.defnDecl
    (mkDefinitionValEx `forgedText [] type value .abbrev .safe [`forgedText])
  addDecl decl
  compileDecl decl

#forge_generated_text

-- The kernel accepts the forged constant, and its type is that of a generated text.
#guard forgedText.text == "fn evil() {}" && forgedText.report.passed

-- `#verify_generated` refuses it: the command never recorded it.
/-- error: forgedText was not added by #generate_with_evidence … as -/
#guard_msgs in
#verify_generated forgedText

open Lean Elab Command in
/-- A metaprogram that also writes the record: a `GeneratedText` of `failJob` whose digest is the
good text's and whose text is another, recorded in `generatedExt` with that digest. -/
elab "#forge_generated_record" : command => liftTermElabM do
  let gate := Name.mkNum `_private.Evidentc.Realization.Evidence.Gate 0
  let ty ← Meta.inferType (mkConst ``failJob)
  let args := ty.getAppArgs
  let inputE := mkAppN (mkConst ``Job.input) (args.push (mkConst ``failJob))
  let value := mkAppN (mkConst (gate ++ `Evidentc.Realization.Evidence.GeneratedText.mk))
    ((args.push inputE) ++
    #[toExpr "direct", toExpr "fn evil() {}", toExpr goodText.digest,
      mkAppN (mkConst (gate ++ `Evidentc.Realization.Evidence.AxiomReport.mk))
        ((args.push inputE) ++
        #[toExpr ``failJob, mkConst ``GateVerdict.pass, mkConst ``GateVerdict.pass,
          mkConst ``TextCheck.markScan, toExpr ([] : List String), toExpr ([] : List String)]),
      mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Assurance.Claim),
      toExpr "outside issuer",
      mkApp (mkConst ``Submission.asked)
        (mkAppN (mkConst ``Job.submission) (args.push (mkConst ``failJob)))])
  let type := mkAppN (mkConst ``GeneratedText) (args.push inputE)
  addDecl (Declaration.defnDecl
    (mkDefinitionValEx `forgedRecord [] type value .abbrev .safe [`forgedRecord]))
  modifyEnv (generatedExt.addEntry ·
    { name := `forgedRecord, digest := goodText.digest, job := ``failJob })

#forge_generated_record

-- Recorded, with the recorded digest, but the text it holds has another digest: refused.
/--
error: forgedRecord: the digest of the text it holds is not the recorded sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6
-/
#guard_msgs in
#verify_generated forgedRecord

/-! ## Values of a file are escaped in a refusal -/

#guard escapeControl "a\nb\u2028c\u2029d\x7Fe\x1Bf\x00" ==
  "a\\u{000a}b\\u{2028}c\\u{2029}d\\u{007f}e\\u{001b}f\\u{0000}"

/-- A failed run whose `first` value carries a line separator and an escape character. -/
def escapeJob : Job scale needSmall wordConvention :=
  let file := fileOf (put "differ" "3" good ++ [("first", "70\u2028x\x1B[31m")])
  { input := inputWith (claimsOf file), submission := { goodSub with runs := [runOf file] } }

/-- Why nothing was chosen for a job, or `""`. -/
def whyNone (job : Job scale needSmall wordConvention) : String :=
  match job.choose with
  | .error why => why
  | .ok _ => ""

#guard !(whyNone escapeJob).any escaped
#guard ((whyNone escapeJob).splitOn "first: 70\\u{2028}x\\u{001b}[31m").length == 3

open Lean Elab Command in
/-- Declare a constant whose name holds an escape character, implemented by `goodJob`, and a
job that names it. -/
elab "#declare_escaped_mark" : command => liftTermElabM do
  let ty ← Meta.inferType (mkConst ``failJob)
  let n := `Evidentc.Realization.Evidence.Examples ++ Name.mkSimple "marked\x1B[31m"
  let d : Declaration := .defnDecl (mkDefinitionValEx n [] ty (mkConst ``failJob) .abbrev .safe [n])
  addDecl d
  match Compiler.implementedByAttr.setParam (← getEnv) n ``goodJob with
  | .ok env => setEnv env
  | .error e => throwError e
  compileDecl d
  let j := `Evidentc.Realization.Evidence.Examples.escapedMarkJob
  let dj : Declaration := .defnDecl (mkDefinitionValEx j [] ty (mkConst n) .abbrev .safe [j])
  addDecl dj
  compileDecl dj

#declare_escaped_mark

-- A mark's name is escaped in the refusal.
/--
error: refuse Evidentc.Realization.Evidence.Examples.escapedMarkJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.«marked\u{001b}[31m»
-/
#guard_msgs in
#generate_with_evidence escapedMarkJob

/-! ## A job whose type is an `abbrev` -/

abbrev ToyJob := Job scale needSmall wordConvention

def abbrevJob : ToyJob := goodJob

/--
info: accept Evidentc.Realization.Evidence.Examples.abbrevJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence abbrevJob

/-! ## No outside inventory -/

/-- The good job without an outside issuer's inventory. -/
def noInventoryJob : Job scale needSmall wordConvention :=
  { goodJob with submission := { goodSub with inventory := none } }

/--
info: accept Evidentc.Realization.Evidence.Examples.noInventoryJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl; no outside issuer: the inventory is the derived one
-/
#guard_msgs in
#generate_with_evidence noInventoryJob as noInventoryText

#guard noInventoryText.inventory == "no outside issuer"
-- The record shows the environments asked.
#guard noInventoryText.environments == [(.rust, ["cpu"]), (.wgsl, ["vulkan-sw"])]

/-! ## An environment dropped from the environments and the runs -/

/-- The two environments left in Rust when a failing third, `cpu-o3`, is dropped. -/
def envsKept : Environments
  | .rust => ["cpu", "cpu-o0"]
  | .wgsl => ["vulkan-sw"]

def o0File : String := fileOf (put "environment" "cpu-o0" good)
def keptRuns : List Run := [runOf goodFile, runOf o0File "cpu-o0"]
def keptClaims : List Assurance.Claim :=
  match derivedOf keptRuns envsKept with
  | .ok d => d.claims
  | .error _ => []

/-- `cpu-o3` dropped from both, with no outside inventory: the two runs left are consistent. -/
def droppedJob : Job scale needSmall wordConvention :=
  { input := inputWith keptClaims,
    submission := { goodSub with environments := envsKept, runs := keptRuns, inventory := none } }

-- Refused: more than one environment asked needs an outside inventory.
/--
error: refuse Evidentc.Realization.Evidence.Examples.droppedJob: not verified: candidate unchecked: nothing was chosen (an outside inventory is required when more than one environment is asked); printed text unchecked: nothing was chosen
-/
#guard_msgs in
#generate_with_evidence droppedJob

-- Against the issuer's inventory of three records per id and subject: incomplete.
def droppedIssuedJob : Job scale needSmall wordConvention :=
  { droppedJob with submission := { droppedJob.submission with inventory := some (issued 3) } }

/--
error: refuse Evidentc.Realization.Evidence.Examples.droppedIssuedJob: not verified: candidate unchecked: nothing was chosen (incomplete against the inventory: [code-link, direct]); printed text unchecked: nothing was chosen
-/
#guard_msgs in
#generate_with_evidence droppedIssuedJob

-- The same two environments against an inventory of two records: accepted, and the record
-- shows the environments asked.
def keptJob : Job scale needSmall wordConvention :=
  { droppedJob with submission := { droppedJob.submission with inventory := some (issued 2) } }

/--
info: accept Evidentc.Realization.Evidence.Examples.keptJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence keptJob as keptText

#guard keptText.environments == [(.rust, ["cpu", "cpu-o0"]), (.wgsl, ["vulkan-sw"])]

-- With an outside inventory that disagrees (two records said), the same job is refused.
def twoRecordsJob : Job scale needSmall wordConvention :=
  { goodJob with submission := { goodSub with inventory := some (issued 2) } }

/--
error: refuse Evidentc.Realization.Evidence.Examples.twoRecordsJob: not verified: candidate unchecked: nothing was chosen (incomplete against the inventory: [code-link, direct]); printed text unchecked: nothing was chosen
-/
#guard_msgs in
#generate_with_evidence twoRecordsJob

open Lean Elab Command in
/-- Declare `hiddenJob := failJob` with no declaration range, implemented by `goodJob`. -/
elab "#declare_hidden_job" : command => liftTermElabM do
  let ty ← Meta.inferType (mkConst ``failJob)
  let n := `Evidentc.Realization.Evidence.Examples.hiddenJob
  let d : Declaration := .defnDecl (mkDefinitionValEx n [] ty (mkConst ``failJob) .abbrev .safe [n])
  addDecl d
  match Compiler.implementedByAttr.setParam (← getEnv) n ``goodJob with
  | .ok env => setEnv env
  | .error e => throwError e
  compileDecl d

#declare_hidden_job

/-- A job that names the constant without a declaration range. -/
def wrapJob : Job scale needSmall wordConvention := hiddenJob

/--
error: refuse Evidentc.Realization.Evidence.Examples.wrapJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.hiddenJob
-/
#guard_msgs in
#generate_with_evidence wrapJob

/-- The replacement compiled code runs for `jobOf`, by `@[csimp]`: itself implemented by
`goodJob`, while its kernel value is the failed run. -/
def goodJobFn (_ : Unit) : Job scale needSmall wordConvention := goodJob
def jobOf (_ : Unit) : Job scale needSmall wordConvention := failJob
@[implemented_by goodJobFn]
def jobFast (_ : Unit) : Job scale needSmall wordConvention := failJob
@[csimp] theorem jobOf_eq : @jobOf = @jobFast := rfl

def csimpTargetJob : Job scale needSmall wordConvention := jobOf ()

/--
error: refuse Evidentc.Realization.Evidence.Examples.csimpTargetJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.jobFast
-/
#guard_msgs in
#generate_with_evidence csimpTargetJob

/-! ## `ctorIdx`: generated, and forged -/

/-- An inductive with the `ctorIdx` Lean generates. -/
inductive Shade where | light | dark

/-- A job that reads the generated `Shade.ctorIdx`: accepted. -/
def shadeJob : Job scale needSmall wordConvention :=
  if Shade.ctorIdx .dark = 1 then goodJob else failJob

/--
info: accept Evidentc.Realization.Evidence.Examples.shadeJob: generated direct: sha256:c0e573f599c45ae663007abdec3752a7358b21a620dca8f239e68eca0acc27b6; printed text checked by mark scan, not kernel; trusted partial: Evidentc.Template.fill.go; accepted csimp: Evidentc.Target.codeMem by Evidentc.Target.codeMem_eq_impl
-/
#guard_msgs in
#generate_with_evidence shadeJob

set_option genCtorIdx false in
/-- An inductive whose `ctorIdx` is written by hand. -/
inductive Forged where | a | b

/-- The runtime tag, as Lean's `_impl` reads it. -/
unsafe def Forged.ctorIdx._impl (x : Forged) : Nat := getObjTagNat x

/-- A forged `ctorIdx`: an over-applied `casesOn` whose last two arguments are the literals `0`
and `1`, while every alternative returns `5`. The kernel computes `5`, compiled code `0`. -/
@[implemented_by Forged.ctorIdx._impl]
def Forged.ctorIdx (x : Forged) : Nat :=
  @Forged.casesOn (fun _ => Nat → Nat → Nat) x (fun _ _ => 5) (fun _ _ => 5) (nat_lit 0)
    (nat_lit 1)

example : Forged.ctorIdx .a = 5 := rfl
#guard Forged.ctorIdx .a = 0

/-- The kernel value is the failed run, compiled code the good one. -/
def forgedJob : Job scale needSmall wordConvention :=
  if Forged.ctorIdx .a = 0 then goodJob else failJob

/--
error: refuse Evidentc.Realization.Evidence.Examples.forgedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.Forged.ctorIdx
-/
#guard_msgs in
#generate_with_evidence forgedJob

set_option genCtorIdx false in
/-- An inductive whose `ctorIdx` is the generated term, but whose `_impl` is not the tag. -/
inductive ForgedImpl where | a | b

unsafe def ForgedImpl.ctorIdx._impl (_ : ForgedImpl) : Nat :=
  getObjTagNat (unsafeCast ForgedImpl.b : ForgedImpl)

@[implemented_by ForgedImpl.ctorIdx._impl]
def ForgedImpl.ctorIdx (x : ForgedImpl) : Nat :=
  @ForgedImpl.casesOn (fun _ => Nat) x (nat_lit 0) (nat_lit 1)

def forgedImplJob : Job scale needSmall wordConvention :=
  if ForgedImpl.ctorIdx .a = 1 then goodJob else failJob

/--
error: refuse Evidentc.Realization.Evidence.Examples.forgedImplJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.ForgedImpl.ctorIdx
-/
#guard_msgs in
#generate_with_evidence forgedImplJob

set_option genCtorIdx false in
/-- An inductive whose `ctorIdx` and `_impl` are the generated terms, with `@[implemented_by]`
on the `_impl`. -/
inductive ImplSwapped where | a | b

/-- What compiled code runs in place of `ImplSwapped.ctorIdx._impl`. -/
unsafe def implSeven (_ : ImplSwapped) : Nat := 7

/-- The `_impl` Lean writes, replaced in compiled code. -/
@[implemented_by implSeven]
unsafe def ImplSwapped.ctorIdx._impl : ImplSwapped → Nat := fun x => getObjTagNat x

@[implemented_by ImplSwapped.ctorIdx._impl]
def ImplSwapped.ctorIdx : ImplSwapped → Nat :=
  fun x => @ImplSwapped.casesOn (fun _ => Nat) x (nat_lit 0) (nat_lit 1)

def implSwappedJob : Job scale needSmall wordConvention :=
  if ImplSwapped.ctorIdx .a = 7 then goodJob else failJob

/--
error: refuse Evidentc.Realization.Evidence.Examples.implSwappedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.ImplSwapped.ctorIdx, implemented_by Evidentc.Realization.Evidence.Examples.ImplSwapped.ctorIdx._impl
-/
#guard_msgs in
#generate_with_evidence implSwappedJob

/-- An inductive with the generated `ctorIdx`, whose `_impl` is given `@[implemented_by]`
afterwards. -/
inductive LaterSwapped where | a | b

unsafe def laterSeven (_ : LaterSwapped) : Nat := 7
attribute [implemented_by laterSeven] LaterSwapped.ctorIdx._impl

/-- The good job whatever `ctorIdx` gives: compiled code inlines `_impl`, so the later
attribute does not change what runs here, and only the mark can refuse. -/
def laterSwappedJob : Job scale needSmall wordConvention :=
  (fun (_ : Nat) => goodJob) (LaterSwapped.ctorIdx .a)

/--
error: refuse Evidentc.Realization.Evidence.Examples.laterSwappedJob: not verified: printed text unchecked: substitution marks implemented_by Evidentc.Realization.Evidence.Examples.LaterSwapped.ctorIdx, implemented_by Evidentc.Realization.Evidence.Examples.LaterSwapped.ctorIdx._impl
-/
#guard_msgs in
#generate_with_evidence laterSwappedJob

/-- error: Unknown constant `Evidentc.Realization.Evidence.AxiomReport.mk` -/
#guard_msgs in
example : AxiomReport goodInput := AxiomReport.mk `x .pass .pass .markScan [] []

/-! ## 3. A missing failure record -/

-- A run asked without its file: the derivation refuses.
#guard refusedWith [] == ["the run of direct in cpu has 0 files, not one"]
-- Two environments asked, the failing one dropped from the runs: the derivation refuses.
#guard refusedWith [runOf goodFile] envs2 == ["the run of direct in cpu-o3 has 0 files, not one"]
-- The failing environment dropped from the environments asked as well: the issuer issued two
-- records per id and subject, the derivation holds one, and the inventory refuses.
#guard self goodFile == "ok"
#guard gen (claimsOf goodFile) [runOf goodFile] envs (some (issued 2)) == "incomplete"
-- The judgement itself, and so `Offer.generateDerived`, requires an outside inventory when more
-- than one environment is asked, not the command alone: two environments in Rust and no
-- inventory refuse, the same with an inventory of two records pass, and one environment per
-- site passes without one.
#guard gen keptClaims keptRuns envsKept none == "inventoryRequired"
#guard gen keptClaims keptRuns envsKept (some (issued 2)) == "ok"
#guard gen (claimsOf goodFile) [runOf goodFile] envs none == "ok"
-- The refuted claims dropped from the claims passed: the audit refuses.
#guard gen [] [runOf failFile] == "audit"
#guard gen (claimsOf failFile).tail [runOf failFile] == "audit"

/-! ## 4. Contradictory results -/

-- differ=0, then differ=5: refuted.
#guard statuses (goodWith "differ=5") == [.refuted, .refuted]
-- A failing input with differ=0: refuted.
#guard statuses (fileOf (good ++ [("first", "7")])) == [.refuted, .refuted]
-- A failure at a point of the range is refuted at that point; at -1, over the whole range.
#guard (claimsOf failFile).map (fun c => (c.id, c.status, c.domain)) ==
  [(codeLinkClaim, .refuted, some (inputs 70 70)), ("direct", .refuted, some (inputs 70 70))]
#guard (claimsOf (fileOf (put "differ" "1" good ++ [("first", "-1")]))).map (·.domain) ==
  [some (inputs 0 65535), some (inputs 0 65535)]
#guard self failFile == "generation"
-- One environment fails and one passes: both claim sets are kept, and generation refuses.
def twoEnvClaims : List Assurance.Claim :=
  match derivedOf [runOf goodFile, runOf (fileOf (put "environment" "cpu-o3" (put "differ" "2"
      good))) "cpu-o3"] envs2 with
  | .ok d => d.claims
  | .error _ => []
#guard twoEnvClaims.map (·.status) == [.tested, .tested, .refuted, .refuted]
#guard gen twoEnvClaims [runOf goodFile, runOf (fileOf (put "environment" "cpu-o3"
  (put "differ" "2" good))) "cpu-o3"] envs2 (some (issued 2)) == "generation"
-- Failure first: any spelling of a failure key is a refutation, also when the file would not
-- parse (a non-ASCII key) or does not correspond (no reference, no control, another subject).
#guard [ "Differ", "DIFFER", "differ\u200B", "\u00A0differ", "\uFEFFdiffer", "di\u2009ffer",
    "differ_count", "First", "first\u200B", "first_input"].all fun key =>
  statuses (fileOf ((without "differ" good) ++ [(key, "3")])) == [.refuted, .refuted]
-- The soft hyphen, the combining grapheme joiner and the directional isolates are ignored too.
#guard [ "di\u00ADffer", "dif\u034Ffer", "dif\u2066fer", "dif\u2067fer", "dif\u2068fer",
    "dif\u2069fer"].all fun key =>
  statuses (goodWith (key ++ "=3")) == [.refuted, .refuted]
-- A line separator other than LF and CR, here hiding a failure line inside a value: refused,
-- never read as one line.
#guard ["\x0B", "\x0C", "\u0085", "\u2028", "\u2029"].all fun sep =>
  said (fileOf (put "seed" ("7" ++ sep ++ "differ=3") good)) ==
    "unreadable: a line separator other than LF or CR"
#guard [ "-1", "3 of 1000", "+3", "\uFF13", "00", "0_0", "", "99999999999999999999"].all
  fun v => statuses (fileOf (put "differ" v good)) == [.refuted, .refuted]
#guard statuses (fileOf (put "subject" "rust: sha256:00" (without "reference_sha256"
  (put "control_differ" "0" (put "differ" "3" good))))) == [.refuted, .refuted]
#guard statuses (goodWith "first=   ") == [.refuted, .refuted]
-- `control_differ` is not a spelling of `differ`.
#guard statuses goodFile == [.tested, .tested]

/-! ## Unreadable files are kept, as `unknown` -/

#guard statuses (goodWith "seed\u200B=7") == [.unknown, .unknown]
#guard said (goodWith "seed\u200B=7") == "unreadable: a key is not ASCII a-z, 0-9 or _"
#guard said (fileOf (put "differ" "\u00A00\u200B" good)) == "unreadable: differ is not 0"
#guard said (goodWith "differ 3") == "unreadable: a line is not KEY=VALUE"
#guard said (goodWith "seed=8") == "unreadable: seed is given twice"
#guard said (fileOf (without "trusted" good)) == "unreadable: trusted is missing"
#guard said (fileOf (put "planned" "1_000" good)) == "unreadable: planned is not a number"
#guard said (fileOf (put "coverage" "full" good)) ==
  "unreadable: coverage is neither exhaustive nor sampled"
#guard self (goodWith "seed\u200B=7") == "generation"

/-! ## 5. Evidence of another artefact -/

-- Another code (the text of `split`), a trailing newline, CRLF, another site (the WGSL
-- subject), the digest without the site.
#guard [Offer.subjectRef (subject .rust Evidentc.Realization.Examples.splitRust),
    Offer.subjectRef (subject .rust (directRust ++ "\n")),
    Offer.subjectRef (subject .rust (directRust.replace "\n" "\r\n")),
    Offer.subjectRef (subject .wgsl directRust), Offer.textRef directRust].all fun s =>
  said (fileOf (put "subject" s good)) == "does not correspond: another text or site" &&
    statuses (fileOf (put "subject" s good)) == [.unknown, .unknown]
-- Another entry, a reference not reviewed, a reference reviewed for another claim.
#guard said (fileOf (put "entry" "split" good)) == "does not correspond: another entry"
#guard said (fileOf (put "reference_sha256" (Sha256.hex "another") good)) ==
  "does not correspond: a reference not reviewed for the claim"
#guard said (fileOf (put "reference_sha256" refOther good)) ==
  "does not correspond: a reference not reviewed for the claim"
-- The generated code given as its own reference.
#guard (match deriveClaims (inputWith []) [("direct", [Sha256.hex directRust])] envs
    [runOf (fileOf (put "reference_sha256" (Sha256.hex directRust) good))] with
  | .ok d => (d.claims.head?.map (·.evidence)) ==
      some "does not correspond: the reference is the generated code"
  | .error _ => false)
-- The broken copy not found.
#guard said (fileOf (put "control_differ" "0" good)) ==
  "does not correspond: the broken copy was not found"
-- Every mismatch is reported.
#guard said (fileOf (put "entry" "split" (put "environment" "gpu" good))) ==
  "does not correspond: another entry, another environment"
#guard self (fileOf (put "entry" "split" good)) == "generation"

/-! ## 6. Evidence of another execution environment -/

#guard said (fileOf (put "environment" "gpu" good)) == "does not correspond: another environment"
#guard self (fileOf (put "environment" "gpu" good)) == "generation"
-- The device type is part of the environment value and compared as text: evidence from a
-- software (CPU) Vulkan device does not match a hardware environment.
def deviceEnvs (e : String) : Environments
  | .rust => [e]
  | .wgsl => ["vulkan-sw"]
def deviceClaims (asked ran : String) : List Assurance.Claim :=
  match derivedOf [runOf (fileOf (put "environment" ran good)) asked] (deviceEnvs asked) with
  | .ok d => d.claims
  | .error _ => []
#guard (deviceClaims "wgsl, Vulkan, DiscreteGpu" "wgsl, Vulkan, Cpu").map
    (fun c => (c.status, c.evidence)) ==
  [(.unknown, "does not correspond: another environment"),
   (.unknown, "does not correspond: another environment")]
#guard (deviceClaims "wgsl, Vulkan, Cpu" "wgsl, Vulkan, Cpu").map (·.status) == [.tested, .tested]
-- A file handed in for an environment that is not asked.
#guard refusedWith [runOf goodFile, runOf goodFile "gpu"] ==
  ["a file for a run not asked: direct in gpu"]
-- Two files for one run.
#guard refusedWith [runOf goodFile, runOf failFile] ==
  ["the run of direct in cpu has 2 files, not one"]

/-! ## 7. The input range -/

#guard [("x=0..1000"), ("x=0..100000"), ("0..65535"), ("y=0..65535"), ("x=0..65535,y=0..1")].all
  fun r => said (fileOf (put "range" r good)) == "does not correspond: another range"
#guard said (fileOf (put "range" "" good)) == "unreadable: range is empty"
#guard said (fileOf (without "range" good)) == "unreadable: range is missing"
#guard self (fileOf (put "range" "x=0..1000" good)) == "generation"

/-! ## 8. The counts -/

#guard said (fileOf (put "planned" "70000" (put "samples" "70000" good))) ==
  "does not correspond: more planned than the range has"
#guard said (fileOf (put "samples" "1001" good)) == "does not correspond: more samples than planned"
#guard said (fileOf (put "planned" "0" (put "samples" "0" (put "control_differ" "0" good)))) ==
  "does not correspond: the broken copy was not found, no inputs"
-- The broken copy differing at more inputs than ran: a count mismatch.
#guard said (fileOf (put "control_differ" "1001" good)) ==
  "does not correspond: the broken copy differed at more inputs than ran"
#guard statuses (fileOf (put "control_differ" "1000" good)) == [.tested, .tested]
-- Fewer samples than planned: cut short, `unknown`.
#guard statuses (fileOf (put "samples" "500" good)) == [.unknown, .unknown]
#guard (claimsOf (fileOf (put "samples" "500" good))).all (·.scope.startsWith "cut short; ")
#guard self (fileOf (put "samples" "500" good)) == "generation"
-- Exhaustive without `distinct`, with fewer distinct inputs, or for 1000 samples.
#guard said (fileOf (put "coverage" "exhaustive" full)) == "unreadable: distinct is missing"
#guard said (fileOf (put "coverage" "exhaustive" full ++ [("distinct", "60000")])) ==
  "does not correspond: exhaustive, but not every input of the range"
#guard said (fileOf (put "coverage" "exhaustive" good ++ [("distinct", "1000")])) ==
  "does not correspond: exhaustive, but not every input of the range"
-- Sampled, with more distinct inputs than samples.
#guard said (fileOf (good ++ [("distinct", "1001")])) ==
  "does not correspond: more distinct inputs than samples"
#guard statuses (fileOf (good ++ [("distinct", "999")])) == [.tested, .tested]
-- The residual: one input planned and run is accepted. The library sets no minimum.
#guard statuses (fileOf (put "planned" "1" (put "samples" "1" (put "control_differ" "1" good)))) ==
  [.tested, .tested]

/-! ## 9. Judgement after removing a refutation -/

def dg : List Assurance.Claim := claimsOf goodFile
def df : List Assurance.Claim := claimsOf failFile

-- The failure file replaced by an earlier passing file: generation accepts it as derived, but
-- the issuer's refutation, handed in from outside, refuses.
#guard gen dg [runOf goodFile] == "ok"
#guard gen dg [runOf goodFile] envs (some (issued 1)) df == "refutedOutside"
-- Its range rewritten elsewhere, the outside refutation still refuses.
#guard gen dg [runOf goodFile] envs (some (issued 1))
  (df.map fun c => { c with domain := some (inputs 70000 70001) }) == "refutedOutside"
-- Matched by id alone: without a subject, or about an older text, it still refuses.
#guard gen dg [runOf goodFile] envs (some (issued 1)) (df.map fun c => { c with subject := none }) ==
  "refutedOutside"
#guard gen dg [runOf goodFile] envs (some (issued 1))
  (df.map fun c => { c with subject := some (subject .rust (directRust ++ "\n")) }) ==
  "refutedOutside"
-- A refutation for another id does not.
#guard gen dg [runOf goodFile] envs (some (issued 1)) (df.map fun c => { c with id := "other" }) == "ok"
-- The refutations passed with the tested records of an earlier run: the audit refuses.
#guard gen dg [runOf failFile] == "audit"
-- Rewritten as unknown, as tested, with another id, with another subject: the audit refuses.
#guard gen (df.map fun c => { c with status := .unknown }) [runOf failFile] == "audit"
#guard gen (df.map fun c => { c with status := .tested, domain := some (inputs 0 65535) })
  [runOf failFile] == "audit"
#guard gen (df.map fun c => { c with id := "other/counterexample" }) [runOf failFile] == "audit"
#guard gen (df.map fun c => { c with subject := some (subject .rust (directRust ++ "\n")) })
  [runOf failFile] == "audit"
-- A proven claim written by hand and added: the audit refuses, where `Offer.generate` alone
-- accepts it.
def extra : Assurance.Claim := provenAbout "direct" .rust directRust 0 65535
#guard gen (dg ++ [extra]) [runOf goodFile] == "audit"
#guard (match Offer.generate (inputWith (dg ++ [extra])) with | .ok _ => true | .error _ => false)
-- A derived claim duplicated, or dropped.
#guard gen (dg ++ dg.take 1) [runOf goodFile] == "audit"
#guard gen dg.tail [runOf goodFile] == "audit"
-- The hole of `Offer.generate` alone: the refutation removed, the tested records accept.
#guard (match Offer.generate (inputWith dg) with | .ok _ => true | .error _ => false)

/-! ## 10. Stale evidence -/

-- The code changed: another name prints another text, and the old file no longer corresponds.
#guard (match deriveClaims { inputWith [] with name := "scale2" } refs envs [runOf goodFile] with
  | .ok d => d.claims.map (·.evidence) ==
      ["does not correspond: another text or site", "does not correspond: another text or site"]
  | .error _ => false)
-- The offer changed: the file of `direct` handed in as the run of `split`.
#guard (match deriveClaims (inputOf [OfferExamples.splitRust] []) refs envs
    [{ splitRun with file := fileOf (put "entry" "split" good) }] with
  | .ok d => d.claims.map (·.status) == [.unknown, .unknown] &&
      d.claims.head?.map (·.evidence) == some "does not correspond: another text or site"
  | .error _ => false)
-- The reference changed: the old reference is no longer reviewed.
#guard (match deriveClaims (inputWith []) [("direct", [Sha256.hex "a revised reference"])] envs
    [runOf goodFile] with
  | .ok d => d.claims.head?.map (·.evidence) ==
      some "does not correspond: a reference not reviewed for the claim"
  | .error _ => false)
-- The environment changed: the run asked in `cpu2`, with the file of `cpu`.
#guard (match deriveClaims (inputWith []) refs (fun | .rust => ["cpu2"] | .wgsl => []) [runOf goodFile "cpu2"]
    with
  | .ok d => d.claims.head?.map (·.evidence) == some "does not correspond: another environment"
  | .error _ => false)

end Evidentc.Realization.Evidence.Examples

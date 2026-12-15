import Lean.Data.Json
import Evidentc.Claim

/-!
# Manifest claims with a target and a layer, and the assurance report

A claim in a manifest that covers several targets (for example that of `tests/generation`)
also records:

* its target (`Target`): `rust`, `wesl`, or `shared` for a claim that is about neither
  target alone (the model, or an IR that both targets are lowered from);
* its layer (`Layer`), the step of the pipeline that it is about: `model`, `lowering`
  (model to IR or target AST), `printing` (AST to text, and what a compiler or validator
  accepts of that text), `linking` (the text combined with other code: a WESL package
  link, a caller compiled against an API) or `execution` (what the compiled code computes,
  and the semantics assumed for it);
* its further independent supports (`further_supports`, optional), each with a status,
  evidence and scope. The claim's own status, evidence and scope are its first support,
  so a claim is the conclusion `Evident.Verification.Assurance.Conclusion` with these supports
  (`ManifestClaim.conclusion`). A manifest claim rests on no named assumption.

The assurance report (`report`) reads such manifests and counts the supports by status for
each kernel (manifest), target and layer: a claim with two supports is counted twice. It
lists every claim with the statuses of its supports, and lists apart every claim with a
refuted support: by `Evident.Verification.Assurance.not_satisfied_of_refuted`, such a claim meets no
requirement, whatever its other supports.

A claim without a target or a layer, or with a value that is not one of the above, is an
error, not skipped. The counts are checked by the `#guard` fixtures below; nothing about
the report is proven.
-/

namespace Evidentc.Report

open Evident.Verification.Assurance (Support Conclusion)

inductive Target where
  | shared
  | rust
  | wesl
  deriving DecidableEq, Repr

def Target.text : Target → String
  | .shared => "shared"
  | .rust => "rust"
  | .wesl => "wesl"

def Target.all : List Target := [.shared, .rust, .wesl]

def Target.parse (s : String) : Option Target := Target.all.find? (·.text == s)

inductive Layer where
  | model
  | lowering
  | printing
  | linking
  | execution
  deriving DecidableEq, Repr

def Layer.text : Layer → String
  | .model => "model"
  | .lowering => "lowering"
  | .printing => "printing"
  | .linking => "linking"
  | .execution => "execution"

def Layer.all : List Layer := [.model, .lowering, .printing, .linking, .execution]

def Layer.parse (s : String) : Option Layer := Layer.all.find? (·.text == s)

def statuses : List Status :=
  [.proven, .tested, .assumed, .unknown, .refuted]

def parseStatus (s : String) : Option Status := statuses.find? (Status.text · == s)

/-- A claim of a manifest with its target, layer and further supports. -/
structure ManifestClaim where
  claim : Claim
  target : Target
  layer : Layer
  further : List Support := []

def supportJson (s : Support) : String :=
  Json.inlineObject [("status", Json.str (Status.text s.status)), ("evidence", Json.str s.evidence),
    ("scope", Json.str s.scope)]

/-- One claim as an inline JSON object with the keys `claim`, `target`, `layer`, `status`,
`evidence`, `scope` and, when it has further supports, `further_supports`. -/
def ManifestClaim.json (c : ManifestClaim) : String :=
  Json.inlineObject ([("claim", Json.str c.claim.id), ("target", Json.str c.target.text),
    ("layer", Json.str c.layer.text), ("status", Json.str c.claim.status.text),
    ("evidence", Json.str c.claim.evidence), ("scope", Json.str c.claim.scope)] ++
    if c.further.isEmpty then [] else
      [("further_supports", "[" ++ ", ".intercalate (c.further.map supportJson) ++ "]")])

/-- The claim as a conclusion: its own support, then its further supports. -/
def ManifestClaim.conclusion (c : ManifestClaim) : Conclusion :=
  ⟨c.claim.id, ⟨c.claim.status, c.claim.evidence, c.claim.scope, []⟩ :: c.further⟩

/-- Some support of the claim is refuted. -/
def ManifestClaim.refuted (c : ManifestClaim) : Bool :=
  c.conclusion.supports.any (·.status == .refuted)

/-! ## Placing claims -/

/-- The shared table of targets and layers: the claim ids of the table that the retired crate
evident-kernels had, and the ids that several manifests share, which the experiments and
`tests/generation` use.
An experiment places its other ids in its own table (`placeWith`). A claim is in the layer of
the last step of the pipeline that its scope or evidence covers; an assumption that the
semantics of a target AST agrees with the language is in the layer `execution`. An id that is
not listed has no placement: there is no default. -/
def place : String → Option (Target × Layer)
  | "step_injective" | "zero_fixed" | "nonzero_preserved" | "contract_output_nonzero"
  | "reference_vectors" | "reference_check_value" | "reference_matches_python"
  | "reference_matches_crc_hqx" | "mutants_change_only_model_layer"
  | "accepted_values_uniform" | "not_covered" => some (.shared, .model)
  | "ir_lowering_exact" | "program_matches_reference" => some (.shared, .lowering)
  | "rust_lowering_exact" | "rust_ast_denotes_model" | "rust_ast_denotes_program"
  | "lowering_exact_rust" => some (.rust, .lowering)
  | "wgsl_lowering_exact" | "wgsl_ast_denotes_model" | "wgsl_ast_denotes_program"
  | "lowering_exact_wesl" => some (.wesl, .lowering)
  | "rust_printer_faithful" | "rust_output_parses" | "printers_faithful_rust" =>
    some (.rust, .printing)
  | "wgsl_printer_faithful" | "wesl_output_validates" | "printers_faithful_wesl" =>
    some (.wesl, .printing)
  | "contract_input_enforced" => some (.rust, .linking)
  | "wesl_package_links" => some (.wesl, .linking)
  | "rust_semantics_faithful" | "period_full" | "cpu_matches_lean" | "cpu_step_matches_oracle"
  | "cpu_matches_reference" | "host_helper_compiles" | "generated_code_keeps_nonzero"
  | "oracle_tests_detect_mutants" | "rust_tests_detect_mutants" | "rust_f32_is_ieee_binary32"
  | "cpu_mutants" | "cpu_matches_vectors" | "signed_bits_assumed_rust" => some (.rust, .execution)
  | "wgsl_semantics_faithful" | "contract_input_wgsl_direct" | "gpu_matches_lean" | "gpu_values"
  | "gpu_values_other_platforms" | "wesl_tests_detect_mutants" | "wgsl_uniform_control_flow"
  | "wgsl_f32_is_ieee_binary32" | "gpu_values_unknown" | "signed_bits_assumed_wesl" =>
    some (.wesl, .execution)
  | "lean_runtime_assumed" => some (.shared, .execution)
  | _ => none

/-- The placement of `id` by `table`, the table of one manifest, or else by `place`. -/
def placeWith (table : String → Option (Target × Layer)) (id : String) :
    Option (Target × Layer) :=
  (table id).orElse fun _ => place id

/-- The ids of the claims of `cs` that neither `table` nor `place` places. -/
def unplaced (table : String → Option (Target × Layer)) (cs : List Claim) : List String :=
  (cs.filter fun c => (placeWith table c.id).isNone).map (·.id)

/-- Every claim of `cs` is placed, by `table` or by `place`. A manifest `#guard`s this, so
that an unplaced id stops the build. -/
def allPlaced (table : String → Option (Target × Layer)) (cs : List Claim) : Bool :=
  (unplaced table cs).isEmpty

/-- One build-profile claim as an inline JSON object with the keys `claim`, `target`, `layer`,
`status`, `build_profile`, `evidence` and `scope`, in this order. -/
def placedBuildProfileJson (c : BuildProfileClaim) (t : Target) (l : Layer) : String :=
  Json.inlineObject [("claim", Json.str c.id), ("target", Json.str t.text),
    ("layer", Json.str l.text), ("status", Json.str c.status.text),
    ("build_profile", Json.str c.buildProfile), ("evidence", Json.str c.evidence),
    ("scope", Json.str c.scope)]

/-- The claims, then the build-profile claims `ps`, as a multi-line JSON array at nesting depth
`depth`, one claim per line, each with its target and layer (`ManifestClaim.json`,
`placedBuildProfileJson`) from `table`, else from `place`. An error, naming the ids, if a claim
is placed by neither. -/
def placedClaimsJson (depth : Nat) (table : String → Option (Target × Layer)) (cs : List Claim)
    (ps : List BuildProfileClaim := []) : Except String String := do
  let missing := s!"no target and layer for the claims {unplaced table (withBuildProfiles cs ps)}"
  let ms ← cs.mapM fun c => match placeWith table c.id with
    | some (t, l) => pure (ManifestClaim.json ⟨c, t, l, []⟩)
    | none => throw missing
  let bs ← ps.mapM fun c => match placeWith table c.id with
    | some (t, l) => pure (placedBuildProfileJson c t l)
    | none => throw missing
  pure (Json.arrayLines depth (ms ++ bs))

/-! ## Reading manifests -/

def str (j : Lean.Json) (k : String) : Except String String := do
  match (← j.getObjVal? k) with
  | .str s => pure s
  | _ => throw s!"{k} is not a string"

def status (j : Lean.Json) : Except String Status := do
  let s ← str j "status"
  match parseStatus s with
  | some st => pure st
  | none => throw s!"unknown status {s}"

/-- The keys `claim`, `status`, `evidence` and `scope` of a claim object. -/
def parseClaim (j : Lean.Json) : Except String Claim :=
  return ⟨← str j "claim", ← status j, ← str j "evidence", ← str j "scope"⟩

/-- A support object, with the keys `status`, `evidence` and `scope`. -/
def parseSupport (j : Lean.Json) : Except String Support :=
  return ⟨← status j, ← str j "evidence", ← str j "scope", []⟩

/-- A claim object with a target, a layer and optional further supports. -/
def parseManifestClaim (j : Lean.Json) : Except String ManifestClaim := do
  let c ← parseClaim j
  let ctx (e : String) := s!"claim {c.id}: {e}"
  let t ← str j "target" |>.mapError ctx
  let l ← str j "layer" |>.mapError ctx
  let some target := Target.parse t | throw (ctx s!"unknown target {t}")
  let some layer := Layer.parse l | throw (ctx s!"unknown layer {l}")
  let further ← match j.getObjVal? "further_supports" with
    | .error _ => pure []
    | .ok (.arr ss) => (ss.toList.mapM parseSupport).mapError ctx
    | .ok _ => throw (ctx "further_supports is not an array")
  pure ⟨c, target, layer, further⟩

/-- The claims of a manifest (the array under `claims`). -/
def parseManifest (text : String) : Except String (List ManifestClaim) := do
  let j ← Lean.Json.parse text
  match (← j.getObjVal? "claims") with
  | .arr cs => cs.toList.mapM parseManifestClaim
  | _ => throw "claims is not an array"

/-! ## Counting -/

/-- The supports of `cs` with target `t` and layer `l`. -/
def supportsAt (cs : List ManifestClaim) (t : Target) (l : Layer) : List Support :=
  (cs.filter fun c => c.target == t && c.layer == l).flatMap (·.conclusion.supports)

/-- The number of supports with each status of `statuses`, in that order. -/
def countByStatus (ss : List Support) : List Nat :=
  statuses.map fun s => (ss.filter (·.status == s)).length

/-! ## The report -/

def row (cells : List String) : String := "| " ++ " | ".intercalate cells ++ " |"

def code (s : String) : String := "`" ++ s ++ "`"

/-- The rows of the count table of one kernel: every layer of `rust` and `wesl`, so that a
layer without a claim shows as a row of zeros, and the layers of `shared` that have a claim. -/
def countRows (cs : List ManifestClaim) : List String :=
  Target.all.flatMap fun t => Layer.all.filterMap fun l =>
    let ss := supportsAt cs t l
    if t == .shared && ss.isEmpty then none else
      let n := (cs.filter fun c => c.target == t && c.layer == l).length
      some (row ([t.text, l.text, toString n] ++ (countByStatus ss).map toString))

def claimRow (c : ManifestClaim) : String :=
  let ss := c.conclusion.supports.map (Status.text ·.status)
  row [code c.claim.id, c.target.text, c.layer.text,
    (if c.refuted then "**refuted support** " else "") ++ ", ".intercalate ss]

/-- The section of one kernel: the counts, then every claim. -/
def kernelSection (kernel : String) (cs : List ManifestClaim) : String :=
  let all := cs.flatMap (·.conclusion.supports)
  "\n".intercalate ([
    s!"## {code kernel}", "",
    s!"{cs.length} claims, {all.length} supports.", "",
    row (["Target", "Layer", "Claims"] ++ statuses.map Status.text),
    row (["---", "---", "---:"] ++ statuses.map fun _ => "---:")] ++
    countRows cs ++
    [row (["total", "", toString cs.length] ++ (countByStatus all).map toString), "",
    row ["Claim", "Target", "Layer", "Supports"], row ["---", "---", "---", "---"]] ++
    cs.map claimRow) ++ "\n"

/-- The report, in Markdown, of the manifests `ms` (each a kernel `<domain>/<model>` and its
claims), in the order of `ms`. -/
def report (title source : String) (ms : List (String × List ManifestClaim)) : String :=
  let refuted := ms.flatMap fun (k, cs) => (cs.filter (·.refuted)).map fun c => (k, c.claim.id)
  "\n".intercalate [
    s!"# {title}", "",
    s!"<!-- Generated from {source}; do not edit. -->", "",
    "Each claim of a manifest is a conclusion with one or more independent supports (its own status, evidence and scope, then its `further_supports`). The tables count supports, not claims: a claim with two supports is counted twice. The status of a support is the generator's record of its evidence, not a guarantee; the evidence and the scope of each support are in the manifest.",
    "",
    "Target `shared` marks a claim about neither target alone (the model, or an IR that both targets are lowered from). The layers are the steps of the pipeline: `model`, `lowering` (model to IR or target AST), `printing` (AST to text, and what a compiler or validator accepts of it), `linking` (the text combined with other code) and `execution` (what the compiled code computes, and the semantics assumed for it). Every layer of `rust` and `wesl` has a row, so a layer without a claim shows as zeros.",
    "",
    "## Claims with a refuted support", "",
    "A claim with a refuted support meets no requirement, whatever its other supports (`Evident.Verification.Assurance.not_satisfied_of_refuted`).",
    ""] ++ "\n" ++
  (if refuted.isEmpty then "None.\n" else
    "\n".intercalate (refuted.map fun (k, c) => s!"- **{code k}: {code c}**") ++ "\n") ++
  String.join (ms.map fun (k, cs) => "\n" ++ kernelSection k cs)

end Evidentc.Report

open Evidentc Evidentc.Report in
private def fixture : List ManifestClaim := [
  ⟨⟨"a", .proven, "", ""⟩, .shared, .model, []⟩,
  ⟨⟨"b", .tested, "", ""⟩, .rust, .execution, [⟨.tested, "", "", []⟩, ⟨.refuted, "", "", []⟩]⟩,
  ⟨⟨"c", .assumed, "", ""⟩, .rust, .execution, []⟩]

open Evidentc.Report in
#guard countByStatus (supportsAt fixture .rust .execution) = [0, 2, 1, 0, 1]
open Evidentc.Report in
#guard countByStatus (supportsAt fixture .shared .model) = [1, 0, 0, 0, 0]
open Evidentc.Report in
#guard countByStatus (supportsAt fixture .wesl .execution) = [0, 0, 0, 0, 0]
open Evidentc.Report in
#guard fixture.map (·.refuted) = [false, true, false]
open Evidentc.Report in
#guard (countRows fixture).length = 1 + 5 + 5
open Evidentc Evidentc.Report in
#guard (parseManifest ("{\"claims\": [" ++ ", ".intercalate (fixture.map ManifestClaim.json) ++ "]}")
    |>.toOption.map (·.map ManifestClaim.json)) == some (fixture.map ManifestClaim.json)
open Evidentc.Report in
#guard (parseManifest "{\"claims\": [{\"claim\": \"a\", \"status\": \"proven\", \"evidence\": \"\", \"scope\": \"\"}]}"
  |>.toOption.isNone)
open Evidentc.Report in
#guard (parseManifest "{\"claims\": [{\"claim\": \"a\", \"target\": \"gpu\", \"layer\": \"model\", \"status\": \"proven\", \"evidence\": \"\", \"scope\": \"\"}]}"
  |>.toOption.isNone)
open Evidentc.Report in
private def fixtureTable : String → Option (Target × Layer)
  | "a" => some (.shared, .model)
  | "gpu_values" => some (.shared, .execution)
  | _ => none

open Evidentc.Report in
#guard placeWith fixtureTable "gpu_values" == some (.shared, .execution)
open Evidentc.Report in
#guard placeWith fixtureTable "rust_output_parses" == some (.rust, .printing)
open Evidentc.Report in
#guard placeWith fixtureTable "b" == none
open Evidentc Evidentc.Report in
#guard unplaced fixtureTable [⟨"a", .proven, "", ""⟩, ⟨"b", .proven, "", ""⟩, ⟨"c", .proven, "", ""⟩] =
  ["b", "c"]
open Evidentc Evidentc.Report in
#guard !allPlaced fixtureTable [⟨"a", .proven, "", ""⟩, ⟨"b", .proven, "", ""⟩]
open Evidentc Evidentc.Report in
#guard (placedClaimsJson 1 fixtureTable [⟨"a", .proven, "", ""⟩, ⟨"b", .proven, "", ""⟩]).toOption.isNone
open Evidentc Evidentc.Report in
#guard (placedClaimsJson 1 fixtureTable [⟨"a", .proven, "e", "s"⟩, ⟨"gpu_values", .unknown, "", ""⟩]
    |>.toOption) == some (Json.arrayLines 1 [
      ManifestClaim.json ⟨⟨"a", .proven, "e", "s"⟩, .shared, .model, []⟩,
      ManifestClaim.json ⟨⟨"gpu_values", .unknown, "", ""⟩, .shared, .execution, []⟩])
open Evidentc Evidentc.Report in
#guard (placedClaimsJson 1 fixtureTable [⟨"a", .proven, "e", "s"⟩]
    [{ id := "a_release", buildProfile := "release", status := .tested, evidence := "", scope := "" }]
    |>.toOption).isNone
open Evidentc Evidentc.Report in
#guard (placedClaimsJson 1 (fun i => if i == "a_release" then some (.rust, .execution) else fixtureTable i)
    [⟨"a", .proven, "e", "s"⟩]
    [{ id := "a_release", buildProfile := "release", status := .refuted, evidence := "f", scope := "t" }]
    |>.toOption) == some (Json.arrayLines 1 [
      ManifestClaim.json ⟨⟨"a", .proven, "e", "s"⟩, .shared, .model, []⟩,
      "{\"claim\": \"a_release\", \"target\": \"rust\", \"layer\": \"execution\", \"status\": \"refuted\", \"build_profile\": \"release\", \"evidence\": \"f\", \"scope\": \"t\"}"])

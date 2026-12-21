import Evidentc
import Evidentc.GenerationRequest
import Reference
import Constructs

/-!
# The layout-readback fixture: A, the derivation of B, and the generator's item texts

Research code, not placed. Three artefacts are kept apart:

* `intent` (A): the logical Exports, written by hand. For each export its emitted name and its
  `Source`; per output target its role, visibility, `enforcedBy`, and, for a public emission,
  the public module path and the signature that a consumer uses.
* `derive` (B): the expected placement, derived from A by a minimal `Layout` (one rule per unit:
  the longest Lean-name prefix of the source; a path template per target; item overrides keyed
  by (name, target)), as a `GenerationRequest` of the product module.
* C, the placement observed in the files written: not here (see `run.py` and `readback/`).

The function bodies are printed by the real lowerings and printers: `Reference.xorshift32Rust`,
`Reference.xorshift32Wgsl`, `Constructs.ArrayState.*`, `Constructs.GuardedDiv.*`, through the
printers of `Evidentc.Target.Rust` and `Evidentc.Target.Wgsl`. The doc line of the step, the
function `xorshift32_next` and the function `gpu_seed_buffer` are copies of the templates of
`tests/generation/Main.lean` (an exe root, which cannot be imported); `run.py` checks that each
copy occurs verbatim in the output of `lake exe generate rust-api` and `rust-host`. The glue
`seed_words` is research text (simulated). Placement, module declarations and visibility are
research code: the real generator has none of them (its paths are fixed text of `generate.sh`,
the Rust printers always print `pub fn`, and `generate.sh` adds WESL `public` with sed).
-/

namespace LayoutReadback

open Evidentc Evidentc.GenerationRequest

inductive Tgt where
  | rs
  | wesl
  deriving Repr, BEq, DecidableEq

def Tgt.id : Tgt → String
  | .rs => "rs"
  | .wesl => "wesl"

inductive Vis where
  | pub
  | internal
  deriving Repr, BEq, DecidableEq

def Vis.id : Vis → String
  | .pub => "pub"
  | .internal => "internal"

/-- One emission of a logical export to one output target. `path` and `sig` are stated only for
public emissions: the module path a consumer names, and the signature (a Rust function type, or
for WESL the call shape `u32 N`, `array N` or `inplace N`). -/
structure Emission where
  target : Tgt
  role : Role := .api
  vis : Vis := .pub
  enforcedBy : List String := []
  path : Option String := none
  sig : String := ""

/-- A logical export (A). -/
structure Intent where
  name : String
  source : Source
  emissions : List Emission

/-- A: written by hand. -/
def intent : List Intent := [
  { name := "xorshift32_step", source := .decl `Reference.xorshift32, emissions := [
      { target := .rs, path := some "prng", sig := "fn(u32) -> u32" },
      { target := .wesl, path := some "prng", sig := "u32 1",
        enforcedBy := ["gpu_seed_buffer", "seed_words"] }] },
  { name := "xorshift32_next", source := .decl `Reference.step, emissions := [
      { target := .rs, path := some "prng",
        sig := "fn(core::num::NonZeroU32) -> core::num::NonZeroU32" }] },
  { name := "gpu_seed_buffer", source := .contractGlue `Reference.stepContract, emissions := [
      { target := .rs, path := some "prng::host",
        sig := "fn(&[core::num::NonZeroU32]) -> Vec<u32>" }] },
  { name := "seed_words", source := .contractGlue `Reference.stepContract, emissions := [
      { target := .rs, path := some "prng::host", sig := "fn(&[u32]) -> Option<Vec<u32>>" }] },
  { name := "array_state_next", source := .decl `Constructs.ArrayState.next, emissions := [
      { target := .rs, path := some "state", sig := "fn(u32, u32, u32, u32) -> [u32; 4]" },
      { target := .wesl, path := some "state", sig := "array 4" }] },
  { name := "array_state_advance", source := .decl `Constructs.ArrayState.next, emissions := [
      { target := .rs, vis := .internal },
      { target := .wesl, path := some "state", sig := "inplace 4" }] },
  { name := "guarded_div_rem", source := .decl `Constructs.GuardedDiv.divRem, emissions := [
      { target := .rs, vis := .internal },
      { target := .wesl, vis := .internal }] }]

/-- The files written by hand. -/
def handWritten : List String := ["Cargo.toml", "src/lib.rs", "src/api.rs"]

/-! ## The Layout and the derivation of B -/

structure Rule where
  pre : Lean.Name
  stem : String

structure Override where
  name : String
  target : Tgt
  path : String

structure Layout where
  rules : List Rule
  overrides : List Override
  /-- Whether the derivation copies A's visibility (`false`: everything public, variant I3). -/
  keepVis : Bool := true

def template : Tgt → String → String
  | .rs, s => s!"src/{s}.rs"
  | .wesl, s => s!"src/shaders/{s}.wesl"

def baseRules : List Rule :=
  [⟨`Reference, "prng"⟩, ⟨`Constructs.ArrayState, "state"⟩, ⟨`Constructs.GuardedDiv, "div"⟩]

def baseOverrides : List Override :=
  [⟨"gpu_seed_buffer", .rs, "src/prng/host.rs"⟩, ⟨"seed_words", .rs, "src/prng/host.rs"⟩]

/-- The Layout of a variant: `base`, or one input mutant fed to both the derivation and the
generator. -/
def layoutOf : String → Option Layout
  | "base" => some { rules := baseRules, overrides := baseOverrides }
  -- I1: one of the two overrides that send items to `src/prng/host.rs` forgotten.
  | "I1" => some { rules := baseRules, overrides := baseOverrides.filter (·.name != "seed_words") }
  -- I2: the rule of `Constructs.ArrayState` given the stem of another unit.
  | "I2" => some { rules := [⟨`Reference, "prng"⟩, ⟨`Constructs.ArrayState, "div"⟩,
      ⟨`Constructs.GuardedDiv, "div"⟩], overrides := baseOverrides }
  -- I3: visibility not carried through the derivation (and so not by the generator).
  | "I3" => some { rules := baseRules, overrides := baseOverrides, keepVis := false }
  -- Added after the pre-registration. I4: a wrong override of the internal Rust
  -- `guarded_div_rem` (a hand-written caller names its path). I5: a wrong override of the
  -- internal WESL `guarded_div_rem` (nothing names its path).
  | "I4" => some ⟨baseRules, baseOverrides ++ [⟨"guarded_div_rem", .rs, "src/prng.rs"⟩], true⟩
  | "I5" =>
    some ⟨baseRules, baseOverrides ++ [⟨"guarded_div_rem", .wesl, "src/shaders/prng.wesl"⟩], true⟩
  | _ => none

/-- One placed emission of B. -/
structure Placed where
  path : String
  target : Tgt
  name : String
  vis : Vis
  source : Source
  role : Role
  enforcedBy : List String

def unitOf (rules : List Rule) (n : Lean.Name) : Option Rule :=
  let ms := rules.filter (·.pre.isPrefixOf n)
  ms.foldl (fun acc r => match acc with
    | none => some r
    | some a => if r.pre.getNumParts > a.pre.getNumParts then some r else some a) none

/-- B as a list of placements, in the order of A, or the names that no rule places. -/
def place (l : Layout) (a : List Intent) : Except (List String) (List Placed) :=
  let rs := a.flatMap fun i => i.emissions.map fun e =>
    let ov := l.overrides.find? (fun o => o.name == i.name && o.target == e.target)
    let path := match ov with
      | some o => some o.path
      | none => (unitOf l.rules i.source.name).map (fun r => template e.target r.stem)
    let vis := if l.keepVis then e.vis else Vis.pub
    match path with
    | some p =>
      let pl : Placed := { path := p, target := e.target, name := i.name, vis := vis,
                           source := i.source, role := e.role, enforcedBy := e.enforcedBy }
      (.ok pl : Except String Placed)
    | none => .error i.name
  let bad := rs.filterMap fun | .error n => some n | .ok _ => none
  if bad.isEmpty then .ok (rs.filterMap fun | .ok p => some p | .error _ => none)
  else .error bad

/-- The distinct paths of a list of placements, in order of first appearance. -/
def pathsOf (ps : List Placed) : List String :=
  ps.foldl (fun acc p => if acc.contains p.path then acc else acc ++ [p.path]) []

/-- B as a product `GenerationRequest`: one file per path, with its exports, and the manifest
as a data file. -/
def requestOf (ps : List Placed) : GenerationRequest where
  generated := (pathsOf ps).map (fun path =>
      let here := ps.filter (fun p => p.path == path)
      let exps : List Export := here.map (fun p =>
        { name := p.name, source := p.source, role := p.role, enforcedBy := p.enforcedBy })
      ({ path := path, exports := exps } : File))
    ++ [({ path := "manifest.json" } : File)]
  handWritten := handWritten

/-! ## Item texts (the generator) -/

/-- Copy of `rustStepDocTemplate` of `tests/generation/Main.lean`, filled. -/
def stepDoc : String :=
  "/// One step of xorshift32 (13, 17, 5). Generated by takakazu; do not edit."

/-- Copy of the function `xorshift32_next` of `rustApiTemplate` of `tests/generation/Main.lean`,
filled with the contract's Rust types as `rustApiOf` fills it. -/
def nextText : String :=
  ("/// Next state. Requires a nonzero state; the result is nonzero.\n" ++
  "///\n/// The result type is justified by the Lean theorem `Reference.stepContract_sound`.\n" ++
  "pub fn xorshift32_next(state: $requires_type) -> $ensures_type {\n" ++
  "    let x = xorshift32_step(state.get());\n" ++
  "    debug_assert!(x != 0);\n" ++
  "    // SAFETY: Reference.stepContract_sound proves step x != 0 for every x != 0.\n" ++
  "    unsafe { $ensures_type::new_unchecked(x) }\n}")
    |>.replace "$requires_type" (ContractTarget.rustType Reference.stepContract.requires)
    |>.replace "$ensures_type" (ContractTarget.rustType Reference.stepContract.ensures)

/-- Copy of the function of `rustHostTemplate` of `tests/generation/Main.lean`, filled as
`rustHostOf` fills it. -/
def hostText : String :=
  ("/// Builds the seed buffer to upload for the WGSL `xorshift32_step`.\n" ++
  "///\n" ++
  "/// The WGSL function requires `$wesl_requires` for every state, but WGSL has no type\n" ++
  "/// that can express this. This function only accepts `$requires_type` seeds, so every word\n" ++
  "/// of the returned buffer satisfies `$wesl_requires` by the Rust type system. Build GPU\n" ++
  "/// seed buffers only through this function; a buffer written by other means bypasses\n" ++
  "/// the check.\n" ++
  "pub fn gpu_seed_buffer(seeds: &[$requires_type]) -> Vec<u32> {\n" ++
  "    seeds.iter().map(|s| s.get()).collect()\n}")
    |>.replace "$requires_type" (ContractTarget.rustType Reference.stepContract.requires)
    |>.replace "$wesl_requires" (ContractTarget.weslText Reference.stepContract.requires "state")

/-- Research glue (simulated): a second contract-glue item of `Reference.stepContract`. -/
def seedWordsText : String :=
  "/// The seed buffer for the WGSL `xorshift32_step` from raw words, or `None` if a word is 0.\n" ++
  "/// Research glue of the layout-readback fixture (not written by tests/generation).\n" ++
  "pub fn seed_words(words: &[u32]) -> Option<Vec<u32>> {\n" ++
  "    words.iter().map(|&w| NonZeroU32::new(w).map(|s| s.get())).collect()\n}"

/-- The printed item of an emission (doc lines, then the function as the real printer prints
it), and the `use` lines it needs. The Rust printers print `pub fn`, the WGSL printers `fn`. -/
def itemText : String → Tgt → Option (String × String × List String)
  | "xorshift32_step", .rs => some (stepDoc, Reference.xorshift32Rust.print, [])
  | "xorshift32_step", .wesl => some ("", Reference.xorshift32Wgsl.print, [])
  | "xorshift32_next", .rs => some ("", nextText, ["use core::num::NonZeroU32;"])
  | "gpu_seed_buffer", .rs => some ("", hostText, ["use core::num::NonZeroU32;"])
  | "seed_words", .rs => some ("", seedWordsText, ["use core::num::NonZeroU32;"])
  | "array_state_next", .rs => some ("", Constructs.ArrayState.nextRust.print, [])
  | "array_state_next", .wesl => some ("", Constructs.ArrayState.nextWgsl.print, [])
  | "array_state_advance", .rs => some ("", Constructs.ArrayState.advanceRust.print, [])
  | "array_state_advance", .wesl => some ("", Constructs.ArrayState.advanceWgsl.print, [])
  | "guarded_div_rem", .rs => some ("", Constructs.GuardedDiv.rust.print, [])
  | "guarded_div_rem", .wesl => some ("", Constructs.GuardedDiv.wgsl.print, [])
  | _, _ => none

/-- Visibility as a text step after printing (research; the real generator has none for Rust). -/
def withVis (t : Tgt) (v : Vis) (fn : String) : String :=
  match t, v with
  | .rs, .pub => fn
  | .rs, .internal => if fn.startsWith "pub fn " then "pub(crate) fn " ++ (fn.drop 7).toString else fn
  | .wesl, .pub => "public " ++ fn
  | .wesl, .internal => fn

/-! ## The product check of B, at build time -/

def baseB : List Placed := match layoutOf "base" >>= fun l => (place l intent).toOption with
  | some ps => ps
  | none => []

#guard baseB.length = 11
#guard pathsOf baseB = ["src/prng.rs", "src/shaders/prng.wesl", "src/prng/host.rs",
  "src/state.rs", "src/shaders/state.wesl", "src/div.rs", "src/shaders/div.wesl"]

/-- The tree that the derivation expects: its generated paths and the hand-written files. -/
def expectedTree (r : GenerationRequest) : List String := r.paths ++ r.handWritten

-- The product check of B against the Lean environment (`checkEnv`): no violation.
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let r := requestOf baseB
  let errs := checkEnv env (expectedTree r) r
  unless errs.isEmpty do throwError s!"B fails the product check: {reprStr errs}"

end LayoutReadback

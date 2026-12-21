import Evidentc.GenerationRequest

/-!
# Trial of per-target exports on a neutral fixture

The fixture has the shape of a downstream crate that a generator writes in two output targets,
Rust (`.rs`) and WESL (`.wesl`):

* the same contract-glue names (`seed_lo`, `seed_hi`) are emitted to both targets, as one
  logical export each (same name, same contract);
* one name has a different role per target (`seed_hi` is `api` in Rust and test-only in WESL;
  `step` is `api` in Rust and test-only in WESL);
* the WESL `step` is enforced by host-side Rust glue (`gpu_seed`, a buffer builder), across
  targets, with the same contract as the Rust `step`'s enforcer.

The trial fails to build unless every case gives exactly the expected list of violations
(`PREDICTION.md`).
-/

open Evidentc Evidentc.GenerationRequest

namespace Demo
def Rng.next : Nat := 1
def Rng.seedContract : Nat := 0
def Mix.steps : Nat := 2
def Mix.contract : Nat := 0
def Range.contract : Nat := 0
end Demo

namespace PerTarget

def glue (name : String) (contract : Lean.Name) (role : Role := .api) : Export :=
  { name, source := .contractGlue contract, role }

def rngNext : Export := ⟨"rng_next", .decl ``Demo.Rng.next, .api, ["seed_lo"]⟩
def seedLo : Export := glue "seed_lo" ``Demo.Rng.seedContract
def seedHi : Export := glue "seed_hi" ``Demo.Rng.seedContract
def stepRs : Export := ⟨"step", .decl ``Demo.Mix.steps, .api, ["step_seed"]⟩
def stepSeed : Export := glue "step_seed" ``Demo.Mix.contract
def gpuSeed : Export := glue "gpu_seed" ``Demo.Mix.contract
def stepWesl : Export := ⟨"step", .decl ``Demo.Mix.steps, .testOnly, ["gpu_seed"]⟩

def libRs : File := { path := "src/lib.rs", exports := [rngNext, seedLo, seedHi, stepRs, stepSeed] }
def hostRs : File := { path := "src/host.rs", exports := [gpuSeed] }
def rngWesl : File :=
  { path := "src/rng.wesl", exports := [rngNext, seedLo, { seedHi with role := .testOnly }, stepWesl] }
def vectors : File := { path := "src/vectors.txt" }

def hand : List String := ["Cargo.toml", "src/tests.rs"]

def good : GenerationRequest := { generated := [libRs, hostRs, rngWesl, vectors], handWritten := hand }

/-- The tree of a case: its generated paths, then the hand-written files. -/
def treeOf (r : GenerationRequest) : List String := paths r ++ r.handWritten

-- shape of the fixture
#guard good.generated.map (·.target) == ["rs", "rs", "wesl", "txt"]
#guard targets good == ["rs", "wesl", "txt"]
#guard glueNamesIn good "rs" == ["seed_lo", "seed_hi", "step_seed", "gpu_seed"]
#guard glueNamesIn good "wesl" == ["seed_lo", "seed_hi"]
#guard handWrittenOf (treeOf good) good == hand

open Lean Elab Command in
/-- Runs `checkInEnv` and fails the build unless it returns exactly `expected`. -/
def expect (name : String) (r : GenerationRequest) (expected : List Error) :
    CommandElabM Unit := do
  let errs ← liftCoreM (checkInEnv (treeOf r) r)
  if errs == expected then logInfo m!"{name}: {repr errs}"
  else logError m!"{name}: expected {repr expected}, got {repr errs}"

/-- The fixture with the file at index `i` changed by `f`. -/
def withFile (i : Nat) (f : File → File) : GenerationRequest :=
  { good with generated := good.generated.modify i f }

/-- The fixture with the export `name` of the file at index `i` changed by `f`. -/
def withExport (i : Nat) (name : String) (f : Export → Export) : GenerationRequest :=
  let change (e : Export) : Export := if e.name == name then f e else e
  withFile i fun file => { file with exports := file.exports.map change }

/-- The fixture without the export `name` of the file at index `i`. -/
def without (i : Nat) (name : String) : GenerationRequest :=
  withFile i fun file => { file with exports := file.exports.filter (·.name != name) }

#eval expect "good" good []

-- accepted by design
#eval expect "P1 WESL rng_next binds the Rust seed_lo" (without 2 "seed_lo") []
#eval expect "L1 one target is not compared" { good with generated := good.generated ++ [
    { path := "src/a.rs", exports := [⟨"only", .decl ``Demo.Rng.next, .api, ["seed_lo"]⟩] },
    { path := "src/b.rs", exports := [⟨"only", .decl ``Demo.Rng.next, .api, ["step_seed"]⟩] }] }
  []
-- L2 is a known limit, recorded as accepted: the module does not check the direction of a
-- cross-target link (here WESL glue named as the enforcer of a Rust `api` function) or data
-- flow; whether such glue stands between the export and its callers is the author's judgement.
#eval expect "L2 Rust rng_next binds the WESL seed_lo" (without 0 "seed_lo") []

-- negative controls
#eval expect "N1 glue name twice in one target" (withFile 1 fun f =>
    { f with exports := f.exports ++ [seedLo] })
  [.duplicateGlue "rs" "seed_lo", .duplicateGlue "rs" "seed_lo"]
#eval expect "N2 glue name twice in one WESL file" (withFile 2 fun f =>
    { f with exports := f.exports ++ [{ seedHi with role := .testOnly }] })
  [.duplicateName "src/rng.wesl" "seed_hi", .duplicateName "src/rng.wesl" "seed_hi",
    .duplicateGlue "wesl" "seed_hi", .duplicateGlue "wesl" "seed_hi"]
#eval expect "N3 cross-target enforcer misspelt" (withExport 2 "step" fun e =>
    { e with enforcedBy := ["gpu_sed"] })
  [.missingEnforcer "src/rng.wesl" "step" "gpu_sed"]
#eval expect "N4 own-target glue test-only" (withExport 2 "seed_lo" fun e =>
    { e with role := .testOnly })
  [.testOnlyEnforcer "src/rng.wesl" "rng_next" "seed_lo"]
#eval expect "N5 host glue for another contract" (withExport 1 "gpu_seed" fun e =>
    { e with source := .contractGlue ``Demo.Range.contract })
  [.enforcerMismatch "src/lib.rs" "step", .enforcerMismatch "src/rng.wesl" "step"]
#eval expect "N6 WESL glue for another contract" (withExport 2 "seed_lo" fun e =>
    { e with source := .contractGlue ``Demo.Range.contract })
  [.enforcerMismatch "src/lib.rs" "rng_next", .enforcerMismatch "src/rng.wesl" "rng_next"]
#eval expect "N7 api WESL step, test-only host glue" { good with generated :=
    (good.generated.modify 2 fun f => { f with exports := f.exports.map fun e =>
      if e.name == "step" then { e with role := .api } else e }).modify 1 fun f =>
        { f with exports := [{ gpuSeed with role := .testOnly }] } }
  [.testOnlyEnforcer "src/rng.wesl" "step" "gpu_seed"]
#eval expect "N8 WESL glue enforcing itself" (withExport 2 "seed_hi" fun e =>
    { e with enforcedBy := ["seed_hi"] })
  [.selfEnforcer "src/rng.wesl" "seed_hi"]
#eval expect "N9 WESL glue with an unknown contract" (withExport 2 "seed_lo" fun e =>
    { e with source := .contractGlue `Demo.Rng.seedContrakt })
  [.notExportable `Demo.Rng.seedContrakt, .enforcerMismatch "src/lib.rs" "rng_next",
    .enforcerMismatch "src/rng.wesl" "rng_next"]
#eval expect "N10 the WESL file renamed to Rust" (withFile 2 fun f => { f with path := "src/rng.rs" })
  [.duplicateGlue "rs" "seed_lo", .duplicateGlue "rs" "seed_hi", .duplicateGlue "rs" "seed_lo",
    .duplicateGlue "rs" "seed_hi"]

/-! Addendum 2 (`PREDICTION-2.md`): glue `g` in two targets, for two contracts and two roles. -/

def gA : Export := glue "g" ``Demo.Rng.seedContract .testOnly
def gB : Export := glue "g" ``Demo.Range.contract
def x : Export := ⟨"X", .decl ``Demo.Rng.next, .api, ["g"]⟩

def aRs : File := { path := "src/a.rs", exports := [gA] }

def shadowed : GenerationRequest :=
  { generated := [aRs, { path := "src/b.wesl", exports := [gB, x] }], handWritten := [] }

def ambiguous : GenerationRequest :=
  { generated := [aRs, { path := "src/b.wesl", exports := [gB] },
      { path := "src/c.wgsl", exports := [x] }], handWritten := [] }

#eval expect "P2 own-target glue shadows the other targets" shadowed []
#eval expect "N11 enforcer ambiguous across targets" ambiguous
  [.ambiguousEnforcer "src/c.wgsl" "X" "g"]

/-! Addendum 3 (`PREDICTION-3.md`): the same contract in two other targets is still ambiguous. -/

def kWgsl : File := { path := "src/k.wgsl", exports := [rngNext] }

#eval expect "N12 same contract in two other targets" { good with generated := good.generated ++ [kWgsl] }
  [.ambiguousEnforcer "src/k.wgsl" "rng_next" "seed_lo"]

end PerTarget

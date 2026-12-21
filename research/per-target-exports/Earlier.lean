import Evidentc.GenerationRequest

/-!
# The earlier trial of `Evidentc.GenerationRequest`, against per-target exports

This is the trial of the module as it was placed (`research/generation-request/Trial.lean` of
draft pull request #841, at `b54f31d8de53004ecceec41066d7f8e6a3dafb7b`), unchanged except for one
mechanical change: the expected list of N16 names the output target of the two files (`rs`), since
`duplicateGlue` now carries it. Every other case keeps its list.

The fixture has the shape of a downstream project with one shared generated crate and several
consumer crates, seen from the generated crate: four top modules and one child file, nine
exported items (seven lowered from a Lean definition, two contract glue for the contract of
`mix_step`, of which `seed_buffer` is named as the enforcer of its precondition, one kept for
tests only), seven of them also in a shader file; 15 generated files and 17 hand-written files.
The `Demo` declarations stand for the model; their values do not matter here. `Demo.thm`,
`Demo.f`'s matcher, `Demo.priv` and `Demo.op` are declarations that a request may not export.

The trial fails to build unless every case gives exactly the expected list of violations.
-/

open Evidentc Evidentc.GenerationRequest

namespace Demo
def Mix.steps : List Nat := [13, 17, 5]
def Mix.contract : Nat := 0
def Word.first : List Nat := [1]
def Word.second : List Nat := [2]
def Tile.word : List Nat := [3]
def Tile.masked : List Nat := [4]
def Tile.pixel : List Nat := [5]
def Check.tag : List Nat := [6]
theorem thm : True := trivial
def f (n : Nat) : Nat := match n with | 0 => 1 | k + 1 => k
private def priv : Nat := 1
opaque op : Nat
end Demo

namespace Trial

/-- Consumer-side layout helpers: one Rust and one shader file per module path, and data files. -/
def rs (m : String) (es : List Export) : File := { path := s!"src/{m}.rs", exports := es }
def wg (m : String) (es : List Export) : File := { path := s!"src/shaders/{m}.wesl", exports := es }
def data (m f : String) : File := { path := s!"src/{m}/{f}" }

def mixStep : Export := ⟨"mix_step", .decl ``Demo.Mix.steps, .api, ["seed_buffer"]⟩
def mixNext : Export := ⟨"mix_next", .contractGlue ``Demo.Mix.contract, .api, []⟩
def seedBuffer : Export := ⟨"seed_buffer", .contractGlue ``Demo.Mix.contract, .api, []⟩
def wordA : Export := ⟨"word_a", .decl ``Demo.Word.first, .api, []⟩
def wordB : Export := ⟨"word_b", .decl ``Demo.Word.second, .api, []⟩
def tileWord : Export := ⟨"tile_word", .decl ``Demo.Tile.word, .testOnly, []⟩
def tileMasked : Export := ⟨"tile_masked_word", .decl ``Demo.Tile.masked, .api, []⟩
def tilePixel : Export := ⟨"tile_masked_pixel", .decl ``Demo.Tile.pixel, .api, []⟩
def checkTag : Export := ⟨"check_tag", .decl ``Demo.Check.tag, .api, []⟩

def generated : List File := [
  rs "random/mix" [mixStep, mixNext], rs "random/mix/host" [seedBuffer],
  wg "random/mix" [mixStep], data "random/mix" "vectors.txt",
  rs "random/word" [wordA, wordB], wg "random/word" [wordA, wordB],
  data "random/word" "vectors.txt",
  rs "image/tile" [tileWord, tileMasked, tilePixel],
  wg "image/tile" [tileWord, tileMasked, tilePixel],
  data "image/tile" "vectors.txt", data "image/tile" "vectors_masked.txt",
  data "image/tile" "vectors_pixel.txt",
  rs "checksum/check" [checkTag], wg "checksum/check" [checkTag],
  data "checksum/check" "vectors.txt"]

def hand : List String := [
  "Cargo.toml", "build.rs", "hand-written.txt", "src/lib.rs", "src/random.rs", "src/image.rs",
  "src/checksum.rs", "src/test_support.rs", "tests/file_classification.rs",
  "src/random/mix/tests.rs", "src/random/mix/link_entry.wesl",
  "src/random/word/tests.rs", "src/random/word/link_entry.wesl",
  "src/image/tile/tests.rs", "src/image/tile/link_entry.wesl",
  "src/checksum/check/tests.rs", "src/checksum/check/link_entry.wesl"]

def good : GenerationRequest := { generated, handWritten := hand }
def tree : List String := paths good ++ hand

/-- The exports of the files whose path ends with `suffix`, with role `role`. -/
def exportsIn (suffix : String) (role : Role) : List String :=
  (generated.filter (·.path.endsWith suffix)).flatMap fun f =>
    (f.exports.filter (·.role == role)).map (·.name)

-- shape of the fixture
#guard (paths good).length = 15 ∧ hand.length = 17 ∧ tree.length = 32
#guard (exportsIn ".rs" .api ++ exportsIn ".rs" .testOnly).length = 9
#guard (exportsIn ".wesl" .api ++ exportsIn ".wesl" .testOnly).length = 7
#guard exportsIn ".rs" .testOnly = ["tile_word"]
#guard handWrittenOf tree good = hand

open Lean Elab Command in
/-- Runs `checkInEnv` and fails the build unless it returns exactly `expected`. -/
def expect (name : String) (r : GenerationRequest) (t : List String) (expected : List Error) :
    CommandElabM Unit := do
  let errs ← liftCoreM (checkInEnv t r)
  if errs == expected then logInfo m!"{name}: {repr errs}"
  else logError m!"{name}: expected {repr expected}, got {repr errs}"

def withFile (i : Nat) (f : File → File) : GenerationRequest :=
  { good with generated := good.generated.modify i f }

#eval expect "good" good tree []

-- negative controls
#eval expect "N1 duplicate name" (withFile 0 fun f => { f with exports := f.exports ++ [mixStep] })
  tree [.duplicateName "src/random/mix.rs" "mix_step", .duplicateName "src/random/mix.rs" "mix_step"]
#eval expect "N2 unknown declaration" (withFile 4 fun f =>
  { f with exports := [⟨"word_a", .decl `Demo.Word.frist, .api, []⟩, wordB] })
  tree [.notExportable `Demo.Word.frist]
#eval expect "N3 missing generated file" good (tree.erase "src/image/tile/vectors_pixel.txt")
  [.missingFile "src/image/tile/vectors_pixel.txt"]
#eval expect "N4 both owners" { good with handWritten := hand ++ ["src/random/mix.rs"] }
  tree [.bothOwners "src/random/mix.rs"]
#eval expect "N5 unowned file" good (tree ++ ["src/stray.rs"]) [.unowned "src/stray.rs"]
#eval expect "N6 same path twice" (withFile 1 fun f => { f with path := "src/random/mix.rs" })
  tree [.duplicatePath "src/random/mix.rs", .duplicatePath "src/random/mix.rs",
    .unowned "src/random/mix/host.rs"]
#eval expect "N7 contract-glue export dropped" (withFile 1 fun f => { f with exports := [] })
  tree [.missingEnforcer "src/random/mix.rs" "mix_step" "seed_buffer",
    .missingEnforcer "src/shaders/random/mix.wesl" "mix_step" "seed_buffer"]
#eval expect "N8 glue with an unknown contract" (withFile 1 fun f =>
  { f with exports := [⟨"seed_buffer", .contractGlue `Demo.Mix.contrakt, .api, []⟩] })
  tree [.notExportable `Demo.Mix.contrakt]
#eval expect "N9 hand-written file missing from the tree" good (tree.erase "build.rs")
  [.missingHand "build.rs"]

/-- The fixture with `word_a` lowered from `n` instead. -/
def withWordA (n : Lean.Name) : GenerationRequest :=
  withFile 4 fun f => { f with exports := [⟨"word_a", .decl n, .api, []⟩, wordB] }

#eval expect "N10 theorem" (withWordA ``Demo.thm) tree [.notExportable ``Demo.thm]
#eval expect "N11 matcher" (withWordA `Demo.f.match_1) tree [.notExportable `Demo.f.match_1]
#eval expect "N12 recursor" (withWordA ``Nat.rec) tree [.notExportable ``Nat.rec]
#eval expect "N13 private definition" (withWordA ``Demo.priv) tree [.notExportable ``Demo.priv]
#eval expect "N14 opaque constant" (withWordA ``Demo.op) tree [.notExportable ``Demo.op]
#eval expect "N15 test-only enforcer of an api export" (withFile 1 fun f =>
  { f with exports := [{ seedBuffer with role := .testOnly }] })
  tree [.testOnlyEnforcer "src/random/mix.rs" "mix_step" "seed_buffer",
    .testOnlyEnforcer "src/shaders/random/mix.wesl" "mix_step" "seed_buffer"]
#eval expect "N16 glue name in two files" (withFile 4 fun f =>
  { f with exports := f.exports ++ [mixNext] })
  tree [.duplicateGlue "rs" "mix_next", .duplicateGlue "rs" "mix_next"]
#eval expect "N17 glue enforcing itself" (withFile 1 fun f =>
  { f with exports := [{ seedBuffer with enforcedBy := ["seed_buffer"] }] })
  tree [.selfEnforcer "src/random/mix/host.rs" "seed_buffer"]
#eval expect "N18 hand-written file listed twice" { good with handWritten := hand ++ ["build.rs"] }
  tree [.duplicateHand "build.rs", .duplicateHand "build.rs"]

end Trial

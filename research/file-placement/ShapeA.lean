import FilePlacement

/-!
# Shape A: few roots, two contract-glue items of one contract in different files

A neutral fixture with the shape met in a downstream project: three targets (Rust, WESL, a data
target for test vectors), four unit rules, two extra data files, and one item override. Two
contract-glue items of the same contract (`prng_next`, `buffer_seed`) are placed in different
files; only the override separates them, because a rule keyed by Lean names sees one contract.

The reference request and the record of generated files are written out literally, not built with
`derive`. The build fails unless every case gives exactly what `PREDICTION.md` states.
-/

open Evidentc Evidentc.GenerationRequest FilePlacement

namespace ShapeA

/-! ## Input: the Layout and the Export -/

def targets : List Target := [
  { id := "rs", template := "src/{dir}/{stem}.rs" },
  { id := "wesl", template := "src/shaders/{dir}/{stem}.wesl" },
  { id := "vec", template := "src/{dir}/{stem}/vectors.txt", carriesExports := false }]

def all3 : List String := ["rs", "wesl", "vec"]

def units : List UnitRule := [
  { pfx := `Demo.Prng, dir := "random", stem := "prng", targets := all3 },
  { pfx := `Demo.Word, dir := "random", stem := "word", targets := all3 },
  { pfx := `Demo.Tile, dir := "image", stem := "tile", targets := all3,
    extra := ["src/image/tile/vectors_masked.txt", "src/image/tile/vectors_pixel.txt"] },
  { pfx := `Demo.Check, dir := "checksum", stem := "crc", targets := all3 }]

def hostOverride : Override :=
  { name := "buffer_seed", target := "rs", path := "src/random/prng/host.rs" }

def layout : Layout := { targets, units, overrides := [hostOverride] }

def both (name : String) (decl : Lean.Name) : Root :=
  { name, source := .decl decl, places := [{ target := "rs" }, { target := "wesl" }] }

def roots : List Root := [
  { name := "prng_step", source := .decl `Demo.Prng.step, places := [
      { target := "rs", enforcedBy := ["prng_next"] },
      { target := "wesl", role := .testOnly, enforcedBy := ["buffer_seed"] }] },
  { name := "prng_next", source := .contractGlue `Demo.Prng.stepContract,
    places := [{ target := "rs" }] },
  { name := "buffer_seed", source := .contractGlue `Demo.Prng.stepContract,
    places := [{ target := "rs" }] },
  both "word_chip" `Demo.Word.chip,
  both "word_state" `Demo.Word.state,
  { name := "tile_word", source := .decl `Demo.Tile.word, places := [
      { target := "rs", role := .testOnly }, { target := "wesl", role := .testOnly }] },
  { name := "tile_masked", source := .decl `Demo.Tile.masked, places := [
      { target := "rs", role := .testOnly }, { target := "wesl" }] },
  { name := "tile_pixel", source := .decl `Demo.Tile.pixel, places := [
      { target := "rs" }, { target := "wesl", role := .testOnly }] },
  both "check_id" `Demo.Check.crc]

/-! ## Independent records: declarations, hand-written files, the reference request -/

/-- The declarations that exist (what `has` answers `true` for). -/
def declared : List Lean.Name := [`Demo.Prng.step, `Demo.Prng.stepContract, `Demo.Word.chip,
  `Demo.Word.state, `Demo.Tile.word, `Demo.Tile.masked, `Demo.Tile.pixel, `Demo.Check.crc]

def has (n : Lean.Name) : Bool := declared.contains n

def hand : List String := ["Cargo.toml", "src/lib.rs", "src/random.rs", "src/image.rs",
  "src/checksum.rs", "src/tests.rs", "src/shaders/link_entry.wesl"]

def ex (name : String) (decl : Lean.Name) (role : Role := .api) (by_ : List String := []) :
    Export := { name, source := .decl decl, role, enforcedBy := by_ }

def glue (name : String) : Export := { name, source := .contractGlue `Demo.Prng.stepContract }

/-- The request as a hand-written reference. -/
def reference : GenerationRequest where
  generated := [
    { path := "src/random/prng.rs", exports := [
        ex "prng_step" `Demo.Prng.step .api ["prng_next"], glue "prng_next"] },
    { path := "src/random/prng/host.rs", exports := [glue "buffer_seed"] },
    { path := "src/shaders/random/prng.wesl", exports := [
        ex "prng_step" `Demo.Prng.step .testOnly ["buffer_seed"]] },
    { path := "src/random/prng/vectors.txt" },
    { path := "src/random/word.rs", exports := [
        ex "word_chip" `Demo.Word.chip, ex "word_state" `Demo.Word.state] },
    { path := "src/shaders/random/word.wesl", exports := [
        ex "word_chip" `Demo.Word.chip, ex "word_state" `Demo.Word.state] },
    { path := "src/random/word/vectors.txt" },
    { path := "src/image/tile.rs", exports := [
        ex "tile_word" `Demo.Tile.word .testOnly, ex "tile_masked" `Demo.Tile.masked .testOnly,
        ex "tile_pixel" `Demo.Tile.pixel] },
    { path := "src/shaders/image/tile.wesl", exports := [
        ex "tile_word" `Demo.Tile.word .testOnly, ex "tile_masked" `Demo.Tile.masked,
        ex "tile_pixel" `Demo.Tile.pixel .testOnly] },
    { path := "src/image/tile/vectors.txt" },
    { path := "src/image/tile/vectors_masked.txt" },
    { path := "src/image/tile/vectors_pixel.txt" },
    { path := "src/checksum/crc.rs", exports := [ex "check_id" `Demo.Check.crc] },
    { path := "src/shaders/checksum/crc.wesl", exports := [ex "check_id" `Demo.Check.crc] },
    { path := "src/checksum/crc/vectors.txt" }]
  handWritten := []

/-- The record of generated files a generator would write beside its output. -/
def recorded : List String := [
  "src/random/prng.rs", "src/random/prng/host.rs", "src/shaders/random/prng.wesl",
  "src/random/prng/vectors.txt", "src/random/word.rs", "src/shaders/random/word.wesl",
  "src/random/word/vectors.txt", "src/image/tile.rs", "src/shaders/image/tile.wesl",
  "src/image/tile/vectors.txt", "src/image/tile/vectors_masked.txt",
  "src/image/tile/vectors_pixel.txt", "src/checksum/crc.rs", "src/shaders/checksum/crc.wesl",
  "src/checksum/crc/vectors.txt"]

def tree : List String := recorded ++ hand

/-- `check` with the stated hand-written list. -/
def chk (r : GenerationRequest) : List Error := check has tree { r with handWritten := hand }

/-! ## A-H1: the derivation reproduces the reference -/

def d := derive layout roots

#guard d.1 == []
#guard d.2.generated == reference.generated
#guard reqText d.2 == reqText reference
#guard (paths d.2).length == 15 && (exports d.2).length == 16
#guard roots.length == 9 && placementCount roots == 16
#guard handWrittenOf tree d.2 == hand
#guard chk d.2 == []
#guard layoutEntries layout == (3, 4, 0, 2, 1)
-- the record of generated files agrees with the reference
#guard paths reference == recorded

/-! ## A-H2 (the control): the override forgotten -/

def d2 := derive { layout with overrides := [] } roots

#guard d2.1 == []
#guard (paths d2.2).length == 14
#guard ((d2.2.generated.find? (·.path == "src/random/prng.rs")).map (·.exports.map (·.name))) ==
  some ["prng_step", "prng_next", "buffer_seed"]
#guard !(paths d2.2).contains "src/random/prng/host.rs"
-- caught with the stated hand-written list
#guard chk d2.2 == [.unowned "src/random/prng/host.rs"]
-- not caught with the derived hand-written list: the real generated file is absorbed as hand-written
#guard check has tree { d2.2 with handWritten := handWrittenOf tree d2.2 } == []
#guard (handWrittenOf tree d2.2).length == 8
#guard (handWrittenOf tree d2.2).filter (· ∉ hand) == ["src/random/prng/host.rs"]
-- caught by the independent record of generated files
#guard recorded.filter (· ∉ paths d2.2) == ["src/random/prng/host.rs"]

/-! ## Negative controls -/

def mapUnit (p : Lean.Name) (f : UnitRule → UnitRule) : List UnitRule :=
  units.map fun u => if u.pfx == p then f u else u

-- A-N1: a wrong stem
def n1 := derive { layout with units := mapUnit `Demo.Word fun u => { u with stem := "wrd" } } roots
#guard n1.1 == []
#guard chk n1.2 == [.missingFile "src/random/wrd.rs", .missingFile "src/shaders/random/wrd.wesl",
  .missingFile "src/random/wrd/vectors.txt", .unowned "src/random/word.rs",
  .unowned "src/shaders/random/word.wesl", .unowned "src/random/word/vectors.txt"]

-- A-N2: a unit rule missing
def n2 := derive { layout with units := units.filter (·.pfx != `Demo.Check) } roots
#guard n2.1 == [.noUnit "check_id" `Demo.Check.crc, .noUnit "check_id" `Demo.Check.crc]

-- A-N3: an override whose name matches no root
def n3 := derive { layout with overrides := [{ hostOverride with name := "buffer_sed" }] } roots
#guard n3.1 == [.unusedOverride "buffer_sed" "rs"]
#guard chk n3.2 == [.unowned "src/random/prng/host.rs"]

-- A-N4: an override to a wrong path
def n4 := derive
  { layout with overrides := [{ hostOverride with path := "src/random/prng/hosts.rs" }] } roots
#guard n4.1 == []
#guard chk n4.2 == [.missingFile "src/random/prng/hosts.rs", .unowned "src/random/prng/host.rs"]

-- A-N5: a wrong target template
def n5 := derive { layout with targets := targets.map fun t =>
  if t.id == "wesl" then { t with template := "src/{dir}/{stem}.wesl" } else t } roots
#guard n5.1 == []
#guard chk n5.2 == [.missingFile "src/random/prng.wesl", .missingFile "src/random/word.wesl",
  .missingFile "src/image/tile.wesl", .missingFile "src/checksum/crc.wesl",
  .unowned "src/shaders/random/prng.wesl", .unowned "src/shaders/random/word.wesl",
  .unowned "src/shaders/image/tile.wesl", .unowned "src/shaders/checksum/crc.wesl"]

-- A-N6: a unit rule stated twice
def n6 := derive { layout with units := units ++ units.take 1 } roots
#guard n6.1 == [.duplicatePrefix `Demo.Prng]

/-! ## A-U1 (a limit): a role is Export information that no layout or tree check sees -/

def weslApi (p : Placement) : Placement := if p.target == "wesl" then { p with role := .api } else p

def u1 := derive layout (roots.map fun r =>
  if r.name == "prng_step" then { r with places := r.places.map weslApi } else r)
#guard u1.1 == []
#guard chk u1.2 == []
#guard u1.2.generated != reference.generated

end ShapeA

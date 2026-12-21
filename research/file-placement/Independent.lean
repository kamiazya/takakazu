import ShapeA
import ShapeB

/-!
# Checking the placement independently of the derivation (follow-up)

The cases of `PREDICTION-2.md`, one marker `-- case: <id>` per case. Logical checks (`audit`) read
the Layout and the Export only; physical checks (`manifestCheck`, `lockDiff`) read what generated
files print, which is known only after lowering. Manifests are written out literally. The build
fails unless every case gives exactly what `PREDICTION-2.md` states.
-/

open Evidentc Evidentc.GenerationRequest FilePlacement

namespace Independent

/-! ## Shape A: names, the manifest of the real output, the generator's helpers -/

def namesA : List String := ShapeA.roots.map (·.name)

/-- What shape A's 15 files print, helpers included (physical, written out). -/
def manifestA : Manifest := [
  ("src/random/prng.rs", ["prng_step", "prng_next", "mix32"]),
  ("src/random/prng/host.rs", ["buffer_seed", "pack_u32"]),
  ("src/shaders/random/prng.wesl", ["prng_step"]),
  ("src/random/prng/vectors.txt", []),
  ("src/random/word.rs", ["word_chip", "word_state"]),
  ("src/shaders/random/word.wesl", ["word_chip", "word_state"]),
  ("src/random/word/vectors.txt", []),
  ("src/image/tile.rs", ["tile_word", "tile_masked", "tile_pixel"]),
  ("src/shaders/image/tile.wesl", ["tile_word", "tile_masked", "tile_pixel"]),
  ("src/image/tile/vectors.txt", []),
  ("src/image/tile/vectors_masked.txt", []),
  ("src/image/tile/vectors_pixel.txt", []),
  ("src/checksum/crc.rs", ["check_id"]),
  ("src/shaders/checksum/crc.wesl", ["check_id"]),
  ("src/checksum/crc/vectors.txt", [])]

def helpersA (p : String) : List String :=
  if p == "src/random/prng.rs" then ["mix32"]
  else if p == "src/random/prng/host.rs" then ["pack_u32"] else []

def helpersRenamed (p : String) : List String :=
  if p == "src/random/prng.rs" then ["mix32b"] else helpersA p

def namesOf (r : GenerationRequest) (p : String) : Option (List String) := (shape r).lookup p

-- case: P0
#guard audit ShapeA.layout ShapeA.roots == []
#guard audit ShapeB.layout (ShapeB.roots false) == []
#guard audit ShapeB.layout (ShapeB.roots true) == []

/-! ## Q1: a forgotten override (the only one for its file) -/

-- case: Q1-a
#guard ShapeA.d2.1 == []
#guard audit { ShapeA.layout with overrides := [] } ShapeA.roots == []

-- case: Q1-c
#guard manifestCheck namesA ShapeA.d2.2 manifestA ==
  [.notDerived "src/random/prng/host.rs", .notPrinted "src/random/prng.rs" "buffer_seed",
   .misplaced "src/random/prng/host.rs" "buffer_seed"]

-- case: Q1-d
#guard realize ShapeA.d.2 helpersA == manifestA
#guard manifestCheck namesA ShapeA.d.2 manifestA == []

-- case: Q1-e
#guard manifestCheck namesA ShapeA.d2.2 (realize ShapeA.d2.2 helpersA) == []

-- case: Q1-f
#guard lockDiff (digestOf manifestA) (digestOf (realize ShapeA.d2.2 helpersA)) ==
  ["src/random/prng.rs", "src/random/prng/host.rs"]

-- case: Q1-g
#guard lockDiff (digestOf manifestA) (digestOf (realize ShapeA.d.2 helpersRenamed)) ==
  ["src/random/prng.rs"]
#guard project namesA manifestA == project namesA (realize ShapeA.d.2 helpersRenamed)

/-! ## Q2: two overrides to one file, one forgotten -/

def lenRoot : Root :=
  { name := "buffer_len", source := .contractGlue `Demo.Prng.stepContract,
    places := [{ target := "rs" }] }

def rootsA2 : List Root := ShapeA.roots.flatMap fun r =>
  if r.name == "buffer_seed" then [r, lenRoot] else [r]

def lenOverride : Override :=
  { name := "buffer_len", target := "rs", path := "src/random/prng/host.rs" }

def layoutA2 : Layout := { ShapeA.layout with overrides := [ShapeA.hostOverride, lenOverride] }

def namesA2 : List String := rootsA2.map (·.name)

def manifestA2 : Manifest := manifestA.map fun (p, ns) =>
  if p == "src/random/prng/host.rs" then (p, ["buffer_seed", "buffer_len", "pack_u32"]) else (p, ns)

def a2 := derive layoutA2 rootsA2
def a2f := derive { layoutA2 with overrides := [ShapeA.hostOverride] } rootsA2

-- case: Q2-a
#guard a2.1 == []
#guard namesOf a2.2 "src/random/prng/host.rs" == some ["buffer_seed", "buffer_len"]
#guard namesOf a2.2 "src/random/prng.rs" == some ["prng_step", "prng_next"]
#guard paths a2.2 == ShapeA.recorded
#guard audit layoutA2 rootsA2 == []

-- case: Q2-b
#guard a2f.1 == []
#guard paths a2f.2 == ShapeA.recorded
#guard ShapeA.chk a2f.2 == []
#guard audit { layoutA2 with overrides := [ShapeA.hostOverride] } rootsA2 == []
#guard namesOf a2f.2 "src/random/prng.rs" == some ["prng_step", "prng_next", "buffer_len"]
#guard namesOf a2f.2 "src/random/prng/host.rs" == some ["buffer_seed"]

-- case: Q2-c
#guard manifestCheck namesA2 a2f.2 manifestA2 ==
  [.notPrinted "src/random/prng.rs" "buffer_len", .misplaced "src/random/prng/host.rs" "buffer_len"]
#guard manifestCheck namesA2 a2.2 manifestA2 == []

-- case: Q2-e
#guard lockDiff (digestOf manifestA2) (digestOf (realize a2f.2 helpersA)) ==
  ["src/random/prng.rs", "src/random/prng/host.rs"]

/-! ## Q3: a catch-all prefix -/

def noTri : List UnitRule := ShapeB.units.filter (·.pfx != `Lib.Tri)
def q3 := derive { ShapeB.layout with units := noTri } (ShapeB.roots true)

-- case: Q3-a
#guard q3.1 == []
#guard namesOf q3.2 "src/lib.rs" ==
  some ["rng_next", "seed_lo", "rng_jump", "tri_r", "tri_g", "tri_b"]

-- case: Q3-b
#guard audit { ShapeB.layout with units := noTri } (ShapeB.roots true) ==
  [.nestedUnderUnit "tri_r" `Lib.Tri.program `Lib, .nestedUnderUnit "tri_g" `Lib.Tri.program `Lib,
   .nestedUnderUnit "tri_b" `Lib.Tri.program `Lib]

-- case: Q3-c
#guard audit { ShapeB.layout with units := noTri.map fun u =>
  if u.pfx == `Lib then { u with catchAll := true } else u } (ShapeB.roots true) == []

/-! ## Q4: relational override and extra files -/

def tileRel : List (String × Rel) :=
  [("vec", .beside "vectors_masked.txt"), ("vec", .beside "vectors_pixel.txt")]

def relUnits : List UnitRule :=
  ShapeA.mapUnit `Demo.Tile fun u => { u with extra := [], extraRel := tileRel }

def relHost : Override := { name := "buffer_seed", target := "rs", rel := some (.under "host.rs") }

def relLayout : Layout := { ShapeA.layout with units := relUnits, overrides := [relHost] }

def q4 := derive relLayout ShapeA.roots

-- case: Q4-a
#guard q4.1 == []
#guard q4.2.generated == ShapeA.reference.generated
#guard audit relLayout ShapeA.roots == []

-- case: Q4-b
#guard literalPaths ShapeA.layout == 3 && literalPaths relLayout == 0 &&
  literalPaths ShapeB.layout == 4

-- case: Q4-d
def rng (us : List UnitRule) : List UnitRule :=
  us.map fun u => if u.pfx == `Demo.Prng then { u with stem := "rng" } else u

#guard namesOf (derive { ShapeA.layout with units := rng ShapeA.units } ShapeA.roots).2
  "src/random/prng/host.rs" == some ["buffer_seed"]
#guard namesOf (derive { relLayout with units := rng relUnits } ShapeA.roots).2
  "src/random/rng/host.rs" == some ["buffer_seed"]

/-! ## Q5: two crates in one target -/

def targetsC (depth : Nat) : List Target :=
  [{ id := "rs", template := "{dir}/{stem}.rs", nsDepth := depth }]

def unitsC : List UnitRule := [
  { pfx := `A.Prng, dir := "crates/a/src", stem := "prng", targets := ["rs"] },
  { pfx := `B.Prng, dir := "crates/b/src", stem := "prng", targets := ["rs"] }]

def layoutC : Layout := { targets := targetsC 2, units := unitsC }

def rootsC : List Root := [
  { name := "step", source := .decl `A.Prng.step, places := [{ target := "rs", enforcedBy := ["seed"] }] },
  { name := "seed", source := .contractGlue `A.Prng.c, places := [{ target := "rs" }] },
  { name := "step", source := .decl `B.Prng.step, places := [{ target := "rs", enforcedBy := ["seed"] }] },
  { name := "seed", source := .contractGlue `B.Prng.c, places := [{ target := "rs" }] }]

def rootsCnoSeedB : List Root := rootsC.filter (·.source != .contractGlue `B.Prng.c)

def hasC (n : Lean.Name) : Bool := [`A.Prng.step, `A.Prng.c, `B.Prng.step, `B.Prng.c].contains n

def handC : List String := ["crates/a/src/lib.rs", "crates/b/src/lib.rs"]
def treeC : List String := ["crates/a/src/prng.rs", "crates/b/src/prng.rs"] ++ handC

def chkC (r : GenerationRequest) : List Error := check hasC treeC { r with handWritten := handC }

def c := derive layoutC rootsC

-- case: Q5-a
#guard c.1 == []
#guard shape c.2 == [("crates/a/src/prng.rs", ["step", "seed"]),
  ("crates/b/src/prng.rs", ["step", "seed"])]

-- case: Q5-b
#guard chkC c.2 == [.duplicateGlue "seed", .duplicateGlue "seed"]

-- case: Q5-c
#guard dupsBy (rootsC.map (·.name)) == ["step", "seed"]
#guard audit layoutC rootsC == []

-- case: Q5-d
#guard chkC (derive layoutC rootsCnoSeedB).2 == []
#guard audit layoutC rootsCnoSeedB == [.missingEnforcerInNamespace "crates/b" "step" "seed"]

-- case: Q5-e
#guard audit { layoutC with targets := targetsC 0 } rootsC ==
  [.duplicateInNamespace "rs" "" "step", .duplicateInNamespace "rs" "" "seed"]

-- case: Q5-f
def c5f := derive { layoutC with
  overrides := [{ name := "seed", target := "rs", path := "crates/a/src/prng/host.rs" }] } rootsC
#guard c5f.1 == []
#guard paths c5f.2 == ["crates/a/src/prng.rs", "crates/a/src/prng/host.rs",
  "crates/b/src/prng.rs", "crates/a/src/prng/host.rs"]

/-! ## Q6: extensions -/

def tileExtra (x : String) : Layout :=
  let us := ShapeA.mapUnit `Demo.Tile fun u => { u with extra := [x, "src/image/tile/vectors_pixel.txt"] }
  { ShapeA.layout with units := us }

-- case: Q6-a
def hostSr : Layout :=
  { ShapeA.layout with overrides := [{ ShapeA.hostOverride with path := "src/random/prng/host.sr" }] }
def q6a := derive hostSr ShapeA.roots
#guard q6a.1 == []
#guard audit hostSr ShapeA.roots == [.extensionMismatch "src/random/prng/host.sr" "rs"]
#guard ShapeA.chk q6a.2 ==
  [.missingFile "src/random/prng/host.sr", .unowned "src/random/prng/host.rs"]

-- case: Q6-b
#guard (derive (tileExtra "src/image/tile/vectors_masked.tx") ShapeA.roots).1 == []
#guard audit (tileExtra "src/image/tile/vectors_masked.tx") ShapeA.roots ==
  [.unknownExtension "src/image/tile/vectors_masked.tx"]

-- case: Q6-c
#guard audit { relLayout with overrides := [{ relHost with rel := some (.under "host.sr") }] }
  ShapeA.roots == [.extensionMismatch "host.sr" "rs"]

-- case: Q6-d
-- Deviation from PREDICTION-2.md, which expected `[]`: shape A has no `json` template, so `json`
-- is outside the known set and the extension is reported.
#guard audit (tileExtra "src/image/tile/vectors_masked.json") ShapeA.roots ==
  [.unknownExtension "src/image/tile/vectors_masked.json"]
#guard ShapeA.chk (derive (tileExtra "src/image/tile/vectors_masked.json") ShapeA.roots).2 ==
  [.missingFile "src/image/tile/vectors_masked.json", .unowned "src/image/tile/vectors_masked.txt"]

-- case: Q6-d2
-- Added after the prediction, for the limit Q6-d meant: a wrong extension inside the known set.
#guard audit (tileExtra "src/image/tile/vectors_masked.rs") ShapeA.roots == []
#guard ShapeA.chk (derive (tileExtra "src/image/tile/vectors_masked.rs") ShapeA.roots).2 ==
  [.missingFile "src/image/tile/vectors_masked.rs", .unowned "src/image/tile/vectors_masked.txt"]

-- case: Q6-e
def wsel : Layout := { ShapeA.layout with targets := ShapeA.targets.map fun t =>
  if t.id == "wesl" then { t with template := "src/shaders/{dir}/{stem}.wsel" } else t }
#guard audit wsel ShapeA.roots == []
#guard ShapeA.chk (derive wsel ShapeA.roots).2 == [
  .missingFile "src/shaders/random/prng.wsel", .missingFile "src/shaders/random/word.wsel",
  .missingFile "src/shaders/image/tile.wsel", .missingFile "src/shaders/checksum/crc.wsel",
  .unowned "src/shaders/random/prng.wesl", .unowned "src/shaders/random/word.wesl",
  .unowned "src/shaders/image/tile.wesl", .unowned "src/shaders/checksum/crc.wesl"]

/-! ## The review's counterexamples that `derive` accepts -/

-- case: R-c
def wsl : Layout :=
  { ShapeA.layout with units := ShapeA.mapUnit `Demo.Check fun u => { u with targets := u.targets ++ ["wsl"] } }
#guard (derive wsl ShapeA.roots).1 == []
#guard ShapeA.chk (derive wsl ShapeA.roots).2 == [.missingFile ""]
#guard audit wsl ShapeA.roots == [.undeclaredTarget `Demo.Check "wsl"]

-- case: R-d
def manfest : Layout := { ShapeB.layout with units := ShapeB.units.map fun u =>
  if u.pfx == `Lib then { u with paths := u.paths.map fun (k, p) =>
    (if k == "manifest" then "manfest" else k, p) } else u }
#guard (derive manfest (ShapeB.roots true)).1 == []
#guard ShapeB.chk (derive manfest (ShapeB.roots true)).2 ==
  [.missingFile "core-manifest.json", .unowned "manifest.json"]
#guard audit manfest (ShapeB.roots true) == [.unknownPathKey `Lib "manfest"]

-- case: R-e
def dupRoots : List Root := ShapeA.roots ++
  [{ name := "check_id", source := .decl `Demo.Check.crc, places := [{ target := "rs" }] }]
#guard (derive ShapeA.layout dupRoots).1 == []
#guard ShapeA.chk (derive ShapeA.layout dupRoots).2 ==
  [.duplicateName "src/checksum/crc.rs" "check_id", .duplicateName "src/checksum/crc.rs" "check_id"]
#guard audit ShapeA.layout dupRoots ==
  [.duplicateRoot `Demo.Check.crc "check_id", .duplicateInNamespace "rs" "" "check_id"]

-- case: R-f
#guard audit
  { ShapeB.layout with units := ShapeB.units ++ [{ pfx := `Lib.Extra, stem := "extra", targets := ShapeB.all4 }] }
  (ShapeB.roots true) == [.emptyCodeFile "src/extra.rs", .emptyCodeFile "src/extra.wesl"]

/-! ## Q7: the Export across placement -/

def refExports : List Export := exports ShapeA.reference

-- case: Q7-a
#guard sameMultiset (exports ShapeA.d.2) refExports

-- case: Q7-b
#guard sameMultiset (exports ShapeA.d2.2) refExports
#guard sameMultiset (exports q4.2) refExports
#guard sameMultiset (exports ShapeA.n4.2) refExports
#guard sameMultiset (exports q6a.2) refExports
#guard sameMultiset (exports a2f.2) (refExports ++ [ShapeA.glue "buffer_len"])
-- `intended` is built with the same `exportOf` as `derive`, so this compares multiplicity only;
-- the contents of shape B's exports are compared against a literal only for `seed_lo` (below).
#guard sameMultiset (exports ShapeB.dB.2) (intended (ShapeB.roots true))
#guard ((exports ShapeB.dB.2).filter (·.name == "seed_lo")).map (·.source) ==
  [.contractGlue `Lib.seedContract, .decl `Lib.seedContract]

-- case: Q7-c
#guard !sameMultiset (exports ShapeA.n2.2) refExports

/-! ## Round 3: the review of the follow-up (`PREDICTION-3.md`) -/

/-! An item new since approval: with and without its override, one `notPrinted` each, differing
only in path. The approved output does not say which is meant. -/

-- case: F1-a
#guard manifestCheck namesA2 a2.2 manifestA == [.notPrinted "src/random/prng/host.rs" "buffer_len"]

-- case: F1-b
#guard manifestCheck namesA2 a2f.2 manifestA == [.notPrinted "src/random/prng.rs" "buffer_len"]

-- case: F2-a
def typoRel : Layout := { relLayout with units := ShapeA.mapUnit `Demo.Tile fun u =>
  { u with extra := [], extraRel := [("vce", .beside "vectors_masked.txt"), ("vec", .beside "vectors_pixel.txt")] } }
#guard (derive typoRel ShapeA.roots).1 == []
#guard (paths (derive typoRel ShapeA.roots).2).contains "vectors_masked.txt"
#guard ShapeA.chk (derive typoRel ShapeA.roots).2 ==
  [.missingFile "vectors_masked.txt", .unowned "src/image/tile/vectors_masked.txt"]
#guard audit typoRel ShapeA.roots == [.undeclaredTarget `Demo.Tile "vce"]

-- case: F2-b
def rzLayout : Layout := { relLayout with overrides := [{ relHost with target := "rz" }] }
#guard (derive rzLayout ShapeA.roots).1 == [.unusedOverride "buffer_seed" "rz"]
#guard audit rzLayout ShapeA.roots == [.undeclaredTarget .anonymous "rz"]

-- case: F2-c
def bothLayout : Layout := { relLayout with overrides := [{ relHost with path := "src/x.rs" }] }
#guard (derive bothLayout ShapeA.roots).1 == []
#guard (derive bothLayout ShapeA.roots).2.generated == ShapeA.reference.generated
#guard audit bothLayout ShapeA.roots == [.overrideRelAndPath "buffer_seed" "rs"]

/-! One `nsDepth` per target: crates at different depths, and targets with different depths. -/

def crates3 (depth : Nat) : Layout where
  targets := [{ id := "rs", template := "{dir}/{stem}.rs", nsDepth := depth }]
  units := [
    { pfx := `A.Prng, dir := "a", stem := "prng", targets := ["rs"] },
    { pfx := `B.Prng, dir := "crates/b/src", stem := "prng", targets := ["rs"] },
    { pfx := `C.Prng, dir := "crates/c/src", stem := "prng", targets := ["rs"] }]
  overrides := [{ name := "seed_a", target := "rs", rel := some (.under "host.rs") }]

def roots3 : List Root := [
  { name := "step", source := .decl `A.Prng.step, places := [{ target := "rs", enforcedBy := ["seed_a"] }] },
  { name := "seed_a", source := .contractGlue `A.Prng.c, places := [{ target := "rs" }] },
  { name := "step", source := .decl `B.Prng.step, places := [{ target := "rs" }] },
  { name := "step", source := .decl `C.Prng.step, places := [{ target := "rs" }] }]

-- case: F3-a
#guard (derive (crates3 1) roots3).1 == []
#guard audit (crates3 1) roots3 == [.duplicateInNamespace "rs" "crates" "step"]

-- case: F3-b
#guard audit (crates3 2) roots3 == [.missingEnforcerInNamespace "a/prng.rs" "step" "seed_a"]

-- case: F3-c
def twoDepths : Layout := { ShapeA.layout with targets := ShapeA.targets.map fun t =>
  if t.id == "rs" then { t with nsDepth := 1 } else if t.id == "wesl" then { t with nsDepth := 2 }
  else t }
#guard audit twoDepths ShapeA.roots ==
  [.missingEnforcerInNamespace "src/shaders" "prng_step" "buffer_seed"]

end Independent

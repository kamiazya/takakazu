import FilePlacement

/-!
# Shape B: many roots, no item override

A neutral fixture with the shape met in a second downstream project: four targets (Rust, WESL, a
manifest and test vectors, the last two data targets), seven unit rules, a root unit whose files
depart from the template (three unit-level explicit paths and one extra data file), and no item
override. One declaration has three roots (`tri_r`, `tri_g`, `tri_b`), keyed by emitted name. One
contract-glue item (`seed_lo`) is emitted to both code targets.

The expected files are written out literally as (path, export names), not built with `derive`.
The build fails unless every case gives exactly what `PREDICTION.md` states.
-/

open Evidentc Evidentc.GenerationRequest FilePlacement

namespace ShapeB

/-! ## Input: the Layout and the Export -/

def targets : List Target := [
  { id := "rs", template := "src/{stem}.rs" },
  { id := "wesl", template := "src/{stem}.wesl" },
  { id := "manifest", template := "{stem}-manifest.json", carriesExports := false },
  { id := "vec", template := "tests/{stem}-vectors.txt", carriesExports := false }]

def all4 : List String := ["rs", "wesl", "manifest", "vec"]

def rootUnit : UnitRule :=
  { pfx := `Lib, stem := "core", targets := all4,
    paths := [("rs", "src/lib.rs"), ("manifest", "manifest.json"), ("vec", "tests/vectors.txt")],
    extra := ["cost.json"] }

def units : List UnitRule := rootUnit :: [
  (`Lib.Alpha, "alpha"), (`Lib.Beta, "beta"), (`Lib.Gamma, "gamma"), (`Lib.Delta, "delta"),
  (`Lib.Mix, "mix"), (`Lib.Tri, "tri")].map fun (p, s) => { pfx := p, stem := s, targets := all4 }

def layout : Layout := { targets, units }

def code : List Placement := [{ target := "rs" }, { target := "wesl" }]

/-- Four roots `<stem>_<i>`, each lowered from `<unit>.p<i>`, in both code targets. -/
def four (u : Lean.Name) (stem : String) : List Root :=
  (List.range 4).map fun i => { name := s!"{stem}_{i}", source := .decl (u.str s!"p{i}"), places := code }

/-- The Export. `relabel` gives the WESL placement of `seed_lo` a `.decl` source (variant
B-relabel). -/
def roots (relabel : Bool) : List Root := [
  { name := "rng_next", source := .decl `Lib.next, places := [
      { target := "rs", enforcedBy := ["seed_lo"] }, { target := "wesl", enforcedBy := ["seed_lo"] }] },
  { name := "seed_lo", source := .contractGlue `Lib.seedContract, places := [
      { target := "rs" },
      { target := "wesl", source := if relabel then some (.decl `Lib.seedContract) else none }] },
  { name := "rng_jump", source := .decl `Lib.jump, places := [{ target := "rs" }] },
  { name := "rng_unit", source := .decl `Lib.unit, places := [{ target := "wesl" }] }] ++
  four `Lib.Alpha "alpha" ++ four `Lib.Beta "beta" ++ four `Lib.Gamma "gamma" ++
  four `Lib.Delta "delta" ++ four `Lib.Mix "mix" ++
  ["tri_r", "tri_g", "tri_b"].map fun n => { name := n, source := .decl `Lib.Tri.program, places := code }

/-! ## Independent records -/

def declared : List Lean.Name :=
  [`Lib.next, `Lib.seedContract, `Lib.jump, `Lib.unit, `Lib.Tri.program] ++
  [`Lib.Alpha, `Lib.Beta, `Lib.Gamma, `Lib.Delta, `Lib.Mix].flatMap fun u =>
    [u.str "p0", u.str "p1", u.str "p2", u.str "p3"]

def has (n : Lean.Name) : Bool := declared.contains n

def hand : List String := ["Cargo.toml", "src/tests.rs", "src/link_entry.wesl"]

/-- The expected files, as (path, export names). -/
def expected : List (String × List String) := [
  ("src/lib.rs", ["rng_next", "seed_lo", "rng_jump"]),
  ("src/core.wesl", ["rng_next", "seed_lo", "rng_unit"]),
  ("manifest.json", []), ("tests/vectors.txt", []), ("cost.json", []),
  ("src/alpha.rs", ["alpha_0", "alpha_1", "alpha_2", "alpha_3"]),
  ("src/alpha.wesl", ["alpha_0", "alpha_1", "alpha_2", "alpha_3"]),
  ("alpha-manifest.json", []), ("tests/alpha-vectors.txt", []),
  ("src/beta.rs", ["beta_0", "beta_1", "beta_2", "beta_3"]),
  ("src/beta.wesl", ["beta_0", "beta_1", "beta_2", "beta_3"]),
  ("beta-manifest.json", []), ("tests/beta-vectors.txt", []),
  ("src/gamma.rs", ["gamma_0", "gamma_1", "gamma_2", "gamma_3"]),
  ("src/gamma.wesl", ["gamma_0", "gamma_1", "gamma_2", "gamma_3"]),
  ("gamma-manifest.json", []), ("tests/gamma-vectors.txt", []),
  ("src/delta.rs", ["delta_0", "delta_1", "delta_2", "delta_3"]),
  ("src/delta.wesl", ["delta_0", "delta_1", "delta_2", "delta_3"]),
  ("delta-manifest.json", []), ("tests/delta-vectors.txt", []),
  ("src/mix.rs", ["mix_0", "mix_1", "mix_2", "mix_3"]),
  ("src/mix.wesl", ["mix_0", "mix_1", "mix_2", "mix_3"]),
  ("mix-manifest.json", []), ("tests/mix-vectors.txt", []),
  ("src/tri.rs", ["tri_r", "tri_g", "tri_b"]),
  ("src/tri.wesl", ["tri_r", "tri_g", "tri_b"]),
  ("tri-manifest.json", []), ("tests/tri-vectors.txt", [])]

def tree : List String := expected.map (·.1) ++ hand

def chk (r : GenerationRequest) : List Error := check has tree { r with handWritten := hand }

/-! ## B-H3: the faithful Export -/

def dA := derive layout (roots false)

#guard dA.1 == []
#guard shape dA.2 == expected
#guard (paths dA.2).length == 29 && (exports dA.2).length == 52
#guard (roots false).length == 27 && placementCount (roots false) == 52
#guard handWrittenOf tree dA.2 == hand
#guard layoutEntries layout == (4, 7, 3, 1, 0)
-- the module's glue-name rule is request-wide: one glue item in two targets is a duplicate
#guard chk dA.2 == [.duplicateGlue "seed_lo", .duplicateGlue "seed_lo"]

/-! ## B-H4: the relabelled Export -/

def dB := derive layout (roots true)

#guard dB.1 == []
#guard shape dB.2 == expected
#guard chk dB.2 == []

/-! ## B-H5: one declaration, three emitted names -/

#guard (shape dB.2).lookup "src/tri.rs" == some ["tri_r", "tri_g", "tri_b"]
#guard ((roots true).filter (·.source.name == `Lib.Tri.program)).length == 3

/-! ## Negative controls (on the relabelled Export) -/

-- B-N7: the root unit without its explicit Rust path
def n7 := derive { layout with units := units.map fun u =>
  if u.pfx == `Lib then { u with paths := u.paths.filter (·.1 != "rs") } else u } (roots true)
#guard n7.1 == []
#guard chk n7.2 == [.missingFile "src/core.rs", .unowned "src/lib.rs"]

-- B-N8: an extra unit with no roots (derived without a derivation error: an empty code file)
def n8 := derive
  { layout with units := units ++ [{ pfx := `Lib.Extra, stem := "extra", targets := all4 }] }
  (roots true)
#guard n8.1 == []
#guard chk n8.2 == [.missingFile "src/extra.rs", .missingFile "src/extra.wesl",
  .missingFile "extra-manifest.json", .missingFile "tests/extra-vectors.txt"]
#guard shape n8.2 != expected

end ShapeB

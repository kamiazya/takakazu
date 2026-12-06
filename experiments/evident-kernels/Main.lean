import EvidentKernels
import Evidentc.Claim
import Evidentc.Report

/-!
Checks of the WESL package of the evident-kernels crate against the package model.

Usage:

* `lake exe generate modules`: the module paths of `EvidentKernels.kernelsPackage`, one
  `<domain>/<model>` per line.
* `lake exe generate entry <domain>/<model>`: the link entry of that module
  (`EvidentKernels.entry`).
* `lake exe generate asts`: the Rust and WGSL ASTs of the kernels in the canonical form of
  `EvidentKernels.Canonical`, one line `<rust|wgsl> <domain>/<model> <function> <form>` per
  function, which `printer-check` compares with the parsed text.
* `lake exe generate wgsl-grammar DIR`: read each WGSL function of the kernels from
  DIR/<domain>/<model>.wesl (with `public ` removed before `fn` at the start of each line)
  with the WGSL grammar subset of `EvidentKernels.WgslGrammar`, and compare it with its
  AST in canonical form. Prints one line per function, `ok`, `MISMATCH` or `ERROR`, then
  `wgsl <domain>/<model> <function>`, as printer-check does; fails unless all are ok.
* `lake exe generate printed (rust | wgsl) <domain>/<model>`: the functions of that module
  as printed from their ASTs, separated by blank lines.
* `lake exe generate layout DIR`: read every file under DIR (the package root,
  `src/shaders` of the crate) into the package model, and fail unless `checkLayout` holds,
  the package equals `kernelsPackage` up to the function bodies, and every module file
  contains the printed text of each of its WGSL ASTs.
* `lake exe generate manifest <domain>/<model> FILE VECTORS RUST-COUNTS WESL-COUNTS
  [VECTORS...]`: the per-model manifest FILE as the crate ships it (`manifest`): the claims
  about the WESL module and the GPU test as the crate ships them, the mutation testing of the
  crate's tests (from the `mutants.py --counts` output in RUST-COUNTS and WESL-COUNTS), and
  the target and layer of every claim. VECTORS is the test vector file of the model; a model
  whose functions take arguments of different shapes has one more file for each further
  shape, after WESL-COUNTS.
* `lake exe generate report DIR`: the assurance report (Markdown) of the manifests under
  DIR (`<domain>/<model>.json`).
-/

open Evidentc.Wesl EvidentKernels

def readPackage (root : System.FilePath) : IO (List (List String × String)) := do
  let paths ← root.walkDir
  let mut out := #[]
  for p in paths do
    if ← p.isDir then continue
    let rel := (p.toString.drop (root.toString.length + 1)).splitOn "/"
    out := out.push (rel, ← IO.FS.readFile p)
  pure out.toList

def layout (root : System.FilePath) : IO UInt32 := do
  let files ← readPackage root
  let pkg ← match Scan.scanPackage files with
    | .ok pkg => pure pkg
    | .error e => IO.eprintln s!"scan: {e}"; return 1
  IO.println s!"scanned {pkg.modules.length} modules: {", ".intercalate (pkg.modules.map (·.path.text))}"
  unless checkLayout pkg do
    IO.eprintln "checkLayout: false (the package breaks the layout rule)"
    return 1
  IO.println "checkLayout: true"
  let expected := kernelsPackage.modules.map Module.eraseBodies
  unless pkg.modules.length == expected.length && expected.all (pkg.modules.contains ·) do
    IO.eprintln "the scanned package differs from kernelsPackage (up to bodies)"
    IO.eprintln s!"scanned:  {reprStr pkg.modules}"
    IO.eprintln s!"expected: {reprStr expected}"
    return 1
  IO.println "scanned package equals kernelsPackage up to the function bodies"
  for (p, fns) in printedFns do
    let some (_, text) := files.find? (·.1 == [p.domain, p.model ++ ".wesl"])
      | IO.eprintln s!"missing module file {p.text}.wesl"; return 1
    for f in fns do
      unless (text.splitOn f).length > 1 do
        IO.eprintln s!"{p.text}.wesl does not contain the printed AST:\n{f}"
        return 1
    IO.println s!"{p.text}.wesl contains the printed ASTs of its {fns.length} functions"
  pure 0

/-- The WGSL functions of the kernels read from `root` with the WGSL grammar subset
(`WgslGrammar.translationUnit`) and compared with their ASTs in canonical form. A file
must hold exactly the functions of its module, in order. -/
def wgslGrammar (root : System.FilePath) : IO UInt32 := do
  let mut total := 0
  let mut ok := 0
  for (p, _, fns) in Canonical.kernels do
    let path := root / p.domain / (p.model ++ ".wesl")
    let parsed ← try
        pure (WgslGrammar.translationUnit (WgslGrammar.stripPublic (← IO.FS.readFile path)))
      catch e => pure (.error s!"cannot read {path}: {e}")
    let parsed := parsed.bind fun got =>
      if got.map (·.1) == fns.map (·.name) then .ok got
      else .error s!"the file holds the functions {got.map (·.1)}, not {fns.map (·.name)}"
    for f in fns do
      total := total + 1
      match parsed with
      | .ok got =>
        let form := (got.lookup f.name).getD ""
        if form == f.canonical then
          ok := ok + 1
          IO.println s!"ok wgsl {p.text} {f.name}"
        else
          IO.println s!"MISMATCH wgsl {p.text} {f.name}"
          IO.println s!"  AST:    {f.canonical}"
          IO.println s!"  parsed: {form}"
      | .error e =>
        IO.println s!"ERROR wgsl {p.text} {f.name}"
        IO.println s!"  {e}"
  IO.println s!"{ok} of {total} functions match the AST they were printed from (WGSL grammar subset)"
  pure (if ok == total then 0 else 1)

/-- The check of WGSL text against the grammar of the WGSL specification. -/
def wgslGrammarCheck : String :=
  "EvidentKernels.WgslGrammar: the productions of the WGSL grammar (W3C Candidate Recommendation Draft, 28 November 2026, https://www.w3.org/TR/2026/CRD-WGSL-20261128/; tokens § 3, template lists § 3.9, types § 6.9, value declarations § 7.4, expressions § 8.19, statements § 9.6, functions § 11.1) restricted to the forms that the printer uses, listed in experiments/evident-kernels/README.md; it rejects any text outside them"

/-- The experiment whose generator prints the WESL module at `p` (generate-crate.sh). -/
def weslExperiment (p : ModPath) : Option String :=
  match p.text with
  | "random/xorshift32" => some "integer-prng"
  | "random/chip_word" => some "chip-word"
  | "random/xoshiro128_output" => some "xoshiro128-output"
  | "random/xoshiro128_state" => some "xoshiro128-state"
  | "random/bounded_u32" => some "bounded-u32"
  | "image/tile_pattern" => some "tile-pattern"
  | "checksum/crc16_ccitt_false" => some "crc16"
  | _ => none

#guard kernelsPackage.modules.all fun m => (weslExperiment m.path).isSome

/-- The per-model generator output that generate-crate.sh writes as the WESL module at `p`. -/
def weslSource (p : ModPath) : String :=
  let exp := (weslExperiment p).getD "?"
  if p == ⟨"image", "tile_pattern"⟩ then
    s!"the output of `lake exe generate wesl-crate`, `lake exe generate wesl-masked` and `lake exe generate wesl-pixel` of experiments/{exp}, joined by blank lines (experiments/{exp}/generate-crate.sh)"
  else
    s!"the output of `lake exe generate wesl` of experiments/{exp}"

/-- The claims about the WESL module at `p` as this crate ships it, which replace the claim
`wesl_output_validates` of the per-model manifest: that claim is about the per-model
generator's output, which has no `public`. -/
def weslClaims (p : ModPath) : List Evidentc.Claim := [
  ⟨"wesl_output_validates", .tested,
    s!"experiments/evident-kernels/check.sh, through scripts/check-generated.sh wgsl: naga --input-kind wgsl (naga-cli 30.0.2) on src/shaders/{p.text}.wesl with `public ` removed before `fn` at the start of each line; the crate drift check of check.sh fails unless the committed file equals what experiments/evident-kernels/generate-crate.sh writes: {weslSource p}, with `fn ` at the start of each line made `public fn `; so this text is that output. check.sh also runs `lake exe generate wgsl-grammar`, which reads the same text with {wgslGrammarCheck}",
    s!"src/shaders/{p.text}.wesl uses the WESL-only keyword `public` (a reserved word of WGSL) and is not itself a WGSL module; with `public ` removed it parses and validates as a WGSL module with the naga version used, and the grammar check derives it from the productions of the WGSL grammar (syntax only: no types, no other rules of the specification). Front ends run: naga 30.0.2 and that grammar check; no other WGSL implementation, such as Tint, was run. The grammar check assumes that its productions are copied correctly from the specification and that the WGSL grammar is unambiguous; neither is proven. Says nothing about other WGSL implementations or about the values computed on a GPU"⟩,
  ⟨"wesl_package_links", .tested,
    s!"experiments/evident-kernels/check.sh: link-check links the entry `generate entry {p.text}`, which imports every public function of this module from evident_kernels::shaders::PACKAGE, with the wesl crate 0.6.0 (default CompileOptions), and requires as many package functions in the result as Evidentc.Wesl.Package.link keeps; naga --input-kind wgsl (naga-cli 30.0.2) validates the linked WGSL",
    "importing all public functions of this module into one entry links with wesl 0.6.0 and the linked WGSL validates with the naga version used. Says nothing about other entries, other WESL linkers or versions, or the values computed on a GPU"⟩]

open Evidentc.Report (Target Layer ManifestClaim)

/-- The target and the layer of each claim id of the manifests (`Evidentc.Report`). A
claim is in the layer of the last step of the pipeline that its scope or evidence covers;
an assumption that the semantics of a target AST agrees with the language is in the layer
`execution`. A claim id that is not listed here is refused by `manifest`. -/
def classify : String → Option (Target × Layer)
  | "step_injective" | "zero_fixed" | "nonzero_preserved" | "contract_output_nonzero"
  | "reference_vectors" | "reference_check_value" | "reference_matches_python"
  | "reference_matches_crc_hqx" | "mutants_change_only_model_layer"
  | "accepted_values_uniform" | "masked_reference_matches_python" | "pixel_reference_matches_python"
  | "pixel_bridge_to_masked_word" => some (.shared, .model)
  | "ir_lowering_exact" | "program_matches_reference" | "program_checked" | "bounds_sound"
  | "program_matches_reference_known" | "program_matches_vectors" | "masked_program_checked"
  | "masked_program_matches_model" | "masked_all_ones" | "masked_unselected_unchanged"
  | "masked_known" | "masked_controls_refuted" | "pixel_program_checked"
  | "pixel_program_matches_model" | "pixel_unselected_unchanged" | "pixel_known"
  | "pixel_controls_refuted" => some (.shared, .lowering)
  | "rust_lowering_exact" | "rust_ast_denotes_model" | "rust_ast_denotes_program"
  | "masked_rust_ast_denotes_model" | "pixel_rust_ast_denotes_model" => some (.rust, .lowering)
  | "wgsl_lowering_exact" | "wgsl_ast_denotes_model" | "wgsl_ast_denotes_program"
  | "masked_wgsl_ast_denotes_model" | "pixel_wgsl_ast_denotes_model" => some (.wesl, .lowering)
  | "rust_printer_faithful" | "rust_output_parses" | "masked_rust_output_parses"
  | "pixel_rust_output_parses" => some (.rust, .printing)
  | "wgsl_printer_faithful" | "wesl_output_validates" | "masked_wesl_output_validates"
  | "pixel_wesl_output_validates" => some (.wesl, .printing)
  | "contract_input_enforced" => some (.rust, .linking)
  | "wesl_package_links" => some (.wesl, .linking)
  | "rust_semantics_faithful" | "period_full" | "cpu_matches_lean" | "cpu_step_matches_oracle"
  | "cpu_matches_reference" | "host_helper_compiles" | "generated_code_keeps_nonzero"
  | "oracle_tests_detect_mutants" | "rust_tests_detect_mutants"
  | "masked_cpu_matches_reference" | "pixel_cpu_matches_reference"
  | "pixel_host_loop_matches_word" => some (.rust, .execution)
  | "pixel_host_iteration" => some (.shared, .execution)
  | "wgsl_semantics_faithful" | "contract_input_wgsl_direct" | "gpu_matches_lean" | "gpu_values"
  | "gpu_values_other_platforms" | "wesl_tests_detect_mutants" | "wgsl_uniform_control_flow"
  | "little_endian_buffer" | "cpu_gpu_agreement" | "masked_gpu_values" | "pixel_gpu_values" =>
    some (.wesl, .execution)
  | _ => none

/-- The GPU test of this crate on lavapipe, as run by experiments/gpu-conformance/run.sh. -/
def lavapipeEvidence : String :=
  "cargo test --features gpu-test of this crate (wesl_on_gpu_matches_lean_vectors, which links the entry that imports the function from evident_kernels::shaders::PACKAGE with wesl 0.6.0 and runs it as a compute shader with wgpu 30.0.2, Vulkan backend), run by experiments/gpu-conformance/run.sh on Mesa lavapipe (the llvmpipe Vulkan driver, which runs on the CPU; tested with mesa-vulkan-drivers 25.2.8-0ubuntu0.24.04.5, adapter \"llvmpipe (LLVM 20.1.2, 256 bits)\"); run.sh fails unless the test ran all functions of the package, none skipped; recorded in experiments/gpu-conformance/records/lavapipe.json (run of 2026-12-05)"

/-- The scope of the GPU test of module `p` on lavapipe, on `n` vectors. -/
def lavapipeScope (p : ModPath) (n : Nat) : String :=
  s!"on lavapipe, each function of src/shaders/{p.text}.wesl returns the Lean reference on every one of the {n} rows of src/{p.text}/vectors.txt. Says nothing about other inputs, GPU hardware, other drivers or other wgpu versions"

/-- The claim `gpu_values` of the per-model manifest, about the per-model WGSL that is not
run, replaced by the GPU test of the module as this crate ships it, and the claim that the
values elsewhere are not tested. -/
def gpuClaims (p : ModPath) (n : Nat) : List Evidentc.Claim := [
  ⟨"gpu_values", .tested, lavapipeEvidence, lavapipeScope p n⟩,
  gpuElsewhere "gpu_values"]
where
  gpuElsewhere (c : String) : Evidentc.Claim :=
    ⟨"gpu_values_other_platforms", .unknown, "none",
      s!"the values that the WESL functions compute on GPUs, drivers, browsers or wgpu versions other than those named in the supports of {c}, or on inputs outside the tested ones, are not tested"⟩

/-- The names of the functions of module `p` printed from ASTs (`Canonical.kernels`). -/
def kernelNames (p : ModPath) : String :=
  match Canonical.kernels.find? (·.1 == p) with
  | some (_, fs, _) => ", ".intercalate (fs.map (·.name))
  | none => ""

/-- The functions of module `p` have a loop: the canonical form of one of their ASTs holds a
`for` statement. The scopes of the printer checks name loops only for such a module. -/
def hasLoop (p : ModPath) : Bool :=
  match Canonical.kernels.find? (·.1 == p) with
  | some (_, fs, ws) => (fs ++ ws).any fun f => (f.canonical.splitOn "(for ").length > 1
  | none => false

/-- The check of the printer of `lang` (`rust` or `wgsl`) on the kernels, by printer-check
and, for WGSL, by the grammar check. -/
def printerEvidence (lang : String) : String :=
  let (parser, file) := if lang == "rust" then
      ("syn 2.0.119 (syn::parse_file)", "src/<domain>/<model>.rs")
    else
      ("naga 30.0.2 (naga::front::wgsl::parse_str, then the naga validator)",
        "src/shaders/<domain>/<model>.wesl with `public ` removed before `fn` at the start of each line")
  let grammar := if lang == "rust" then "" else
      s!"; `lake exe generate wgsl-grammar` reads the same file with {wgslGrammarCheck}, writes each function in the same form (a literal with the type its suffix gives: 13u is u32, 13 is AbstractInt) and requires it to equal the AST"
  let teeth := if lang == "rust" then "fails on the functions that check.sh lists" else
      "fails in printer-check and in the grammar check on the functions that check.sh lists for each"
  let choice := if lang == "rust" then "the two values of every if expression" else
      "the first two arguments of every select, the values when the condition fails and holds,"
  let (same, pass) := if lang == "rust" then ("The same check", "passes") else ("The same checks", "pass")
  let (count, suffix) := if lang == "rust" then ("eight", "") else ("nine", "the suffix u of literals dropped; ")
  s!"experiments/evident-kernels/check.sh (rustc 1.97.1, x86_64 Linux): `lake exe generate asts` writes each {lang} AST of the kernels in the canonical form of EvidentKernels.Canonical; printer-check parses {file} with {parser}, writes the function of the same name in the same form and requires the two to be equal{grammar}. {same} on `lake exe generate printed {lang}` {pass}, and on that text changed as {count} broken printers would print it (the tokens of << and >> swapped; parentheses dropped; the tokens of + and * swapped in WGSL, and the methods wrapping_add and wrapping_mul in Rust; {choice} swapped; the comparison tokens < and == swapped; {suffix}the tokens & and | swapped; the tokens + and - swapped in WGSL, and the methods wrapping_add and wrapping_sub in Rust; the tokens / and % swapped) {teeth}"

/-- The scope of the Rust printer check on module `p`. -/
def rustPrinterScope (p : ModPath) : String :=
  s!"the Rust functions {kernelNames p} in src/{p.text}.rs parse with syn to the Rust ASTs they are printed from: the same name, parameters and their types (an array [u32; N] and a reference &mut to one included), result type, statements in order (let mut, let, assignment, compound assignment and its operator, assignment through a reference{if hasLoop p then ", for loops with their pattern, range bounds and body" else ""}) and expression trees (operators, method calls with their receiver and argument, if expressions with their comparison and their two values, array expressions and their elements, indexing, operands and their grouping, literal values; an integer literal has no suffix). Parentheses are compared through the tree they give, not as text; comments, layout and the other items of the file are not compared. Says nothing about other ASTs (for those the claim stays assumed), or about rustc where it would parse the text differently from syn"

/-- The scope of the WGSL printer check on module `p`. -/
def wgslPrinterScope (p : ModPath) : String :=
  s!"the WGSL functions {kernelNames p} in src/shaders/{p.text}.wesl, with `public` removed, parse with naga to the WGSL ASTs they are printed from: the same name, parameters and their types (array<u32, N> and ptr<function, array<u32, N>> included), result type, var and let declarations, assignments, stores through a pointer{if hasLoop p then ", for loops (their initializer, condition, increment and body)" else ""} and return in source order, and expression trees (operators, operands and their grouping, select calls with their comparison and which value is taken when it holds, array value constructors and their arguments, indirection and indexing, literal values with the type naga gives them). The comparison is on naga's IR, after its type inference and constant evaluation, and naga accepts text that the WGSL grammar rejects (x ^ x << 13u), so the same text is also read with the productions of the WGSL grammar (the subset of EvidentKernels.WgslGrammar), which give the same trees, with every literal suffixed u as printed. Front ends that checked the text: naga 30.0.2 and that grammar check (syntax only); no other WGSL implementation, such as Tint, was run. The grammar check assumes that its productions are copied correctly from the specification and that the WGSL grammar is unambiguous; neither is proven. Says nothing about other ASTs (for those the claim stays assumed), other naga versions or other WGSL implementations"

/-- The scope of the GPU test of the function `f` of module `p` on lavapipe, on the `n` rows
of `file`, the test vector file of `f` in the directory of the module. -/
def lavapipeFnScope (p : ModPath) (f file : String) (n : Nat) : String :=
  s!"on lavapipe, the function {f} of src/shaders/{p.text}.wesl returns the Lean reference on every one of the {n} rows of src/{p.text}/{file}. Says nothing about other inputs, GPU hardware, other drivers or other wgpu versions"

/-- For a model whose per-model manifest has neither `gpu_values` nor `gpu_matches_lean`, the
claims that the GPU test of this crate bears on, one per function: the claim, whether the
test replaces it (a claim that the function is not run on a GPU) or is a further support of
it, the function and its test vector file. -/
def gpuTests (p : ModPath) : List (String × Bool × String × String) :=
  if p == ⟨"image", "tile_pattern"⟩ then
    [("cpu_gpu_agreement", false, "tile_pattern_word", "vectors.txt"),
     ("masked_gpu_values", true, "tile_pattern_masked_word", "vectors_masked.txt"),
     ("pixel_gpu_values", true, "tile_pattern_masked_pixel", "vectors_pixel.txt")]
  else []

/-- The claims of `gpuTests p`, as the text that names them: `a and b`, `a, b and c`. -/
def gpuTestClaims (p : ModPath) : String :=
  match ((gpuTests p).map (·.1)).reverse with
  | last :: rest@(_ :: _) => ", ".intercalate rest.reverse ++ " and " ++ last
  | cs => " and ".intercalate cs

/-- Further supports of a claim of the per-model manifest of `p`, from the tests of this
crate. `n` is the number of rows of the test vector file of the model, and `rows` the number
of rows of each test vector file of the model, by name. -/
def furtherSupports (p : ModPath) (n : Nat) (rows : List (String × Nat)) (c : String) :
    List EvidentStd.Assurance.Support :=
  match c, (gpuTests p).find? (·.1 == c) with
  | _, some (_, false, f, file) =>
    [⟨.tested, lavapipeEvidence, lavapipeFnScope p f file ((rows.lookup file).getD 0), []⟩]
  | c, _ => supports c
where
  supports : String → List EvidentStd.Assurance.Support
  | "gpu_matches_lean" => [⟨.tested, lavapipeEvidence, lavapipeScope p n, []⟩]
  | "rust_printer_faithful" => [⟨.tested, printerEvidence "rust", rustPrinterScope p, []⟩]
  | "wgsl_printer_faithful" => [⟨.tested, printerEvidence "wgsl", wgslPrinterScope p, []⟩]
  | _ => []

/-- The claim that the crate's tests detect the mutants of the kernels of `p` in `target`
(`rust` or `wesl`) that `mutants.py` selects by default, from `mutants.py --counts`: one
`(function, mutants, equivalent)` per kernel. -/
def mutantClaim (p : ModPath) (target : String) (rows : List (String × Nat × Nat)) :
    Evidentc.Claim :=
  let see := if (gpuTests p).isEmpty then "gpu_values or gpu_matches_lean" else gpuTestClaims p
  let rust := target == "rust"
  let file := if rust then s!"src/{p.text}.rs" else s!"src/shaders/{p.text}.wesl"
  let test := if rust then "rust_matches_lean_vectors" else "wesl_on_gpu_matches_lean_vectors"
  let run := if rust then
      "experiments/evident-kernels/check.sh (rustc 1.97.1, x86_64 Linux): cargo test --features random,checksum,image"
    else
      s!"experiments/gpu-conformance/run.sh on Mesa lavapipe (see {see}; recorded in experiments/gpu-conformance/records/lavapipe.json): cargo test --features gpu-test"
  let ops := if rust then
      "^ by | and by &, ^= by |= and by &=, << by >> and >> by <<, & by | and | by &, the methods wrapping_add by wrapping_sub and by wrapping_mul, wrapping_mul by wrapping_add, wrapping_sub by wrapping_add and rotate_left by rotate_right, % by / and / by %, < by <= and == by !=, the two values of an if expression swapped"
    else
      "^ by | and by &, ^= by |= and by &=, << by >> and >> by <<, & by | and | by &, + by - and by *, - by +, * (a product) by +, % by / and / by %, < by <= and == by !=, the increment ++ of a loop by --, the first two arguments of a select swapped"
  let counts := "; ".intercalate (rows.map fun (f, m, e) =>
    s!"{f}: {m} mutants, {m - e} detected, {e} equivalent")
  ⟨s!"{target}_tests_detect_mutants", .tested,
    s!"experiments/evident-kernels/mutants.py {target}, run by {run} on each mutated copy of the crate; the script fails unless every mutant fails the test {test} of this model and no test of another model, except the mutants it lists as equivalent, which must survive. The counts are those of mutants.py {target} --counts",
    s!"the mutants of the kernels in {file} that mutants.py selects by default (one change in one line, at one occurrence of each distinct line; the changes are exactly these: {ops}; an integer constant n by n - 1 and by n + 1, keeping a shift amount below 32 and an index inside its array; no other operator is changed): {counts}. Mutation score: every mutant not listed as equivalent is detected. The equivalent mutants are argued by hand to return the same value on every input, not proven. Says nothing about other kinds of faults (a deleted line, a wrong variable, two changes at once), or about the other occurrences of a line (mutants.py --all, not run in CI)"⟩

/-- `mutants.py --counts` output for module `p`: `(function, mutants, equivalent)` for each
of its kernels, in order. -/
def readCounts (p : ModPath) (path : System.FilePath) : IO (List (String × Nat × Nat)) := do
  let rows ← (← IO.FS.lines path).toList.filterMapM fun l =>
    match l.splitOn " " with
    | [m, f, n, e] =>
      if m != p.text then pure none else
      match n.toNat?, e.toNat? with
      | some n, some e => pure (some (f, n, e))
      | _, _ => throw (IO.userError s!"{path}: bad line {l}")
    | _ => throw (IO.userError s!"{path}: bad line {l}")
  if rows.isEmpty then throw (IO.userError s!"{path}: no kernel of {p.text}")
  pure rows

/-- The per-model manifest at `src` as this crate ships it, one claim per line: the claim
`wesl_output_validates` replaced by `weslClaims p`, the claim `gpu_values` (if any) by
`gpuClaims`; for a model of `gpuTests`, each claim there that the GPU test replaces by a
tested claim of the same id, and the claim `gpu_values_other_platforms` by the crate's; the
further supports of `furtherSupports`, the claims about the mutation testing of the crate's
tests (`mutantClaim`, from the `mutants.py --counts` output in `rustCounts` and
`weslCounts`), and, for each claim, its target and layer (`classify`). `vectors` is the test
vector file of the model, whose rows the GPU test runs, and `more` the further test vector
files of a model whose functions take arguments of different shapes. Fails on a claim that
`classify` does not know, on a claim of `gpuTests` that the manifest lacks, and on a claim id
that would be listed twice. -/
def manifest (p : ModPath) (src vectors rustCounts weslCounts : System.FilePath)
    (more : List System.FilePath := []) : IO UInt32 := do
  let lines := (← IO.FS.readFile src).splitOn "\n"
  let isClaim (l : String) := l.startsWith "    {\"claim\": "
  let before := lines.takeWhile (!isClaim ·)
  let claimLines := (lines.drop before.length).takeWhile isClaim
  let after := lines.drop (before.length + claimLines.length)
  let claims ← claimLines.mapM fun l =>
    IO.ofExcept (Lean.Json.parse (l.trimRight.dropRightWhile (· == ',')) >>= Evidentc.Report.parseClaim)
  unless (claims.filter (·.id == "wesl_output_validates")).length == 1 do
    IO.eprintln s!"{src}: expected one claim wesl_output_validates"
    return 1
  let count (f : System.FilePath) : IO Nat := do
    pure ((← IO.FS.lines f).filter fun l => !l.startsWith "#").size
  let n ← count vectors
  let rows ← (vectors :: more).mapM fun f => do pure (f.fileName.getD "", ← count f)
  for (c, _) in gpuTests p do
    unless claims.any (·.id == c) do
      IO.eprintln s!"{src}: expected a claim {c}, which the GPU test of {p.text} bears on"
      return 1
  -- The claim that the values elsewhere are not tested: the crate's, unless gpu_values gives
  -- it; for a model of `gpuTests`, it replaces the per-model one.
  let elsewhere := if (gpuTests p).isEmpty then "gpu_matches_lean" else gpuTestClaims p
  let gpu := if claims.any (·.id == "gpu_values") then [] else [gpuClaims.gpuElsewhere elsewhere]
  let claims := claims.flatMap (fun c =>
      if c.id == "wesl_output_validates" then weslClaims p
      else if c.id == "gpu_values" then gpuClaims p n
      else if c.id == "gpu_values_other_platforms" && !(gpuTests p).isEmpty then []
      else match (gpuTests p).find? (·.1 == c.id) with
        | some (_, true, f, file) =>
          [⟨c.id, .tested, lavapipeEvidence, lavapipeFnScope p f file ((rows.lookup file).getD 0)⟩]
        | _ => [c]) ++ gpu ++
    [mutantClaim p "rust" (← readCounts p rustCounts), mutantClaim p "wesl" (← readCounts p weslCounts)]
  let ids := claims.map (·.id)
  for c in ids do
    unless (ids.filter (· == c)).length == 1 do
      IO.eprintln s!"{src}: the claim {c} would be listed twice"
      return 1
  let mut out := #[]
  for c in claims do
    let some (t, l) := classify c.id
      | IO.eprintln s!"{src}: no target and layer for the claim {c.id}"; return 1
    out := out.push (ManifestClaim.json ⟨c, t, l, furtherSupports p n rows c.id⟩)
  unless after.head? == some "  ]" do
    IO.eprintln s!"{src}: expected the claims to end the manifest"
    return 1
  IO.print ("\n".intercalate (before ++ [",\n".intercalate (out.toList.map ("    " ++ ·))] ++ after))
  pure 0

/-- The assurance report of the manifests under `dir` (`<domain>/<model>.json`), in the
order of their paths (`Evidentc.Report.report`). -/
def report (dir : System.FilePath) : IO UInt32 := do
  let mut ms := #[]
  for d in ← dir.readDir do
    for f in ← d.path.readDir do
      unless f.fileName.endsWith ".json" do
        IO.eprintln s!"not a manifest: {f.path}"; return 1
      match Evidentc.Report.parseManifest (← IO.FS.readFile f.path) with
      | .ok cs => ms := ms.push (s!"{d.fileName}/{f.fileName.dropRight 5}", cs)
      | .error e => IO.eprintln s!"{f.path}: {e}"; return 1
  IO.print (Evidentc.Report.report "Assurance report: crates/evident-kernels"
    "the manifests crates/evident-kernels/manifests/<domain>/<model>.json by `lake exe generate report` of experiments/evident-kernels"
    (ms.qsort (·.1 < ·.1)).toList)
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "manifest" :: path :: src :: vectors :: rustCounts :: weslCounts :: more =>
    let some m := kernelsPackage.modules.find? (·.path.text == path)
      | IO.eprintln s!"no module {path}"; pure 2
    manifest m.path src vectors rustCounts weslCounts (more.map System.FilePath.mk)
  | ["report", dir] => report dir
  | ["modules"] =>
    for m in kernelsPackage.modules do IO.println m.path.text
    pure 0
  | ["entry", path] =>
    let some m := kernelsPackage.modules.find? (·.path.text == path)
      | IO.eprintln s!"no module {path}"; pure 2
    IO.print (entry kernelsPackage m)
    pure 0
  | ["layout", dir] => layout dir
  | ["wgsl-grammar", dir] => wgslGrammar dir
  | ["asts"] =>
    for (p, rust, wgsl) in Canonical.kernels do
      for f in rust do IO.println s!"rust {p.text} {f.name} {f.canonical}"
      for f in wgsl do IO.println s!"wgsl {p.text} {f.name} {f.canonical}"
    pure 0
  | ["printed", lang, path] =>
    let some (_, rust, wgsl) := Canonical.kernels.find? (·.1.text == path)
      | IO.eprintln s!"no module {path}"; pure 2
    let fs ← match lang with
      | "rust" => pure rust
      | "wgsl" => pure wgsl
      | _ => IO.eprintln s!"unknown language {lang}"; return 2
    IO.println ("\n\n".intercalate (fs.map (·.text)))
    pure 0
  | _ =>
    IO.eprintln ("usage: generate (modules | entry DOMAIN/MODEL | layout DIR | asts | wgsl-grammar DIR | printed (rust | wgsl) DOMAIN/MODEL | " ++
      "manifest DOMAIN/MODEL FILE VECTORS RUST-COUNTS WESL-COUNTS [VECTORS...] | report DIR)")
    pure 2

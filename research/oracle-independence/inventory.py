#!/usr/bin/env python3
"""Build the oracle-independence inventory of the verification suites.

Usage: python3 -I research/oracle-independence/inventory.py [--check]

Run from the root of the repository. It reads the files of the base revision (no Lean, no cargo),
resolves every producer locator (a file and a regular expression) to file:line, traces the
imports of the producers that can be traced mechanically (the `#[path]` includes of the GPU
programs, the Python imports of the independent checkers), classifies the tested claims of the
experiments that were not traced by hand by the pattern of their identifier, and writes
research/oracle-independence/inventory.json. With --check it fails if the written file differs
from the committed one (the inventory is reproducible from the tree).

Oracle classes and defect classes are defined in README.md (pre-registration).
"""
import ast
import json
import os
import re
import sys

ROOT = os.getcwd()
OUT = os.path.join(ROOT, "research/oracle-independence/inventory.json")

INDEPENDENT_STRICT = {"A-ext", "F-ext"}
INDEPENDENT_LENIENT = {"A-ext", "A-int", "F-ext"}

# What each oracle class can detect (README, pre-registration table; A split into A-ext and
# A-int, a refinement recorded as a deviation).
DETECTS = {
    "A-ext": ["S", "G", "P", "T", "SH", "R"],
    "A-int": ["S-transcription", "G", "P", "T", "SH-code", "R"],
    "B": ["G", "P", "T", "R"],
    "C": ["G-if-lowerings-differ", "P-if-printers-differ", "T", "R-one-side"],
    "D": ["G-invalid-only", "P-syntax-type-only", "R-invalidating"],
    "E": ["R"],
    "F-self": ["G-proven-region"],
    "F-ext": ["S-for-stated-relation", "G-if-proof-reaches-code", "SH", "R"],
    "M": [],
    "structural": [],
    "measurement": [],
}

ORACLE_CLASSES = ["A-ext", "A-int", "B", "C", "D", "E", "F-self", "F-ext", "M", "structural", "measurement"]


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def locate(path, pattern):
    """file:line of the first line of `path` matching `pattern`; fails if there is none."""
    rx = re.compile(pattern)
    for i, line in enumerate(read(path).splitlines(), 1):
        if rx.search(line):
            return f"{path}:{i}"
    raise SystemExit(f"locator not found: {path} /{pattern}/")


def L(path, pattern):
    return (path, pattern)


# ---------------------------------------------------------------------------------------------
# Hand-traced rows. Each row: suite, claim, status, checks (a list of oracles), shared, s_applicable,
# note. Each oracle: class, producer locator, what it compares.
# `shared`: independent | same-model | same-artifact | shared-code | n/a.
#   same-model: the expected value and the code under test are both derived from one model
#   definition (a defect in it reaches both). same-artifact: the expected value is the evaluation
#   of the very program that is lowered. shared-code: the producer includes the code under test.
# `s_applicable`: False for compiler fixtures, whose model is not meant to match anything outside
#   the repository; a wrong specification is then not a defect class of interest.
# ---------------------------------------------------------------------------------------------

G = "tests/generation"
XOR_MODEL = L(f"{G}/Reference/Model.lean", r"^def xorshift32 : List Op")
XOR_ORACLE = L(f"{G}/Main.lean", r"^def oracle \(seed count")
XOR_RUST = L(f"{G}/Reference/RustLower.lean", r"^def xorshift32Rust : FnDef")
XOR_WGSL = L(f"{G}/Reference/WgslLower.lean", r"^def xorshift32Wgsl : FnDef")

HAND = []


def row(suite, claim, status, checks, shared, note, s_applicable=True, gated=None):
    HAND.append(dict(suite=suite, claim=claim, status=status, checks=checks, shared=shared,
                     note=note, s_applicable=s_applicable, gated=gated, traced="hand"))


def chk(cls, producer, compares):
    return dict(cls=cls, producer=producer, compares=compares)


def anchor(cls, producer):
    """The same vectors that a B check compares with are checked by an independent oracle."""
    return dict(cls=cls, producer=producer, compares="anchor: the same vectors file is checked by this independent oracle", via="anchor")


# tests/generation: the reference model xorshift32
row(G, "cpu_step_matches_oracle", "tested",
    [chk("B", XOR_ORACLE, "generated Rust step vs vectors.txt = Reference.step (evalOps xorshift32)")],
    "same-model",
    "vectors and generated code both come from the op list `xorshift32` (Model.lean); the Rust is "
    "(Ir.lower xorshift32).toRust (RustLower.lean). A wrong shift amount in the op list changes both.")
row(G, "period_full", "tested",
    [chk("A-ext", L(f"{G}/generate.sh", r"assert_eq!\(steps, \(1u64 << 32\) - 1"),
         "Rust step from seed 1 returns after 2^32-1 steps: a full-period triple (Marsaglia 2003)")],
    "independent",
    "A property from the literature, not from the model; detects only those wrong triples that are "
    "not full-period (measured by control C2). Runs only with --exhaustive.", gated="--exhaustive")
row(G, "generated_code_keeps_nonzero", "tested",
    [chk("B", L(f"{G}/Reference/Contract.lean", r"^theorem stepContract_sound"),
         "every nonzero u32 stays nonzero (the model's contract) and xorshift32_next agrees with the step"),
     chk("C", L(f"{G}/generate.sh", r"fn exhaustive_nonzero_and_next"), "xorshift32_next vs the step: two outputs of one generator")],
    "same-model", "The property holds for every xorshift triple, so it cannot detect a wrong shift amount.",
    gated="--exhaustive")
for c in ("rust_output_parses", "host_helper_compiles"):
    row(G, c, "tested", [chk("D", None, "rustc -Dwarnings accepts the generated crate")], "n/a", "")
row(G, "wesl_output_validates", "tested",
    [chk("D", None, "naga validates the WGSL; rejects the shift amount 32 (a required rejection)")], "n/a", "")
row(G, "wesl_package_links", "tested",
    [chk("D", None, "wesl links the entry, naga validates the result"),
     chk("B", L(f"{G}/Main.lean", r"lean-link-keeps|Package.link"), "number of kept functions = the Lean linking model")],
    "same-model", "")
row(G, "rust_printer_faithful", "tested",
    [chk("B", L(f"{G}/Reference/Canonical.lean", r"."), "syn parse of the printed text = the Lean AST it was printed from"),
     chk("D", None, "syn parses the text")],
    "same-artifact", "Detects a printer error only (P); the AST is the one the generator lowered.")
row(G, "wgsl_printer_faithful", "tested",
    [chk("B", L(f"{G}/Reference/Canonical.lean", r"."), "naga parse of the printed WGSL = the Lean AST"),
     chk("D", None, "naga parses and validates")],
    "same-artifact", "Detects P only.")
row(G, "rust_tests_detect_mutants", "tested", [chk("M", L(f"{G}/mutants.py", r"."), "mutants of the generated Rust fail the vector test")], "n/a", "")
row(G, "gpu_matches_lean", "unknown",
    [chk("B", XOR_ORACLE, "WESL step on a GPU vs vectors.txt (not run in the generation job)")], "same-model",
    "Run only in tests/gpu-conformance/run.sh (records/lavapipe.json).")
# fixtures
FIX_AS = L(f"{G}/Main.lean", r"^def oracleArrayState")
FIX_GD = L(f"{G}/Main.lean", r"^def oracleGuardedDiv")
row(G, "fixture_cpu_matches_oracle", "tested",
    [chk("B", FIX_AS, "Rust of array_state vs Constructs.ArrayState.next (plain BitVec model)"),
     chk("B", FIX_GD, "Rust of guarded_div vs Constructs.GuardedDiv.divRem")],
    "independent",
    "The value models `next` and `divRem` use Lean core BitVec only; the IR programs are written "
    "separately and proven equal (program_eval). The oracle shares no code with the lowering or the printers.",
    s_applicable=False)
row(G, "fixture_wgsl_constructs", "tested",
    [chk("A-int", L(f"{G}/check.sh", r"grep -F"), "hand-written expected lines (array<u32, 4> return, *state store, select guard, nine params)")],
    "independent", "Structural presence of a construct, not values.", s_applicable=False)
row(G, "fixture_wesl_output_validates", "tested", [chk("D", None, "naga validates; rejects four broken variants")], "n/a", "", s_applicable=False)
row(G, "fixture_wesl_package_links", "tested", [chk("D", None, "wesl links, naga validates")], "n/a", "", s_applicable=False)
row(G, "fixture_rust_tests_detect_mutants", "tested", [chk("M", L(f"{G}/mutants.py", r"."), "mutants fail the vector test")], "n/a", "", s_applicable=False)
row(G, "fixture_gpu_matches_lean", "unknown", [chk("B", FIX_AS, "WESL on a GPU vs vectors (run in gpu-conformance only)")], "independent", "", s_applicable=False)
# proven claims of the generation manifest
for c, thm, cls in [
    ("step_injective", "theorem step_injective", "F-self"),
    ("zero_fixed", "theorem step_zero", "F-self"),
    ("nonzero_preserved", "theorem step_ne_zero", "F-self"),
]:
    row(G, c, "proven", [chk(cls, L(f"{G}/Reference/Model.lean", thm), "kernel-checked property of the model")], "same-model",
        "True of every xorshift triple: says nothing about whether (13, 17, 5) was intended.")
for c, f, thm in [
    ("ir_lowering_exact", "Reference/Ir.lean", r"theorem eval_lower"),
    ("rust_ast_denotes_model", "Reference/RustLower.lean", r"^theorem xorshift32Rust_eval"),
    ("wgsl_ast_denotes_model", "Reference/WgslLower.lean", r"^theorem xorshift32Wgsl_eval"),
    ("contract_output_nonzero", "Reference/Contract.lean", r"theorem"),
]:
    row(G, c, "proven", [chk("F-self", L(f"{G}/{f}", thm), "AST/IR denotes the model, under assumed target semantics")], "same-model", "")
row(G, "fixture_reference_vectors", "proven",
    [chk("F-self", L(f"{G}/Constructs/ArrayState.lean", r"theorem reference_vectors"),
         "kernel evaluates the model on hand-written known values (provenance of the values not stated)"),
     chk("F-ext", L(f"{G}/Constructs/GuardedDiv.lean", r"theorem divRem_toNat"), "divRem equals Nat / and % of Lean core for d != 0")],
    "independent", "divRem_toNat relates the model to Lean core's Nat division; the known values of ArrayState have no cited source.",
    s_applicable=False)
for c in ("fixture_ir_matches_model", "fixture_rust_ast_denotes_model", "fixture_wgsl_ast_denotes_model"):
    row(G, c, "proven", [chk("F-self", L(f"{G}/Constructs/GuardedDiv.lean", r"theorem program_eval"), "IR/AST denotes the value model")], "independent", "", s_applicable=False)
# unrecorded checks of generation/check.sh (no manifest claim of their own)
row(G, "check:drift (step 2)", "check",
    [chk("E", L(f"{G}/check.sh", r"diff -r --exclude=target out/regen"), "fresh regeneration vs committed expected/")],
    "same-artifact", "Detects any change; accepts any output once regenerated and committed (control C5).")
row(G, "check:fingerprints (step 3)", "check",
    [chk("C", L(f"{G}/check.sh", r"fingerprints: each layer"), "sha256sum of the layer text vs Lean's fingerprint"),
     chk("E", L(f"{G}/check.sh", r"fingerprints: each layer"), "vs the manifest's committed fingerprint")],
    "same-artifact", "")
row(G, "check:negation printing (step 6)", "check",
    [chk("B", L(f"{G}/F32NegPrint.lean", r"."), "syn/naga parse = the tree it was printed from"), chk("D", None, "rustc -D warnings, naga")],
    "same-artifact", "Detects P only.", s_applicable=False)

# tests/conformance-harness
CH = "tests/conformance-harness"
row(CH, "runner_matches_lean", "tested",
    [chk("B", L(f"{CH}/ConformanceHarness/Verdict.lean", r"def verdict|def classify"), "Rust runner decides the rows of the Lean table alike")],
    "independent", "The runner is a hand port of the Lean definitions; the Lean definitions are the harness's own spec (no external spec exists).")
row(CH, "two_sum_rust", "tested",
    [chk("B", L("experiments/two-sum/Main.lean", r'\| \["vectors"\]'), "emitted Rust vs the model's vectors via the shared runner"),
     chk("A-ext", L("experiments/two-sum/check_vectors.py", r"^def main"), "the vectors checked by check_vectors.py (IEEE 754, exact rationals) before any target")],
    "same-artifact", "B is anchored by A-ext on the same vectors file (check.sh runs it first).")
row(CH, "splitmix64_rust", "tested",
    [chk("B", L("experiments/splitmix64/Main.lean", r'\| \["vectors"\]'), "emitted Rust vs the model's vectors"),
     chk("A-ext", L("experiments/splitmix64/check_vectors.py", r"def next_state|def "), "vectors checked against Vigna's reference C, transcribed")],
    "same-artifact", "")
row(CH, "nan_bits_reproduced", "refuted",
    [chk("C", L("experiments/two-sum/vectors_cpu.rs", r"."), "NaN-bit count of the adapter vs that of vectors_cpu.rs")], "shared-code", "")
row(CH, "negative_controls", "tested", [chk("M", L(f"{CH}/verify_record.py", r"."), "stale/fabricated record, wrong comparator, skipped, wrong encoding")], "n/a", "")
row(CH, "agreeing_mutants", "tested", [chk("M", L(f"{CH}/check.sh", r"mutant"), "two builds of one mutant agree; the verdict against the model fails")], "n/a",
    "A recorded control of class C: two targets that agree on a wrong result.")
for c in ("contract_properties", "outcomes_and_verdict"):
    row(CH, c, "proven", [chk("F-self", L(f"{CH}/ConformanceHarness/Contract.lean", r"theorem"), "properties of the repository's own definitions")], "same-model", "")

# tests/graph-generators
GG = "tests/graph-generators"
GGPY = L(f"{GG}/check_vectors.py", r"^def weakly_connected")
row(GG, "python_oracle", "tested", [chk("A-int", GGPY, "union-find, Kahn, brute-force enumeration, written from PREREGISTRATION.md")], "independent", "")
row(GG, "lean_vectors", "tested", [chk("B", L(f"{GG}/Main.lean", r"vectors"), "Lean counts of well-formed graphs"), chk("A-int", GGPY, "rechecked by check_vectors.py")], "independent", "")
row(GG, "class_witnesses", "tested", [chk("B", L(f"{GG}/Main.lean", r"class"), "Lean classification"), chk("A-int", GGPY, "class recomputed in Python")], "independent", "")
row(GG, "enumeration_counts", "tested", [chk("A-int", L(f"{GG}/check_vectors.py", r"^def enumerate_small"), "brute-force enumeration vs Lean counts")], "independent", "")
row(GG, "shrink_runs", "tested", [chk("B", L(f"{GG}/Main.lean", r"shrink"), "Lean shrinker"), chk("A-int", GGPY, "shrunk graph is a local minimum, rechecked")], "independent", "")
row(GG, "edge_removal_disconnects", "tested", [chk("B", L(f"{GG}/Main.lean", r"remov"), "Lean count"), chk("A-int", GGPY, "rechecked in Python")], "independent", "")
row(GG, "negative_controls", "tested", [chk("M", L(f"{GG}/Main.lean", r"mutant"), "mutant generators leave the family")], "n/a", "")
for c in ("bfs_coverage", "bfs_coverage_prediction"):
    row(GG, c, "tested", [chk("measurement", L(f"{GG}/records/certifying-bfs.json", r"."), "a committed coverage record")], "n/a", "A measurement, not a correctness claim.")

# tests/reference-realization
RR = "tests/reference-realization"
row(RR, "sampled_agreement", "tested",
    [chk("F-ext", L(f"{RR}/ReferenceRealization/Proof/Enclosure.lean", r"^theorem (enclose_sound|expEnclose_sound)"), "enclosure proven to contain Real.exp (mathlib)"),
     chk("A-ext", L(f"{RR}/check.sh", r"getcontext|import decimal|from decimal"), "edge control against e^x to 60 digits (Python decimal)")],
    "independent", "Shares mathlib Real.exp and the Lean kernel with the universal bound of exp-f32 (README table).")
row(RR, "sampled_sweep", "tested", [chk("F-ext", L(f"{RR}/ReferenceRealization/Proof/Enclosure.lean", r"theorem"), "as above, on the binade [1, 2)")], "independent", "", gated="--exhaustive")
row(RR, "perturbation_detected", "tested", [chk("M", L(f"{RR}/check.sh", r"--perturb"), "one-ulp perturbation moves one bracket")], "n/a", "")
row(RR, "reference_independent", "tested", [chk("structural", L(f"{RR}/check.sh", r"import"), "the evaluator imports Lean core only")], "n/a", "An independence check in its own right.")
row(RR, "no_runtime_dependency", "tested", [chk("structural", L(f"{RR}/check.sh", r"No production code may use the reference"), "no product file names the reference")], "n/a", "")

# tests/ir-fuzz (no tested claims; the checks of check.sh)
IF = "tests/ir-fuzz"
row(IF, "check:checked programs compile and validate", "check", [chk("D", L(f"{IF}/compile.py", r"def rust_batch"), "rustc -Dwarnings and naga accept every accepted program")], "n/a",
    "Detects printed text that is invalid; not a wrong value.")
row(IF, "check:teeth (scope rejections)", "check", [chk("D", L(f"{IF}/check.sh", r"teeth"), "rustc and naga reject programs the checks reject")], "n/a", "")
row(IF, "check:Horner rewrite returns the same words", "check",
    [chk("C", L(f"{IF}/Main.lean", r"rewrite|Horner"), "rewritten vs original program, both evaluated by the IR evaluator, six argument lists")],
    "shared-code", "Both sides are evaluated by the same Ir evaluator; the universal statement is the proof Ir.ArrayProgram.rewrite_eval (F-self).")
row(IF, "check:minimum counts", "check", [chk("M", L(f"{IF}/check.sh", r"minimum|100"), "coverage counts of generated program kinds")], "n/a", "")

# tests/library
LB = "tests/library"
row(LB, "check:theorems of evident and evidentc hold", "check",
    [chk("F-self", L(f"{LB}/Axioms.lean", r"."), "every theorem of the libraries, kernel-checked; statements relate the libraries' own definitions")],
    "same-model", "The libraries depend on Lean core only (no mathlib), so no statement is about an externally defined real-number object; see note in README.")
row(LB, "check:axioms shards equal committed", "check", [chk("E", L(f"{LB}/axioms_shards.py", r"."), "axiom reports vs committed shards")], "same-artifact", "")
row(LB, "check:boundary and entry modules", "check", [chk("structural", L(f"{LB}/boundary.py", r"."), "import boundary; deprecated names elaborate")], "n/a", "")

# tests/gpu-conformance: one row per program (the claims of the records)
GP = "tests/gpu-conformance"


def path_includes(rs):
    return re.findall(r'#\[path = "([^"]+)"\]', read(rs))


GPU_ROWS = [
    ("main (run.sh): xorshift32_step vs Rust", "src/main.rs", [("C", r"Rust reference on one item", "GPU vs the Rust module of the same crate")], "lavapipe.json"),
    ("main (run.sh): gpu-test of the reference crate", "src/main.rs", [("B", r".", "WESL functions vs Lean vectors.txt (tests/generation)")], "lavapipe.json"),
    ("main (run.sh): WESL mutants", "wesl-mutants.py", [("M", r".", "34 mutants detected, 3 equivalent survive")], "lavapipe.json"),
    ("conversions", "src/bin/conversions.rs", [("A-int", r"^fn expected", "hand-written prototype following the WGSL specification, with the differences WGSL allows")], "conversions.json"),
    ("exp", "src/bin/exp.rs", [("C", r'#\[path = ".*/out/', "GPU within 17u of the generated Rust")], "exp.json"),
    ("fixed_point", "src/bin/fixed_point.rs", [("C", r"^fn cpu_words", "GPU vs generated Rust")], "fixed-point.json"),
    ("overflow_policy", "src/bin/overflow_policy.rs", [("C", r"^fn cpu_words", "GPU vs generated Rust"), ("A-ext", r"^fn std_agrees", "generated Rust vs Rust's standard library operations")], "overflow-policy.json"),
    ("posterize", "src/bin/posterize.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust")], "posterize.json"),
    ("prefix_xor", "src/bin/prefix_xor.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust"), ("A-int", r"^fn native", "generated Rust vs a native bit-by-bit implementation")], "prefix-xor.json"),
    ("scalar_params", "src/bin/scalar_params.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust")], "scalar-params.json"),
    ("scalar_params_u32", "src/bin/scalar_params_u32.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust")], "scalar-params-u32.json"),
    ("splitmix64", "src/bin/splitmix64.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust"), ("A-ext", r"^fn native_next", "generated Rust vs next() of Vigna's reference C, on u64")], "splitmix64.json"),
    ("storage", "src/bin/storage.rs", [("C", r"^fn cpu_step", "GPU vs the Rust loop form"), ("B", r"^fn vectors", "vs prev after the Lean loop program (vectors.txt)")], "storage.json"),
    ("storage_uniform", "src/bin/storage_uniform.rs", [("B", r"^fn wave_vectors", "GPU vs the Lean program's vectors")], "storage.json"),
    ("two_sum", "src/bin/two_sum.rs", [("C", r'#\[path = ".*/out/', "GPU sum/product bits vs generated Rust"), ("A-ext", r"^fn sum_exact", "exact relations a+b=s+e, a*b=p+e on the GPU's results")], "two-sum.json"),
    ("wave", "src/bin/wave.rs", [("C", r'#\[path = ".*/out/', "GPU vs generated Rust, bit for bit")], "wave.json"),
]
for name, f, checks, rec in GPU_ROWS:
    incs = path_includes(f"{GP}/{f}") if f.endswith(".rs") else []
    gen = [p for p in incs if "/out/" in p]
    shared = "shared-code" if gen and any(c[0] == "C" for c in checks) else ("same-model" if any(c[0] == "B" for c in checks) else "independent")
    note = ""
    if gen:
        note = "CPU side is the generated Rust of the same generator, included by #[path]: " + ", ".join(os.path.normpath(os.path.join(GP, os.path.dirname(f), p)) for p in gen) + ". "
    if any(c[0] == "C" for c in checks) and not any(c[0] in INDEPENDENT_LENIENT for c in checks):
        note += "On the `vectors` set the generated Rust was separately checked against the Lean vectors (B) in its experiment; on the random set the CPU is the only oracle."
    row(GP, name, "tested", [chk(c, L(f"{GP}/{f}", rx), what) for c, rx, what in checks], shared,
        note + f" Record: records/{rec} (run by hand or by the non-required gpu-conformance workflow).")

for r in HAND:
    if r["suite"] == GP and r["claim"] == "storage_uniform":
        r["checks"].append(anchor("A-int", L("experiments/storage-lowering/uniform_reference.py", r"^def main")))

# ---------------------------------------------------------------------------------------------
# Experiments. Sampled ones are traced by hand; the rest by the pattern of the claim identifier.
# ---------------------------------------------------------------------------------------------

E = "experiments"


def vec_loc(e):
    return L(f"{E}/{e}/Main.lean", r'\| \["vectors"\]|\| "vectors" =>')


def exp_row(e, claim, checks, shared, note="", s_applicable=True):
    row(f"{E}/{e}", claim, "tested", checks, shared, note, s_applicable)


D_ROW = lambda: [chk("D", None, "rustc / naga accept the emitted file")]

# splitmix64 (integer PRNG; external reference C)
SM = "splitmix64"
exp_row(SM, "rust_output_parses", D_ROW(), "n/a")
exp_row(SM, "wesl_output_validates", D_ROW(), "n/a")
exp_row(SM, "reference_matches_python", [chk("A-ext", L(f"{E}/{SM}/check_vectors.py", r"^def main"), "Lean vectors vs Vigna's reference C transcribed to Python")], "independent")
exp_row(SM, "cpu_matches_reference", [chk("B", vec_loc(SM), "emitted Rust vs Lean vectors"), chk("A-ext", L(f"{E}/{SM}/vectors_cpu.rs", r"native|u64"), "emitted Rust vs a native u64 next() in vectors_cpu.rs")], "same-artifact")
exp_row(SM, "cpu_gpu_agreement_rust", [chk("C", L(f"{GP}/src/bin/splitmix64.rs", r'#\[path = ".*/out/'), "GPU vs emitted Rust"), chk("A-ext", L(f"{GP}/src/bin/splitmix64.rs", r"^fn native_next"), "emitted Rust vs native u64")], "shared-code")
exp_row(SM, "cpu_gpu_agreement_wesl", [chk("C", L(f"{GP}/src/bin/splitmix64.rs", r'#\[path = ".*/out/'), "GPU vs emitted Rust"), chk("A-ext", L(f"{GP}/src/bin/splitmix64.rs", r"^fn native_next"), "emitted Rust vs native u64 (transitively anchors the GPU)")], "shared-code")
# two-sum (IEEE 754; textbook error-free transformations)
TS = "two-sum"
exp_row(TS, "rust_output_parses", D_ROW(), "n/a")
exp_row(TS, "wesl_output_validates", D_ROW(), "n/a")
exp_row(TS, "reference_matches_python", [chk("A-ext", L(f"{E}/{TS}/check_vectors.py", r"^def main"), "Lean vectors vs IEEE 754 binary32 with exact rationals, and the exact relations")], "independent")
exp_row(TS, "cpu_matches_reference", [chk("B", vec_loc(TS), "emitted Rust vs Lean vectors (the IR program evaluated)"), anchor("A-ext", L(f"{E}/{TS}/check_vectors.py", r"^def main"))], "same-artifact")
exp_row(TS, "cpu_relation_random", [chk("A-ext", L(f"{E}/{TS}/vectors_cpu.rs", r"exact"), "exact relations a+b=s+e on random pairs, f32::mul_add")], "independent")
exp_row(TS, "dekker_two_prod_tested", [chk("A-ext", L(f"{E}/{TS}/vectors_cpu.rs", r"dekker|Dekker"), "exact relation a*b=p+e")], "independent")
exp_row(TS, "gpu_sum_relation_lavapipe", [chk("A-ext", L(f"{GP}/src/bin/two_sum.rs", r"^fn sum_exact"), "exact relations on the GPU's results"), chk("C", L(f"{GP}/src/bin/two_sum.rs", r'#\[path = ".*/out/'), "bits vs CPU")], "shared-code")
exp_row(TS, "gpu_dekker_lavapipe", [chk("C", L(f"{GP}/src/bin/two_sum.rs", r'#\[path = ".*/out/'), "Dekker term vs CPU"), chk("A-ext", L(f"{GP}/src/bin/two_sum.rs", r"fn prod_exact"), "exact product relation")], "shared-code")
# exp-f32 (transcendental; decimal e^x)
EX = "exp-f32"
exp_row(EX, "rust_output_parses", D_ROW(), "n/a")
exp_row(EX, "wesl_output_validates", D_ROW(), "n/a")
exp_row(EX, "reference_matches_python", [chk("A-int", L(f"{E}/{EX}/check_vectors.py", r"^def main"), "the program re-implemented from its description with IEEE 754 exact rationals")], "independent",
        "Program structure from the repository's description; arithmetic from IEEE 754.")
exp_row(EX, "reference_within_bound", [chk("A-ext", L(f"{E}/{EX}/check_vectors.py", r"decimal|getcontext"), "|z - e^x| <= 6u e^x with e^x to 60 digits")], "independent")
exp_row(EX, "trunc_convert_match_cpu", [chk("A-ext", L(f"{E}/{EX}/vectors_cpu.rs", r"trunc"), "IR trunc/convert vs Rust's f32::trunc and `as`")], "independent")
exp_row(EX, "cpu_matches_reference", [chk("B", vec_loc(EX), "emitted Rust vs the IR program evaluated"), anchor("A-int", L(f"{E}/{EX}/check_vectors.py", r"^def main")), anchor("A-ext", L(f"{E}/{EX}/check_vectors.py", r"getcontext|decimal"))], "same-artifact")
exp_row(EX, "cpu_within_bound", [chk("A-ext", L(f"{E}/{EX}/vectors_cpu.rs", r"f64|exp"), "emitted Rust within 6u of f64::exp on every |x| <= 87")], "independent")
exp_row(EX, "cpu_gpu_agreement_rust", [chk("C", L(f"{GP}/src/bin/exp.rs", r'#\[path = ".*/out/'), "GPU within 17u of the emitted Rust")], "shared-code", "Random inputs: CPU is the only oracle.")
exp_row(EX, "cpu_gpu_agreement_wesl", [chk("C", L(f"{GP}/src/bin/exp.rs", r'#\[path = ".*/out/'), "GPU within 17u of the emitted Rust")], "shared-code", "Random inputs: CPU is the only oracle.")
# certifying-bfs (graph; Python from PREREGISTRATION)
CB = "certifying-bfs"
exp_row(CB, "lean_vectors", [chk("B", vec_loc(CB), "Lean checker's verdicts and counts"), chk("A-int", L(f"{E}/{CB}/check_vectors.py", r"^def main"), "rechecked by check_vectors.py")], "independent")
exp_row(CB, "python_oracle", [chk("A-int", L(f"{E}/{CB}/check_vectors.py", r"^def main"), "queue BFS distances and hashlib SHA-256")], "independent",
        "SHA-256 by hashlib is external; BFS from PREREGISTRATION.md.")
exp_row(CB, "rust_checker_agrees", [chk("B", vec_loc(CB), "Rust checker verdict vs the Lean checker's on every case"), anchor("A-int", L(f"{E}/{CB}/check_vectors.py", r"^def main"))], "independent",
        "The Rust checker is hand-written (bfs_cert.rs), not generated; anchored by A-int on the honest cases.")
exp_row(CB, "rust_checker_mutants", [chk("M", L(f"{E}/{CB}/check.sh", r"mutant"), "mutants of the Rust checker")], "n/a")
for c in ("checker_cost", "checker_cost_with_digest"):
    exp_row(CB, c, [chk("measurement", L(f"{E}/{CB}/records/timing.json", r"."), "timing record")], "n/a")
# dimensioned-quantities (no Python oracle)
DQ = "dimensioned-quantities"
exp_row(DQ, "rust_output_parses", D_ROW(), "n/a")
exp_row(DQ, "wesl_output_validates", D_ROW(), "n/a")
exp_row(DQ, "incompatible_addition_rejected_by_types", [chk("D", None, "Lean elaborator rejects negative/AddDimensions.lean")], "n/a")
exp_row(DQ, "point_addition_rejected_by_types", [chk("D", None, "Lean elaborator rejects negative/AddPoints.lean")], "n/a")
exp_row(DQ, "generator_refuses_rejected_models_rust", [chk("B", L(f"{E}/{DQ}/Main.lean", r"reject"), "generator exits 1 with the checker's reason")], "same-model")
exp_row(DQ, "generator_refuses_rejected_models_wesl", [chk("B", L(f"{E}/{DQ}/Main.lean", r"reject"), "generator exits 1 with the checker's reason")], "same-model")
exp_row(DQ, "metadata_retained_rust", [chk("A-int", L(f"{E}/{DQ}/check.sh", r"unit"), "units in comments vs units written in check.sh")], "independent")
exp_row(DQ, "metadata_retained_wesl", [chk("A-int", L(f"{E}/{DQ}/check.sh", r"unit"), "units in comments vs units written in check.sh")], "independent")
exp_row(DQ, "cpu_matches_vectors", [chk("B", vec_loc(DQ), "emitted Rust vs the lowered IR program evaluated over Evidentc.Binary32.rne")], "same-artifact",
        "No independent check of the vectors: an error in the IR program (e.g. a wrong constant of the Rayleigh formula) reaches both sides.")
exp_row(DQ, "cpu_mutants", [chk("M", L(f"{E}/{DQ}/check.sh", r"mutat"), "three mutated copies fail")], "n/a")
# conversions (hand-written prototype vs Lean model: the code under test is not generated)
CV = "conversions"
exp_row(CV, "reference_vectors", [chk("measurement", vec_loc(CV), "count of vector lines")], "n/a")
exp_row(CV, "prototype_matches_vectors", [chk("B", vec_loc(CV), "hand-written Rust prototype vs the Lean model's vectors")], "independent",
        "The prototype is written by hand from the WGSL specification, not generated: model and prototype are two independent readings of WGSL, but both written in this repository.")
exp_row(CV, "prototype_mutants", [chk("M", L(f"{E}/{CV}/check.sh", r"mutat"), "nine mutants fail")], "n/a")
exp_row(CV, "gpu_conversions_lavapipe", [chk("A-int", L(f"{GP}/src/bin/conversions.rs", r"^fn expected"), "GPU vs the prototype where WGSL determines the value")], "independent")
exp_row(CV, "gpu_out_of_range_lavapipe", [chk("measurement", L(f"{GP}/src/bin/conversions.rs", r"OBSERVED"), "observed values where WGSL leaves them open")], "n/a")
# fixed-point
FP = "fixed-point"
exp_row(FP, "rust_output_parses", D_ROW(), "n/a")
exp_row(FP, "wesl_output_validates", D_ROW(), "n/a")
exp_row(FP, "f32_literals_nearest", [chk("A-ext", L(f"{E}/{FP}/check.sh", r"fractions|Fraction"), "decimal literals vs the exact coefficients (Python fractions)")], "independent")
exp_row(FP, "cpu_matches_vectors", [chk("B", vec_loc(FP), "emitted Rust vs the IR programs evaluated")], "same-artifact",
        "No Python oracle of the vectors; comparison_measured relates the code to the exact filter within a tolerance on other inputs.")
exp_row(FP, "cpu_mutants", [chk("M", L(f"{E}/{FP}/check.sh", r"mutat"), "seven mutants fail")], "n/a")
exp_row(FP, "comparison_measured", [chk("A-ext", L(f"{E}/{FP}/vectors_cpu.rs", r"i128|exact"), "fixed-point results vs the exact value of the filter, tolerance 3/2000, in i128")], "independent",
        "The filter coefficients (numerators over 35) are written again in vectors_cpu.rs, from the same design.")
exp_row(FP, "cpu_gpu_agreement_rust", [chk("C", L(f"{GP}/src/bin/fixed_point.rs", r"^fn cpu_words"), "GPU vs emitted Rust")], "shared-code")
exp_row(FP, "cpu_gpu_agreement_wesl", [chk("C", L(f"{GP}/src/bin/fixed_point.rs", r"^fn cpu_words"), "GPU vs emitted Rust")], "shared-code")
# wave-grid
WG = "wave-grid"
exp_row(WG, "rust_output_parses", D_ROW(), "n/a")
exp_row(WG, "wesl_output_validates", D_ROW(), "n/a")
exp_row(WG, "reference_matches_python", [chk("A-int", L(f"{E}/{WG}/check_vectors.py", r"^def main"), "written from README's description of the step, IEEE rounding")], "independent")
exp_row(WG, "cpu_matches_reference", [chk("B", vec_loc(WG), "emitted Rust vs Lean vectors"), anchor("A-int", L(f"{E}/{WG}/check_vectors.py", r"^def main"))], "same-artifact")
exp_row(WG, "cpu_gpu_agreement_rust", [chk("C", L(f"{GP}/src/bin/wave.rs", r'#\[path = ".*/out/'), "GPU vs emitted Rust")], "shared-code")
exp_row(WG, "cpu_gpu_agreement_wesl", [chk("C", L(f"{GP}/src/bin/wave.rs", r'#\[path = ".*/out/'), "GPU vs emitted Rust")], "shared-code")
# storage-lowering
SL = "storage-lowering"
exp_row(SL, "kernel_validates", D_ROW(), "n/a")
exp_row(SL, "lean_kernel_matches_loop", [chk("C", L(f"{E}/{SL}/Main.lean", r"compare|dispatch"), "Lean per-cell kernel vs Lean loop program on the vectors")], "same-model")
exp_row(SL, "gpu_values", [chk("C", L(f"{GP}/src/bin/storage.rs", r"^fn cpu_step"), "GPU vs Rust loop form"), chk("B", L(f"{GP}/src/bin/storage.rs", r"^fn vectors"), "vs the Lean loop program's vectors")], "shared-code",
        "The loop program is a copy of wave-grid's, whose vectors wave-grid checks with A-int; this experiment's vectors are not checked by Python.")
exp_row(SL, "same_loop_as_wave_grid", [chk("E", L(f"{E}/{SL}/same_as_wave_grid.py", r"^def |README"), "printed loop forms vs the code shown in wave-grid's README")], "same-artifact")
exp_row(SL, "uniform_kernel_validates", D_ROW(), "n/a")
exp_row(SL, "uniform_lean_kernel_matches_program", [chk("C", L(f"{E}/{SL}/Main.lean", r"uniform"), "Lean kernel vs Lean program")], "same-model")
exp_row(SL, "uniform_reference_matches_python", [chk("A-int", L(f"{E}/{SL}/uniform_reference.py", r"^def main"), "written from PREREGISTRATION.md")], "independent")
exp_row(SL, "uniform_negative_controls", [chk("M", L(f"{E}/{SL}/Main.lean", r"swap"), "swapped fields differ")], "n/a")
exp_row(SL, "uniform_as_element_control", [chk("M", L(f"{E}/{SL}/Main.lean", r"elem"), "as-element control")], "n/a")
exp_row(SL, "uniform_gpu_values", [chk("B", L(f"{GP}/src/bin/storage_uniform.rs", r"^fn wave_vectors"), "GPU vs the Lean program's vectors"), anchor("A-int", L(f"{E}/{SL}/uniform_reference.py", r"^def main"))], "same-artifact")
# binary-format
BF = "binary-format"
exp_row(BF, "reference_vectors", [chk("measurement", vec_loc(BF), "count of vector lines")], "n/a")
exp_row(BF, "rust_matches_vectors", [chk("A-ext", L(f"{E}/{BF}/vectors_cpu.rs", r"f64|f32"), "Rust's f32 and f64 (hardware IEEE 754) and a binary16 reference vs the model's vectors")], "independent",
        "Here the model is under test and Rust's arithmetic is the oracle.")
exp_row(BF, "model_mutants", [chk("M", L(f"{E}/{BF}/check.sh", r"wrong model|mutant"), "deliberately wrong models fail")], "n/a")
exp_row(BF, "reference_mutants", [chk("M", L(f"{E}/{BF}/check.sh", r"mutat"), "mutated vectors_cpu.rs fail")], "n/a")

SAMPLED = {SM, TS, EX, CB, DQ, CV, FP, WG, SL, BF}

# ---------------------------------------------------------------------------------------------
# Automatic classification of the remaining experiments' tested claims by identifier pattern.
# ---------------------------------------------------------------------------------------------
PY_CHECKERS = r"(check_vectors|check_relations|check_examples|uniform_reference|check_u32_heat|check_gather|check_exposure|check_log_vectors|check_sincos|check_rings)\.py"
EXTERNAL_WORDS = re.compile(r"reference C|OpenBSD|arc4random|decimal module|60 significant digits|70 significant digits", re.I)


def python_anchor(e):
    """The Python checkers that check.sh runs, with their grade and imports (by ast)."""
    sh = read(f"{E}/{e}/check.sh")
    found = []
    for m in sorted(set(re.findall(PY_CHECKERS, sh))):
        p = f"{E}/{e}/{m}.py"
        if not os.path.exists(os.path.join(ROOT, p)):
            continue
        tree = ast.parse(read(p))
        doc = ast.get_docstring(tree) or ""
        imps = sorted({(n.module if isinstance(n, ast.ImportFrom) else a.name)
                       for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom))
                       for a in (n.names if isinstance(n, ast.Import) else [None])})
        grade = "A-ext" if EXTERNAL_WORDS.search(doc) else "A-int"
        known = any(isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id.lower().startswith("known") for t in n.targets)
                    for n in ast.walk(tree))
        found.append(dict(file=p, grade=grade, imports=imps, has_known_values=known,
                          shares_with_lean=False))  # a Python script cannot import Lean code
    return found


RULES = [
    (r"output_parses|output_validates|kernel_validates|_compiles|package_links|rejected_by_types", "D"),
    (r"python|_oracle$|python_oracle", "A?"),
    (r"matches_std", "A-ext"),
    (r"within_bound|within_margin|within_wgsl_bound|within_relative", "A-ext"),
    (r"mutant|negative_controls|_controls$|control$|teeth|harness_controls", "M"),
    (r"cpu_gpu_agreement|gpu_values$|_lavapipe|lavapipe_", "C"),
    (r"exposure_application", "A?"),
    (r"^timing_", "measurement"),
    (r"_agrees$", "B"),
    (r"cpu_matches|programs_match|_matches_vectors|_matches_reference|_matches_model|_matches_oracle|rows_hold_in_model|cpu_relations|cpu_exhaustive|identity_checked|_ast_matches", "B"),
    (r"^lean_vectors$|^reference_vectors$|time_measurements|cost|measured|exhaustive$|_sample$|fract_rounding_range|compiled$|name_no_tool", "measurement"),
]


def auto_class(claim):
    for rx, cls in RULES:
        if re.search(rx, claim):
            return cls
    return "unclassified"


def claims_of(path):
    ids = []
    for line in read(path).splitlines():
        if not line or line.startswith("#") or line.startswith("record "):
            continue
        cid = line.split("\t", 1)[0]
        if cid not in ids:
            ids.append(cid)
    return ids


def auto_row(tc, cid, anchors):
    """A row classified by identifier. Attaching the experiment's Python checkers to a B claim
    assumes that they check the same vectors file the B claim compares with (not traced)."""
    cls = auto_class(cid)
    checks = []
    if cls == "A?":
        for a in anchors:
            checks.append(chk(a["grade"], (a["file"], r"."), "independent Python checker (auto)"))
        if not anchors:
            checks.append(chk("unclassified", None, "python named but no checker found"))
    elif cls == "B":
        checks.append(chk("B", (f"{E}/{tc}/Main.lean", r"."), "emitted code vs Lean vectors (auto)"))
        for a in anchors:
            checks.append(chk(a["grade"], (a["file"], r"."), "same vectors checked by Python (auto; assumed same file)", ) | {"via": "anchor"})
    else:
        checks.append(chk(cls, None, "(auto)"))
    return dict(suite=f"{E}/{tc}", claim=cid, status="tested", checks=checks,
                shared="unknown", note="classified by identifier pattern, not traced by hand",
                s_applicable=True, gated=None, traced="auto", python_checkers=anchors)


AUTO = []
for tc in sorted(os.listdir(os.path.join(ROOT, E))):
    p = f"{E}/{tc}/tested-claims.txt"
    if tc in SAMPLED or not os.path.exists(os.path.join(ROOT, p)):
        continue
    anchors = python_anchor(tc)
    for cid in claims_of(p):
        AUTO.append(auto_row(tc, cid, anchors))


# ---------------------------------------------------------------------------------------------
# Resolve, judge, summarise
# ---------------------------------------------------------------------------------------------
CORRECTNESS = {"A-ext", "A-int", "B", "C", "D", "E", "F-self", "F-ext"}


def judge(r):
    classes = [c["cls"] for c in r["checks"]]
    r["classes"] = sorted(set(classes))
    if not (set(classes) & CORRECTNESS):
        r["kind"] = "control-or-measurement"
        r["independent_strict"] = r["independent_lenient"] = None
        return r
    r["kind"] = "correctness"
    r["claim_kind"] = "acceptance" if set(classes) <= {"D", "structural"} else "value"
    r["independent_strict"] = bool(set(classes) & INDEPENDENT_STRICT)
    r["independent_lenient"] = bool(set(classes) & INDEPENDENT_LENIENT)
    if not r["s_applicable"]:
        # For a compiler fixture, a B oracle that shares no code with the compiler is independent
        # of the code under test; a wrong specification is not a defect class of interest.
        r["independent_compiler"] = r["independent_lenient"] or ("B" in classes and r["shared"] == "independent")
    det = set()
    for c in classes:
        det |= set(DETECTS.get(c, []))
    r["detects"] = sorted(det)
    r["undetectable_S"] = not any(d.startswith("S") for d in det)
    return r


def resolve(r):
    for c in r["checks"]:
        if c["producer"] is None:
            c["producer_at"] = "external tool"
        else:
            path, rx = c["producer"]
            c["producer_at"] = locate(path, rx) if rx != "." else f"{path}:1"
        c.pop("producer")
    return r


def main():
    rows = [judge(resolve(r)) for r in HAND + AUTO]
    corr = [r for r in rows if r["kind"] == "correctness"]

    def stats(sel):
        n = len(sel)
        gs = [r for r in sel if not r["independent_strict"]]
        gl = [r for r in sel if not r["independent_lenient"]]
        return dict(claims=n, gaps_strict=len(gs), gaps_lenient=len(gl),
                    share_strict=round(len(gs) / n, 3) if n else None,
                    share_lenient=round(len(gl) / n, 3) if n else None)

    val = [r for r in corr if r["claim_kind"] == "value"]
    summary = dict(
        all_correctness=stats(corr),
        value_claims=stats(val),
        value_claims_hand_all=stats([r for r in val if r["traced"] == "hand"]),
        value_claims_hand_tested_or_check_no_fixtures=stats([r for r in val if r["traced"] == "hand" and r["status"] in ("tested", "check") and r["s_applicable"]]),
        value_claims_without_fself_only=stats([r for r in val if r["classes"] != ["F-self"]]),
        value_claims_hand=stats([r for r in val if r["traced"] == "hand" and r["status"] in ("tested", "check")]),
        value_claims_auto=stats([r for r in val if r["traced"] == "auto"]),
        acceptance_claims=stats([r for r in corr if r["claim_kind"] == "acceptance"]),
        tested_or_check_hand=stats([r for r in corr if r["traced"] == "hand" and r["status"] in ("tested", "check")]),
        tested_auto=stats([r for r in corr if r["traced"] == "auto"]),
        proven=stats([r for r in corr if r["status"] == "proven"]),
        by_suite_value={s: stats([r for r in val if r["suite"] == s]) for s in sorted({r["suite"] for r in val})},
        class_counts={c: sum(1 for r in rows for k in r["checks"] if k["cls"] == c) for c in ORACLE_CLASSES + ["unclassified"]},
        unclassified=[f"{r['suite']}:{r['claim']}" for r in rows if "unclassified" in r["classes"]],
        gaps_lenient_value=[f"{r['suite']}:{r['claim']} [{'+'.join(r['classes'])}]" for r in val if not r["independent_lenient"]],
        gaps_strict_only_value=[f"{r['suite']}:{r['claim']} [{'+'.join(r['classes'])}]" for r in val if r["independent_lenient"] and not r["independent_strict"]],
        compiler_fixture_rows=[f"{r['suite']}:{r['claim']} independent_compiler={r.get('independent_compiler')}" for r in rows if r.get("independent_compiler") is not None],
    )
    # The identifier classifier, applied to the claims traced by hand in the sampled experiments.
    agree, total, diffs = 0, 0, []
    for r in HAND:
        if r["suite"].startswith(E + "/") and r["suite"].split("/")[1] in SAMPLED:
            hand = {c["cls"] for c in r["checks"] if c.get("via") != "anchor"}
            auto = auto_class(r["claim"])
            ok = (auto in hand) or (auto == "A?" and hand & {"A-ext", "A-int"})
            total += 1
            agree += bool(ok)
            if not ok:
                diffs.append(f"{r['suite']}:{r['claim']} hand={sorted(hand)} auto={auto}")
    from collections import Counter
    gl = [r for r in val if not r["independent_lenient"]]
    # A C-only gap whose CPU side is the emitted Rust of an experiment whose own B claim is
    # anchored by an independent oracle is anchored transitively on the `vectors` inputs only.
    anchored_exps = {r["suite"].split("/")[1] for r in val if r["suite"].startswith(E + "/") and "B" in r["classes"] and r["independent_lenient"]}
    gpu_map = {"exp": "exp-f32", "fixed_point": "fixed-point", "posterize": "posterize-f32", "scalar_params": "scalar-params",
               "scalar_params_u32": "scalar-params", "wave": "wave-grid", "storage": "storage-lowering"}
    trans = []
    for r in gl:
        if r["classes"] != ["C"] or not ("gpu" in r["claim"] or r["suite"].endswith("gpu-conformance")):
            continue
        exp = r["suite"].split("/")[1] if r["suite"].startswith(E + "/") else gpu_map.get(r["claim"])
        r["transitively_anchored_on_vectors_subset"] = bool(exp and exp in anchored_exps)
        trans.append(f"{r['suite']}:{r['claim']} -> {exp}: {r['transitively_anchored_on_vectors_subset']}")
    summary["c_only_gaps_transitive_anchor"] = trans
    summary["value_gaps_lenient_by_signature"] = dict(Counter("+".join(r["classes"]) for r in gl).most_common())
    tv = [r for r in val if r["status"] in ("tested", "check") and r["s_applicable"]]
    summary["tested_value_claims_excl_proofs_and_fixtures"] = stats(tv)
    summary["tested_value_claims_excl_proofs_and_fixtures_hand"] = stats([r for r in tv if r["traced"] == "hand"])
    summary["auto_classifier_vs_hand"] = dict(claims=total, agree=agree, disagreements=diffs)
    # Agreement on the verdict (independent or not), not only on the class: the automatic rules
    # applied to the sampled claims, compared with the hand verdicts.
    vl = vs = vn = 0
    vval = [0, 0, 0]
    vdiff = []
    for r in rows:
        if r["traced"] != "hand" or not r["suite"].startswith(E + "/") or r["suite"].split("/")[1] not in SAMPLED:
            continue
        if r["kind"] != "correctness":
            continue
        e = r["suite"].split("/")[1]
        a = judge(resolve(auto_row(e, r["claim"], python_anchor(e))))
        if a["kind"] != "correctness":
            vdiff.append(f"{r['suite']}:{r['claim']} auto={a['classes']} (drops out)")
            continue
        vn += 1
        if r["claim_kind"] == "value":
            vval[0] += 1
            vval[1] += a["independent_lenient"] == r["independent_lenient"]
            vval[2] += a["independent_strict"] == r["independent_strict"]
        vl += a["independent_lenient"] == r["independent_lenient"]
        vs += a["independent_strict"] == r["independent_strict"]
        if a["independent_lenient"] != r["independent_lenient"] or a["independent_strict"] != r["independent_strict"]:
            vdiff.append(f"{r['suite']}:{r['claim']} hand={r['independent_lenient']}/{r['independent_strict']} auto={a['independent_lenient']}/{a['independent_strict']}")
    summary["auto_verdict_vs_hand"] = dict(compared=vn, agree_lenient=vl, agree_strict=vs,
                                          value_compared=vval[0], value_agree_lenient=vval[1], value_agree_strict=vval[2],
                                          differences=vdiff)
    summary["auto_rows_as_measurement"] = [f"{r['suite']}:{r['claim']}" for r in rows if r["traced"] == "auto" and r["classes"] == ["measurement"]]
    checkers = {}
    for e in sorted(os.listdir(os.path.join(ROOT, E))):
        if os.path.exists(os.path.join(ROOT, E, e, "check.sh")):
            for a in python_anchor(e):
                checkers[a["file"]] = dict(grade=a["grade"], has_known_values=a["has_known_values"], imports=a["imports"])
    summary["python_checkers"] = checkers
    data = dict(base="07df11b1eeb0f286a42e8f8514d554f150dc78d0", generator="research/oracle-independence/inventory.py",
                summary=summary, rows=rows)
    text = json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    if "--table" in sys.argv:
        lines = ["| Suite | Claim | Status | Oracle (class: producer) | Shared with code under test | Detects | Independent (lenient / strict) |",
                 "| --- | --- | --- | --- | --- | --- | --- |"]
        for r in rows:
            if r["traced"] != "hand":
                continue
            orc = "<br>".join(f"{c['cls']}{' (anchor)' if c.get('via') == 'anchor' else ''}: `{c['producer_at']}`" for c in r["checks"])
            ind = "-" if r["independent_lenient"] is None else f"{'yes' if r['independent_lenient'] else 'NO'} / {'yes' if r['independent_strict'] else 'no'}"
            gate = f" ({r['gated']})" if r.get("gated") else ""
            lines.append(f"| {r['suite'].replace('experiments/', 'exp/')} | {r['claim']}{gate} | {r['status']} | {orc} | {r['shared']} | {', '.join(r.get('detects', [])) or '-'} | {ind} |")
        readme = "research/oracle-independence/README.md"
        text = read(readme)
        start, end = "<!-- table:start -->", "<!-- table:end -->"
        i, j = text.index(start) + len(start), text.index(end)
        with open(os.path.join(ROOT, readme), "w", encoding="utf-8") as f:
            f.write(text[:i] + "\n" + "\n".join(lines) + "\n" + text[j:])
        print(f"table: {len(lines) - 2} rows")
        return
    if "--check" in sys.argv:
        if read("research/oracle-independence/inventory.json") != text:
            raise SystemExit("inventory.json differs from a fresh run")
        print("inventory.json is up to date")
        return
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    main()

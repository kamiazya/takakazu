#!/usr/bin/env python3
"""A matrix of compiler features and the evidence that exists for them, derived from files.

Report only: it reads committed evidence and prints a table and a list of gaps. It runs no
Lean, Cargo or GPU program, and it decides nothing; the exit code is 0 unless an input cannot
be read or parsed (2). See README.md in this directory.

What is derived, and from which file (paths relative to --root):

* the IR operations: the constructors of `inductive Expr` in Evidentc/Ir.lean;
* the fixtures: `fixtures` of tests/generation/expected/manifest.json, each the module
  `Constructs.<Name>` of tests/generation/Constructs/<Name>.lean;
* the operations of a fixture: the `Expr` constructors written in its `def ... : Expr` and
  `def program : ArrayProgram` blocks (the IR, not the emitted text, which rewrites `not` and
  WGSL's `rotl`);
* the functions of a fixture and their shape: the `public fn` signatures and bodies of
  tests/generation/expected/src/shaders/fixture/<module>.wesl (array return type, a
  `ptr<function, array<..>>` parameter, the number of parameters, a divisor guarded by
  `select(d, k, d == 0u)` with k != 0);
* the vector rows and the divisor-zero partition: tests/generation/expected/src/fixture/<module>/
  vectors.txt, whose first comment line names the columns;
* proof, Rust CPU, Rust mutant and WGSL validation evidence: the claims of the manifest;
* lavapipe execution and WESL mutant evidence: tests/gpu-conformance/records/lavapipe.json,
  and the mutant classes as defined by tests/gpu-conformance/wesl-mutants.py (`EXPECTED` and
  `mutants()`, which map each class to the function its mutants change);
* the capability level of an operation per target (native, emulated, conditional,
  unsupported), when experiments/target-capabilities/TargetCapabilities/Adapter.lean exists.

States: passed, failed, stale, skipped/unavailable, untested, unsupported, n/a. Absence of
evidence is never passed. A GPU cell is filled only from a GPU record, never from a manifest
claim or from CPU or naga evidence.
"""
import argparse
import importlib.util
import json
import os
import re
import subprocess
import sys

# ---------------------------------------------------------------------------------------------
# Annotations: only what the files above do not say. Each says why it cannot be derived.

# Which IR constructors are bitwise operations of the slice. `Expr` does not classify its
# constructors, so the family of an operation is stated here. A constructor of `Expr` that is
# in neither set is reported as an unclassified operation (a gap), so that a new operation
# cannot enter the IR without a decision about the evidence it needs.
BITWISE = ("xor", "and", "or", "not", "shl", "shr", "rotl", "shlBy", "shrBy")
OUTSIDE_SLICE = ("var", "lit", "add", "sub", "mul", "rem", "div", "select")

# The feature each WESL mutant class is about. The class names are free text in
# wesl-mutants.py, and which construct a class targets is stated only in its prose; a class
# not listed here counts for no feature. `param-op` and `div-rem` change an arithmetic
# operation, not a feature of the slice. The rejection classes and `equivalent` are controls
# of the mutation run, not evidence for a feature.
CLASS_FEATURES = {
    "array-return-order": ("array.return",),
    "array-return-elem": ("array.return",),
    "array-store-drop": ("array.store-in-place",),
    "array-store-part": ("array.store-in-place",),
    "array-store-order": ("array.store-in-place",),
    "array-load-index": ("array.store-in-place",),
    "guard-value": ("divrem.select-guard",),
    "guard-swap": ("divrem.select-guard",),
    "param-order": ("abi.params.8", "abi.params.9"),
}

# The comparator of a GPU record key. The record names a count, not what it was compared
# with; run.sh compares `conformance.*` with the Rust module of the same crate (another
# target) and `gpu-test.*` with the Lean vectors (an independent expectation).
ORACLE = {"gpu-test.": "lean-vectors", "conformance.": "rust-target"}

# The input partition a feature's evidence must contain. Which inputs matter is intent, not
# a property of the vectors; the count is derived from vectors.txt.
PARTITIONS = {"divrem.select-guard": "the guarded divisor is 0"}

# ---------------------------------------------------------------------------------------------

FEATURES = ("array.return", "array.store-in-place", "divrem.select-guard",
            "abi.params.8", "abi.params.9") + tuple(f"bitwise.{op}" for op in BITWISE)
COLUMNS = ("fixture-proof", "rust-cpu", "rust-mutants", "wgsl-validate",
           "gpu-lavapipe", "gpu-mutants", "gpu-physical")
# A feature's state is the first state in this order that one of its functions has: a failure
# or stale evidence of any function shows, otherwise one function with evidence suffices for
# the cell. The gaps list every function whose cell is not passed.
ORDER = ("failed", "stale", "passed", "skipped/unavailable", "untested", "unsupported", "n/a")

IR = "Evidentc/Ir.lean"
GEN = "tests/generation"
MANIFEST = f"{GEN}/expected/manifest.json"
RECORDS = "tests/gpu-conformance/records"
LAVAPIPE = f"{RECORDS}/lavapipe.json"
WESL_MUTANTS = "tests/gpu-conformance/wesl-mutants.py"
ADAPTER = "experiments/target-capabilities/TargetCapabilities/Adapter.lean"


class InputError(Exception):
    pass


def read(root, path):
    try:
        with open(os.path.join(root, path), encoding="utf-8") as f:
            return f.read()
    except OSError as e:
        raise InputError(f"{path}: {e.strerror}")


def expr_constructors(text):
    m = re.search(r"^inductive Expr where\n", text, re.M)
    if not m:
        raise InputError(f"{IR}: no `inductive Expr where`")
    out = []
    for line in text[m.end():].split("\n"):
        if re.match(r"^\S", line) or re.match(r"^\s+deriving\b", line):
            break
        c = re.match(r"^\s+\|\s+(\w+)", line)
        if c:
            out.append(c.group(1))
    if not out:
        raise InputError(f"{IR}: no constructor of Expr")
    return out


def lean_blocks(text):
    """`def NAME : TYPE ...` blocks, up to the next blank line, by name."""
    return {m.group(1): (m.group(2), m.group(0))
            for m in re.finditer(r"^def (\w+) : (\w+)\b.*?(?=\n\s*\n|\Z)", text, re.M | re.S)}


def fixture_ops(text, ctors, path):
    blocks = lean_blocks(text)
    if "program" not in blocks:
        raise InputError(f"{path}: no `def program`")
    seen, todo, ops = set(), ["program"], set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        body = blocks[name][1].split(":=", 1)[-1] if blocks[name][0] == "Expr" else blocks[name][1]
        ops |= {t for t in re.findall(r"\.(\w+)\b", body) if t in ctors}
        todo += [n for n, (ty, _) in blocks.items() if ty == "Expr" and re.search(rf"\b{n}\b", body)]
    return ops


WESL_FN = re.compile(r"^public fn (\w+)\(([^)]*)\)(?: -> ([^{]+?))? \{\n(.*?)^\}", re.M | re.S)
GUARD = re.compile(r"[/%] select\((\w+), ([1-9][0-9]*)u, \1 == 0u\)")


def wesl_functions(text):
    out = {}
    for m in WESL_FN.finditer(text):
        params = [p.split(":")[0].strip() for p in m.group(2).split(",") if p.strip()]
        out[m.group(1)] = dict(params=params, ret=(m.group(3) or "").strip(),
                               sig=m.group(2), body=m.group(4))
    return out


def vectors(text):
    rows = [l.split() for l in text.split("\n") if l.strip() and not l.startswith("#")]
    head = re.search(r"each line is `([^`]+)`", text)
    return rows, (head.group(1).split() if head else None)


def load_wesl_mutants(root):
    """EXPECTED and the (class, function) pairs of mutants() of wesl-mutants.py. mutants()
    only builds tuples of strings; main() is not called."""
    path = os.path.join(root, WESL_MUTANTS)
    if not os.path.exists(path):
        return None
    spec = importlib.util.spec_from_file_location("wesl_mutants_definition", path)
    mod = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True  # leave no __pycache__ in tests/gpu-conformance
    try:
        spec.loader.exec_module(mod)
        pairs = [(m[0], m[2]) for m in mod.mutants()]
    except Exception as e:  # a definition that does not load is an input error, not a pass
        raise InputError(f"{WESL_MUTANTS}: {type(e).__name__}: {e}")
    return dict(expected=dict(mod.EXPECTED), pairs=pairs)


def capability_levels(root):
    """{target: {op: level}} from Adapter.lean, or None when the file is not there."""
    path = os.path.join(root, ADAPTER)
    if not os.path.exists(path):
        return None
    levels, target = {"rust": {}, "wgsl": {}}, None
    for line in read(root, ADAPTER).split("\n"):
        if re.match(r"^def rustBackend\b", line):
            target = "rust"
        elif re.match(r"^def wgslBackend\b", line):
            target = "wgsl"
        m = re.match(r"^\s+((?:\|\s*\.\w+\s*)+)=>\s*(?:rustCap|wgslCap|⟨)\s*\.(\w+)", line)
        if target and m:
            for op in re.findall(r"\.(\w+)", m.group(1)):
                levels[target][op] = m.group(2)
    return levels


def claim_state(status):
    return {"proven": "passed", "tested": "passed", "refuted": "failed"}.get(status, "untested")


def all_of(states):
    """Every one of several claims must hold: passed only when all passed."""
    return "failed" if "failed" in states else "passed" if all(s == "passed" for s in states) else "untested"


def combine(states):
    states = [s for s in states if s]
    return min(states, key=ORDER.index) if states else "untested"


def derive(root, revision=None, require_binding=False):
    ctors = expr_constructors(read(root, IR))
    manifest = json.loads(read(root, MANIFEST))
    claims = {c["claim"]: c for c in manifest.get("claims", [])}
    fixtures = re.findall(r"(\w+) \(Constructs\.(\w+)\.program\)", manifest.get("fixtures", ""))
    if not fixtures:
        raise InputError(f"{MANIFEST}: no fixture in `fixtures`")
    record = json.loads(read(root, LAVAPIPE)) if os.path.exists(os.path.join(root, LAVAPIPE)) else None
    definition = load_wesl_mutants(root)
    levels = capability_levels(root)
    physical = []
    if os.path.isdir(os.path.join(root, RECORDS)):
        for name in sorted(os.listdir(os.path.join(root, RECORDS))):
            if name.endswith(".json"):
                adapter = json.loads(read(root, f"{RECORDS}/{name}")).get("adapter", "")
                if adapter and "llvmpipe" not in adapter:
                    physical.append(name)

    gaps, notes, functions = [], [], {}
    for op in ctors:
        if op not in BITWISE and op not in OUTSIDE_SLICE:
            gaps.append(("op." + op, "-", "-", "untested",
                         f"IR constructor `{op}` is in no feature family (unclassified operation)"))

    binding = "none"
    if record is not None:
        bound = {k: record[k] for k in ("commit", "tree") if k in record}
        if bound:
            binding = ", ".join(f"{k} {v}" for k, v in bound.items())
        notes.append(f"{LAVAPIPE}: date {record.get('date', '?')}, adapter {record.get('adapter', '?')}, "
                     f"bound to {binding}")
        others = sorted(k for k in record if k.startswith("gpu-test.") and k.endswith(".vectors")
                        and not k.startswith("gpu-test.fixture::") and not k.startswith("gpu-test.total."))
        if others:
            notes.append("not counted for a feature (not a fixture of the shared IR Evidentc.Ir): "
                         + ", ".join(others))
        if not bound:
            notes.append(f"{LAVAPIPE} names no commit or digest: its counts are bound to this tree only "
                         "where the gpu-conformance check passed on it, which this report does not see")

    for module, name in fixtures:
        lean_path = f"{GEN}/Constructs/{name}.lean"
        ops = fixture_ops(read(root, lean_path), ctors, lean_path)
        wesl_path = f"{GEN}/expected/src/shaders/fixture/{module}.wesl"
        fns = wesl_functions(read(root, wesl_path))
        if not fns:
            raise InputError(f"{wesl_path}: no public fn")
        rows, columns = vectors(read(root, f"{GEN}/expected/src/fixture/{module}/vectors.txt"))
        for fn, f in fns.items():
            feats = set()
            if re.fullmatch(r"array<u32, \d+>", f["ret"]):
                feats.add("array.return")
            if re.search(r"ptr<function, array<", f["sig"]):
                feats.add("array.store-in-place")
            if len(f["params"]) in (8, 9):
                feats.add(f"abi.params.{len(f['params'])}")
            guard = GUARD.search(f["body"])
            if guard:
                feats.add("divrem.select-guard")
            feats |= {f"bitwise.{op}" for op in ops if op in BITWISE}
            cells = derive_cells(root, module, name, fn, rows, claims, record, definition, physical,
                                 revision, require_binding)
            fcells = {}
            for feat in feats:
                c = dict(cells)
                c["gpu-mutants"] = mutant_cell(record, definition, fn, feat, revision, require_binding)
                op = feat.split(".", 1)[1] if feat.startswith("bitwise.") else None
                if levels and op:
                    if levels["wgsl"].get(op) == "unsupported":
                        for col in ("wgsl-validate", "gpu-lavapipe", "gpu-mutants", "gpu-physical"):
                            c[col] = ("unsupported", "WGSL capability level unsupported")
                    if levels["rust"].get(op) == "unsupported":
                        for col in ("rust-cpu", "rust-mutants"):
                            c[col] = ("unsupported", "Rust capability level unsupported")
                fcells[feat] = c
            if guard and "divrem.select-guard" in feats:
                var = guard.group(1)
                if columns and var in columns:
                    i = columns.index(var)
                    zero = sum(1 for r in rows if len(r) > i and int(r[i], 16) == 0)
                    notes.append(f"{fn}: {zero} of {len(rows)} vector rows have {var} = 0")
                    if zero == 0:
                        gaps.append(("divrem.select-guard", "partition", fn, "untested",
                                     f"no vector row where {PARTITIONS['divrem.select-guard']}"))
                else:
                    gaps.append(("divrem.select-guard", "partition", fn, "untested",
                                 f"cannot find column {var} in the header of vectors.txt"))
            functions[fn] = dict(module=module, features=sorted(feats), cells=fcells,
                                 ops=sorted(ops))

    table = {}
    for feat in FEATURES:
        carriers = [fn for fn, f in functions.items() if feat in f["features"]]
        row = {}
        if not carriers:
            gaps.append((feat, "all", "-", "untested", "no fixture function carries this feature"))
        for col in COLUMNS:
            if not carriers:
                row[col] = "untested"
                continue
            states = [functions[fn]["cells"][feat][col][0] for fn in carriers]
            row[col] = combine(states)
            for fn in carriers:
                state, why = functions[fn]["cells"][feat][col]
                if state not in ("passed", "n/a", "unsupported"):
                    gaps.append((feat, col, fn, state, why))
        op = feat.split(".", 1)[1] if feat.startswith("bitwise.") else None
        level = ""
        if op and levels:
            level = ", ".join(f"{t}: {levels[t].get(op, '?')}" for t in ("rust", "wgsl"))
        table[feat] = dict(functions=carriers, cells=row, level=level)
    return dict(revision=revision, binding=binding, table=table, functions=functions,
                gaps=gaps, notes=notes, levels_read=levels is not None)


def derive_cells(root, module, name, fn, rows, claims, record, definition, physical,
                 revision, require_binding):
    c = {}
    lean = f"Constructs.{name}."
    proofs = [claims.get(k) for k in ("fixture_rust_ast_denotes_model", "fixture_wgsl_ast_denotes_model")]
    if all(p and lean in p.get("evidence", "") for p in proofs):
        c["fixture-proof"] = (all_of([claim_state(p["status"]) for p in proofs]),
                              "manifest claims fixture_{rust,wgsl}_ast_denotes_model")
    else:
        c["fixture-proof"] = ("untested", "no fixture theorem names " + lean.rstrip("."))
    cpu = claims.get("fixture_cpu_matches_oracle")
    if cpu and fn in cpu.get("scope", "") and rows:
        c["rust-cpu"] = (claim_state(cpu["status"]), f"manifest claim fixture_cpu_matches_oracle, {len(rows)} rows")
    else:
        c["rust-cpu"] = ("untested", "no Rust vector claim names the function, or no vector rows")
    mut = claims.get("fixture_rust_tests_detect_mutants")
    m = re.search(rf"\b{fn}: (\d+) mutants, (\d+) detected", mut.get("scope", "")) if mut else None
    if m and mut["status"] == "tested":
        n, d = int(m.group(1)), int(m.group(2))
        c["rust-mutants"] = (("passed" if n == d and n > 0 else "failed" if d < n else "untested"),
                             f"{d} of {n} Rust mutants detected (per function, not per feature)")
    else:
        c["rust-mutants"] = ("untested", "no Rust mutant count for the function")
    val = [claims.get(k) for k in ("fixture_wesl_output_validates", "fixture_wesl_package_links")]
    if all(v and module in v.get("evidence", "") for v in val):
        c["wgsl-validate"] = (all_of([claim_state(v["status"]) for v in val]),
                              "naga validation and wesl link (parse stage only, not execution)")
    else:
        c["wgsl-validate"] = ("untested", "no validation claim names the module")
    c["gpu-lavapipe"] = gpu_cell(record, module, fn, rows, revision, require_binding)
    c["gpu-physical"] = (("untested", "no record of a run on a non-software adapter") if not physical
                         else ("untested", f"records on other adapters ({', '.join(physical)}) have no fixture counts"))
    return c


def binding_problem(record, revision, require_binding):
    """Why the record does not belong to the evaluated revision, or None."""
    if revision and record.get("commit") and record["commit"] != revision:
        return f"record commit {record['commit']} is not the evaluated revision {revision}"
    if require_binding and not record.get("commit"):
        return "the record names no commit (--require-binding)"
    return None


def gpu_cell(record, module, fn, rows, revision, require_binding):
    if record is None:
        return ("skipped/unavailable", f"{LAVAPIPE} is missing")
    if "llvmpipe" not in record.get("adapter", ""):
        return ("untested", "the record is not of lavapipe")
    unbound = binding_problem(record, revision, require_binding)
    if unbound:
        return ("stale", unbound)
    key = f"gpu-test.fixture::{module}::{fn}.vectors"
    if key in record:
        n = int(record[key])
        if n == 0:
            return ("untested", f"{key} is 0")
        if n != len(rows):
            return ("stale", f"{key} is {n}, vectors.txt of this tree has {len(rows)} rows")
        return ("passed", f"{n} vectors matched on lavapipe, oracle {ORACLE['gpu-test.']}")
    other = [k for k in record if k.startswith("conformance.") and k.split(".", 1)[1].startswith(fn + " ")]
    if other:
        return ("untested", f"executed but compared only with {ORACLE['conformance.']} "
                            "(not an independent expectation): " + ", ".join(sorted(other)))
    return ("untested", "no GPU record of the function")


def mutant_cell(record, definition, fn, feat, revision, require_binding):
    classes = sorted({cl for cl, f in (definition or {}).get("pairs", [])
                      if f == fn and feat in CLASS_FEATURES.get(cl, ())})
    if definition is None:
        return ("skipped/unavailable", f"{WESL_MUTANTS} is missing")
    if not classes:
        return ("untested", "no WESL mutant class of the function is about this feature")
    if record is None:
        return ("skipped/unavailable", f"{LAVAPIPE} is missing")
    unbound = binding_problem(record, revision, require_binding)
    if unbound:
        return ("stale", unbound)
    states, why = [], []
    for cl in classes:
        keys = [f"mutants-wesl.{cl}.{k}" for k in ("mutants", "detected", "rejected")]
        if not all(k in record for k in keys):
            states.append("stale")
            why.append(f"{cl}: defined in {WESL_MUTANTS} but not in the record")
            continue
        n, d, r = (int(record[k]) for k in keys)
        if n != definition["expected"].get(cl):
            states.append("stale")
            why.append(f"{cl}: record has {n} mutants, the definition expects {definition['expected'].get(cl)}")
        elif d < n or r:
            states.append("failed")
            why.append(f"{cl}: {d} of {n} detected, {r} rejected")
        else:
            states.append("passed")
            why.append(f"{cl}: {d} of {n} detected")
    return (combine(states), "; ".join(why))


def markdown(result):
    out = [f"Revision: {result['revision'] or 'unknown'}. GPU record bound to: {result['binding']}.", ""]
    out.append("| Feature | Functions | " + " | ".join(COLUMNS) + " | Capability level |")
    out.append("|---|---|" + "---|" * len(COLUMNS) + "---|")
    for feat, row in result["table"].items():
        out.append(f"| `{feat}` | {', '.join(row['functions']) or '-'} | "
                   + " | ".join(row["cells"][c] for c in COLUMNS)
                   + f" | {row['level'] or ('-' if result['levels_read'] else 'not read')} |")
    out += ["", "Features by function (co-occurrence only; whether a test isolates an interaction "
            "is not recorded):", ""]
    for fn, f in result["functions"].items():
        out.append(f"- `{fn}` ({f['module']}): {', '.join(f['features'])}")
    out += ["", "Notes:", ""] + [f"- {n}" for n in result["notes"]]
    out += ["", f"Gaps ({len(result['gaps'])}):", ""]
    out += [f"- `{g[0]}` {g[1]} {g[2]}: {g[3]}: {g[4]}" for g in result["gaps"]]
    return "\n".join(out)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--root", default=".", help="the root of the repository (default: .)")
    ap.add_argument("--revision", help="the commit evaluated (default: git rev-parse HEAD of --root)")
    ap.add_argument("--require-binding", action="store_true",
                    help="report a GPU record that names no commit as stale")
    ap.add_argument("--json", action="store_true", help="print JSON instead of Markdown")
    a = ap.parse_args(argv)
    rev = a.revision
    if rev is None:
        p = subprocess.run(["git", "-C", a.root, "rev-parse", "HEAD"], capture_output=True, text=True)
        rev = p.stdout.strip() if p.returncode == 0 else None
    try:
        result = derive(a.root, rev, a.require_binding)
    except (InputError, ValueError, KeyError) as e:
        print(f"feature-evidence: {e}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=1) if a.json else markdown(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Compile the Rust and validate the WGSL that the fuzz wrote, and classify the rejections.

Usage:
  compile.py check DIR      every .rs and .wgsl in DIR must pass, except for the allowances
                            below; exit code 1 otherwise, with each rejection listed.
  compile.py check-rust DIR the same for the .rs files of a directory without WGSL (the
                            orc_* programs of `fuzz --oracle`, DIR/orc).
  compile.py teeth DIR      every .rs and every .wgsl in DIR must be rejected (rustc with an
                            error other than an allowance, naga with any error).
  compile.py run DIR --rounds N [--min-programs N] [--min-vectors N] [--min-construct N]
                            the oracle: run the u32 programs of `fuzz --oracle` on their vectors
                            (DIR/oracle) and compare the words (below).
  compile.py controls DIR   the negative controls of the oracle, on 50 programs that `run` passed.

`run` also runs the orc_* programs of `fuzz --oracle` (DIR/orc), a population of its own: it is
reported apart, and the minimum counts apply to it alone; the other population (the programs of
check.sh's default run) is reported with the same minimum counts, which are not a condition of the
exit code. Without DIR/orc, or with no orc_* program, `run` fails.

The programs are concatenated into batches (each function has its own name), so that rustc
runs once per batch: rustc --edition=2021 --crate-type lib -D warnings, a full build as
scripts/check-generated.sh does, and naga --input-kind wgsl. Rejections are mapped back to the
program by line. A WGSL batch that naga rejects is validated again program by program, since
naga stops at the first error.

Allowances: rustc's unused_variables lint on a parameter (the line of `pub fn`, or, in an
in-place program `inpl_*` or its rewrite `rw_inpl_*`, the `let p = state[k];` that reads the
parameter from the state) or a
loop counter (a `for` line). The checks do not reject a parameter or a loop counter that nothing
reads (see Ir.Program.checked and Ir.ArrayProgram.inPlaceChecked); every other rustc error, and
every naga error, is a rejection.
"""

import concurrent.futures
import os
import re
import subprocess
import sys

BATCH = 50
JOBS = os.cpu_count() or 2

STATE_LET = re.compile(r"^let [a-z_0-9]+ = state\[\d+\];$")
ERROR = re.compile(r"^(error(?:\[E\d+\])?: [^\n]*)\n\s*--> ([^:\n]+):(\d+):", re.M)


def programs(directory, ext):
    names = sorted(f[: -len(ext)] for f in os.listdir(directory) if f.endswith(ext))
    return [(n, open(os.path.join(directory, n + ext)).read()) for n in names]


def write_batch(directory, stem, ext, progs):
    """Concatenate the programs; return the path and, per program, its first line (1-based)."""
    path = os.path.join(directory, stem + ext)
    starts, text, line = [], "", 1
    for name, src in progs:
        starts.append((line, name))
        text += src
        line += src.count("\n")
    with open(path, "w") as f:
        f.write(text)
    return path, starts


def owner(starts, line):
    name = starts[0][1]
    for start, n in starts:
        if start <= line:
            name = n
    return name


def rust_batch(work, index, progs):
    """Return the rejections [(program, message)] and the number of allowances."""
    path, starts = write_batch(work, f"batch_{index}", ".rs", progs)
    lines = open(path).read().split("\n")
    r = subprocess.run(
        ["rustc", "--edition=2021", "--crate-type", "lib", "-Dwarnings", "--crate-name",
         f"batch_{index}", path, "-o", os.path.join(work, f"libbatch_{index}.rlib")],
        capture_output=True, text=True)
    rejected, allowed = [], 0
    if r.returncode == 0:
        return rejected, allowed
    found = ERROR.findall(r.stderr)
    for msg, _, line in found:
        src = lines[int(line) - 1].strip()
        name = owner(starts, int(line))
        param = src.startswith("pub fn ") or (
            name.startswith(("inpl_", "rw_inpl_")) and STATE_LET.match(src))
        if msg.startswith("error: unused variable") and (param or src.startswith("for ")):
            allowed += 1
            continue
        rejected.append((name, msg))
    if not found:
        rejected.append((progs[0][0] + "..", "rustc failed: " + r.stderr.strip()[:300]))
    return rejected, allowed


def naga(path):
    r = subprocess.run(["naga", "--input-kind", "wgsl", path], capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr).strip()


def wgsl_batch(work, index, progs):
    path, _ = write_batch(work, f"batch_{index}", ".wgsl", progs)
    ok, _ = naga(path)
    if ok:
        return []
    rejected = []
    for name, src in progs:
        one = os.path.join(work, name + ".wgsl")
        with open(one, "w") as f:
            f.write(src)
        ok, out = naga(one)
        if not ok:
            first = next((l for l in out.split("\n") if "error" in l.lower()), out[:200])
            rejected.append((name, first.strip()))
    return rejected


# The oracle (`run`, `controls`).
#
# `fuzz --oracle` writes, for every u32 program in scope (prog_, arr_, inpl_, hp_ and their
# rewrites rw_*), the words that the IR's eval of the program as generated returns on a list of
# argument tuples (DIR/oracle/NAME.vec, in decimal; a rewrite gets the vectors of the program it
# rewrites), and DIR/oracle/manifest.tsv: every program in scope with its status (run,
# checker-refusal, evaluator-refusal) and the constructs it runs. `run` compiles the programs in
# batches of BATCH with a generated `main` that calls each program on its vectors and compares
# the words (rustc only: --cap-lints warn, since the lints are the business of `check`, and
# -C overflow-checks=on), and runs each batch with a timeout. Each program's calls run under
# catch_unwind, so a panic is that program's execution failure; a timeout or a crash is the
# failure of the program that was running, and the batch is run again from the next program. A
# batch that rustc rejects is checked program by program (rustc --emit=metadata), each program
# that fails alone is a compile failure, and the rest is built again (one program at a time if
# that fails too). Every program gets one outcome: passed, mismatch, exec-failure (panic,
# timeout or crash), compile-failure, evaluator-refusal, checker-refusal, or skipped (the
# programs out of scope: f32, indexed); a program in scope with no outcome is missing. The run
# fails on any mismatch, execution failure, compile failure, evaluator refusal or missing
# program, and below the minimum counts of executed programs (passed or mismatch), executed
# vectors and executed programs per construct.

IN_SCOPE = ("prog", "rw_prog", "arr", "rw_arr", "inpl", "rw_inpl", "hp", "rw_hp")
BASE_KINDS = ("prog", "arr", "inpl", "hp")
CONSTRUCTS = ("div", "shlBy", "shrBy", "sub", "rotl", "select", "loop1")
REPORTED = ("shl", "shr")
TIMEOUT = 10
RUSTC_RUN = ["rustc", "--edition=2021", "--cap-lints", "warn", "-C", "overflow-checks=on",
             "-C", "opt-level=0", "-C", "debuginfo=0"]
INJECT = {
    "panic": '    if std::hint::black_box(true) { panic!("negative control"); }\n',
    "loop": "    if std::hint::black_box(true) { loop { std::hint::black_box(0u32); } }\n",
}


def kind(name):
    return name.rsplit("_", 1)[0]


ORC_KINDS = ("orc_prog", "orc_rw_prog", "orc_arr", "orc_rw_arr", "orc_inpl", "orc_rw_inpl")


def parse_vec(text):
    lines = text.strip("\n").split("\n")
    shape, n, m = lines[0].split()
    vecs = []
    for line in lines[1:]:
        tag, rest = line.split(" ", 1)
        args, exp = rest.split(" : ")
        vecs.append((tag, [int(x) for x in args.split()], [int(x) for x in exp.split()]))
    return shape, int(n), int(m), vecs


def test_fn(prog):
    """The Rust function that calls the program on its vectors: (vectors, mismatches, first)."""
    name, (shape, n, m, vecs) = prog["name"], prog["vec"]
    rows = ", ".join(f"([{', '.join(f'{a}u32' for a in args)}], [{', '.join(f'{e}u32' for e in exp)}])"
                     for _, args, exp in vecs)
    call_args = ", ".join(f"a[{i}]" for i in range(n))
    got = {"scalar": f"[{name}({call_args})]", "array": f"{name}({call_args})",
           "inplace": f"{{ let mut s = *a; {name}(&mut s); s }}"}[shape]
    return (f"fn t_{name}() -> (usize, usize, String) {{\n"
            f"    let v: &[([u32; {n}], [u32; {m}])] = &[{rows}];\n"
            f"    let mut bad = 0usize;\n    let mut first = String::new();\n"
            f"    for (a, e) in v.iter() {{\n        let got: [u32; {m}] = {got};\n"
            f"        if got != *e {{\n            if bad == 0 {{ first = format!(\"args {{:?}} expected {{:?}} got {{:?}}\", a, e, got); }}\n"
            f"            bad += 1;\n        }}\n    }}\n    (v.len(), bad, first)\n}}\n")


MAIN = '''
fn main() {
    use std::io::Write;
    std::panic::set_hook(Box::new(|_| {}));
    let start: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(0);
    let mut out = std::io::stdout();
    for (i, (name, t)) in TESTS.iter().enumerate().skip(start) {
        writeln!(out, "S {} {}", i, name).unwrap();
        out.flush().unwrap();
        match std::panic::catch_unwind(*t) {
            Ok((n, bad, first)) => writeln!(out, "D {} {} {} {} {}", i, name, n, bad, first).unwrap(),
            Err(e) => {
                let msg = e.downcast_ref::<&str>().map(|s| s.to_string())
                    .or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default();
                writeln!(out, "P {} {} {}", i, name, msg.replace('\\n', " ")).unwrap();
            }
        }
        out.flush().unwrap();
    }
    writeln!(out, "END").unwrap();
}
'''


def harness(progs):
    """The source of a batch: each program and its test function, then the table and main."""
    text = ""
    for p in progs:
        src = p["src"]
        if p.get("inject"):
            i = src.index("{\n") + 2
            src = src[:i] + INJECT[p["inject"]] + src[i:]
        text += src + test_fn(p)
    called = [p for p in progs if not p.get("uncalled")]
    text += "const TESTS: &[(&str, fn() -> (usize, usize, String))] = &[\n"
    text += "".join(f'    ("{p["name"]}", t_{p["name"]}),\n' for p in called)
    text += "];\n" + MAIN
    return text, called


def run_exe(exe, called):
    """Run the batch from program 0; on a timeout or a crash, the running program fails and the
    batch runs again from the next one. Return {name: (outcome, vectors, detail)}."""
    res, start = {}, 0
    while start < len(called):
        try:
            r = subprocess.run([exe, str(start)], capture_output=True, timeout=TIMEOUT)
            out, why = r.stdout, f"crash (exit code {r.returncode})"
        except subprocess.TimeoutExpired as e:
            out, why = e.stdout or b"", f"timeout ({TIMEOUT} s)"
        running, done = None, False
        for line in out.decode(errors="replace").split("\n"):
            parts = line.split(" ", 5)
            if parts[0] == "S":
                running = int(parts[1])
            elif parts[0] == "D":
                n, bad = int(parts[3]), int(parts[4])
                res[parts[2]] = ("passed", n, "") if bad == 0 else \
                    ("mismatch", n, f"{bad} of {n} vectors; " + (parts[5] if len(parts) > 5 else ""))
                running = None
            elif parts[0] == "P":
                res[parts[2]] = ("exec-failure", 0, "panic: " + line.split(" ", 3)[3] if len(parts) > 3 else "panic")
                running = None
            elif parts[0] == "END":
                done = True
        if done:
            break
        failed = running if running is not None else start
        res[called[failed]["name"]] = ("exec-failure", 0, why)
        start = failed + 1
    return res


def build(work, stem, progs, metadata=False):
    """Compile the batch; return (ok, executable or None, stderr)."""
    text, called = harness(progs)
    src = os.path.join(work, stem + ".rs")
    with open(src, "w") as f:
        f.write(text)
    exe = os.path.join(work, stem)
    cmd = RUSTC_RUN + ["--crate-name", stem, src, "-o", exe]
    if metadata:
        cmd = RUSTC_RUN + ["--crate-name", stem, "--emit=metadata", src, "--out-dir", os.path.join(work, stem + ".meta")]
    r = subprocess.run(cmd, capture_output=True, text=True)
    os.remove(src)
    if metadata:
        subprocess.run(["rm", "-rf", os.path.join(work, stem + ".meta")])
    return r.returncode == 0, exe, called, r.stderr


def run_batch(work, stem, progs):
    """Outcomes of a batch: {name: (outcome, vectors, detail)} for the programs that are called."""
    ok, exe, called, err = build(work, stem, progs)
    res = {}
    if not ok:
        rest = []
        for i, p in enumerate(progs):
            ok1, _, _, err1 = build(work, f"{stem}_m{i}", [p], metadata=True)
            if ok1:
                rest.append(p)
            elif not p.get("uncalled"):
                first = next((l for l in err1.split("\n") if l.startswith("error")), err1[:200])
                res[p["name"]] = ("compile-failure", 0, first.strip())
        if not rest:
            return res
        ok, exe, called, err = build(work, stem, rest)
        if not ok:
            for i, p in enumerate(rest):
                ok1, exe1, called1, err1 = build(work, f"{stem}_p{i}", [p])
                if ok1:
                    res.update(run_exe(exe1, called1))
                    os.remove(exe1)
                elif not p.get("uncalled"):
                    first = next((l for l in err1.split("\n") if l.startswith("error")), err1[:200])
                    res[p["name"]] = ("compile-failure", 0, first.strip())
            return res
    res.update(run_exe(exe, called))
    os.remove(exe)
    return res


def run_all(work, progs):
    batches = [progs[i:i + BATCH] for i in range(0, len(progs), BATCH)]
    res = {}
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for r in pool.map(lambda a: run_batch(work, f"run_{a[0]}", a[1]), enumerate(batches)):
            res.update(r)
    return res


def load(directory):
    """The manifest, the runnable programs and the skipped and unlisted .rs files."""
    odir = os.path.join(directory, "oracle")
    manifest = {}
    with open(os.path.join(odir, "manifest.tsv")) as f:
        for line in f:
            name, status, cons = line.rstrip("\n").split("\t")
            manifest[name] = (status, [c for c in cons.split(",") if c])
    rs = {n: s for n, s in programs(directory, ".rs")}
    skipped = sorted(n for n in rs if kind(n) not in IN_SCOPE)
    unlisted = sorted(n for n in rs if kind(n) in IN_SCOPE and n not in manifest)
    progs, broken = [], []
    for name in sorted(manifest):
        status, _ = manifest[name]
        if status != "run":
            continue
        vec = os.path.join(odir, name + ".vec")
        if name not in rs or not os.path.exists(vec):
            broken.append(name)
            continue
        progs.append({"name": name, "src": rs[name], "vec": parse_vec(open(vec).read())})
    return manifest, progs, skipped, unlisted, broken


def load_orc(directory):
    """The orc_* population (DIR/orc): manifest {name: (status, constructs, effective,
    boundary, target)}, the runnable programs, and the .rs files not in the manifest or without
    vectors."""
    odir = os.path.join(directory, "orc")
    manifest = {}
    with open(os.path.join(odir, "manifest.tsv")) as f:
        for line in f:
            name, status, cons, eff, bnd, target = line.rstrip("\n").split("\t")
            manifest[name] = (status, *[[c for c in x.split(",") if c] for x in (cons, eff, bnd)], target)
    rs = {n: s for n, s in programs(odir, ".rs")}
    unlisted = sorted(n for n in rs if n not in manifest)
    progs, broken = [], []
    for name in sorted(manifest):
        if manifest[name][0] != "run":
            continue
        vec = os.path.join(odir, name + ".vec")
        if name not in rs or not os.path.exists(vec):
            broken.append(name)
            continue
        progs.append({"name": name, "src": rs[name], "vec": parse_vec(open(vec).read())})
    return manifest, progs, unlisted + broken


def opt(args, key, default):
    return int(args[args.index(key) + 1]) if key in args else default


def oracle_run(directory, args):
    rounds = opt(args, "--rounds", None)
    mins = (opt(args, "--min-programs", 0), opt(args, "--min-vectors", 0), opt(args, "--min-construct", 0))
    work = os.path.join(directory, "oracle-build")
    os.makedirs(work, exist_ok=True)
    manifest, progs, skipped, unlisted, broken = load(directory)
    res = run_all(work, progs)
    outcome = {}
    for name, (status, _) in manifest.items():
        if status != "run":
            outcome[name] = (status, 0, "")
    for p in progs:
        outcome[p["name"]] = res.get(p["name"], ("missing", 0, "no outcome recorded"))
    for name in broken + unlisted:
        outcome[name] = ("missing", 0, "no vectors, no program, or not in the manifest")
    for name in skipped:
        outcome[name] = ("skipped", 0, "")
    # Enumeration: every round has its four programs in scope in the manifest.
    if rounds is not None:
        for k in range(rounds):
            for b in BASE_KINDS:
                if f"{b}_{k}" not in manifest:
                    outcome[f"{b}_{k}"] = ("missing", 0, "not in the manifest")
    with open(os.path.join(directory, "oracle", "outcomes.tsv"), "w") as f:
        for name in sorted(outcome):
            o, n, detail = outcome[name]
            f.write(f"{name}\t{o}\t{n}\t{detail}\n")
    counts = {}
    for o, _, _ in outcome.values():
        counts[o] = counts.get(o, 0) + 1
    executed = [p for p in progs if outcome[p["name"]][0] in ("passed", "mismatch")]
    vectors = sum(len(p["vec"][3]) for p in executed)
    tags = {}
    for p in executed:
        for t, _, _ in p["vec"][3]:
            tags[t] = tags.get(t, 0) + 1
    per_kind = {}
    for name, (o, _, _) in outcome.items():
        per_kind.setdefault(kind(name), {}).setdefault(o, 0)
        per_kind[kind(name)][o] += 1
    per_cons = {c: sum(1 for p in executed if c in manifest[p["name"]][1]) for c in CONSTRUCTS + REPORTED}
    order = ("passed", "mismatch", "exec-failure", "compile-failure", "evaluator-refusal",
             "checker-refusal", "skipped", "missing")
    print("oracle outcomes: " + ", ".join(f"{o} {counts.get(o, 0)}" for o in order))
    for k in IN_SCOPE:
        print(f"  {k}: " + ", ".join(f"{o} {n}" for o, n in sorted(per_kind.get(k, {}).items())))
    print(f"oracle executed: programs {len(executed)}, vectors {vectors} "
          f"(boundary {tags.get('b', 0)}, all equal {tags.get('e', 0)}, random {tags.get('r', 0)})")
    print("oracle executed programs with: " + ", ".join(f"{c} {per_cons[c]}" for c in CONSTRUCTS + REPORTED))
    bad = [(n, o, d) for n, (o, _, d) in sorted(outcome.items())
           if o in ("mismatch", "exec-failure", "compile-failure", "evaluator-refusal", "missing")]
    for n, o, d in bad[:40]:
        print(f"  {o}: {n}: {d}", file=sys.stderr)
    if len(bad) > 40:
        print(f"  ... {len(bad) - 40} more (oracle/outcomes.tsv)", file=sys.stderr)
    failures = [f"{len(bad)} programs failed or are missing"] if bad else []
    # The minimum counts of the default run's programs: reported, not a condition of the exit code.
    for f in below_minimums(len(executed), vectors, per_cons, mins):
        print("oracle (programs of the default run, reported, not a condition): " + f, file=sys.stderr)
    # The minimum counts apply to the orc_* population, so it must be there.
    if os.path.isdir(os.path.join(directory, "orc")):
        failures += orc_run(directory, rounds, mins)
    else:
        failures.append(f"no orc_* population ({os.path.join(directory, 'orc')} is missing; run `fuzz --oracle`)")
    for f in failures:
        print("oracle: " + f, file=sys.stderr)
    return 1 if failures else 0


def below_minimums(programs, vectors, per_cons, mins, extra=()):
    out = []
    if programs < mins[0]:
        out.append(f"{programs} executed programs, below {mins[0]}")
    if vectors < mins[1]:
        out.append(f"{vectors} executed vectors, below {mins[1]}")
    for c in CONSTRUCTS:
        if per_cons[c] < mins[2]:
            out.append(f"{per_cons[c]} executed programs with {c}, below {mins[2]}")
    for label, counts, minimum in extra:
        for c in CONSTRUCTS:
            if counts[c] < minimum:
                out.append(f"{counts[c]} executed programs with {c} {label}, below {minimum}")
    return out


def orc_run(directory, rounds, mins):
    """Run the orc_* population; return its failures. Its minimum counts: those of `run` on
    executed programs and vectors, and per construct (each of CONSTRUCTS) the executed programs
    that run it, the executed programs in which its counterpart mutant (`mutE` of Main.lean)
    changes a word of eval (effective), at the same minimum, and the executed programs with a
    boundary word in its operand, at half that minimum. A checker refusal of an orc_* program
    fails the run (a generator bug on the unmutated tree; under a mutant that changes the checks,
    the outcome of that mutant)."""
    odir = os.path.join(directory, "orc")
    work = os.path.join(odir, "build")
    os.makedirs(work, exist_ok=True)
    manifest, progs, broken = load_orc(directory)
    if not manifest:
        return [f"no orc_* program in {os.path.join(odir, 'manifest.tsv')}"]
    res = run_all(work, progs)
    outcome = {}
    for name, m in manifest.items():
        if m[0] != "run":
            outcome[name] = (m[0], 0, "")
    for p in progs:
        outcome[p["name"]] = res.get(p["name"], ("missing", 0, "no outcome recorded"))
    for name in broken:
        outcome[name] = ("missing", 0, "no vectors, no program, or not in the manifest")
    # Enumeration: round k has orc_prog_k (k even) or orc_arr_k and orc_inpl_k (k odd).
    if rounds is not None:
        for k in range(rounds):
            for b in (("orc_prog",) if k % 2 == 0 else ("orc_arr", "orc_inpl")):
                if f"{b}_{k}" not in manifest:
                    outcome[f"{b}_{k}"] = ("missing", 0, "not in the manifest")
    with open(os.path.join(odir, "outcomes.tsv"), "w") as f:
        for name in sorted(outcome):
            o, n, detail = outcome[name]
            f.write(f"{name}\t{o}\t{n}\t{detail}\n")
    counts = {}
    for o, _, _ in outcome.values():
        counts[o] = counts.get(o, 0) + 1
    executed = [p for p in progs if outcome[p["name"]][0] in ("passed", "mismatch")]
    vectors = sum(len(p["vec"][3]) for p in executed)
    tags = {}
    for p in executed:
        for t, _, _ in p["vec"][3]:
            tags[t] = tags.get(t, 0) + 1
    per_kind = {}
    for name, (o, _, _) in outcome.items():
        per_kind.setdefault(kind(name), {}).setdefault(o, 0)
        per_kind[kind(name)][o] += 1

    def count(field):
        return {c: sum(1 for p in executed if c in manifest[p["name"]][field]) for c in CONSTRUCTS + REPORTED}

    per_cons, eff, bnd = count(1), count(2), count(3)
    targeted = {c: sum(1 for n, m in manifest.items() if m[4] == c and kind(n) in ("orc_prog", "orc_arr"))
                for c in CONSTRUCTS}
    order = ("passed", "mismatch", "exec-failure", "compile-failure", "evaluator-refusal",
             "checker-refusal", "missing")
    print("orc outcomes: " + ", ".join(f"{o} {counts.get(o, 0)}" for o in order))
    for k in ORC_KINDS:
        print(f"  {k}: " + ", ".join(f"{o} {n}" for o, n in sorted(per_kind.get(k, {}).items())))
    print(f"orc executed: programs {len(executed)}, vectors {vectors} "
          f"(boundary {tags.get('b', 0)}, all equal {tags.get('e', 0)}, random {tags.get('r', 0)})")
    print("orc executed programs with: " + ", ".join(f"{c} {per_cons[c]}" for c in CONSTRUCTS + REPORTED))
    print("orc executed programs with the construct effective: " + ", ".join(f"{c} {eff[c]}" for c in CONSTRUCTS))
    print("orc executed programs with a boundary literal in the construct: " +
          ", ".join(f"{c} {bnd[c]}" for c in CONSTRUCTS))
    print("orc generated programs (orc_prog, orc_arr) by target: " + ", ".join(f"{c} {targeted[c]}" for c in CONSTRUCTS))
    bad = [(n, o, d) for n, (o, _, d) in sorted(outcome.items())
           if o in ("mismatch", "exec-failure", "compile-failure", "evaluator-refusal", "missing",
                    "checker-refusal")]
    for n, o, d in bad[:40]:
        print(f"  {o}: {n}: {d}", file=sys.stderr)
    if len(bad) > 40:
        print(f"  ... {len(bad) - 40} more (orc/outcomes.tsv)", file=sys.stderr)
    failures = [f"{len(bad)} orc_* programs failed, were refused by the checks or are missing"] if bad else []
    failures += ["orc_*: " + f for f in below_minimums(
        len(executed), vectors, per_cons, mins,
        (("effective", eff, mins[2]), ("with a boundary literal", bnd, mins[2] // 2)))]
    return failures


def oracle_controls(directory):
    """Four negative controls on 50 programs that `run` passed; the 25th is changed."""
    outcomes = {}
    with open(os.path.join(directory, "oracle", "outcomes.tsv")) as f:
        for line in f:
            name, o = line.split("\t")[:2]
            outcomes[name] = o
    _, progs, _, _, _ = load(directory)
    chosen = [p for p in progs if outcomes.get(p["name"]) == "passed"][:BATCH]
    if len(chosen) < BATCH:
        print(f"controls: only {len(chosen)} passed programs", file=sys.stderr)
        return 1
    x = chosen[BATCH // 2]["name"]
    work = os.path.join(directory, "oracle-controls")
    os.makedirs(work, exist_ok=True)

    def variant(change):
        ps = []
        for p in chosen:
            q = dict(p)
            if p["name"] == x:
                change(q)
            ps.append(q)
        return ps

    def flip(q):
        shape, n, m, vecs = q["vec"]
        tag, args, exp = vecs[0]
        q["vec"] = (shape, n, m, [(tag, args, [exp[0] ^ 1] + exp[1:])] + vecs[1:])

    controls = [
        ("flipped expected word", flip, "mismatch", None),
        ("panic mid-batch", lambda q: q.update(inject="panic"), "exec-failure", "panic"),
        ("deleted call", lambda q: q.update(uncalled=True), "missing", None),
        ("infinite loop", lambda q: q.update(inject="loop"), "exec-failure", "timeout"),
    ]
    failed = 0
    for i, (label, change, expected, why) in enumerate(controls):
        res = run_batch(work, f"control_{i}", variant(change))
        got = {p["name"]: res.get(p["name"], ("missing", 0, ""))[:3:2] for p in chosen}
        others = sorted({o for n, (o, _) in got.items() if n != x})
        o, detail = got[x]
        ok = o == expected and (why is None or detail.startswith(why)) and others == ["passed"]
        print(f"control {label}: {x} {o} ({detail}); the other {BATCH - 1}: {', '.join(others)}"
              f" -> {'as expected' if ok else 'NOT as expected'}")
        failed += not ok
    return 1 if failed else 0


def oracle_main(mode, directory, args):
    if mode == "run":
        return oracle_run(directory, args)
    return oracle_controls(directory)


def main():
    if len(sys.argv) >= 3 and sys.argv[1] in ("run", "controls"):
        return oracle_main(sys.argv[1], sys.argv[2], sys.argv[3:])
    if len(sys.argv) != 3 or sys.argv[1] not in ("check", "teeth", "check-rust"):
        print(__doc__, file=sys.stderr)
        return 2
    mode, directory = sys.argv[1], sys.argv[2]
    work = os.path.join(directory, "build")
    os.makedirs(work, exist_ok=True)
    rs, wgsl = programs(directory, ".rs"), programs(directory, ".wgsl")
    if mode == "check-rust":
        with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
            rust = list(pool.map(lambda a: rust_batch(work, *a),
                                 enumerate(rs[i:i + BATCH] for i in range(0, len(rs), BATCH))))
        rejected = [r for rej, _ in rust for r in rej]
        print(f"rust (no WGSL): {len(rs)} programs in {len(rust)} batches, {len(rejected)} rejections, "
              f"{sum(a for _, a in rust)} allowed (unread parameter or loop counter)")
        for name, msg in rejected:
            print(f"  rustc rejected {name}: {msg}", file=sys.stderr)
        return 1 if rejected or not rs else 0
    if mode == "teeth":
        rs_batches = [[p] for p in rs]
        wgsl_batches = [[p] for p in wgsl]
    else:
        rs_batches = [rs[i:i + BATCH] for i in range(0, len(rs), BATCH)]
        wgsl_batches = [wgsl[i:i + BATCH] for i in range(0, len(wgsl), BATCH)]
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        rust = list(pool.map(lambda a: rust_batch(work, *a), enumerate(rs_batches)))
        naga_out = list(pool.map(lambda a: wgsl_batch(work, *a), enumerate(wgsl_batches)))
    rust_rejected = [r for rej, _ in rust for r in rej]
    allowed = sum(a for _, a in rust)
    wgsl_rejected = [r for rej in naga_out for r in rej]
    print(f"rust: {len(rs)} programs in {len(rs_batches)} batches, {len(rust_rejected)} rejections, "
          f"{allowed} allowed (unread parameter or loop counter)")
    print(f"wgsl: {len(wgsl)} programs in {len(wgsl_batches)} batches, {len(wgsl_rejected)} rejections")
    if mode == "teeth":
        missed = sorted({n for n, _ in rs} - {n for n, _ in rust_rejected}) + \
            sorted({n + ".wgsl" for n, _ in wgsl} - {n + ".wgsl" for n, _ in wgsl_rejected})
        for name, msg in rust_rejected + wgsl_rejected:
            print(f"  rejected as expected: {name}: {msg}")
        if missed or not rs or not wgsl:
            print("not rejected: " + ", ".join(missed), file=sys.stderr)
            return 1
        return 0
    for name, msg in rust_rejected:
        print(f"  rustc rejected {name}: {msg}", file=sys.stderr)
    for name, msg in wgsl_rejected:
        print(f"  naga rejected {name}: {msg}", file=sys.stderr)
    if not rs or not wgsl:
        print("no programs to check", file=sys.stderr)
        return 1
    return 1 if rust_rejected or wgsl_rejected else 0


if __name__ == "__main__":
    sys.exit(main())

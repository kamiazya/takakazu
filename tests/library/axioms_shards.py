#!/usr/bin/env python3
"""Split the output of Axioms.lean into the shards of each module, compare them with the
committed shards, and write the aggregate (check.sh passes a candidate path, which it
publishes only after the remaining checks of the whole library pass).

Usage: axioms_shards.py run --output FILE --shards DIR --aggregate PATH [--update]
       axioms_shards.py self-test

`run` reads FILE, the output of `lake env lean tests/library/Axioms.lean`: for each theorem a
marker line `@@module<TAB><module><TAB><name>`, then one `#print axioms` report, whose first line
starts with `'` and whose continuation lines (Lean wraps a long report after each comma) start
with a space. The first thing it does is delete PATH, so that the aggregate of an earlier run
never stands for this one. It fails, with one line for each problem on standard error, when:

  * the output is not markers and reports: a malformed marker (not three fields, an empty
    module or name, a module with `/` or starting with `.`), a marker without a report, a
    report without a marker, a line outside a report (also an empty line), a report that is
    not `'NAME' depends on axioms: [...]` or `'NAME' does not depend on any axioms`, or no
    theorem at all;
  * the name of a marker is not the name in the quotes of its report (a misplaced report);
  * a theorem is reported twice, anywhere in the output;
  * without --update, the shards differ from DIR: a missing shard (a module declares theorems
    but has no shard), a stale shard (no module of that name declares a listed theorem), an
    unexpected file (not a file named <module>.txt), a committed shard that is not in the form
    the generator writes (its reports in the order of their names, each line ending with a
    newline), or a shard whose content differs (a unified diff, - committed, + now).

DIR/<module>.txt holds the reports of the theorems that <module> declares, in the order of
their names. With --update, run writes the shards into DIR and removes the stale ones instead of
comparing; every check of the output still runs. Only when every check has passed does it write
PATH, the output without the markers, atomically (a temporary file in the same directory, then
a rename), and print the number of theorems on standard output (check.sh passes it to
scripts/check-axioms.py --count). On a failure PATH does not exist afterwards. Exit code 0: the
checks passed; 1: a check failed; 2: wrong usage.

`self-test` runs `run` on small outputs and shard directories held in this file, in a temporary
directory, and fails unless each is accepted or rejected for the stated reason.
"""
import argparse
import difflib
import os
import pathlib
import re
import subprocess
import sys
import tempfile

MARKER = "@@module\t"
# The whole of one report, its continuation lines joined with newlines.
REPORT = re.compile(r"'(?P<name>.+?)' (?:does not depend on any axioms"
                    r"|depends on axioms: \[[^\[\]]*\])")
UPDATE_HINT = ("Review the change, then run tests/library/check.sh --update.")


def parse(text):
    """The theorems of the output `text`, as a list of (module, name, report lines), and the
    problems found. Reading stops at the first problem of the form of the output."""
    theorems = []
    problems = []
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    pending = None  # the marker (module, name) that waits for its report
    current = None  # the report being read, which continuation lines extend

    def fail(number, message):
        problems.append(f"Axioms.lean output, line {number}: {message}")

    for number, line in enumerate(lines, 1):
        if line.startswith(MARKER) or line == MARKER.rstrip("\t"):
            if pending:
                fail(number, "a marker without a report")
                break
            fields = line.split("\t")
            if (len(fields) != 3 or not fields[1] or not fields[2] or "/" in fields[1]
                    or fields[1].startswith(".")):
                fail(number, f"a malformed marker: {line}")
                break
            pending = (fields[1], fields[2], number)
            current = None
        elif line.startswith("'"):
            if not pending:
                fail(number, f"a report without a marker: {line}")
                break
            current = [line]
            theorems.append((pending[0], pending[1], current, number))
            pending = None
        elif line.startswith(" "):
            if current is None:
                fail(number, f"a line outside a report: {line}")
                break
            current.append(line)
        else:
            fail(number, f"a line outside a report: {line}")
            break
    else:
        if pending:
            fail(pending[2], "a marker without a report")
    if problems:
        return [], problems
    if not theorems:
        return [], ["Axioms.lean reported no theorem: the libraries have theorems, so the listing broke"]
    seen = {}
    for module, name, report, number in theorems:
        match = REPORT.fullmatch("\n".join(report))
        if not match:
            fail(number, f"a malformed report: {report[0]}")
            continue
        if match["name"] != name:
            fail(number, f"a misplaced report: the marker names {name}, the report {match['name']}")
        if match["name"] in seen:
            fail(number, f"'{match['name']}' is reported twice (first on line {seen[match['name']]})")
        seen.setdefault(match["name"], number)
    return [(m, n, r) for m, n, r, _ in theorems], problems


def render(reports):
    """A shard as the generator writes it: the reports in the order of their names."""
    return "".join("\n".join(lines) + "\n" for _, lines in sorted(reports, key=lambda r: r[0]))


def shards_of(theorems):
    found = {}
    for module, name, lines in theorems:
        found.setdefault(f"{module}.txt", []).append((name, lines))
    return {f: render(reports) for f, reports in found.items()}


def canonical(text):
    """`text` as the generator would write the same reports, or None if it is not reports."""
    reports = []
    for line in text.split("\n")[:-1] if text.endswith("\n") else text.split("\n"):
        if line.startswith("'"):
            match = re.match(r"'(.+?)' (?:does|depends)", line)
            reports.append([match[1] if match else line, [line]])
        elif line.startswith(" ") and reports:
            reports[-1][1].append(line)
        else:
            return None
    return render(reports)


def compare(shards, generated):
    """The problems of the committed shards in `shards` against the `generated` ones."""
    problems = []
    label = str(shards)
    entries = {p.name: p for p in shards.iterdir()} if shards.is_dir() else {}
    for f in sorted(set(generated) - set(entries)):
        problems.append(f"missing shard {label}/{f}: a module declares theorems but has no shard")
    for f in sorted(set(entries) - set(generated)):
        if f.endswith(".txt") and entries[f].is_file() and not entries[f].is_symlink():
            problems.append(f"stale shard {label}/{f}: no module of that name declares a listed theorem")
        else:
            problems.append(f"unexpected file {label}/{f}: the directory holds only the shards <module>.txt")
    for f in sorted(set(entries) & set(generated)):
        path = entries[f]
        if not path.is_file() or path.is_symlink():
            problems.append(f"unexpected file {label}/{f}: a shard must be a regular file")
            continue
        committed = path.read_text(encoding="utf-8")
        if canonical(committed) != committed:
            problems.append(f"shard {label}/{f} is not in the form the generator writes "
                            "(its reports in the order of their names, each line ending with a newline)")
        if committed != generated[f]:
            diff = "".join(difflib.unified_diff(
                committed.splitlines(keepends=True), generated[f].splitlines(keepends=True),
                f"{label}/{f} (committed)", f"{label}/{f} (now)"))
            problems.append(diff.rstrip("\n"))
            problems.append(f"shard {label}/{f} differs (above, - committed, + now)")
    if problems:
        problems.append(f"The axioms of the libraries differ from the shards in {label}/ (above). "
                        + UPDATE_HINT)
    return problems


def update(shards, generated):
    """Writes the generated shards and removes the stale ones; the problems that prevent it."""
    shards.mkdir(parents=True, exist_ok=True)
    removed = 0
    for path in sorted(shards.iterdir()):
        if path.name in generated:
            if not path.is_file() or path.is_symlink():
                return [f"unexpected file {shards}/{path.name}: a shard must be a regular file"], 0
            continue
        if path.is_dir() and not path.is_symlink():
            return [f"unexpected directory {shards}/{path.name}: remove it by hand"], 0
        path.unlink()
        removed += 1
    for f, text in generated.items():
        (shards / f).write_text(text, encoding="utf-8")
    return [], removed


def write_atomically(path, text):
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(text)
        # mkstemp makes the file private; give it the mode of any file this process creates.
        mask = os.umask(0)
        os.umask(mask)
        os.chmod(tmp, 0o666 & ~mask)
        os.replace(tmp, path)
    except BaseException:
        pathlib.Path(tmp).unlink(missing_ok=True)
        raise


def run(output, shards, aggregate, do_update=False, log=lambda line: None):
    """The number of theorems, or None, and the problems found."""
    aggregate = pathlib.Path(aggregate)
    # Before anything else: an earlier run's aggregate never stands for this one.
    aggregate.unlink(missing_ok=True)
    text = pathlib.Path(output).read_text(encoding="utf-8")
    theorems, problems = parse(text)
    if problems:
        return None, problems
    generated = shards_of(theorems)
    shards = pathlib.Path(shards)
    if do_update:
        problems, removed = update(shards, generated)
        if not problems:
            log(f"wrote {len(generated)} shards in {shards}/ ({len(theorems)} theorems), removed {removed}")
    else:
        problems = compare(shards, generated)
    if problems:
        return None, problems
    write_atomically(aggregate, "".join("\n".join(lines) + "\n" for _, _, lines in theorems))
    return len(theorems), []


# ---- self-test ----------------------------------------------------------------------------

LONG = "B.a_theorem_whose_name_is_long_enough_for_lean_to_wrap_its_report"
OUTPUT = f"""\
@@module\tA\tA.one
'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]
@@module\tA.Sub\t_private.A.Sub.0.A.Sub.hidden
'_private.A.Sub.0.A.Sub.hidden' does not depend on any axioms
@@module\tB\tA.two'
'A.two'' depends on axioms: [propext]
@@module\tB\t{LONG}
'{LONG}' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@@module\tA\tA.zero
'A.zero' does not depend on any axioms
"""
AGGREGATE = "".join(line + "\n" for line in OUTPUT.splitlines() if not line.startswith("@@"))
SHARDS = {
    "A.txt": "'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
             "'A.zero' does not depend on any axioms\n",
    "A.Sub.txt": "'_private.A.Sub.0.A.Sub.hidden' does not depend on any axioms\n",
    "B.txt": f"'A.two'' depends on axioms: [propext]\n'{LONG}' depends on axioms: [propext,\n"
             " Classical.choice,\n Quot.sound]\n",
}
SORRY = OUTPUT.replace("'A.two'' depends on axioms: [propext]",
                       "'A.two'' depends on axioms: [propext, sorryAx]")


def replaced(old, new, text=OUTPUT):
    assert old in text, old
    return text.replace(old, new)


# Each case: a name, the output, changes to the committed shards (None removes one, a name
# ending with / makes a directory), --update, and either None (accepted) or texts that must each
# occur in a problem. Every case starts with an aggregate left by an earlier run.
CASES = [
    ("good output and shards, a wrapped report kept intact, a name ending with a quote",
     OUTPUT, {}, False, None),
    ("--update writes the shards from nothing", OUTPUT, {name: None for name in SHARDS}, True, None),
    ("--update removes a stale shard and an unexpected file", OUTPUT, {"C.txt": "x\n", "notes": "x"}, True, None),
    ("a missing shard", OUTPUT, {"A.Sub.txt": None}, False, ["missing shard", "differ from the shards"]),
    ("a stale shard", OUTPUT, {"C.txt": "'C.x' does not depend on any axioms\n"}, False, ["stale shard", "C.txt: no module of that name"]),
    ("an unexpected file", OUTPUT, {"README": "x"}, False, ["unexpected file", "README"]),
    ("an unexpected directory", OUTPUT, {"sub/": ""}, False, ["unexpected file", "sub"]),
    ("a theorem added", replaced("@@module\tA\tA.zero", "@@module\tA\tA.new\n'A.new' does not depend on any "
                                 "axioms\n@@module\tA\tA.zero"), {}, False, ["+'A.new'", "shard", "A.txt differs"]),
    ("a theorem removed", replaced("@@module\tA\tA.zero\n'A.zero' does not depend on any axioms\n", ""), {},
     False, ["-'A.zero'", "A.txt differs"]),
    ("the axioms of a theorem changed", replaced("[propext]", "[propext, Quot.sound]"), {}, False,
     ["+'A.two'' depends on axioms: [propext, Quot.sound]", "B.txt differs"]),
    ("a line of a wrapped report changed", replaced(" Classical.choice,\n Quot.sound]", " Quot.sound]"), {}, False,
     ["- Classical.choice,", "B.txt differs"]),
    ("a committed report moved to another module's shard", OUTPUT,
     {"A.txt": "'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n'A.two'' depends on axioms: "
      "[propext]\n'A.zero' does not depend on any axioms\n", "B.txt": SHARDS["B.txt"].split("\n", 1)[1]},
     False, ["+'A.two''", "-'A.two''", "A.txt differs", "B.txt differs"]),
    ("a committed shard out of order", OUTPUT,
     {"A.txt": "'A.zero' does not depend on any axioms\n"
      "'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n"},
     False, ["not in the form the generator writes", "A.txt differs"]),
    ("a committed shard without its last newline", OUTPUT, {"A.Sub.txt": SHARDS["A.Sub.txt"].rstrip("\n")},
     False, ["not in the form the generator writes", "A.Sub.txt differs"]),
    ("a theorem reported twice in different modules",
     OUTPUT + "@@module\tC\tA.one\n'A.one' does not depend on any axioms\n", {}, False, ["'A.one' is reported twice"]),
    ("a theorem reported twice, also with --update",
     OUTPUT + "@@module\tA\tA.one\n'A.one' does not depend on any axioms\n", {}, True, ["'A.one' is reported twice"]),
    ("a report under the marker of another theorem",
     replaced("@@module\tA\tA.zero", "@@module\tA\tA.nought"), {}, False, ["misplaced report", "A.nought"]),
    ("a marker with two fields", replaced("@@module\tA\tA.one", "@@module\tA"), {}, False, ["malformed marker"]),
    ("a marker with four fields", replaced("@@module\tA\tA.one", "@@module\tA\tA.one\tx"), {}, False,
     ["malformed marker"]),
    ("a marker with an empty module", replaced("@@module\tA\tA.one", "@@module\t\tA.one"), {}, False,
     ["malformed marker"]),
    ("a marker with an empty name", replaced("@@module\tA\tA.one", "@@module\tA\t"), {}, False, ["malformed marker"]),
    ("a module with a slash", replaced("@@module\tA\tA.one", "@@module\t../A\tA.one"), {}, False,
     ["malformed marker"]),
    ("a module starting with a dot", replaced("@@module\tA\tA.one", "@@module\t.A\tA.one"), {}, False,
     ["malformed marker"]),
    ("a marker without a report", replaced("'A.one' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
                                           ""), {}, False, ["line 2: a marker without a report"]),
    ("a marker without a report at the end", OUTPUT + "@@module\tA\tA.last\n", {}, False,
     ["marker without a report"]),
    ("a report without a marker", replaced("@@module\tA\tA.zero\n", ""), {}, False, ["report without a marker"]),
    ("a continuation line outside a report", " Quot.sound]\n" + OUTPUT, {}, False, ["line 1: a line outside a report"]),
    ("a continuation line after a marker", replaced("@@module\tA\tA.zero\n", "@@module\tA\tA.zero\n x\n"), {},
     False, ["a line outside a report"]),
    ("a warning in the output", "Axioms.lean:1:0: warning: x\n" + OUTPUT, {}, False, ["a line outside a report"]),
    ("an empty line in the output", replaced("@@module\tA\tA.zero", "\n@@module\tA\tA.zero"), {}, False,
     ["a line outside a report"]),
    ("a report cut short", replaced(" Classical.choice,\n Quot.sound]\n", " Classical.choice,\n"), {}, False,
     ["malformed report"]),
    ("an empty output", "", {}, False, ["reported no theorem"]),
    ("an empty output, also with --update", "", {}, True, ["reported no theorem"]),
]


def self_test():
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for index, (what, output, change, do_update, want) in enumerate(CASES):
            base = pathlib.Path(tmp, str(index))
            shards = base / "axioms"
            shards.mkdir(parents=True)
            for name, text in {**SHARDS, **change}.items():
                if text is None:
                    continue
                if name.endswith("/"):
                    (shards / name).mkdir()
                else:
                    (shards / name).write_text(text, encoding="utf-8")
            (base / "out.txt").write_text(output, encoding="utf-8")
            aggregate = base / "axioms.txt"
            aggregate.write_text("an earlier run's aggregate\n", encoding="utf-8")
            count, got = run(base / "out.txt", shards, aggregate, do_update)
            if want is None:
                ok = (not got and count == output.count("\n@@module\t") + output.startswith("@@module\t")
                      and aggregate.read_text(encoding="utf-8")
                      == "".join(line + "\n" for line in output.splitlines() if not line.startswith("@@")))
                if ok and do_update:
                    # Round trip: the shards just written compare equal, and are what is committed.
                    count2, again = run(base / "out.txt", shards, aggregate)
                    ok = not again and count2 == count and sorted(p.name for p in shards.iterdir()) == sorted(SHARDS) \
                        and all((shards / f).read_text(encoding="utf-8") == t for f, t in SHARDS.items())
            else:
                text = "\n".join(got)
                ok = count is None and all(w in text for w in want) and not aggregate.exists()
            print(f"{'ok' if ok else 'FAIL'}: {what}: {got[0].splitlines()[0] if got else count}")
            failed += not ok
        failed += not end_to_end(pathlib.Path(tmp))
    if failed:
        print(f"self-test: {failed} case(s) failed", file=sys.stderr)
        return 1
    print(f"self-test: {len(CASES) + 2} cases passed")
    return 0


def end_to_end(tmp):
    """The aggregate is accepted by scripts/check-axioms.py, and rejected when a theorem
    depends on sorryAx."""
    script = pathlib.Path(__file__).resolve().parents[2] / "scripts" / "check-axioms.py"
    ok = True
    for what, output, code in (("check-axioms.py accepts the aggregate", OUTPUT, 0),
                               ("check-axioms.py rejects the aggregate with sorryAx", SORRY, 1)):
        base = tmp / f"e2e{code}"
        shards = base / "axioms"
        shards.mkdir(parents=True)
        (base / "out.txt").write_text(output, encoding="utf-8")
        count, got = run(base / "out.txt", shards, base / "axioms.txt", do_update=True)
        result = subprocess.run([sys.executable, "-I", str(script), "check", "--count", str(count),
                                 str(base / "axioms.txt")], capture_output=True, text=True, check=False)
        good = not got and result.returncode == code and (code == 0 or "'A.two'' depends on sorryAx" in result.stderr)
        print(f"{'ok' if good else 'FAIL'}: {what}: exit {result.returncode} {result.stderr.strip()[:120]}")
        ok &= good
    return ok


def main(argv):
    if argv[1:] == ["self-test"]:
        return self_test()
    parser = argparse.ArgumentParser(description="See the docstring of tests/library/axioms_shards.py.")
    parser.add_argument("command", choices=["run"])
    parser.add_argument("--output", required=True)
    parser.add_argument("--shards", required=True)
    parser.add_argument("--aggregate", required=True)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args(argv[1:])
    count, problems = run(args.output, args.shards, args.aggregate, args.update,
                          log=lambda line: print(line, file=sys.stderr))
    for line in problems:
        print(line, file=sys.stderr)
    if problems:
        return 1
    print(count)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

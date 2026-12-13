#!/usr/bin/env python3
"""Report where the experiments differ from each other in ways that look unintended.

Usage: lint-experiments.py [--strict] [REPO_ROOT]
       lint-experiments.py --self-test

Experiments are added by copying an older one, so their check.sh, ci.json, lakefile.toml,
lean-toolchain and Axioms.lean share most of their text, and the copies drift. This script
reads those files (it runs nothing and writes nothing) and prints:

1. a table of which shared blocks each check.sh has;
2. findings, one per line, `<code> <experiment>: <message>`. A code that starts with `E` is
   an inconsistency inside one experiment, or between it and the files it must agree with
   (for example a count in check.sh that differs from the number of theorems in
   Axioms.lean); a code that starts with `W` is a block or a convention that some
   experiments have and this one lacks, which may be intended; `X-stale` is an entry of
   ALLOWED that excuses nothing.

It also reads the Lean sources of each experiment and of the shared packages (Evidentc,
std, governance), without comments and string literals, for what the axioms step cannot
see because it only prints the theorems of Axioms.lean: a declared axiom, `sorry`, a proof
that the kernel is told to skip, and, in an experiment whose check.sh names no theorem
with --native, native evaluation (native_decide, decide +native, bv_decide).

Exit codes: 0 when the report was printed, whatever it lists; with `--strict`, 1 when it
lists a finding whose code starts with `E` (other codes never fail). 1 when an input cannot
be read or is malformed (no experiments/*/check.sh, bytes that are not UTF-8, a ci.json,
lake-manifest.json or file of a unit under governance/units/ that is not JSON of the
expected shape, a lakefile.toml that is not TOML): one line `error: <path>: <reason>` on
stderr and no report.
2 for wrong arguments.

`--self-test` builds small repositories in a temporary directory, one per case of CASES
below: a repository of unchanged experiments, which must give no finding, and repositories
with one experiment edited, each of which must give exactly the findings (code and
experiment) that its case names, so a finding on an unchanged experiment fails the case.
It also checks the order of the report, the errors above and `--strict`. It exits with 1
when a case differs. Every code has a case. No case covers the table columns limit and
axioms beyond one row (several limits, the labels `exact`, `+<axiom>` and `native:<n>`).

The checks match text, so a check.sh that reaches the same goal with other text is
reported. Known cases: a memory bound (`ulimit -v`, or scripts/lean-mem.py by its name or as
`$lean_mem `) is recognised on the same line, on the line before it, or as an earlier line
that starts with `ulimit -v`, not when a function or another wrapper script sets it; a tool is recognised as run only when its name is followed by a space; a
step that is commented out counts as absent, and text inside a here-document counts as
code, except that a `set` or an `exit` line there is not read as one of check.sh (a
here-document is recognised by `<<WORD` or `<<-WORD`, quoted or not, and a later line that
is WORD alone); the axioms step is recognised as a line that runs `lake env lean
Axioms.lean` and a call `check-axioms.py check` with its options written out (lines joined
at a final `\\`), and that the output of the first reaches the second is not checked; that
the result of the call stops check.sh is checked only as far as these show it: the `set`
lines that are not indented and start the line (`-e` in a group of letters, `-o errexit`;
a `#!` line with `-e` does not count, because CI runs `bash check.sh`), a `||` on the line
of the call, after which only `exit <1 to 255>` or `{ echo ...; exit <1 to 255>; }` is
taken to stop check.sh (a function that exits is reported), and a line `exit` or `exit 0`
that is not indented. So a call inside `if false` or after an indented `exit 0` is not
reported. `exit 0` as the last line is accepted where `set -e` is in effect, because a
failure above it has then already ended check.sh; without `set -e` it turns the status of
the line before it into success, and is reported. The theorems of Axioms.lean are its
`#print axioms` lines outside comments; any other line than these and its imports is
reported. In the Lean sources, strings are read as `"..."` with `\\` escapes and the
character literals `'"'` and `'\\"'` are skipped; a raw string (`r"..."`, `r#"..."#`) that
holds a quote or ends with a backslash, and a string inside the braces of `s!"...{...}"`,
are not read as Lean reads them, so a word in a string after one can be reported and a word
in code after one can be missed. The fix for a report on text that is as intended (also a
source that is a negative control) is an entry in ALLOWED below, with the reason, not a
change to the experiment.

It also reads every file of every directory under experiments/, with or without a check.sh,
for text that leaves the directory without naming the experiment it goes to (E-reach; see
REACH below for the forms, and `reach_findings` for the files that are read). The forms that
name one, and that are not reported, are `../<name>/...`, `experiments/<name>/...` from the
root of the repository, a `path` requirement of lakefile.toml that is another experiment, and
in tested-claims.txt a rule `CLAIM<TAB>@<name>` and a `record` line under `../<name>/`. The
root of the repository (`../..`, as in `../../scripts/...`) is not another experiment. A
line that starts with `#` or `//` is taken to be a comment, also in a here-document; of a
*.lean file only `../` before a variable or a pattern is reported, comments included. A name
built from parts (`d=..; "$d/other"`) is not seen.
"""

import functools
import importlib.util
import json
import os
import re
import sys
import tempfile
import tomllib
from pathlib import Path

# Findings that are intended. Each entry: (code, experiment) -> the reason, shown in the
# report under "intended". An entry that matches no finding is itself reported (X-stale),
# so that the list cannot outlive what it excuses.
ALLOWED = {
    ("W-axioms", "ir-fuzz"): "an executable only: it has no theorems of its own",
    ("W-axioms", "placement-policy"): "its theorems are those of governance/, whose axioms it checks",
    ("W-readme", "placement-policy"): "documented by docs/placement-policy.md",
    ("W-lakefile", "placement-policy"): "it builds governance/, not a package of its own",
    ("W-block", "placement-policy"): "it ends with `OK: placement policy`",
    ("W-shared-build", "placement-policy"): "it builds governance/, which requires evident-std only",
    ("W-shared-build", "contract-vacuity"): "it requires evident-std only, not the shared library",
    ("W-shared-build", "ir-fuzz"): "it builds the shared library, which builds evident-std",
    ("W-shared-build", "evident-kernels"): "the experiments it requires build both on their own",
    ("E-reach", "placement-policy"): "its check.sh runs this lint and scripts/placement-collect.py, "
                                     "which read every experiment, on the root of the repository",
}

END = r"(\s+#.*)?$"  # A line may end with a comment.
# The call of the shared check of axiom reports (scripts/check-axioms.py), and the checks of
# the reports that the experiments had of their own before it.
SHARED = r"check-axioms\.py[\"']? check\b"
OWN_AXIOM_CHECKS = (r"grep -q '?sorryAx", r"^allowed='", r"sed -n 's/\.\*depends on axioms",
                    r"grep -c (-e )?'depends on axioms")
NATIVE_AXIOM = "Lean.ofReduceBool"
# scripts/tested-claims.py as a word of a command: through the variable `tc` or by its path.
TESTED_CLAIMS = r"""("\$\{?tc\}?"|tested-claims\.py["']?)"""
# The blocks of the table: (column, pattern on the code lines of check.sh, the usual text).
BLOCKS = [
    ("strict", r"^set -euo pipefail" + END, "set -euo pipefail"),
    ("usage", r'echo "usage: check\.sh', '*) echo "usage: check.sh" >&2; exit 2 ;;'),
    ("cd", r'^cd "\$\(dirname "\$0"\)"' + END, 'cd "$(dirname "$0")"'),
    ("elan", r'export PATH="\$HOME/\.elan/bin:\$PATH"', 'export PATH="$HOME/.elan/bin:$PATH"'),
    ("trap", r"^trap on_exit EXIT" + END, "trap on_exit EXIT"),
    ("step", r"^step\(\) \{" + END, "step() {"),
    ("tools", r"^for tool in .*; do" + END, "for tool in lake python3; do"),
    ("std", r"\(cd \.\./\.\./std && (ulimit -v \S+ && )?lake build\)", "(cd ../../std && lake build)"),
    ("root", r"\(cd \.\./\.\. && (ulimit -v \S+ && |\$lean_mem \S+ -- )?lake build\)", "(cd ../.. && lake build)"),
    ("mem", r"ulimit -v|lean-mem\.py|\$lean_mem ", None),
    ("cache", r"lake exe cache get", None),
    ("nodecide", r"grep -\w*r\w* (-\w+ )*[\"']?native_decide", None),
    ("axioms", r"lake env lean (\S*/)?Axioms\.lean", None),
    ("shared", SHARED, None),
    ("count", r"--count \S", None),
    ("native", r"--native[ =]\S", None),
    ("named", r"theorems named by proven claims", None),
    ("selftest", r'"\$checker" self-test', None),
    ("rust", r'"\$checker" rust ', None),
    ("wgsl", r'"\$checker" wgsl ', None),
    ("shift32", r'"\$checker" (rust|wgsl)-shift32 ', None),
    ("claims", TESTED_CLAIMS + r"\s+verify\s", None),
    ("teeth", TESTED_CLAIMS + r"\s+teeth\s", None),
    ("cost", r"cost-check\.py", None),
    ("vecpy", r"python3 check_vectors\.py", None),
    ("veccpu", r"vectors_cpu\.rs", None),
    ("mutants", r"^mutate\(\) \{|mutants\.py", None),
    ("crate", r"bash generate-crate\.sh", None),
    ("final", r'^echo "All .*checks passed', 'echo "All <name> checks passed."'),
]
# Blocks that every check.sh is expected to have (W-block when missing).
REQUIRED = ("strict", "usage", "cd", "elan", "trap", "step", "tools", "final")
BASE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Files that, when present, a line of check.sh must name (E-file-unused).
USED_FILES = ("tested-claims.txt", "cost.json", "check_vectors.py", "vectors_cpu.rs",
              "generate-crate.sh", "mutants.py")
# What the Lean sources must not have, outside comments and strings: (code, pattern, what).
SOURCE_CHECKS = [
    # The keyword anywhere in the code, not only at the start of a line: after `in`, after
    # attributes or another declaration on the same line, at the end of a line with the name
    # on the next, or before `«`. Also an axiom added by a program.
    ("E-source-axiom", r"(?<![\w.'\u00ab!?])axiom(?![\w'!?])|\baxiomDecl\b|\baxiomInfo\b|\bAxiomVal\b"
                       r"|\bmkAxiomVal\w*",
     "declares an axiom, which a theorem outside Axioms.lean can use unseen"),
    ("E-source-sorry", r"\bsorry(?:Ax)?\b",
     "has `sorry`, which Lean accepts with a warning: a theorem outside Axioms.lean can be unproven"),
    ("E-source-unchecked", r"debug\.skipKernelTC",
     "sets debug.skipKernelTC, with which the kernel does not check a proof and no axiom shows it"),
]
NATIVE_USE = r"\bnative_decide\b|\bbv_decide\b|\bdecide\s*\+native\b|\bofReduceBool\b|\btrustCompiler\b"
# A word that every match of SOURCE_CHECKS and NATIVE_USE holds: only lines with one are read.
SOURCE_WORD = re.compile(r"axiom|Axiom|sorry|skipKernelTC|native|bv_decide|ofReduceBool|trustCompiler")
# Where lean_code stops: a comment, a string, or a character literal of a quote (`'"'`,
# `'\"'`; not after a letter, digit or `'`, where the `'` ends a name such as a').
LEAN_TOKEN = re.compile(r"""/-|--|"|(?<![\w'!?])'\\?"'""")
LEAN_COMMENT_EDGE = re.compile(r"/-|-/")
LEAN_STRING_REST = re.compile(r'(?:[^"\\]|\\.)*"?', re.S)
# After the `||` that follows the shared check: what ends check.sh with a failure.
EXIT_FAILURE = r"exit (?:[1-9]\d?|1\d\d|2[0-4]\d|25[0-5])"
STOPS = re.compile(r"\s*(?:%s|\{\s*(?:(?:echo|printf)\b(?:[^;&|]|>&\d)*;\s*)*%s\s*;\s*\})%s"
                   % (EXIT_FAILURE, EXIT_FAILURE, END))
HEREDOC = re.compile(r"""(?<!<)<<(-?)\s*(?:\\?([A-Za-z_]\w*)|'([A-Za-z_]\w*)'|"([A-Za-z_]\w*)")""")
# E-reach: text with which a file of an experiment leaves its directory without naming the
# experiment it goes to. The selection of the experiments that a pull request can affect
# (`read_tree` of scripts/experiments-matrix.py) reads which experiment depends on which
# from the forms that name one, and takes an experiment with any of the text below to depend
# on every other one. This script does not import that one; the two must agree: OUTPUT_DIRS,
# ROOTED, ANY_SIBLING and REACH (there UNRESOLVED) are the constants of the same names in
# that script, and `reach_findings` reports what `read_tree` collects as `unresolved`, and of
# its doubts a `path` of lakefile.toml that it cannot resolve. A change to one side is a
# change to both: the self-test runs `read_tree` on the repository of each of CASES and on
# its repository "reach", and fails where the two name different experiments.
# Directories of build output, which hold no source.
OUTPUT_DIRS = (".lake", "out", "target", "__pycache__")
# Another experiment named from the root of the repository.
ROOTED = re.compile(r"(?<![\w.-])experiments/([a-z0-9][a-z0-9-]*)")
# A sibling given by a variable, a pattern or a format (`../%s`).
ANY_SIBLING = re.compile(r"\.\./[\"'$*{\[?%]")
# ANY_SIBLING; the directory of the experiments itself (`..` as a word that ends a command or
# follows an option, as in `cd ..`, `cd ../`, `pushd ..`, `git -C ..`, `find .. -name`,
# `x=..`, `cd .. # up`, `cd .. 2>/dev/null`, `cd ..}`; `cd ..` or `pushd ..` before a
# quote, as in `bash -c 'cd ..'`; `<path>/..`; a name followed by `/../..`, as in
# `../<name>/../..` and `sub/../..`, which climbs past where it started; `".."` as an
# argument; the directory of $PWD; a `dirname` of a `dirname`; `.parent.parent`); the root
# of the repository asked of git; and
# the directory experiments/ of the root without the name of an experiment after it. `..`
# followed by another word that is not an option is not in this list: in prose it is a
# range (`x0 .. x7`).
# `../..`, the root of the repository, is not in this list: every check.sh builds the shared
# libraries there, and a path from the root into another experiment spells `experiments`.
# `../<name>/../..` also reaches the root and is reported all the same: a pattern cannot
# count how far a path climbs, so a file that means the root writes `../..`.
REACH = re.compile("|".join((
    ANY_SIBLING.pattern,
    r"(?:[\w-]+[ \t]+|=)(?:\.\./?|\"\.\./?\"|'\.\./?')(?=[ \t]*(?:[\n;&|)<>#}`\\]|\d*>|-\w|$))",
    r"-\w[\w-]*[ \t]+(?:\.\./?|\"\.\./?\"|'\.\./?')(?=[\s;&|)<>}`\\]|$)",
    r"\b(?:cd|pushd)\s+[\"']?\.\.(?![\w./])",
    r"(?<!\.\.)/\.\.(?![\w./])",
    r"[(,/=]\s*[\"']\.\.[\"']",
    r"(?<![^\s\"'=(])(?:\.\.?/)?[\w-]+/\.\./\.\.(?![\w.])",
    r"dirname\s+[\"']?\$[({]?(?:PWD|pwd)",
    r"\bdirname[\s(\"'$]+(?:os\.path\.)?dirname\b",
    r"\$\{PWD%",
    r"--show-toplevel",
    r"\.parent\.parent|\.parents\[|os\.pardir",
    r"(?<![\w.-])experiments/(?![a-z0-9])",
    r"/experiments(?![\w/-])",
    r"[\"']experiments[\"']",
    r"\bcd\s+[\"']?experiments(?![\w/-])",
)))
CLAIMS_FILE = "tested-claims.txt"
# Where the scripts that this one loads stand: beside it. The self-test points it elsewhere.
SCRIPTS = Path(__file__).resolve().parent
HOW_TO_ALLOW = ("An intended difference is recorded in ALLOWED of scripts/lint-experiments.py: "
                '("<code>", "<experiment>"): "<the reason>".')


BOUND = re.compile(r"ulimit -v|lean-mem\.py|\$lean_mem ")


def bounded(line, before):
    """Whether a `lake` line of check.sh runs under a memory bound: `ulimit -v`, or
    scripts/lean-mem.py by its name or through the variable `$lean_mem`, ahead of `lake` on the
    line itself (not in a comment after it), or on the line before: `ulimit -v` anywhere in it,
    scripts/lean-mem.py only when this line is the rest of its command (it ends with `\\`)."""
    code = line.split(" #", 1)[0]
    lake = re.search(r"\blake\b", code)
    if BOUND.search(code[:lake.start()] if lake else code):
        return True
    if "ulimit -v" in before:
        return True  # as before scripts/lean-mem.py, any line after `ulimit -v`
    # A wrapper bounds only the command it runs: the line before counts when this line is the
    # rest of its command (it ends with `\\`), not after `&&`, which starts another command.
    return bool(BOUND.search(before)) and before.rstrip().endswith("\\")


class InputError(Exception):
    """An input that cannot be read or has not the expected shape."""

    def __init__(self, path, reason):
        super().__init__(f"{path}: {reason}")


def read(path):
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise InputError(path, f"cannot be read: {error}") from None


def read_json(path, kind):
    try:
        data = json.loads(read(path))
    except ValueError as error:
        raise InputError(path, f"not valid JSON: {error}") from None
    if not isinstance(data, kind):
        raise InputError(path, "the top level must be a JSON " + ("object" if kind is dict else "list"))
    return data


def has(lines, pattern):
    rx = re.compile(pattern)
    return any(rx.search(line) for line in lines)


def lean_code(text):
    """Lean source without its comments (`--` to the end of the line, `/- ... -/`, which
    nest) and with every string literal emptied. The line breaks stay."""
    out, i, n = [], 0, len(text)
    while i < n:
        token = LEAN_TOKEN.search(text, i)
        if not token:
            out.append(text[i:])
            break
        out.append(text[i:token.start()])
        i = token.end()
        if token.group() == "--":
            i = text.find("\n", i)
            if i < 0:
                break
        elif token.group() == "/-":
            depth, start = 1, i
            while depth:
                edge = LEAN_COMMENT_EDGE.search(text, i)
                if not edge:
                    i = n
                    break
                depth += 1 if edge.group() == "/-" else -1
                i = edge.end()
            # A comment within a line separates what stands on its two sides, as in Lean.
            out.append("\n" * text.count("\n", start, i) or " ")
        elif token.group() == '"':
            start, i = i, LEAN_STRING_REST.match(text, i).end()
            out.append("\n" * text.count("\n", start, i) + '""')
        else:
            out.append("' '")
    return "".join(out)


def here_document_lines(lines):
    """For each line of a shell script, whether it is text of a here-document (or the line
    that ends one). `<<` with no line that ends it starts none."""
    inside, i = [False] * len(lines), 0
    while i < len(lines):
        line = lines[i]
        i += 1
        if line.lstrip().startswith("#"):
            continue
        for opener in HEREDOC.finditer(line):
            word = opener.group(2) or opener.group(3) or opener.group(4)
            last = next((k for k in range(i, len(lines))
                         if (lines[k].lstrip("\t") if opener.group(1) else lines[k]) == word), None)
            if last is None:
                break
            inside[i:last + 1] = [True] * (last + 1 - i)
            i = last + 1
    return inside


def errexit_switch(line):
    """True or False when the line is a `set` that turns `-e` on or off (`set -e`, `set -Eeuo
    pipefail`, `set -o errexit`, `set +e`, `set +o errexit`), None for any other line."""
    switch = None
    if re.match(r"set\s", line):
        words = [word.rstrip(";") for word in line.split()[1:]]
        while words and re.fullmatch(r"[-+][A-Za-z]+", words[0]):
            flags = words.pop(0)
            if "e" in flags[1:]:
                switch = flags[0] == "-"
            if flags.endswith("o") and words and words.pop(0) == "errexit":
                switch = flags[0] == "-"
    return switch


def lean_sources(directory):
    """The .lean files under `directory`, as (path, code without comments and strings), not
    those of directories whose name starts with a dot (.lake) and not those of out/."""
    found = []
    for folder, subdirs, files in os.walk(directory):
        subdirs[:] = sorted(s for s in subdirs if not s.startswith(".") and s != "out")
        found += [Path(folder) / f for f in sorted(files) if f.endswith(".lean")]
    return [(path, lean_code(read(path))) for path in found]


def source_findings(root, sources, native_named):
    """(code, message) for the lines of `sources` that SOURCE_CHECKS forbid and, unless
    check.sh names theorems with --native, for those that use native evaluation."""
    checks = list(SOURCE_CHECKS)
    if native_named is False:
        checks.append(("E-source-native", NATIVE_USE,
                       f"uses native evaluation, which trusts {NATIVE_AXIOM}, but check.sh names "
                       "no theorem with --native: a theorem outside Axioms.lean can trust the compiler"))
    found = []
    for path, code in sources:
        if not SOURCE_WORD.search(code):
            continue
        for number, line in enumerate(code.splitlines(), 1):
            if not SOURCE_WORD.search(line):
                continue
            for finding, pattern, what in checks:
                match = re.search(pattern, line)
                if match:
                    found.append((finding, f"{path.relative_to(root)}:{number}: "
                                           f"{' '.join(match.group(0).split())}: {what}"))
    return found


def lakefile_facts(path):
    """Name, default targets, executables, mathlib revision and the experiments required by
    path (`../<name>`) of a lakefile.toml."""
    try:
        data = tomllib.loads(read(path))
        requires = [r for r in data.get("require", [])]
        return {
            "name": data.get("name"),
            "defaults": list(data.get("defaultTargets", [])),
            "exes": [exe.get("name") for exe in data.get("lean_exe", [])],
            "mathlib_rev": next((r.get("rev") for r in requires if r.get("name") == "mathlib"), None),
            "experiments": [m.group(1) for m in (
                re.match(r"^\.\./([a-z0-9][a-z0-9-]*)/?$", str(r.get("path", ""))) for r in requires) if m],
        }
    except (tomllib.TOMLDecodeError, AttributeError, TypeError) as error:
        raise InputError(path, f"not a lakefile.toml of the expected shape: {error}") from None


def sibling_script(path):
    """The module of the script `path`."""
    spec = importlib.util.spec_from_file_location(path.stem.replace("-", "_"), path)
    module = importlib.util.module_from_spec(spec)
    written, sys.dont_write_bytecode = sys.dont_write_bytecode, True  # Leave no __pycache__ in the checkout.
    try:
        spec.loader.exec_module(module)
    finally:
        sys.dont_write_bytecode = written
    return module


@functools.lru_cache(maxsize=None)
def claims_parser(scripts):
    """`parse_rules` of tested-claims.py in the directory `scripts`, loaded once. A script that
    is missing or fails to load is an input error: without it the rules of every
    tested-claims.txt would go unread, and their findings would vanish without a word."""
    path = scripts / "tested-claims.py"
    try:
        return sibling_script(path).parse_rules
    except (Exception, SystemExit) as error:
        raise InputError(path, f"cannot be loaded, so no tested-claims.txt can be read: "
                               f"{type(error).__name__}: {error}") from None


def below_experiments(directory, path):
    """The parts below experiments/ of `path`, written in a file of `directory` (a path from
    the root of the repository): () for experiments/ itself, None for a path outside it."""
    parts = Path(os.path.normpath(os.path.join(directory, path))).parts
    return parts[1:] if parts[:1] == ("experiments",) else None


def reach_findings(exp_dir, name, dirs):
    """The messages of E-reach for the directory `name` of `exp_dir`, whose directories are
    `dirs`: one for each file and each text of it that leaves the experiment without naming
    another one. Every file is read, in every subdirectory but build output (OUTPUT_DIRS),
    except *.md; see the comment above REACH for what must agree with this."""
    here, found = exp_dir / name, []
    no_name = "leaves the experiment without naming the one it goes to (`../<name>/...` names one)"
    for folder, subfolders, files in os.walk(here):
        subfolders[:] = sorted(d for d in subfolders if d not in OUTPUT_DIRS)
        inside = Path(folder).relative_to(exp_dir).as_posix()
        for file in sorted(files + subfolders):
            path = Path(folder) / file
            shown = path.relative_to(here).as_posix()
            if path.is_symlink():
                # Where it points is not read; os.walk does not enter a linked directory.
                found.append(f"{shown} is a symbolic link, which is not followed to what it names")
                continue
            if file in subfolders or file.endswith(".md"):
                continue
            if file == "lakefile.toml":
                # A path that Lake resolves to something under experiments/ other than
                # another experiment. (A lakefile.toml that is not TOML is reported, for an
                # experiment with a check.sh, as an input error.)
                try:
                    requires = tomllib.loads(path.read_text(encoding="utf-8")).get("require", [])
                    paths = [r["path"] for r in requires if isinstance(r.get("path"), str)]
                except (ValueError, TypeError, AttributeError, OSError):
                    paths = []
                for required in paths:
                    parts = below_experiments(f"experiments/{name}", required)
                    if parts is not None and not (len(parts) == 1 and parts[0] in dirs and parts[0] != name):
                        found.append(f"{shown}: requires the path {required!r}, which is not the directory of another experiment")
            if file == CLAIMS_FILE:
                # The grammar of scripts/tested-claims.py, read with its own parser. A file
                # that it rejects fails the check.sh that verifies it. A template is text
                # that is compared, never a path that is opened.
                parse = claims_parser(SCRIPTS)
                try:
                    recorded, rules = parse(str(path))
                except (Exception, SystemExit):
                    continue
                for record in recorded.values():
                    parts = below_experiments("experiments", os.path.relpath(record, exp_dir))
                    if parts is not None and (not parts or parts[0] not in dirs):
                        found.append(f"{shown}: reads the record {'/'.join(parts)!r}, which is in no directory of experiments/")
                for rule in rules:
                    if rule["template"].startswith("@"):
                        # As tested-claims.py resolves it: ../NAME/tested-claims.txt.
                        parts = below_experiments(f"experiments/{inside}", os.path.join("..", rule["template"][1:]))
                        if parts is None or len(parts) != 1 or parts[0] not in dirs:
                            found.append(f"{shown}:{rule['where'].rsplit(':', 1)[1]}: `{rule['template']}` "
                                         "names no directory of experiments/")
                continue
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError as error:
                raise InputError(path, f"cannot be read: {error}") from None
            texts = {}  # Each text once, with the line of its first occurrence.
            if file.endswith(".lean"):
                # The manifests of claims are Lean strings that name scripts and records in
                # prose; of a Lean file only `../` before a variable or a pattern is read.
                matches = [(m, no_name) for m in ANY_SIBLING.finditer(text)]
            else:
                # A line that is a comment (`#`, `//`) runs nothing. It is emptied, not
                # removed, so that the line numbers stay; a text may span lines.
                text = "\n".join("" if line.lstrip().startswith(("#", "//")) else line
                                 for line in text.split("\n"))
                matches = [(m, "names no directory of experiments/") for m in ROOTED.finditer(text) if m.group(1) not in dirs]
                matches += [(m, no_name) for m in REACH.finditer(text)]
            for match, why in sorted(matches, key=lambda pair: pair[0].start()):
                texts.setdefault(match.group(0), (text.count("\n", 0, match.start()) + 1, why))
            found += [f"{shown}:{number}: `{' '.join(what.split())}` {why}" for what, (number, why) in texts.items()]
    return found


def lint(root, allowed):
    """Return (rows, findings, intended): the block table, the findings and the findings that
    `allowed` excuses, each a sorted list of (code, experiment, message)."""
    root = Path(root)
    exp_dir = root / "experiments"
    names = sorted(p.parent.name for p in exp_dir.glob("*/check.sh"))
    if not names:
        raise InputError(exp_dir, "no experiments/*/check.sh found")
    findings, rows = [], {}

    def report(code, name, message):
        findings.append((code, name, message))

    root_toolchain = None
    if (root / "lean-toolchain").is_file():
        root_toolchain = read(root / "lean-toolchain").strip()
    # A unit of an experiment that no longer exists, and a unit that has moved to an external
    # research repository (its key `external`) while its experiment is still here. That every
    # experiment has a unit is checked by experiments/placement-policy/collect_checks.py, not
    # here. The units are the files governance/units/<experiment>/<name>.json, one unit each;
    # the layout and the key `external` themselves are checked by scripts/placement-collect.py.
    experiments, moved = set(), set()
    for unit_path in sorted((root / "governance" / "units").glob("*/*.json")):
        unit = read_json(unit_path, dict)
        experiment = unit.get("experiment")
        if not isinstance(experiment, str):
            raise InputError(unit_path, 'a unit must be a JSON object with an "experiment"')
        (moved if "external" in unit else experiments).add(experiment)
    for extra in sorted(experiments):
        if not (exp_dir / extra).is_dir():
            report("E-unit", extra, "governance/units/ names an experiment with no directory")
    for name in sorted(moved):
        if (exp_dir / name).exists():
            report("E-unit", name, "governance/units/ has a unit of this experiment that has moved "
                   "to an external research repository, but the experiment is still under experiments/")

    # Every directory under experiments/, also one without a check.sh: another experiment may
    # run its scripts.
    dirs = sorted(p.name for p in exp_dir.iterdir() if p.is_dir())
    for name in dirs:
        for message in reach_findings(exp_dir, name, dirs):
            report("E-reach", name, message)

    # The shared packages, under the name of their directory; the root's own .lean files
    # (Evidentc.lean) with Evidentc. Whether they may use native evaluation is not decided here.
    for shared in ("Evidentc", "std", "governance"):
        sources = lean_sources(root / shared) if (root / shared).is_dir() else []
        if shared == "Evidentc":
            sources += [(p, lean_code(read(p))) for p in sorted(root.glob("*.lean"))]
        for code, message in source_findings(root, sources, None):
            report(code, shared, message)

    lakefiles = {name: lakefile_facts(exp_dir / name / "lakefile.toml") for name in names
                 if (exp_dir / name / "lakefile.toml").is_file()}

    def closure(name, seen):
        for dep in lakefiles.get(name, {"experiments": []})["experiments"]:
            if dep not in seen:
                seen.add(dep)
                closure(dep, seen)
        return seen

    git_revs = {}
    for name in names:
        d = exp_dir / name
        text = read(d / "check.sh")
        numbered = [(i, line.strip()) for i, line in enumerate(text.splitlines(), 1)
                    if line.strip() and not line.strip().startswith("#")]
        lines = [line for _, line in numbered]
        code = "\n".join(lines)
        row = {col: has(lines, pattern) for col, pattern, _ in BLOCKS}
        rows[name] = row

        for col, _, usual in BLOCKS:
            if col in REQUIRED and not row[col]:
                report("W-block", name, f"check.sh has no line `{usual}`, which the others have")
        missing = [usual for col, _, usual in BLOCKS if col in ("std", "root") and not row[col]]
        if missing:
            report("W-shared-build", name, "check.sh has no step that builds a shared package "
                   "before its own, so a failure there is not told apart: "
                   + " and ".join(f"`{usual}`" for usual in missing))

        # Memory bound: the builds and Lean runs of the package itself.
        own, unbounded, top_level = [], [], False
        for index, (number, line) in enumerate(numbered):
            if line.startswith("ulimit -v"):
                top_level = True
            if (re.search(r"\blake (build|env lean)\b", line)
                    and not re.search(r"cd \.\./\.\.(/std)? &&", line)
                    and not line.startswith(("step ", "echo "))):
                own.append(number)
                before = numbered[index - 1][1] if index else ""
                if not (bounded(line, before) or top_level):
                    unbounded.append(f"{number}: {line}")
        row["_mem"] = f"{len(own) - len(unbounded)}/{len(own)}"
        if own and len(unbounded) == len(own):
            report("W-mem", name, f"none of the {len(own)} lake build / lake env lean lines of "
                                  "the package runs under a memory bound")
        elif unbounded:
            report("W-mem-partial", name, "other lake lines of this check.sh run under a memory bound, "
                                          "these do not: " + "; ".join(f"line {u}" for u in unbounded))
        limits = sorted(set(re.findall(r"^(?:mem\w*|rss)_kib=(\d+)", code, re.M)), key=int)
        row["_limits"] = ",".join(f"{int(v) // 1048576}G" for v in limits) or "-"

        # Whether `set -e` is in effect, line by line (the last `set` line that is not
        # indented decides), and the calls of the shared check where it is not.
        raw = text.splitlines()
        in_heredoc = here_document_lines(raw)
        errexit, unstopped = None, []
        for line, quoted in zip(raw, in_heredoc):
            switch = None if quoted else errexit_switch(line)
            if switch is not None:
                errexit = switch
            elif re.search(SHARED, line) and not line.lstrip().startswith("#") and not errexit:
                unstopped.append("after `set +e`" if errexit is False else "before any `set -e`")

        # Axioms.
        row["_allowed"] = "-"
        axioms_file = d / "Axioms.lean"
        if not axioms_file.is_file():
            report("W-axioms", name, "no Axioms.lean")
        elif not row["axioms"]:
            report("E-axioms-unused", name, "Axioms.lean exists but check.sh never runs it "
                                            "(`lake env lean Axioms.lean`)")
        else:
            source = lean_code(read(axioms_file))
            listed = re.findall(r"^[ \t]*#print axioms (\S+)", source, re.M)
            # Axioms.lean only imports and prints: a theorem that it declared itself, or an
            # option that it set, would stand between the report and the package's theorems.
            for number, line in enumerate(source.splitlines(), 1):
                if line.strip() and not re.fullmatch(r"\s*(import \S+|#print axioms \S+)\s*", line):
                    report("E-axioms-file", name, "Axioms.lean has a line that is neither an "
                           f"import nor `#print axioms <theorem>`: line {number}: {line.strip()}")
            for theorem in sorted(set(listed)):
                if listed.count(theorem) > 1:
                    report("E-axioms-twice", name, f"Axioms.lean prints {theorem} "
                           f"{listed.count(theorem)} times, which meets --count in the place "
                           "of another theorem")
            # The calls of the shared check, each with its options on one line.
            calls = re.findall(SHARED + r"([^\n]*)", code.replace("\\\n", " "))
            if not calls and any(has(lines, pattern) for pattern in OWN_AXIOM_CHECKS):
                report("E-axioms-own", name, "the axioms step checks the reports with its own "
                       "grep or sed, not with the shared check (`python3 -I "
                       "../../scripts/check-axioms.py check --count <n>`)")
            elif not calls:
                report("E-axioms-step", name, "check.sh runs Axioms.lean but never passes its "
                       "output to the shared check (`python3 -I ../../scripts/check-axioms.py "
                       "check --count <n>`)")
            # The result of the shared check must stop check.sh: `set -e` in effect at the
            # call, and after it no `||` with a command that lets check.sh go on.
            for where in unstopped:
                report("E-axioms-ignored", name, f"the shared check runs {where}, so check.sh "
                                                 "goes on when it fails")
            for options in calls:
                if "||" in options and not STOPS.fullmatch(options.split("||", 1)[1]):
                    report("E-axioms-ignored", name, "the shared check is followed by a "
                           "command after `||` that is not seen to end check.sh with a failure "
                           "(`|| exit 1` and `|| { echo ...; exit 1; }` are), so check.sh goes "
                           "on when it fails")
                # --count: one report for each `#print axioms` line.
                counts = re.findall(r"--count[ =](\S+)", options)
                if not counts:
                    report("E-axioms-count", name, "the shared check runs without --count, so "
                           "a missing axiom report is not noticed")
                for count in counts:
                    # The number, also quoted or before the `)` or `;` that ends the command.
                    if count.rstrip(");").strip("\"'") != str(len(listed)):
                        report("E-axioms-count", name, "the number of axiom reports: check.sh "
                               f"expects --count {count}, Axioms.lean has {len(listed)} "
                               "`#print axioms` lines")
                # --native: the theorems that may trust the compiler, by their full names.
                natives = re.findall(r"--native[ =](\S+)", options)
                for theorem in natives:
                    if theorem.strip("\"'") not in listed:
                        report("E-axioms-native", name, f"--native {theorem} names no theorem "
                               "that Axioms.lean prints (`#print axioms`), so it excuses nothing")
                allow = re.search(r"--allowed[ =](\S+)", options)
                # The names, also quoted or before the `)` or `;` that ends the command.
                given = (set(allow.group(1).rstrip(");").strip("\"'").split(",")) - {""} if allow
                         else BASE_AXIOMS)
                extra = sorted(given - BASE_AXIOMS)
                row["_allowed"] = ("exact" if re.search(r"--exact\b", options) else
                                   "+" + ",".join(extra) if extra else "base") + (
                                       f" native:{len(natives)}" if natives else "")
                others = [a for a in extra if a != NATIVE_AXIOM]
                if others:
                    report("E-axioms-allowed", name, "--allowed has more than Lean's three "
                           f"standard axioms: {', '.join(others)}. Every theorem may then "
                           "depend on it")
                if NATIVE_AXIOM in extra:
                    report("E-axioms-reduce", name, f"--allowed has {NATIVE_AXIOM}, which "
                           "allows it for every theorem: name the theorems that may trust "
                           "the compiler with --native")
                elif not natives and not row["nodecide"]:
                    report("W-nodecide", name, f"{NATIVE_AXIOM} is not allowed, but no step greps "
                           "the sources for native_decide as other experiments do (a theorem "
                           "outside Axioms.lean could use it)")

        for finding, message in source_findings(d, lean_sources(d), row["native"]):
            report(finding, name, message)

        # A line `exit` or `exit 0` that is not indented ends check.sh with success before the
        # steps below it. As the last line it skips nothing; `exit 0` there still turns a
        # failure of the line before it into success unless `set -e` has ended check.sh at it.
        last = max((number for number, line in enumerate(raw, 1) if not in_heredoc[number - 1]
                    and line.strip() and not line.strip().startswith("#")), default=0)
        for number, line in enumerate(raw, 1):
            ends = None if in_heredoc[number - 1] else re.fullmatch(r"exit( 0)?" + END, line)
            if ends and number != last:
                report("E-exit", name, f"check.sh line {number} is `{line}`, not inside a "
                                       "condition: the steps below it never run")
            elif ends and ends.group(1) and not errexit:
                report("E-exit", name, f"check.sh line {number}, the last, is `{line}` with no "
                       "`set -e` in effect: check.sh ends with success whatever the line "
                       "before it returned")

        for file in USED_FILES:
            if (d / file).is_file() and not has(lines, r"(^|[\s\"'/=])" + re.escape(file) + r"\b"):
                report("E-file-unused", name, f"{file} exists but no line of check.sh names it")
        if (d / "tested-claims.txt").is_file() and not row["claims"]:
            report("E-claims-verify", name, "tested-claims.txt exists but check.sh never "
                                            "verifies the manifests against it (tested-claims.py verify)")
        if row["claims"] and not row["teeth"]:
            report("E-claims-teeth", name, "tested-claims.py verify runs without its negative "
                                           "control (tested-claims.py teeth)")
        # A tool that check.sh runs is either in the loop of required tools or, for rustc and
        # naga, looked for by the self-test of the shared checker.
        loop = re.search(r"^for tool in (.*); do", code, re.M)
        looked_for = loop.group(1).split() if loop else []
        for tool, through_checker in (("rustc", row["rust"]), ("naga", row["wgsl"]), ("cargo", False)):
            runs = through_checker or has(lines, r"(^|[\s(|;&])" + tool + r" (?!--version)")
            covered = tool in looked_for or (tool != "cargo" and row["selftest"])
            if runs and not covered:
                report("W-tools", name, f"check.sh runs {tool} but does not look for it first: add "
                       f"it to `for tool in ...; do`" + ("" if tool == "cargo" else
                       ' or run `bash "$checker" self-test ...`'))

        # ci.json against the lakefile and check.sh.
        ci_path = d / "ci.json"
        ci = read_json(ci_path, dict) if ci_path.is_file() else {}
        tools = ci.get("tools", ["naga-cli"])
        deps = ci.get("lake-dependencies", [])
        if not isinstance(tools, list) or not isinstance(deps, list):
            raise InputError(ci_path, "tools and lake-dependencies must be lists")
        facts = lakefiles.get(name)
        if facts is None:
            report("W-lakefile", name, "no lakefile.toml")
        else:
            direct, deps = set(facts["experiments"]), set(map(str, deps))
            needed = closure(name, set())
            if deps - needed:
                report("E-ci-deps", name, "ci.json lake-dependencies not required by the lakefile: "
                       + ", ".join(sorted(deps - needed)))
            if direct - deps:
                report("E-ci-deps", name, "the lakefile requires experiments that ci.json "
                       "lake-dependencies omits (their .lake is not cached): "
                       + ", ".join(sorted(direct - deps)))
            elif needed - deps:
                report("W-ci-deps", name, "experiments required through another experiment are "
                       "not in ci.json lake-dependencies: " + ", ".join(sorted(needed - deps)))
            if facts["name"] != name:
                report("W-lake-name", name, f"the Lake package is named `{facts['name']}`, "
                                            "not as the directory")
            for exe in facts["exes"]:
                if exe not in facts["defaults"]:
                    report("W-lake-default", name, f"the executable `{exe}` is not in defaultTargets")
            if facts["mathlib_rev"]:
                if root_toolchain and not root_toolchain.endswith(":" + str(facts["mathlib_rev"])):
                    report("E-mathlib-rev", name, f"mathlib rev {facts['mathlib_rev']} differs "
                                                  f"from the toolchain {root_toolchain}")
                if not row["cache"] and "mathlib-cache" not in tools:
                    report("W-mathlib-cache", name, "mathlib is required but neither check.sh "
                           "(`lake exe cache get`) nor ci.json (the tool mathlib-cache) fetches "
                           "its build cache")
                timeout = ci.get("timeout-minutes", 15)
                if isinstance(timeout, int) and timeout < 60:
                    report("W-timeout", name, f"mathlib is required with a timeout of {timeout} "
                                              "minutes; the others have 60 or more")
        uses_naga = row["selftest"] or row["wgsl"] or has(lines, r"\bnaga\b")
        if uses_naga and "naga-cli" not in tools:
            report("E-ci-tools", name, "check.sh runs naga but the `tools` of ci.json do not "
                                       "have naga-cli")
        if not uses_naga and "naga-cli" in tools:
            report("W-ci-tools", name, "naga-cli is installed (the default of `tools` in ci.json) "
                                       "but check.sh never runs naga")
        if has(lines, r'"\$tc" set "\$rec" rustc ') and "rust-toolchain" not in tools:
            report("E-ci-tools", name, "check.sh records the rustc version for the tested claims "
                                       "but the `tools` of ci.json do not pin it (rust-toolchain)")

        toolchain = d / "lean-toolchain"
        if not toolchain.is_file():
            if facts is not None:
                report("E-toolchain", name, "no lean-toolchain")
        elif root_toolchain and read(toolchain).strip() != root_toolchain:
            report("E-toolchain", name, f"lean-toolchain is {read(toolchain).strip()}, "
                                        f"the root has {root_toolchain}")

        manifest = d / "lake-manifest.json"
        if manifest.is_file():
            packages = read_json(manifest, dict).get("packages", [])
            if not isinstance(packages, list) or not all(isinstance(p, dict) for p in packages):
                raise InputError(manifest, '"packages" must be a list of objects')
            for pkg in packages:
                if pkg.get("type") == "git":
                    git_revs.setdefault(str(pkg.get("name")), {}).setdefault(
                        str(pkg.get("rev")), []).append(name)
        elif facts is not None:
            report("E-manifest", name, "no lake-manifest.json")

        readme = d / "README.md"
        if not readme.is_file():
            report("W-readme", name, "no README.md")
        elif not re.search(r"^## (Running|Reproduce|Run|Checks)\b", read(readme), re.M):
            report("W-readme", name, "README.md has no section on how to run the checks "
                                     "(`## Running`, `## Reproduce`, `## Run` or `## Checks`)")

    for pkg, revs in sorted(git_revs.items()):
        if len(revs) > 1:
            rev, minority = sorted(revs.items(), key=lambda kv: (len(kv[1]), kv[0]))[0]
            for name in minority:
                report("E-manifest-rev", name, f"lake-manifest.json pins {pkg} at {rev}, "
                                               "other experiments pin another revision")

    kept, intended = [], []
    for code, name, message in findings:
        reason = allowed.get((code, name))
        if reason:
            intended.append((code, name, f"{message} [{reason}]"))
        else:
            kept.append((code, name, message))
    seen = {(code, name) for code, name, _ in findings}
    for code, name in allowed:
        if (code, name) not in seen:
            kept.append(("X-stale", name, f"ALLOWED excuses {code}, which is not reported: "
                                          "remove the entry"))
    return rows, sorted(kept), sorted(intended)


def render(rows, findings, intended):
    out = []
    cols = [c for c, _, _ in BLOCKS]
    n = len(rows)
    out.append(f"experiments with a check.sh: {n}")
    out.append("")
    out.append("blocks of check.sh (x: present; mem: lake lines of the package under ulimit -v)")
    width = max(len(name) for name in rows)
    for i in range(max(len(c) for c in cols)):
        out.append(" " * (width + 1) + " ".join(c[i] if i < len(c) else " " for c in cols)
                   + ("  mem   limit  axioms" if i == 0 else ""))
    for name, row in rows.items():
        out.append(f"{name:<{width}} " + " ".join("x" if row[c] else "." for c in cols)
                   + f"  {row['_mem']:<5} {row['_limits']:<6} {row['_allowed']}")
    out.append("")
    out.append("experiments that have each block: " + ", ".join(
        f"{c} {sum(1 for r in rows.values() if r[c])}/{n}" for c in cols))
    out.append("")
    by_code = {}
    for code, _, _ in findings:
        by_code[code] = by_code.get(code, 0) + 1
    count = lambda letter: sum(v for k, v in by_code.items() if k[0] == letter)
    out.append(f"findings: {len(findings)} ({count('E')} inconsistencies (E), {count('W')} blocks "
               f"or conventions that other experiments have (W), {count('X')} stale entries of "
               f"ALLOWED (X)); intended: {len(intended)}")
    out += [f"  {code} x{number}" for code, number in sorted(by_code.items())]
    out.append("")
    out += [f"{code} {name}: {message}" for code, name, message in findings]
    if findings:
        out.append("")
        out.append(HOW_TO_ALLOW)
    if intended:
        out.append("")
        out.append("intended (ALLOWED):")
        out += [f"{code} {name}: {message}" for code, name, message in intended]
    return "\n".join(out) + "\n"


def run(argv, allowed, out=sys.stdout, err=sys.stderr):
    """The command line without --self-test; returns the exit code."""
    args = argv[1:]
    strict = "--strict" in args
    args = [a for a in args if a != "--strict"]
    if len(args) > 1 or any(a.startswith("-") for a in args):
        print("usage: lint-experiments.py [--strict] [REPO_ROOT] | --self-test", file=err)
        return 2
    try:
        rows, findings, intended = lint(Path(args[0] if args else "."), allowed)
    except InputError as error:
        print(f"error: {error}", file=err)
        return 1
    out.write(render(rows, findings, intended))
    return 1 if strict and any(code.startswith("E") for code, _, _ in findings) else 0


# The self-test. @name@ and @Name@ stand for the experiment and its library.
BASE_CHECK = """#!/usr/bin/env bash
# The checks of @name@.
set -euo pipefail
case "${1:-}" in
  "") ;;
  *) echo "usage: check.sh" >&2; exit 2 ;;
esac
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
current=""
on_exit() { :; }
trap on_exit EXIT
step() {
  current="$1"
}
for tool in lake python3; do
  command -v "$tool" >/dev/null
done
checker=../../scripts/check-generated.sh
tc=../../scripts/tested-claims.py
rec=out/tested-claims.json
bash "$checker" self-test out/self-test
(cd ../../std && lake build)
(cd ../.. && lake build)
mem_kib=4194304
(ulimit -v "$mem_kib" && lake build)
if grep -rn "native_decide" @Name@; then exit 1; fi
axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)
echo "$axioms"
python3 -I ../../scripts/check-axioms.py check --count 2 <<<"$axioms"
bash "$checker" rust out out/@name@.rs
bash "$checker" wgsl out/@name@.wesl
python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json
python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json c a b
echo "All @name@ checks passed."
"""
BASE_FILES = {
    "check.sh": BASE_CHECK,
    "lakefile.toml": 'name = "@name@"\ndefaultTargets = ["@Name@", "generate"]\n\n'
                     '[[require]]\nname = "evidentc"\npath = "../.."\n\n'
                     '[[lean_lib]]\nname = "@Name@"\n\n[[lean_exe]]\nname = "generate"\nroot = "Main"\n',
    "ci.json": "{}",
    "lean-toolchain": "leanprover/lean4:v4.19.0\n",
    "README.md": "# @Name@\n\n## Running\n",
    "Axioms.lean": "import @Name@\n#print axioms @Name@.a\n#print axioms @Name@.b\n",
    "tested-claims.txt": "c: text\n",
    "lake-manifest.json": '{"packages": [{"type": "git", "name": "dep", "rev": "aaa"}]}',
}
SELF = 'bash "$checker" self-test out/self-test\n'
RUST = 'bash "$checker" rust out out/@name@.rs\n'
WGSL = 'bash "$checker" wgsl out/@name@.wesl\n'
BUILD = '(ulimit -v "$mem_kib" && lake build)\n'
RUN = 'axioms=$(ulimit -v "$mem_kib" && lake env lean Axioms.lean)\n'
CHECK = 'python3 -I ../../scripts/check-axioms.py check --count 2 <<<"$axioms"\n'
NATIVE = CHECK.replace(" <<<", " \\\n  --native @Name@.a \\\n  --native @Name@.b <<<")
# The step as the experiments had it before the shared check.
OWN = ('if echo "$axioms" | grep -q sorryAx; then exit 1; fi\n'
       "allowed='propext|Classical.choice|Quot.sound'\n"
       "if [ \"$(echo \"$axioms\" | grep -c -e 'depends on axioms' -e 'does not depend on any "
       "axioms')\" -ne 2 ]; then exit 1; fi\n")
NODECIDE = 'if grep -rn "native_decide" @Name@; then exit 1; fi\n'
VERIFY = 'python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json\n'
TEETH = 'python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json c a b\n'
FINAL = 'echo "All @name@ checks passed."\n'
STANDARD = "propext,Classical.choice,Quot.sound"
LIB = "[[lean_lib]]"
REQUIRE = '[[require]]\nname = "%s"\npath = %s\n\n'
MATHLIB = '[[require]]\nname = "mathlib"\ngit = "https://example.invalid/m"\nrev = "%s"\n\n' + LIB
CACHE = "lake exe cache get\n" + BUILD


def sh(old, new):
    return ("check.sh", old, new)


# Files of an experiment that leave it and say where: (file, content). None is reported.
REACHES_NAMED = [
    ("run.sh", "bash ../good/generate.sh"),
    ("run.sh", '(cd ../.. && bash experiments/good/generate.sh) && cat "$root/experiments/mid/x.txt"'),
    ("run.sh", "cat experiments/@name@/x.txt"),
    ("run.sh", 'python3 -I ../../scripts/check-axioms.py self-test && ls "$(dirname "$0")/../../std" ../..'),
    ("run.sh", "bash ../gone/generate.sh"),  # A directory that does not exist is read by nobody.
    ("run.sh", "ls my-experiments/ x.experiments/y && cd .././out && cd experiments-old && ls a/../b"),
    ("run.sh", "# cd ..\n  # ls ../*/check.sh\n# root=$(git rev-parse --show-toplevel)"),
    ("src/main.rs", "// include_str!(concat!(\"..\", \"/good\"))\n    // let root = \"experiments\";"),
    ("tools/check.py", 'data = open("../good/records/a.json").read()'),
    ("NOTES.md", "Run `cd ..` and then `ls ../*/check.sh`; see experiments/gone."),
    ("docs/NOTES.md", 'root=$(git rev-parse --show-toplevel); ls "$root/experiments"'),
    *[(f"{output}/run.sh", "cd ..") for output in ("out", ".lake/build", "target/debug", "tools/__pycache__")],
    ("Bad/Claims.lean", 'def evidence := "run `cd ..`, then experiments/gone/run.sh; see \\"experiments\\""'),
    ("Bad/Read.lean", 'def text := include_str "../good/x.txt"'),
    ("tested-claims.txt", "c\t@good"),
    ("tested-claims.txt", "record gpu ../good/records/a.json\nc\tran in ../$name after `cd ..`, see experiments/gone"),
    ("tested-claims.txt", "record own records/a.json\nrecord shared ../../docs/a.json\nc\ttext"),
    ("tested-claims.txt", "c: `cd ..`, which scripts/tested-claims.py rejects"),
    # Look-alikes of the forms below that stay inside the experiment or name where they go.
    ("run.sh", "cd ../good/ && cd ../mid && cat ../good/../mid/x.txt"),
    ("run.sh", "realpath ./src && ls sub/../src a/b/../.. ... && echo done..."),
    ("tools/check.py", "here = os.path.dirname(os.path.abspath(__file__))"),
    ("tools/check.py", '"""Data.\n\n.. note:: read here only\n\nEach line is `s x0 .. x7`, then c0 .. c7\n"""'),
    ("src/main.rs", "let s = &v[..];\nlet t = b.slice(..);\nlet Foo { a, .. } = x;\nfor i in 0..n {}\nlet [a, ..] = s;"),
    ("run.sh", "# pushd .. && git -C .. log && cd ../ && ls sub/../..\n  // find .."),
    ("NOTES.md", "Or `pushd ..`, `cd ../`, `find ..`, `../good/../../x` and `../%s`."),
]
# Files that leave it without naming where: (file, content, the line and the text reported).
REACHES_UNNAMED = [
    # A sibling given by a variable or a pattern.
    ("run.sh", 'bash ../"$other"/generate.sh', 1, '../"'),
    ("run.sh", "bash ../'$other'/generate.sh", 1, "../'"),
    ("run.sh", "bash ../$other/generate.sh", 1, "../$"),
    ("run.sh", "ls ../*/check.sh", 1, "../*"),
    ("run.sh", "ls ../{good,mid}/check.sh", 1, "../{"),
    ("run.sh", "ls ../[gm]*/check.sh", 1, "../["),
    ("run.sh", "ls ../?ood/check.sh", 1, "../?"),
    # The directory of the experiments.
    ("run.sh", "true\ncd .. && bash good/generate.sh", 2, "cd .."),
    ("run.sh", 'cd ".."', 1, 'cd ".."'),
    ("run.sh", 'ls "$here/.."', 1, "/.."),
    ("tools/check.py", 'siblings = os.path.join(here, "..")', 1, ', ".."'),
    ("tools/check.py", "siblings = os.path.join(\n    here,\n    '..', 'good')", 2, ", '..'"),
    ("tools/check.py", 'siblings = here / ".."', 1, '/ ".."'),
    ("run.sh", 'siblings=$(dirname "$PWD")', 1, 'dirname "$PWD'),
    ("run.sh", "siblings=$(dirname $(pwd))", 1, "dirname $(pwd"),
    ("run.sh", "siblings=${PWD%/*}", 1, "${PWD%"),
    ("tools/check.py", "siblings = Path(__file__).parent.parent", 1, ".parent.parent"),
    ("tools/check.py", "siblings = Path(__file__).resolve().parents[1]", 1, ".parents["),
    ("tools/check.py", "siblings = os.path.join(here, os.pardir)", 1, "os.pardir"),
    ("run.sh", "cd ../ && bash good/generate.sh", 1, "cd ../"),
    ("run.sh", "pushd .. >/dev/null", 1, "pushd .."),
    ("run.sh", "cd .. # x", 1, "cd .."),
    ("run.sh", "cd .. 2>/dev/null", 1, "cd .."),
    ("run.sh", "cd ..}", 1, "cd .."),
    ("run.sh", "pushd .. # x", 1, "pushd .."),
    ("run.sh", "bash -c 'cd ..'", 1, "cd .."),
    ("run.sh", "git -C .. ls-files", 1, "-C .."),
    ("run.sh", "find .. -name check.sh", 1, "find .."),
    ("run.sh", "siblings=$(realpath ..)", 1, "realpath .."),
    ("run.sh", 'ls ".."', 1, 'ls ".."'),
    ("run.sh", "siblings=..", 1, "=.."),
    ("tools/check.py", 'base = "../%s/x.txt" % name', 1, "../%"),
    ("tools/check.py", 'base = "../{}/x.txt".format(name)', 1, "../{"),
    ("tools/check.py", 'base = f"../{name}/x.txt"', 1, "../{"),
    ("tools/check.py", "siblings = os.path.dirname(os.path.dirname(__file__))", 1, "dirname(os.path.dirname"),
    ("run.sh", 'siblings=$(dirname "$(dirname "$0")")', 1, 'dirname "$(dirname'),
    # It reaches the root, which `../..` may, and is reported: the pattern cannot count.
    ("run.sh", "cat ../good/../../x", 1, "../good/../.."),
    ("run.sh", "ls sub/../..", 1, "sub/../.."),
    # The root of the repository asked of git, and experiments/ of the root without a name.
    ("run.sh", "root=$(git rev-parse --show-toplevel)", 1, "--show-toplevel"),
    ("run.sh", 'bash "$root/experiments/$other/generate.sh"', 1, "experiments/"),
    ("run.sh", 'ls "$root/experiments"', 1, "/experiments"),
    ("tools/check.py", 'siblings = root / "experiments" / other', 1, '"experiments"'),
    ("src/main.rs", "let siblings = root.join('experiments');", 1, "'experiments'"),
    ("run.sh", "(cd ../.. && cd experiments && bash good/generate.sh)", 1, "cd experiments"),
    ("run.sh", "bash ../../experiments/gone/generate.sh", 1, "experiments/gone"),
    # After a comment, in a file without a known type, and in a Lean file (comments included).
    ("run.sh", "# The siblings.\n  // none\nx=1 # cd ..\ncd ..", 3, "cd .."),
    ("data", "../$other", 1, "../$"),
    ("Bad/Read.lean", '-- def text := include_str "../good/x.txt"\ndef path := s!"../{other}/x.txt"', 2, "../{"),
    ("Bad/Read.lean", "-- ../$other", 1, "../$"),
    # tested-claims.txt.
    ("tested-claims.txt", "c\ttext\nc\t@gone", 2, "@gone"),
    ("tested-claims.txt", "c\t@good/part", 1, "@good/part"),
    ("tested-claims.txt", "c\t@../docs", 1, "@../docs"),
]
REACHES_UNNAMED += [("tested-claims.txt", f"record gpu {path}", "", f"reads the record '{shown}'")
                    for path, shown in (("../gone/records/a.json", "gone/records/a.json"), ("../a.json", "a.json"), ("..", ""))]


# (label, edits of experiments/bad, the codes it must give on `bad` and nothing else,
#  a text that one of its messages must contain or None). An edit is (file, old, new): `old`
#  must occur once; old None sets the file's content, and new None then removes the file.
CASES = [
    ("unchanged", [], [], None),
    # Text that the patterns must accept.
    ("comment after set", [sh("set -euo pipefail\n", "set -euo pipefail  # strict\n")], [], None),
    ("grep -rnw", [sh('grep -rn "native_decide"', "grep -rnw native_decide")], [], None),
    ("ulimit on the line before", [sh(BUILD, '(ulimit -v "$mem_kib" &&\n  lake build)\n')], [], None),
    ("ulimit for the whole script", [sh(BUILD, 'ulimit -v "$mem_kib"\nlake build\n'),
                                     sh(RUN, "axioms=$(lake env lean Axioms.lean)\n")], [], None),
    ("lean-mem.py through $lean_mem", [sh(BUILD, '$lean_mem "$rss_kib" -- lake build\n'),
                                       sh(RUN, 'axioms=$($lean_mem "$rss_kib" -- lake env lean Axioms.lean)\n')],
     [], None),
    ("lean-mem.py by its name", [sh(BUILD, 'python3 -I ../../scripts/lean-mem.py "$rss_kib" -- lake build\n')],
     [], None),
    ("a variable named like lean_mem is not a bound", [sh(BUILD, '$lean_memory lake build\n')],
     ["W-mem-partial"], "line 28"),
    ("lean-mem.py on the line before that does not go on to it",
     [sh(BUILD, '$lean_mem self-test\nlake build\n')], ["W-mem-partial"], "line 29"),
    ("lean-mem.py only in a comment after lake", [sh(BUILD, 'lake build  # not under lean-mem.py\n')],
     ["W-mem-partial"], "line 28"),
    ("lean-mem.py on the line before, then another command after &&",
     [sh(BUILD, '$lean_mem "$rss_kib" -- true &&\n  lake build\n')], ["W-mem-partial"], "line 29"),
    ("lean-mem.py on the line before, its command going on after \\",
     [sh(BUILD, '$lean_mem "$rss_kib" -- \\\n  lake build\n')], [], None),
    ("single-quoted TOML path", [("lakefile.toml", LIB, REQUIRE % ("good", "'../good'") + LIB),
                                 ("ci.json", "{}", '{"lake-dependencies": ["good"]}')], [], None),
    ("theorems named with --native, on continued lines", [sh(CHECK, NATIVE), sh(NODECIDE, "")], [], None),
    ("--native with a quoted name", [sh(CHECK, NATIVE.replace("--native @Name@.a", '--native "@Name@.a"'))],
     [], None),
    ("--exact with fewer axioms", [sh("check --count 2", "check --allowed propext,Quot.sound --exact --count 2")],
     [], None),
    ("Axioms.lean with comments and blank lines", [
        ("Axioms.lean", "import @Name@\n", "/- The theorems. -/\nimport @Name@\n\n-- First.\n")], [], None),
    ("set +e around another command, and set -e again", [sh(RUN, "set +e\nfalse\nrc=$?\nset -e\n" + RUN)], [], None),
    ("set +e inside a function", [sh(RUN, "fails() {\n  set +e\n  \"$@\"\n}\n" + RUN)], [], None),
    ("the shared check called through a variable", [
        sh("python3 -I ../../scripts/check-axioms.py check", 'python3 -I "$root/scripts/check-axioms.py" check')],
     [], None),
    ("--count with a quoted number", [sh("--count 2", '--count "2"')], [], None),
    ("--count=2", [sh("--count 2", "--count=2")], [], None),
    ("--count as the last word of a command substitution", [
        sh(CHECK, 'res=$(python3 -I ../../scripts/check-axioms.py check <<<"$axioms" --count 2)\n')], [], None),
    ("--count as the last word before `; then`", [
        sh(CHECK, 'if ! python3 -I ../../scripts/check-axioms.py check <<<"$axioms" --count 2; then exit 1; fi\n')],
     [], None),
    ("a theorem in a block comment of Axioms.lean is not counted", [
        ("Axioms.lean", "#print axioms @Name@.b\n", "#print axioms @Name@.b\n/- not yet proven:\n#print axioms @Name@.c\n-/\n")],
     [], None),
    ("an indented #print axioms is counted", [
        ("Axioms.lean", "#print axioms @Name@.b\n", "  #print axioms @Name@.b\n")], [], None),
    ("the shared check followed by `|| exit 1`", [sh(CHECK, CHECK.replace("\n", " || exit 1\n"))], [], None),
    ("the shared check followed by `|| { echo ...; exit 1; }`", [
        sh(CHECK, CHECK.replace("\n", ' || { echo "the axioms differ" >&2; exit 1; }\n'))], [], None),
    ("the shared check followed by `|| exit 3`, on continued lines", [
        sh(CHECK, NATIVE.replace('<<<"$axioms"', '<<<"$axioms" || \\\n  exit 3  # stop')), sh(NODECIDE, "")], [], None),
    ("exit 0 as the last line", [sh(FINAL, FINAL + "exit 0\n")], [], None),
    ("exit 0 as the last line, before a comment and a blank line", [sh(FINAL, FINAL + "exit 0  # done\n\n# The end.\n")],
     [], None),
    ("exit as the last line", [sh(FINAL, FINAL + "exit\n")], [], None),
    ("--allowed as the last word before `; then`", [
        sh(CHECK, f'if ! python3 -I ../../scripts/check-axioms.py check --count 2 <<<"$axioms" --allowed {STANDARD}; then exit 1; fi\n')],
     [], None),
    ("--allowed as the last word of a command substitution", [
        sh(CHECK, f'res=$(python3 -I ../../scripts/check-axioms.py check --count 2 <<<"$axioms" --allowed {STANDARD})\n')],
     [], None),
    ("set +e and exit 0 in a here-document", [
        sh(RUN, "cat > out/helper.sh <<'EOF'\nset +e\nexit 0\nEOF\ncat > out/other.sh <<-\"END\"\n\texit 0\n"
                "exit\nset +e\n\tEND\n" + RUN)], [], None),
    ("tested-claims.py called by its path", [
        sh(VERIFY, VERIFY.replace('"$tc"', "../../scripts/tested-claims.py")),
        sh(TEETH, TEETH.replace('"$tc"', "../../scripts/tested-claims.py"))], [], None),
    ("tested-claims.py called through ${tc}", [
        sh(VERIFY, VERIFY.replace('"$tc"', '"${tc}"')), sh(TEETH, TEETH.replace('"$tc" ', '"${tc}"  '))], [], None),
    ("a proof by bv_decide, and theorems named by --native=", [
        ("Model.lean", None, "theorem @Name@.a : 2 ^ 10 = 1024 := by bv_decide\n"),
        sh(CHECK, NATIVE.replace("--native ", "--native=")), sh(NODECIDE, "")], [], None),
    # The blocks that every check.sh has.
    ("set -Eeuo pipefail", [sh("set -euo pipefail\n", "set -Eeuo pipefail\n")], ["W-block"], "no line `set -euo pipefail`"),
    ("set -o errexit", [sh("set -euo pipefail\n", "set -o errexit -o nounset -o pipefail\n")], ["W-block"],
     "no line `set -euo pipefail`"),
    ("set -uo errexit", [sh("set -euo pipefail\n", "set -uo errexit\n")], ["W-block"], "no line `set -euo pipefail`"),
    ("set -Euo pipefail, without e", [sh("set -euo pipefail\n", "set -Euo pipefail\n")],
     ["E-axioms-ignored", "W-block"], "before any `set -e`"),
    ("no set", [sh("set -euo pipefail\n", "")], ["E-axioms-ignored", "W-block"], "no line `set -euo pipefail`"),
    ("no usage", [sh('  *) echo "usage: check.sh" >&2; exit 2 ;;\n', "")], ["W-block"], "usage: check.sh"),
    ("no cd", [sh('cd "$(dirname "$0")"\n', "")], ["W-block"], 'cd "$(dirname "$0")"'),
    ("no elan", [sh('  export PATH="$HOME/.elan/bin:$PATH"\n', "")], ["W-block"], ".elan/bin"),
    ("no trap", [sh("trap on_exit EXIT\n", "")], ["W-block"], "trap on_exit EXIT"),
    ("no step", [sh("step() {\n", "step2() {\n")], ["W-block"], "`step() {`"),
    ("no tool loop", [sh("for tool in lake python3; do\n", "for t in lake; do\n")], ["W-block"],
     "`for tool in lake python3; do`"),
    ("no final line", [sh('echo "All @name@ checks passed."\n', "")], ["W-block"],
     'echo "All <name> checks passed."'),
    ("no std build", [sh("(cd ../../std && lake build)\n", "")], ["W-shared-build"],
     "`(cd ../../std && lake build)`"),
    ("no root build", [sh("(cd ../.. && lake build)\n", "")], ["W-shared-build"],
     "`(cd ../.. && lake build)`"),
    # Memory.
    ("one line without ulimit", [sh(BUILD, "lake build\n")], ["W-mem-partial"], "line 28: lake build"),
    ("no line with ulimit", [sh(BUILD, "lake build\n"), sh(RUN, "axioms=$(lake env lean Axioms.lean)\n")],
     ["W-mem"], "none of the 2"),
    # Axioms.
    ("--count with another number", [sh("--count 2", "--count 9")], ["E-axioms-count"],
     "expects --count 9, Axioms.lean has 2"),
    ("a theorem fewer in Axioms.lean", [("Axioms.lean", "#print axioms @Name@.b\n", "")],
     ["E-axioms-count"], "Axioms.lean has 1"),
    ("--count that is not a number", [sh("--count 2", '--count "$n"')], ["E-axioms-count"],
     'expects --count "$n"'),
    ("no --count", [sh(" --count 2", "")], ["E-axioms-count"], "without --count"),
    ("no --count on continued lines", [sh(CHECK, NATIVE.replace(" --count 2", "")), sh(NODECIDE, "")],
     ["E-axioms-count"], "without --count"),
    ("--native with a name that Axioms.lean does not print", [
        sh(CHECK, NATIVE.replace("--native @Name@.b", "--native @Name@.c"))],
     ["E-axioms-native"], "--native Bad.c names no theorem"),
    ("--native with a prefix of a name", [
        sh(CHECK, NATIVE), ("Axioms.lean", "#print axioms @Name@.b\n", "#print axioms @Name@.b2\n")],
     ["E-axioms-native"], "--native Bad.b names no theorem"),
    ("the output never passed to the shared check", [sh(CHECK, "")], ["E-axioms-step"], "never passes"),
    ("the shared check only in a comment", [sh(CHECK, "# " + CHECK)], ["E-axioms-step"], "never passes"),
    ("another subcommand of the shared script", [sh(CHECK, "python3 -I ../../scripts/check-axioms.py self-test\n")],
     ["E-axioms-step"], "never passes"),
    ("the reports checked with grep, not the shared check", [sh(CHECK, OWN)], ["E-axioms-own"],
     "its own grep or sed"),
    ("only a sorryAx grep", [sh(CHECK, OWN.split("\n")[0] + "\n")], ["E-axioms-own"], "its own grep or sed"),
    ("only a list of allowed axioms", [sh(CHECK, OWN.split("\n")[1] + "\n")], ["E-axioms-own"], "its own grep or sed"),
    ("only a sed over the reports", [sh(CHECK, "echo \"$axioms\" | sed -n 's/.*depends on axioms: \\[\\(.*\\)\\]/\\1/p'\n")],
     ["E-axioms-own"], "its own grep or sed"),
    ("a commented-out theorem of Axioms.lean still expected by --count", [
        ("Axioms.lean", "#print axioms @Name@.b\n", "-- #print axioms @Name@.b\n")],
     ["E-axioms-count"], "Axioms.lean has 1"),
    ("a theorem printed twice in the place of another", [
        ("Axioms.lean", "#print axioms @Name@.b\n", "#print axioms @Name@.a\n")],
     ["E-axioms-twice"], "prints Bad.a 2 times"),
    ("Axioms.lean declares the theorem that it prints", [
        ("Axioms.lean", "#print axioms @Name@.b\n", "theorem @Name@.b' : True := trivial\n#print axioms @Name@.b'\n")],
     ["E-axioms-file"], "line 3: theorem Bad.b' : True := trivial"),
    ("Axioms.lean sets an option", [
        ("Axioms.lean", "import @Name@\n", "import @Name@\nset_option maxRecDepth 9 in\n")],
     ["E-axioms-file"], "line 2: set_option"),
    ("the result of the shared check discarded", [sh(CHECK, CHECK.replace("\n", " || true\n"))],
     ["E-axioms-ignored"], "after `||`"),
    ("the result of the shared check discarded, on continued lines", [
        sh(CHECK, NATIVE.replace('<<<"$axioms"', '<<<"$axioms" ||\n  echo "axioms differ"')), sh(NODECIDE, "")],
     ["E-axioms-ignored"], "after `||`"),
    ("the shared check after set +e", [sh(RUN, "set +e\n" + RUN)], ["E-axioms-ignored"], "set +e"),
    ("the shared check followed by `|| exit 0`", [sh(CHECK, CHECK.replace("\n", " || exit 0\n"))],
     ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| { echo ...; exit 0; }`", [
        sh(CHECK, CHECK.replace("\n", ' || { echo "the axioms differ"; exit 0; }\n'))], ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| { exit 0; exit 1; }`", [
        sh(CHECK, CHECK.replace("\n", " || { exit 0; exit 1; }\n"))], ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| { exit 1; } || true`", [
        sh(CHECK, CHECK.replace("\n", " || { exit 1; } || true\n"))], ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| exit 1 || true`", [
        sh(CHECK, CHECK.replace("\n", " || exit 1 || true\n"))], ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| exit 256`", [sh(CHECK, CHECK.replace("\n", " || exit 256\n"))],
     ["E-axioms-ignored"], "after `||`"),
    ("the shared check followed by `|| fail`", [sh(CHECK, CHECK.replace("\n", ' || fail "the axioms differ"\n'))],
     ["E-axioms-ignored"], "after `||`"),
    ("the shared check after set +o errexit", [sh(RUN, "set +o errexit\n" + RUN)], ["E-axioms-ignored"], "set +e"),
    ("the shared check after set +e, which follows a here-document", [
        sh(RUN, "cat > out/helper.sh <<'EOF'\nset -e\nEOF\nset +e\n" + RUN)], ["E-axioms-ignored"], "set +e"),
    ("the shared check after set +e, and a here-document with set -e", [
        sh(RUN, "set +e\ncat > out/helper.sh <<'EOF'\nset -e\nEOF\n" + RUN)], ["E-axioms-ignored"], "set +e"),
    ("exit 0 before the last step", [sh(RUN, "exit 0\n" + RUN)], ["E-exit"], "line 30"),
    ("exit before the last step", [sh(RUN, "exit\n" + RUN)], ["E-exit"], "line 30"),
    ("exit 0 after a here-document", [sh(RUN, "cat > out/helper.sh <<'EOF'\nexit 0\nEOF\nexit 0\n" + RUN)],
     ["E-exit"], "line 33"),
    ("exit 0 after `<<` that starts no here-document", [sh(RUN, "shifted=$((1 << EOF))\nexit 0\n" + RUN)],
     ["E-exit"], "line 31"),
    ("exit 0 as the last line, without set -e", [sh("set -euo pipefail\n", ""), sh(FINAL, FINAL + "exit 0\n")],
     ["E-axioms-ignored", "E-exit", "W-block"], "whatever the line before it returned"),
    ("exit 0 as the last line, after set +e", [sh(FINAL, "set +e\n" + FINAL + "exit 0\n")],
     ["E-exit"], "whatever the line before it returned"),
    ("Axioms.lean never run", [sh(RUN, "")], ["E-axioms-unused"], None),
    ("no Axioms.lean", [("Axioms.lean", None, None), sh(RUN, "")], ["W-axioms"], None),
    ("no native_decide check", [sh(NODECIDE, "")], ["W-nodecide"], None),
    ("no native_decide check with --native", [sh(NODECIDE, ""), sh(CHECK, NATIVE)], [], None),
    ("ofReduceBool for every theorem", [
        sh("check --count 2", "check --allowed propext,Classical.choice,Quot.sound,Lean.ofReduceBool --count 2")],
     ["E-axioms-reduce"], "--allowed has Lean.ofReduceBool"),
    ("an axiom of the experiment among the allowed ones", [
        sh("check --count 2", "check --allowed propext,Classical.choice,Quot.sound,@Name@.assumed --count 2")],
     ["E-axioms-allowed"], "Bad.assumed"),
    ("an axiom of the experiment among the allowed ones, before `; then`", [
        sh(CHECK, 'if ! python3 -I ../../scripts/check-axioms.py check --count 2 <<<"$axioms" '
                  f"--allowed {STANDARD},@Name@.assumed; then exit 1; fi\n")],
     ["E-axioms-allowed"], "Bad.assumed. Every"),
    ("the allowed axioms not written out", [sh("check --count 2", 'check --allowed "$allowed" --count 2')],
     ["E-axioms-allowed"], "$allowed"),
    ("ofReduceBool for every theorem, written --allowed=", [
        sh("check --count 2", "check --allowed=propext,Lean.ofReduceBool --count 2")],
     ["E-axioms-reduce"], "--allowed has Lean.ofReduceBool"),
    # The Lean sources.
    ("an axiom declared in a source", [("Model.lean", None, "theorem @Name@.a : True := trivial\naxiom @Name@.assumed : False\n")],
     ["E-source-axiom"], "Model.lean:2"),
    ("a private axiom with an attribute, in a namespace", [
        ("Bad/Model.lean", None, "namespace Bad\n  @[simp] private axiom assumed : False\nend Bad\n")],
     ["E-source-axiom"], "Bad/Model.lean:2"),
    # The name of an auxiliary axiom of native evaluation holds `native_decide`, which
    # E-source-native reports as well.
    *[(f"an axiom declared {where}", [("Model.lean", None, text)], codes, f"Model.lean:{line}")
      for where, text, line, codes in (
          ("after `in`", "set_option pp.all true in axiom @Name@.t._native.native_decide.ax_1 : False\n", 1,
           ["E-source-axiom", "E-source-native"]),
          ("after two attributes", "@[simp] @[reducible] axiom X : False\n", 1, ["E-source-axiom"]),
          ("after a definition on the same line", "def a := 1 axiom X : False\n", 1, ["E-source-axiom"]),
          ("after a namespace on the same line", "namespace M axiom t._native.native_decide.ax_1 : False\nend M\n", 1,
           ["E-source-axiom", "E-source-native"]),
          ("on the line after its attribute", "@[simp]\naxiom X : False\n", 2, ["E-source-axiom"]),
          ("by a program", "open Lean in\ndef add : CoreM Unit := addDecl (.axiomDecl v)\n", 2, ["E-source-axiom"]),
          ("at the end of a line", "@[simp] axiom\n  M.t._native.native_decide.ax_1 : False\n", 1,
           ["E-source-axiom", "E-source-native"]),
          ("alone on a line", "axiom\nX : False\n", 1, ["E-source-axiom"]),
          ("in a syntax quotation", "def q := `(axiom\n X : False)\n", 1, ["E-source-axiom"]),
          ("before a comment without a space", "axiom/- c -/X : False\n", 1, ["E-source-axiom"]),
          ("before a quoted name", "axiom\u00abX\u00bb : False\n", 1, ["E-source-axiom"]),
          ("as an AxiomVal", "open Lean in\ndef v : AxiomVal := w\n", 2, ["E-source-axiom"]),
          ("by mkAxiomValEx", "open Lean in\ndef v := mkAxiomValEx n [] t\n", 2, ["E-source-axiom"]),
          ("as an axiomInfo", "open Lean in\ndef i := ConstantInfo.axiomInfo v\n", 2, ["E-source-axiom"]))],
    ("names and fields with the word axiom", [
        ("Model.lean", None, "def axiom_free := 1\ndef x := Foo.axiom\ndef «axiom» := 2\n"
                             "def y := axioms\ntheorem @Name@.t : True := trivial\n")], [], None),
    ("a proof by sorry", [("Model.lean", None, "theorem @Name@.c : 1 + 1 = 2 := by sorry\n")],
     ["E-source-sorry"], "Model.lean:1"),
    ("a theorem that the kernel does not check", [
        ("Model.lean", None, "set_option debug.skipKernelTC true in\ntheorem @Name@.c : True := trivial\n")],
     ["E-source-unchecked"], "Model.lean:1"),
    *[(f"a proof by {tactic} with no theorem named by --native",
       [("Model.lean", None, f"theorem @Name@.c : 2 ^ 10 = 1024 := by\n  {tactic}\n")],
       ["E-source-native"], f"Model.lean:2: {tactic}")
      for tactic in ("native_decide", "decide +native", "bv_decide")],
    ("a proof by bv_decide, and theorems named by --native", [
        ("Model.lean", None, "theorem @Name@.a : 2 ^ 10 = 1024 := by bv_decide\n"), sh(CHECK, NATIVE)], [], None),
    ("the words in comments, strings and longer names", [
        ("Model.lean", None, "-- sorry: no axiom here, no native_decide\n/- axiom a : False\n/- bv_decide -/ sorry -/\n"
                             "def note := \"axiom sorry native_decide\"\ntheorem @Name@.axiom_free : True := trivial\n"
                             "theorem @Name@.sorry_free : True := trivial\n")], [], None),
    ("the word in a string after a character literal of a quote", [
        ("Model.lean", None, "def quote : Char := '\"'\ndef note := \"sorry\"\ndef escaped : Char := '\\\"'\n"
                             "def other := \"sorry, an axiom\"\n")], [], None),
    ("a proof by sorry after a character literal of a quote", [
        ("Model.lean", None, "def quote : Char := '\"'\ntheorem @Name@.c : 1 = 2 := by sorry\ndef note := \"x\"\n")],
     ["E-source-sorry"], "Model.lean:2"),
    ("a proof by sorry after a name with a prime and a string", [
        ("Model.lean", None, "def a' := 1\ndef f (n : Nat) (s : String) := s\ndef note := f a'\"'\"\n"
                             "theorem @Name@.c : 1 = 2 := by sorry\n")],
     ["E-source-sorry"], "Model.lean:4"),
    ("a proof by sorry after a string that ends a line with a backslash", [
        ("Model.lean", None, "def note := \"a \\\n  b\"\ntheorem @Name@.c : 1 = 2 := by sorry\n")],
     ["E-source-sorry"], "Model.lean:3"),
    ("an axiom in a fetched package", [(".lake/packages/dep/Dep.lean", None, "axiom Dep.assumed : False\n")], [], None),
    # Files and tools.
    ("no teeth", [sh('python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json c a b\n', "")],
     ["E-claims-teeth"], None),
    ("tested-claims.txt not named", [
        sh('python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json\n', ""),
        sh('python3 "$tc" teeth "$rec" tested-claims.txt out/manifest.json c a b\n', "")],
     ["E-claims-verify", "E-file-unused"], "tested-claims.txt"),
    ("the negative control of the tested claims without their verification", [
        sh('python3 "$tc" verify "$rec" tested-claims.txt out/manifest.json\n', "")],
     ["E-claims-verify"], "tested-claims.py verify"),
    *[(f"{file} not named", [(file, None, "x\n")], ["E-file-unused"], file)
      for file in ("cost.json", "check_vectors.py", "vectors_cpu.rs", "generate-crate.sh", "mutants.py")],
    ("naga not looked for", [sh(SELF, ""), sh(RUST, "")], ["W-tools"], "runs naga"),
    ("rustc not looked for", [sh(SELF, ""), sh(WGSL, "naga out/x.wgsl\n"),
                              sh("for tool in lake python3; do", "for tool in lake naga; do")],
     ["W-tools"], "runs rustc"),
    ("rustc run directly", [sh(SELF, ""), sh(RUST, "rustc --edition=2021 x.rs\n"),
                            sh("for tool in lake python3; do", "for tool in lake naga; do")],
     ["W-tools"], "runs rustc"),
    ("cargo not looked for", [sh(RUST, RUST + "cargo test --locked\n")], ["W-tools"], "runs cargo"),
    ("tools in the loop", [sh(SELF, ""), sh(RUST, RUST + "cargo test\n"),
                           sh("for tool in lake python3; do", "for tool in lake rustc naga cargo; do")],
     [], None),
    ("naga without naga-cli", [("ci.json", "{}", '{"tools": []}')], ["E-ci-tools"], "naga-cli"),
    ("naga-cli without naga", [sh(SELF, ""), sh(WGSL, ""),
                               sh("for tool in lake python3; do", "for tool in lake rustc; do")],
     ["W-ci-tools"], None),
    ("rustc recorded but not pinned", [sh(RUST, RUST + 'python3 "$tc" set "$rec" rustc "$(rustc --version)"\n')],
     ["E-ci-tools"], "rust-toolchain"),
    ("rustc recorded and pinned", [sh(RUST, RUST + 'python3 "$tc" set "$rec" rustc "$(rustc --version)"\n'),
                                   ("ci.json", "{}", '{"tools": ["naga-cli", "rust-toolchain"]}')], [], None),
    # Lake and ci.json.
    ("a required experiment not in ci.json", [("lakefile.toml", LIB, REQUIRE % ("good", '"../good"') + LIB)],
     ["E-ci-deps"], "omits"),
    ("a dependency in ci.json not required", [("ci.json", "{}", '{"lake-dependencies": ["good"]}')],
     ["E-ci-deps"], "not required by the lakefile: good"),
    ("a transitive dependency not in ci.json", [
        ("lakefile.toml", LIB, REQUIRE % ("mid", '"../mid"') + LIB),
        ("ci.json", "{}", '{"lake-dependencies": ["mid"]}')], ["W-ci-deps"], "good"),
    ("a transitive dependency in ci.json", [
        ("lakefile.toml", LIB, REQUIRE % ("mid", '"../mid"') + LIB),
        ("ci.json", "{}", '{"lake-dependencies": ["mid", "good"]}')], [], None),
    ("another package name", [("lakefile.toml", 'name = "@name@"', 'name = "bad_name"')],
     ["W-lake-name"], "`bad_name`"),
    ("an executable outside defaultTargets", [("lakefile.toml", '["@Name@", "generate"]', '["@Name@"]')],
     ["W-lake-default"], "`generate`"),
    ("mathlib at another revision", [("lakefile.toml", LIB, MATHLIB % "v4.0.0"), sh(BUILD, CACHE),
                                     ("ci.json", "{}", '{"timeout-minutes": 60}')], ["E-mathlib-rev"], None),
    ("mathlib without its cache", [("lakefile.toml", LIB, MATHLIB % "v4.19.0"),
                                   ("ci.json", "{}", '{"timeout-minutes": 60}')], ["W-mathlib-cache"], None),
    ("mathlib with the cache of ci.json", [
        ("lakefile.toml", LIB, MATHLIB % "v4.19.0"),
        ("ci.json", "{}", '{"timeout-minutes": 60, "tools": ["naga-cli", "mathlib-cache"]}')], [], None),
    ("mathlib with a short timeout", [("lakefile.toml", LIB, MATHLIB % "v4.19.0"), sh(BUILD, CACHE)],
     ["W-timeout"], "15 minutes"),
    ("no lakefile.toml", [("lakefile.toml", None, None)], ["W-lakefile"], None),
    ("another toolchain", [("lean-toolchain", "v4.19.0", "v4.18.0")], ["E-toolchain"], "v4.18.0"),
    ("no lean-toolchain", [("lean-toolchain", None, None)], ["E-toolchain"], "no lean-toolchain"),
    ("no lake-manifest.json", [("lake-manifest.json", None, None)], ["E-manifest"], None),
    ("another revision in the manifest", [("lake-manifest.json", "aaa", "bbb")], ["E-manifest-rev"], "bbb"),
    ("README without a section", [("README.md", "## Running", "## Notes")], ["W-readme"], "## Running"),
    ("no README", [("README.md", None, None)], ["W-readme"], "no README.md"),
    # Text that leaves the experiment: the forms that name another one, or the root.
    *[(f"not reported in {file}: {content!r}", [(file, None, content + "\n")], [], None) for file, content in REACHES_NAMED],
    # The forms that name none, each with the text that the message shows.
    *[(f"reported in {file}: {content!r}", [(file, None, content + "\n")], ["E-reach"], f"{file}:{line}: `{shown}`" if line else f"{file}: {shown}")
      for file, content, line, shown in REACHES_UNNAMED],
    ("a path of the lakefile inside another experiment", [("lakefile.toml", LIB, REQUIRE % ("part", '"../good/part"') + LIB)],
     ["E-reach"], "lakefile.toml: requires the path '../good/part'"),
    ("a path of the lakefile that is the experiment itself", [("lakefile.toml", LIB, REQUIRE % ("self", '"../bad"') + LIB)],
     ["E-ci-deps", "E-reach"], "lakefile.toml: requires the path '../bad'"),
    ("a path of the lakefile to another experiment, from the root", [
        ("lakefile.toml", LIB, REQUIRE % ("good", '"../../experiments/good"') + LIB)], [], None),
    ("a path of the lakefile to another experiment, through a third", [
        ("lakefile.toml", LIB, REQUIRE % ("mid", '"../good/../mid"') + LIB)], [], None),
    ("one text twice in a file, and two texts", [("tools/run.sh", None, "cd ..\ncd ..\nls ../*/check.sh\n")],
     ["E-reach", "E-reach"], "tools/run.sh:3: `../*`"),
]
# (label, the path under the repository, its content, a text of the error).
ERRORS = [
    ("ci.json that is not JSON", "experiments/good/ci.json", "{", "experiments/good/ci.json: not valid JSON"),
    ("ci.json that is a list", "experiments/good/ci.json", "[]", "ci.json: the top level must be a JSON object"),
    ("ci.json with tools that are no list", "experiments/good/ci.json", '{"tools": 1}', "must be lists"),
    ("a unit without an experiment", "governance/units/good/package.json", "{}",
     'governance/units/good/package.json: a unit must be a JSON object with an "experiment"'),
    ("check.sh that is not UTF-8", "experiments/good/check.sh", b"\xff\xfe", "check.sh: cannot be read"),
    ("lakefile.toml that is not TOML", "experiments/good/lakefile.toml", "name = ", "lakefile.toml: not a"),
    ("lake-manifest.json with other packages", "experiments/good/lake-manifest.json",
     '{"packages": 1}', '"packages" must be a list'),
]


def build(repo, bad_edits, units=("good", "mid", "bad"), moved=()):
    """A repository of the experiments good, mid (which requires good) and bad (edited), with
    the units of `units`, and the units of `moved` marked as moved to an external repository."""
    (repo / "governance").mkdir(parents=True)
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.19.0\n")
    for u in (*units, *moved):
        (repo / "governance" / "units" / u).mkdir(parents=True)
        unit = {"unit": f"{u}/package", "experiment": u}
        if u in moved:
            unit["external"] = {}
        (repo / "governance" / "units" / u / "package.json").write_text(json.dumps(unit))
    mid = [("lakefile.toml", LIB, REQUIRE % ("good", '"../good"') + LIB),
           ("ci.json", "{}", '{"lake-dependencies": ["good"]}')]
    for name, edits in (("good", []), ("mid", mid), ("bad", bad_edits)):
        files = dict(BASE_FILES)
        for file, old, new in edits:
            if old is None:
                files[file] = new
            elif files[file].count(old) != 1:
                raise RuntimeError(f"the edit of {file} does not apply once: {old!r}")
            else:
                files[file] = files[file].replace(old, new)
        d = repo / "experiments" / name
        d.mkdir(parents=True)
        for file, content in files.items():
            if content is not None:
                (d / file).parent.mkdir(parents=True, exist_ok=True)
                (d / file).write_text(content.replace("@name@", name).replace("@Name@", name.capitalize()))


def reach_disagreement(selector, repo, findings, intended):
    """Where E-reach and `read_tree` of scripts/experiments-matrix.py (`selector`) differ on
    `repo`: the experiments that only one of them names, or None. The selector names an
    experiment that it takes to depend on every other one, or whose lakefile.toml requires a
    path that it cannot resolve."""
    lint_names = {name for code, name, _ in findings + intended if code == "E-reach"}
    tree = selector.read_tree(repo)
    selector_names = set(tree.wide) | {
        doubt.split("/")[1] for doubt in (tree.doubt or "").split("; ")
        if re.match(r"experiments/[^/]+/lakefile\.toml requires the path ", doubt)}
    return sorted(lint_names ^ selector_names) or None


class Sink:
    def __init__(self):
        self.text = ""

    def write(self, text):
        self.text += text


def self_test():
    global SCRIPTS  # Its last cases point it at a directory of their own.
    failures = []
    selector = sibling_script(SCRIPTS / "experiments-matrix.py")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for index, (label, edits, codes, text) in enumerate(CASES):
            repo = tmp / f"case-{index}"
            build(repo, edits)
            _, findings, intended = lint(repo, {})
            differ = reach_disagreement(selector, repo, findings, intended)
            if differ:
                failures.append(f"{label}: E-reach and read_tree of experiments-matrix.py differ on {differ}")
            got = sorted((code, name) for code, name, _ in findings)
            if got != sorted((code, "bad") for code in codes) or intended:
                failures.append(f"{label}: the findings are {findings}, the case names {codes}")
            elif text is not None and not any(text in message for _, _, message in findings):
                failures.append(f"{label}: no message contains {text!r}: {findings}")

        # ALLOWED: an entry moves its finding to the intended ones with the reason, and an
        # entry that matches nothing is reported, also for an experiment that is gone.
        repo = tmp / "allowed"
        build(repo, [sh(NODECIDE, ""), sh("trap on_exit EXIT\n", ""), ("README.md", None, None)],
              units=("good", "gone"))
        allowed = {("W-readme", "bad"): "the reason", ("W-nodecide", "bad"): "the reason",
                   ("W-block", "good"): "stale",
                   ("W-mem", "gone"): "stale"}
        rows, findings, intended = lint(repo, allowed)
        want = [("E-unit", "gone"), ("W-block", "bad"), ("X-stale", "gone"), ("X-stale", "good")]
        if [(code, name) for code, name, _ in findings] != want:
            failures.append(f"ALLOWED: the findings are {findings}, expected {want} in this order")
        if [(c, n) for c, n, _ in intended] != [("W-nodecide", "bad"), ("W-readme", "bad")] or not all(
                m.endswith("[the reason]") for _, _, m in intended):
            failures.append(f"ALLOWED: the intended findings are {intended}")
        report = render(rows, findings, intended)
        listed = [line.split(":")[0] for line in report.splitlines() if re.match(r"^[EWX]-", line)]
        if listed != ["E-unit gone", "W-block bad", "X-stale gone", "X-stale good", "W-nodecide bad",
                      "W-readme bad"]:
            failures.append(f"ALLOWED: the report lists {listed}")
        for text in ("experiments with a check.sh: 3", "trap 2/3", "nodecide 2/3", HOW_TO_ALLOW,
                     "findings: 4 (1 inconsistencies (E), 1 blocks or conventions that other "
                     "experiments have (W), 2 stale entries of ALLOWED (X)); intended: 2",
                     "bad  x x x x . x x x x x . . x x x . . x x x . x x . . . . . x  2/2   4G     base"):
            if text not in report:
                failures.append(f"ALLOWED: the report does not contain {text!r}")

        # E-unit of a unit moved to an external research repository: its experiment gone is
        # no finding (elsewhere), its experiment still under experiments/ is one (good).
        repo = tmp / "moved"
        build(repo, [], units=("mid", "bad"), moved=("good", "elsewhere"))
        _, findings, intended = lint(repo, {})
        if [(c, n) for c, n, _ in findings] != [("E-unit", "good")] or intended \
                or "moved to an external research repository" not in findings[0][2]:
            failures.append(f"moved units: the findings are {findings}, expected one E-unit of good")

        # E-reach: an entry of ALLOWED excuses every file of its experiment; a directory
        # without a check.sh is read too, under its name; a symbolic link is reported, not
        # followed, also one to a directory.
        repo = tmp / "reach"
        build(repo, [("run.sh", None, "cd ..\n"), ("tools/run.py", None, "import os\nup = os.pardir\n")])
        for path, content in (("experiments/data/run.sh", 'ls "$root/experiments"\n'),
                              ("experiments/data/records/a.json", "{}\n")):
            (repo / path).parent.mkdir(parents=True, exist_ok=True)
            (repo / path).write_text(content)
        os.symlink("../good/check.sh", repo / "experiments" / "good" / "same.sh")
        os.symlink("../good", repo / "experiments" / "mid" / "linked")
        _, findings, intended = lint(repo, {("E-reach", "bad"): "the reason"})
        want = [("E-reach", "data", "run.sh:1: `/experiments`"), ("E-reach", "good", "same.sh is a symbolic link"),
                ("E-reach", "mid", "linked is a symbolic link")]
        if [(c, n) for c, n, _ in findings] != [(c, n) for c, n, _ in want] or not all(
                w[2] in f[2] for w, f in zip(want, findings)):
            failures.append(f"E-reach: the findings are {findings}, expected {want}")
        if [(c, n, m.split(":")[0]) for c, n, m in intended] != [("E-reach", "bad", "run.sh"), ("E-reach", "bad", "tools/run.py")]:
            failures.append(f"E-reach: the intended findings are {intended}")
        differ = reach_disagreement(selector, repo, findings, intended)
        if differ:
            failures.append(f"E-reach: it and read_tree of experiments-matrix.py differ on {differ}")
        if run(["lint", "--strict", str(repo)], {("E-reach", "bad"): "the reason"}, Sink(), Sink()) != 1:
            failures.append("E-reach: --strict does not fail on it")

        # The shared packages: an axiom or a sorry in their sources, under the directory's name.
        shared = tmp / "shared"
        build(shared, [])
        for path, content in (("Evidentc/Ir.lean", "axiom Evidentc.assumed : False\n"),
                              ("std/EvidentStd/Law.lean", "theorem EvidentStd.law : 1 = 1 := by\n  sorry\n"),
                              ("Evidentc.lean", "import Evidentc.Ir\n")):
            (shared / path).parent.mkdir(parents=True, exist_ok=True)
            (shared / path).write_text(content)
        want = [("E-source-axiom", "Evidentc", "Evidentc/Ir.lean:1"), ("E-source-sorry", "std", "std/EvidentStd/Law.lean:2")]
        _, findings, _ = lint(shared, {})
        if [(c, n) for c, n, _ in findings] != [(c, n) for c, n, _ in want] or not all(
                w[2] in f[2] for w, f in zip(want, findings)):
            failures.append(f"shared packages: the findings are {findings}, expected {want}")

        # The command line: exit codes, --strict, and one line per unreadable input.
        out, err = Sink(), Sink()
        for args, code in (([], 0), (["--strict"], 1), (["--bogus"], 2), (["a", "b"], 2)):
            got = run(["lint", *args, str(repo)], allowed, out, err)
            if got != code:
                failures.append(f"arguments {args}: exit code {got}, expected {code}")
        clean = tmp / "case-0"
        if run(["lint", "--strict", str(clean)], {}, out, err) != 0:
            failures.append("--strict fails on a repository without findings")
        build(tmp / "warn", [sh(NODECIDE, "")])
        if run(["lint", "--strict", str(tmp / "warn")], {("W-none", "bad"): "stale"}, out, err) != 0:
            failures.append("--strict fails on W and X findings")
        (tmp / "empty" / "experiments").mkdir(parents=True)
        for index, (label, path, content, text) in enumerate(
                ERRORS + [("no experiment", None, None, "no experiments/*/check.sh found")]):
            repo = tmp / f"error-{index}" if path else tmp / "empty"
            if path:
                build(repo, [])
                (repo / path).write_bytes(content if isinstance(content, bytes) else content.encode())
            out, err = Sink(), Sink()
            try:
                code = run(["lint", str(repo)], {}, out, err)
            except Exception as error:  # A traceback is what this case forbids.
                failures.append(f"{label}: {type(error).__name__}: {error}")
                continue
            lines = err.text.splitlines()
            if code != 1 or out.text or len(lines) != 1 or not lines[0].startswith("error: ") \
                    or text not in lines[0]:
                failures.append(f"{label}: exit code {code}, stderr {err.text!r}, stdout {out.text!r}")

        # A tested-claims.py that is missing or fails to load is an error that names it, not
        # a check of tested-claims.txt that is skipped.
        scripts = SCRIPTS
        for label, content in (("missing tested-claims.py", None),
                               ("tested-claims.py that raises", "raise RuntimeError('broken')\n"),
                               ("tested-claims.py that exits", "raise SystemExit(3)\n"),
                               ("tested-claims.py without parse_rules", "x = 1\n")):
            SCRIPTS = tmp / label.replace(" ", "-")
            SCRIPTS.mkdir()
            if content is not None:
                (SCRIPTS / "tested-claims.py").write_text(content)
            out, err = Sink(), Sink()
            try:
                code = run(["lint", str(tmp / "case-0")], {}, out, err)
            except BaseException as error:  # A traceback is what this case forbids.
                code, err.text = None, f"{type(error).__name__}: {error}"
            finally:
                SCRIPTS = scripts
            lines = err.text.splitlines()
            if code != 1 or out.text or len(lines) != 1 or not lines[0].startswith("error: ") \
                    or "tested-claims.py: cannot be loaded" not in lines[0]:
                failures.append(f"{label}: exit code {code}, stderr {err.text!r}, stdout {out.text!r}")
    for failure in failures:
        print(f"FAILED: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"lint-experiments self-test: ok ({len(CASES)} cases, {len(ERRORS) + 1} errors)")
    return 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        sys.exit(self_test())
    sys.exit(run(sys.argv, ALLOWED))

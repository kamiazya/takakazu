#!/usr/bin/env python3
"""Check the import boundary of the shared libraries, and that their root modules import
every module.

Usage: boundary.py check ROOT
       boundary.py self-test

`check` reads the Lean sources of evidentc (ROOT/Evidentc.lean, ROOT/Evidentc/) and of
evident-std (ROOT/std/EvidentStd.lean, ROOT/std/EvidentStd/) and fails when:

  * a module imports something outside what its library may depend on: evident-std depends
    on Lean core only (Init, Std, Lean and its own modules), evidentc on Lean core and
    evident-std;
  * a module file is not imported by its library's root module, so that `lake build` of the
    library would not build or check it;
  * the root module imports a module that has no file;
  * a lakefile.toml requires a package other than the library's dependencies: evident-std
    requires none, evidentc requires evident-std only.

Prints one line for each problem on standard error and exits with code 1, or prints a summary
and exits with code 0. Exit code 2: wrong usage.

`self-test` runs the check on trees held in this file, and fails unless each is accepted or
rejected for the stated reason.
"""
import pathlib
import re
import sys
import tempfile

CORE = ("Init", "Std", "Lean")
# library root module -> (source directory relative to ROOT, roots it may import, packages
# its lakefile.toml may require)
LIBRARIES = {
    "EvidentStd": ("std", CORE + ("EvidentStd",), ()),
    "Evidentc": (".", CORE + ("EvidentStd", "Evidentc"), ("evident-std",)),
}
REQUIRE = re.compile(r'^\[\[require\]\]\s*\n\s*name\s*=\s*"([^"]+)"', re.M)
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(\S+)$")


def imports(text):
    """The modules that a Lean source imports. Imports come before any command, after blank
    lines, line comments, block comments (`/- ... -/`, also doc comments) and `module`; a
    comment after an import on the same line is ignored. Reading stops at the first command,
    since Lean accepts no import after one."""
    found = []
    depth = 0
    for line in text.splitlines():
        rest = line
        # Drop block comments, which may span lines and nest.
        kept = ""
        i = 0
        while i < len(rest):
            if rest.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and rest.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if not depth:
                    kept += rest[i]
                i += 1
        stripped = kept.split("--", 1)[0].strip()
        if not stripped or stripped == "module":
            continue
        match = IMPORT.match(stripped)
        if not match:
            break
        found.append(match.group(1))
    return found


def problems(root):
    root = pathlib.Path(root)
    found = []
    for library, (directory, allowed, packages) in LIBRARIES.items():
        base = root / directory
        lakefile = base / "lakefile.toml"
        if not lakefile.is_file():
            found.append(f"{library}: no {lakefile.relative_to(root)}")
        else:
            text = lakefile.read_text(encoding="utf-8")
            required = REQUIRE.findall(text)
            if text.count("[[require]]") != len(required):
                found.append(f"{lakefile.relative_to(root)}: a [[require]] whose first line is not its name")
            for package in required:
                if package not in packages:
                    found.append(f"{lakefile.relative_to(root)}: requires {package}, outside {library}'s "
                                 f"dependencies ({', '.join(packages) or 'none'})")
        main = base / f"{library}.lean"
        if not main.is_file():
            found.append(f"{library}: no root module {main.relative_to(root)}")
            continue
        files = sorted((base / library).rglob("*.lean"))
        modules = {".".join(f.relative_to(base).with_suffix("").parts): f for f in files}
        for path in [main, *files]:
            for imported in imports(path.read_text(encoding="utf-8")):
                if imported.split(".")[0] not in allowed:
                    found.append(f"{path.relative_to(root)}: imports {imported}, outside {library}'s "
                                 f"dependencies ({', '.join(allowed)})")
        listed = set(imports(main.read_text(encoding="utf-8")))
        for module in sorted(set(modules) - listed):
            found.append(f"{library}: {module} is not imported by {main.relative_to(root)}")
        for module in sorted(m for m in listed - set(modules) if m.split(".")[0] == library):
            found.append(f"{library}: {main.relative_to(root)} imports {module}, which has no file")
    return found


def check(root):
    found = problems(root)
    for line in found:
        print(line, file=sys.stderr)
    if found:
        return 1
    print("boundary: every module of EvidentStd and Evidentc is imported by its root module and "
          "imports only what its library may depend on")
    return 0


GOOD = {
    "std/lakefile.toml": 'name = "evident-std"\n',
    "lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident-std"\npath = "std"\n',
    "std/EvidentStd.lean": "import EvidentStd.A\n",
    "std/EvidentStd/A.lean": "-- comment\nimport Std.Data\n\ndef a := 1\nimport Nope\n",
    "Evidentc.lean": "import Evidentc.B\n",
    "Evidentc/B.lean": "module\nimport EvidentStd.A\nimport Lean.Data.Json\n",
}
CASES = [
    ("a good tree", {}, []),
    ("std imports evidentc", {"std/EvidentStd/A.lean": "import Evidentc.B\n"}, ["imports Evidentc.B"]),
    ("evidentc imports mathlib", {"Evidentc/B.lean": "import Mathlib.Data.Real.Basic\n"},
     ["imports Mathlib.Data.Real.Basic"]),
    ("a module not imported by the root", {"Evidentc/C.lean": "def c := 1\n"},
     ["Evidentc.C is not imported"]),
    ("the root imports a missing module", {"Evidentc.lean": "import Evidentc.B\nimport Evidentc.Gone\n"},
     ["Evidentc.Gone, which has no file"]),
    ("no root module", {"Evidentc.lean": None}, ["no root module"]),
    ("an import after a block comment", {"std/EvidentStd/A.lean": "/- licence\n   text -/\nimport Evidentc.B\n"},
     ["imports Evidentc.B"]),
    ("an import with a comment after it", {"std/EvidentStd/A.lean": "import Evidentc.B -- why\n"},
     ["imports Evidentc.B"]),
    ("a public import", {"std/EvidentStd/A.lean": "module\npublic import Evidentc.B\n"},
     ["imports Evidentc.B"]),
    ("an import after a doc comment of the module", {"Evidentc/B.lean": "/-! doc /- nested -/ -/\nimport Mathlib.X\n"},
     ["imports Mathlib.X"]),
    ("std requires a package", {"std/lakefile.toml": '[[require]]\nname = "batteries"\n'},
     ["requires batteries"]),
    ("evidentc requires mathlib", {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident-std"\n'
                                   '[[require]]\nname = "mathlib"\n'}, ["requires mathlib"]),
    ("a require written otherwise", {"lakefile.toml": '[[require]]\npath = "std"\nname = "evident-std"\n'},
     ["whose first line is not its name"]),
]


def self_test():
    failed = 0
    for what, change, want in CASES:
        with tempfile.TemporaryDirectory() as tmp:
            tree = {**GOOD, **change}
            for name, text in tree.items():
                if text is None:
                    continue
                path = pathlib.Path(tmp, name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            got = problems(tmp)
        ok = (not want and not got) or (want and len(got) == len(want)
                                         and all(any(w in g for g in got) for w in want))
        print(f"{'ok' if ok else 'FAIL'}: {what}: {got}")
        failed += not ok
    if failed:
        print(f"self-test: {failed} case(s) failed", file=sys.stderr)
        return 1
    print(f"self-test: {len(CASES)} cases passed")
    return 0


def main(argv):
    if len(argv) == 2 and argv[1] == "self-test":
        return self_test()
    if len(argv) == 3 and argv[1] == "check":
        return check(argv[2])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))

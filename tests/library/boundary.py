#!/usr/bin/env python3
"""Check the import boundary of the shared libraries, and that every module is built: the roots
of Evident and EvidentStd import every module, and Evidentc's globs select its submodules.

Usage: boundary.py check ROOT
       boundary.py modules ROOT
       boundary.py built ROOT
       boundary.py self-test

`check` reads the Lean sources of evidentc (ROOT/Evidentc.lean, ROOT/Evidentc/) and of the
two libraries of the package evident: Evident (ROOT/std/Evident.lean, ROOT/std/Evident/)
and EvidentStd (ROOT/std/EvidentStd.lean, ROOT/std/EvidentStd/, deprecated aliases only). It
fails when:

  * a module imports something outside what its library may depend on: Evident depends on
    Lean core only (Init, Std, Lean and its own modules), EvidentStd on Lean core and
    Evident, evidentc on Lean core and Evident (not on the deprecated EvidentStd);
  * an implementation module of Evident (`Evident.<Area>.<...>`, three components or more)
    imports an entry module (`Evident.<Name>`, two components) or the root module `Evident`:
    entry modules import implementation modules, never the reverse;
  * an entry module of Evident imports another entry module or the root module;
  * a module file is not imported by its library's root module, so that `lake build` of the
    library would not build or check it. For a library of RELAXED (Evidentc), a module that a
    glob of the library in lakefile.toml builds (`globs = ["<Library>", "<Library>.+"]`) need
    not be imported by the root module. A glob decides what is built, not what the root module
    exports: `import <Library>` gives only the modules the root module imports;
  * the root module imports a module that has no file;
  * a module file, or a directory above it in the library, has a name that is not a plain Lean
    name (NAME): Lake builds `Foo.Bar.lean` as the module «Foo.Bar», which `modules` would
    print as Foo.Bar;
  * the directory of a library, or anything under it, is a symbolic link: Lake follows it and
    builds the modules behind it, and this check and `modules` do not read a linked directory;
  * the `globs` of a library is empty: Lake then builds nothing, and `lake build` still succeeds;
  * a lakefile.toml requires a package other than the library's dependencies: evident
    requires none, evidentc requires evident only.

`modules` prints, one per line, every module of the three libraries found from their files (the
root module and every file under its directory): the one list from which check.sh builds the
imports of the axiom listing, so a module is listed whether or not a root module imports it.
`built` fails unless `lake build` left a .olean for each of those modules (Evident and
EvidentStd under std/.lake, Evidentc under .lake): that what the boundary and the axiom listing
count as the library is what Lake built.

Prints one line for each problem on standard error and exits with code 1, or prints a summary
and exits with code 0. Exit code 2: wrong usage.

`self-test` runs the check on trees held in this file, and fails unless each is accepted or
rejected for the stated reason.
"""
import pathlib
import re
import sys
import tempfile
import tomllib

CORE = ("Init", "Std", "Lean")
# library root module -> (source directory relative to ROOT, roots it may import, packages
# its lakefile.toml may require)
LIBRARIES = {
    "Evident": ("std", CORE + ("Evident",), ()),
    "EvidentStd": ("std", CORE + ("Evident", "EvidentStd"), ()),
    "Evidentc": (".", CORE + ("Evident", "Evidentc"), ("evident",)),
}
# The libraries whose modules may be built by a glob instead of an import of the root module.
# Only Evidentc: the axiom listing imports every module of all three libraries, but the
# relaxed rule is enabled where the regression test (discovery-test.sh) exercises it.
RELAXED = ("Evidentc",)
# The library whose implementation modules may not import its entry modules.
LAYERED = "Evident"
REQUIRE = re.compile(r'^\[\[require\]\]\s*\n\s*name\s*=\s*"([^"]+)"', re.M)
# One component of a module name that needs no «» in an import. Narrower than Lean on purpose:
# Lean also accepts `!`, `?` and some characters outside ASCII.
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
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


def module_files(base, library):
    """The module files under the directory of `library`, in order."""
    return sorted(f for f in (base / library).rglob("*.lean") if f.is_file())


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
                    found.append(f"{lakefile.relative_to(root)}: requires {package}, outside the "
                                 f"dependencies of its package ({', '.join(packages) or 'none'})")
        main = base / f"{library}.lean"
        if not main.is_file():
            found.append(f"{library}: no root module {main.relative_to(root)}")
            continue
        for link in sorted(p for p in [base / library, *(base / library).rglob("*")] if p.is_symlink()):
            found.append(f"{link.relative_to(root)}: a symbolic link in a library, which "
                         f"Lake follows; use a real file or directory")
        files = module_files(base, library)
        modules = {}
        for f in files:
            parts = f.relative_to(base).with_suffix("").parts
            odd = [part for part in parts if not NAME.fullmatch(part)]
            if odd:
                found.append(f"{f.relative_to(root)}: {odd[0]!r} is not a plain Lean name (an ASCII "
                             f"letter or _, then ASCII letters, digits, _ and '); rename the file or directory")
            else:
                modules[".".join(parts)] = f
        for path in [main, *files]:
            for imported in imports(path.read_text(encoding="utf-8")):
                if imported.split(".")[0] not in allowed:
                    found.append(f"{path.relative_to(root)}: imports {imported}, outside {library}'s "
                                 f"dependencies ({', '.join(allowed)})")
        if library == LAYERED:
            for module, path in modules.items():
                kind = "an implementation module" if len(module.split(".")) >= 3 else "an entry module"
                for imported in imports(path.read_text(encoding="utf-8")):
                    parts = imported.split(".")
                    if parts[0] == library and len(parts) <= 2:
                        found.append(f"{path.relative_to(root)}: {kind}, {module}, imports "
                                     f"{imported}, an entry module or the root")
        listed = set(imports(main.read_text(encoding="utf-8")))
        globs = set()
        if lakefile.is_file():
            try:
                config = tomllib.loads(lakefile.read_text(encoding="utf-8"))
            except tomllib.TOMLDecodeError as e:
                config = {}
                found.append(f"{lakefile.relative_to(root)}: not TOML: {e}")
            # Only the [[lean_lib]] of this library: another library of the same package (std
            # has Evident and EvidentStd) does not build this library's modules.
            for lib in config.get("lean_lib", []):
                if not isinstance(lib, dict) or lib.get("name") != library or "globs" not in lib:
                    continue
                value = lib["globs"]
                allowed_globs = {library, f"{library}.+", f"{library}.*"}
                if not isinstance(value, list) or not all(isinstance(g, str) for g in value):
                    found.append(f"{lakefile.relative_to(root)}: globs of {library} is "
                                 f"{value!r}; expected a list of strings")
                    continue
                if not value:
                    found.append(f"{lakefile.relative_to(root)}: globs of {library} is empty, so "
                                 f"lake build builds none of its modules")
                for g in value:
                    if g not in allowed_globs:
                        found.append(f"{lakefile.relative_to(root)}: glob {g!r} of {library}; "
                                     f"expected only {', '.join(sorted(allowed_globs))}")
                globs |= set(value)
        # `<Library>.+` builds every module under the library's directory (Lake's submodule glob).
        built = set(modules) if library in RELAXED and globs & {f"{library}.+", f"{library}.*"} \
            else set()
        for module in sorted(set(modules) - listed - built):
            found.append(f"{library}: {module} is not imported by {main.relative_to(root)} "
                         f"and not built by a glob of {library}")
        for module in sorted(m for m in listed - set(modules) if m.split(".")[0] == library):
            found.append(f"{library}: {main.relative_to(root)} imports {module}, which has no file")
    # The libraries Evident and EvidentStd share std/lakefile.toml, so a problem of it is found
    # twice.
    return list(dict.fromkeys(found))


def library_modules(root):
    """library -> (its package directory, its modules from files, the root module first)."""
    root = pathlib.Path(root)
    found = {}
    for library, (directory, _, _) in LIBRARIES.items():
        base = root / directory
        files = module_files(base, library)
        found[library] = (base, [library] + sorted(
            ".".join(f.relative_to(base).with_suffix("").parts) for f in files))
    return found


def modules(root):
    for _, names in library_modules(root).values():
        for name in names:
            print(name)
    return 0


def built(root):
    missing = []
    count = 0
    for library, (base, names) in library_modules(root).items():
        for name in names:
            count += 1
            olean = base / ".lake/build/lib/lean" / (name.replace(".", "/") + ".olean")
            if not olean.is_file():
                missing.append(f"{library}: lake build left no {olean.relative_to(root)} for {name}")
    for line in missing:
        print(line, file=sys.stderr)
    if missing:
        return 1
    print(f"built: lake build left a .olean for each of the {count} modules of the three libraries")
    return 0


def check(root):
    found = problems(root)
    for line in found:
        print(line, file=sys.stderr)
    if found:
        return 1
    print("boundary: every module of Evident, EvidentStd and Evidentc is imported by its root module "
          "or built by a glob of its library, "
          "and imports only what its library may depend on; no implementation module of Evident "
          "imports an entry module, and no entry module imports another")
    return 0


GOOD = {
    "std/lakefile.toml": 'name = "evident"\n',
    "lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n',
    "std/Evident.lean": "import Evident.A\nimport Evident.Area.Impl\nimport Evident.Area.Base\n",
    "std/Evident/A.lean": "-- comment\nimport Evident.Area.Impl\nimport Std.Data\n\ndef a := 1\nimport Nope\n",
    "std/Evident/Area/Impl.lean": "import Evident.Area.Base\n",
    "std/Evident/Area/Base.lean": "def b := 1\n",
    "std/EvidentStd.lean": "import EvidentStd.A\n",
    "std/EvidentStd/A.lean": "import Evident.Area.Impl\n",
    "Evidentc.lean": "import Evidentc.B\n",
    "Evidentc/B.lean": "module\nimport Evident.A\nimport Lean.Data.Json\n",
}
CASES = [
    ("a good tree", {}, []),
    ("std imports evidentc", {"std/EvidentStd/A.lean": "import Evidentc.B\n"}, ["imports Evidentc.B"]),
    ("Evident imports evidentc", {"std/Evident/Area/Base.lean": "import Evidentc.B\n"}, ["imports Evidentc.B"]),
    ("Evident imports the deprecated EvidentStd", {"std/Evident/A.lean": "import EvidentStd.A\n"},
     ["imports EvidentStd.A"]),
    ("an implementation module imports an entry module", {"std/Evident/Area/Base.lean": "import Evident.A\n"},
     ["imports Evident.A, an entry module"]),
    ("an implementation module imports the root", {"std/Evident/Area/Base.lean": "import Evident\n"},
     ["imports Evident, an entry module or the root"]),
    ("an entry module imports another", {"std/Evident/A.lean": "import Evident.B\n", "std/Evident/B.lean": "def b := 1\n",
     "std/Evident.lean": "import Evident.A\nimport Evident.B\nimport Evident.Area.Impl\nimport Evident.Area.Base\n"},
     ["an entry module, Evident.A, imports Evident.B"]),
    ("evidentc imports the deprecated EvidentStd", {"Evidentc/B.lean": "import EvidentStd.A\n"},
     ["imports EvidentStd.A"]),
    ("evidentc imports mathlib", {"Evidentc/B.lean": "import Mathlib.Data.Real.Basic\n"},
     ["imports Mathlib.Data.Real.Basic"]),
    ("a module not imported by the root", {"Evidentc/C.lean": "def c := 1\n"},
     ["Evidentc.C is not imported"]),
    ("a module built by the glob of evidentc, not imported by the root",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\n'
                       'name = "Evidentc"\nglobs = ["Evidentc", "Evidentc.+"]\n',
      "Evidentc/C.lean": "def c := 1\n"}, []),
    ("a glob of Evident does not exempt its modules: the relaxed rule is Evidentc's only",
     {"std/lakefile.toml": 'name = "evident"\n\n[[lean_lib]]\nname = "Evident"\nglobs = ["Evident", "Evident.+"]\n',
      "std/Evident/C.lean": "def c := 1\n"}, ["Evident.C is not imported"]),
    ("a glob of the root module alone does not build the others",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\n'
                       'name = "Evidentc"\nglobs = ["Evidentc"]\n',
      "Evidentc/C.lean": "def c := 1\n"}, ["Evidentc.C is not imported"]),
    ("the glob of another library of the package does not build this one's modules",
     {"std/lakefile.toml": 'name = "evident"\n\n[[lean_lib]]\nname = "Evident"\n\n'
                           '[[lean_lib]]\nname = "EvidentStd"\nglobs = ["EvidentStd", "EvidentStd.+"]\n',
      "std/Evident/C.lean": "def c := 1\n"}, ["Evident.C is not imported"]),
    ("a glob of evidentc that names another library",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\nname = "Evidentc"\nglobs = ["Evidentc", "Evident.+"]\n',
      "Evidentc/C.lean": "def c := 1\n"}, ["glob 'Evident.+' of Evidentc", "Evidentc.C is not imported"]),
    ("globs that is a string",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\nname = "Evidentc"\nglobs = "Evidentc.+"\n'}, ["expected a list of strings"]),
    ("globs with a value that is not a string",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\nname = "Evidentc"\nglobs = ["Evidentc", 1]\n'}, ["expected a list of strings"]),
    ("a lakefile that is not TOML", {"lakefile.toml": 'name = "evidentc\n'}, ["not TOML"]),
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
    ("evidentc requires mathlib", {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\n'
                                   '[[require]]\nname = "mathlib"\n'}, ["requires mathlib"]),
    ("a file name with a dot", {"Evidentc/Foo.Bar.lean": "def c := 1\n"},
     ["Evidentc/Foo.Bar.lean: 'Foo.Bar' is not a plain Lean name"]),
    ("a file name with a dot, beside the file whose module name it would share",
     {"Evidentc.lean": "import Evidentc.B\nimport Evidentc.Foo.Bar\n",
      "Evidentc/Foo.Bar.lean": "def c := 1\n", "Evidentc/Foo/Bar.lean": "def d := 1\n"},
     ["Evidentc/Foo.Bar.lean: 'Foo.Bar' is not a plain Lean name"]),
    ("a directory with a hyphen, in a library built by a glob",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\n'
                       'name = "Evidentc"\nglobs = ["Evidentc", "Evidentc.+"]\n',
      "Evidentc/my-dir/X.lean": "def c := 1\n"}, ["Evidentc/my-dir/X.lean: 'my-dir' is not a plain Lean name"]),
    ("a file name that starts with a digit", {"std/Evident/1X.lean": "def c := 1\n"},
     ["std/Evident/1X.lean: '1X' is not a plain Lean name"]),
    ("a letter outside ASCII, which Lean accepts and this check does not",
     {"Evidentc/\u03b1.lean": "def c := 1\n"}, ["is not a plain Lean name (an ASCII letter"]),
    ("a digit outside ASCII", {"Evidentc/A\u2081.lean": "def c := 1\n"}, ["is not a plain Lean name"]),
    ("a file name with a prime", {"Evidentc.lean": "import Evidentc.B\nimport Evidentc.B'\n",
                                  "Evidentc/B'.lean": "def c := 1\n"}, []),
    ("a linked directory, in a library built by a glob",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\n'
                       'name = "Evidentc"\nglobs = ["Evidentc", "Evidentc.+"]\n',
      "elsewhere/X.lean": "import Mathlib\n", "Evidentc/Linked": pathlib.Path("../elsewhere")},
     ["Evidentc/Linked: a symbolic link in a library"]),
    ("a linked directory further down", {"Evidentc/A/Linked": pathlib.Path("../../elsewhere"),
                                         "elsewhere/X.lean": "import Mathlib\n"},
     ["Evidentc/A/Linked: a symbolic link in a library"]),
    ("the directory of a library is a link",
     {"std/EvidentStd/A.lean": None, "std/EvidentStd.lean": "import EvidentStd.X\n", "std/EvidentStd": pathlib.Path("../elsewhere"),
      "elsewhere/X.lean": "def x := 1\n"}, ["std/EvidentStd: a symbolic link in a library"]),
    ("a link to a file that does not exist", {"Evidentc/Gone.lean": pathlib.Path("nowhere.lean")},
     ["Evidentc/Gone.lean: a symbolic link in a library"]),
    ("empty globs, which build nothing",
     {"lakefile.toml": 'name = "evidentc"\n[[require]]\nname = "evident"\npath = "std"\n\n[[lean_lib]]\nname = "Evidentc"\nglobs = []\n'},
     ["globs of Evidentc is empty"]),
    ("a require written otherwise", {"lakefile.toml": '[[require]]\npath = "std"\nname = "evident"\n'},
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
                if isinstance(text, pathlib.Path):
                    path.symlink_to(text)
                else:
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
    if len(argv) == 3 and argv[1] in ("check", "modules", "built"):
        return {"check": check, "modules": modules, "built": built}[argv[1]](argv[2])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))

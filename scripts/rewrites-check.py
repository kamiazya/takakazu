#!/usr/bin/env python3
"""Compare the rewrites that a manifest records with the declarations in the emitted code.

Generators that lower a `u32` program after the rewrites of Evidentc/Ir/Rewrite.lean
(`Evidentc.Ir.ArrayProgram.rewrite`, `Evidentc.Ir.Program.rewrite`), an `f32` program after
those of Evidentc/Ir/F32Rewrite.lean (`Evidentc.Ir.F32Program.rewrite`, which folds nothing),
or an indexed program after those of Evidentc/Ir/IndexedRewrite.lean
(`Evidentc.Ir.IndexedProgram.rewrite`, whose names may be declared in a loop body),
record what they applied in the member `rewrites` of the manifest: for each rewritten function, the number of folded
operations (`fold_constants`), the number of shared subexpressions (`share_subexpression`)
and the names bound to them (`bound`, such as `cse_0`, `cse_1`, ..., in the order in which the
rewritten program declares them), and, for a `u32` function where Horner's form was kept, the
number of polynomials written in it (`horner`).

Usage: rewrites-check.py MANIFEST RUST WGSL

Fails (exit code 1) unless, for every function of the member `rewrites`,
`share_subexpression` is the length of `bound`, and the names that the function declares with
the prefix `cse_` (`let cse_N = ...;` in Rust and in WGSL) are `bound`, in that order, in both
the emitted Rust and the emitted WGSL; and unless no other function of either file declares
such a name. When the record matches, it runs negative controls: for each recorded function,
the record with one more shared subexpression (and one more bound name) must fail, and so
must, where a function binds two or more names, the record with its first two names
exchanged.

What it does not check: `fold_constants` leaves no trace in the text (a folded operation is a
literal), so the number is not compared with anything here, and neither is `horner`; that the rewrites keep the value
of the program is a theorem (`Evidentc.Ir.ArrayProgram.rewrite_eval`), not something this
script observes.
"""
import copy
import json
import re
import sys

DECL = re.compile(r"\blet (cse_[0-9]+)\b")
FN = re.compile(r"^(?:pub )?fn ([a-z_0-9]+)\(", re.M)


def functions(text):
    """Map each function name to its text, from its `fn` line to the next `fn` line."""
    starts = [(m.start(), m.group(1)) for m in FN.finditer(text)]
    found = {}
    for i, (start, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        found[name] = text[start:end]
    return found


def failures(record, texts):
    """The reasons why the record differs from the declarations in the texts."""
    found = []
    for lang, text in texts:
        fns = functions(text)
        for name, body in fns.items():
            declared = DECL.findall(body)
            entry = record.get(name)
            if entry is None:
                if declared:
                    found.append(f"{lang}: {name} declares {declared} but the manifest records no rewrite of it")
                continue
            if declared != entry["bound"]:
                found.append(f"{lang}: {name} declares {declared}, the manifest records {entry['bound']}")
        for name in record:
            if name not in fns:
                found.append(f"{lang}: the manifest records rewrites of {name}, which is not in the file")
    for name, entry in record.items():
        if entry["share_subexpression"] != len(entry["bound"]):
            found.append(f"{name}: share_subexpression is {entry['share_subexpression']}, "
                         f"but {len(entry['bound'])} names are bound")
    return found


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    manifest_path, rust_path, wgsl_path = argv
    with open(manifest_path, encoding="utf-8") as f:
        member = json.load(f)["rewrites"]
    record = {k: v for k, v in member.items() if k != "note"}
    if not record:
        print(f"rewrites-check: {manifest_path} records no rewritten function", file=sys.stderr)
        return 1
    texts = []
    for lang, path in (("rust", rust_path), ("wgsl", wgsl_path)):
        with open(path, encoding="utf-8") as f:
            texts.append((lang, f.read()))

    # The record is compared first: the negative controls below edit one function's record
    # and expect exactly its two mismatches, which holds only when the rest of it matches.
    found = failures(record, texts)
    for f in found:
        print(f"rewrites-check: {f}", file=sys.stderr)
    if found:
        return 1

    # Negative control, for every recorded function: one more shared subexpression in its
    # record must be detected, in the count and in both texts.
    # The added name is one that neither file declares.
    used = [int(n[4:]) for _, text in texts for n in DECL.findall(text)]
    used += [int(n[4:]) for e in record.values() for n in e["bound"] if re.fullmatch(r"cse_[0-9]+", n)]
    for name in record:
        edited = copy.deepcopy(record)
        edited[name]["share_subexpression"] += 1
        edited[name]["bound"].append(f"cse_{max(used, default=-1) + 1}")
        caught = failures(edited, texts)
        if len(caught) != 2:
            print(f"rewrites-check: negative control: one more shared subexpression of {name} was "
                  f"not detected in both files ({caught})", file=sys.stderr)
            return 1
        print(f"negative control: the record of {name} with one more shared subexpression fails "
              f"{len(caught)} of 2 comparisons")

    # Negative control: the names of a function that binds two or more, recorded in another
    # order, must be detected in both texts (the order is that of the declarations).
    multi = [n for n, e in record.items() if len(set(e["bound"])) >= 2]
    if multi:
        edited = copy.deepcopy(record)
        bound = edited[multi[0]]["bound"]
        bound[0], bound[1] = bound[1], bound[0]
        caught = failures(edited, texts)
        if len(caught) != 2:
            print(f"rewrites-check: negative control: the names of {multi[0]} in another order were "
                  f"not detected in both files ({caught})", file=sys.stderr)
            return 1
        print(f"negative control: the record of {multi[0]} with two names exchanged fails "
              f"{len(caught)} of 2 comparisons")

    summary = ", ".join(f"{n}: {e['share_subexpression']} shared, {e['fold_constants']} folded"
                        for n, e in record.items())
    print(f"{manifest_path}: the recorded rewrites match the declarations of {rust_path} and "
          f"{wgsl_path} ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

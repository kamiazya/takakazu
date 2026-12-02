#!/usr/bin/env python3
"""Compare the committed static cost of an experiment's emitted functions with what its
generator produces.

The generators record, for each function printed from a target AST, the number of operations
of each kind in the emitted Rust and WGSL (`Evidentc.Cost`, in Evidentc/Target/Cost.lean):
the member `cost` of the manifest, which `lake exe generate ... cost` also prints alone. An
experiment whose manifest is not committed commits that output instead (for example
experiments/heat-grid/cost-held.json), so that a change of the emitted code that changes the
measure shows in the diff of a pull request. The manifests of crates/evident-kernels are
committed and hold the member themselves; the crate drift check of
experiments/evident-kernels/check.sh compares them.

Usage: cost-check.py COMMITTED GENERATED MANIFEST...

Fails (exit code 1) unless the file GENERATED, the output of `generate cost`, has the same
text as COMMITTED, and the member `cost` of each MANIFEST, written by the same generator
run, equals COMMITTED as JSON. Before comparing, it runs a negative control: COMMITTED with
its first count increased by one must fail both comparisons.

This is a static measure, not a benchmark: see Evidentc/Target/Cost.lean for what it counts
and what it does not show.
"""
import difflib
import json
import re
import sys

COUNT = re.compile(r'("static": \{"[^"]+": )([0-9]+)')


def failures(committed_text, generated_text, manifests):
    """The reasons why committed_text differs from the generated output or a manifest."""
    found = []
    if committed_text != generated_text:
        diff = "".join(difflib.unified_diff(committed_text.splitlines(True),
                                            generated_text.splitlines(True), "committed", "generated"))
        found.append(f"the committed cost differs from what the generator produces:\n{diff}")
    committed = json.loads(committed_text)
    for path, member in manifests:
        if member != committed:
            found.append(f"{path}: the member cost differs from the committed cost")
    return found


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    committed_path, generated_path, manifest_paths = argv[0], argv[1], argv[2:]
    with open(committed_path, encoding="utf-8") as f:
        committed_text = f.read()
    with open(generated_path, encoding="utf-8") as f:
        generated_text = f.read()
    manifests = []
    for path in manifest_paths:
        with open(path, encoding="utf-8") as f:
            manifests.append((path, json.load(f)["cost"]))

    # Negative control: the committed cost with its first count changed fails both
    # comparisons.
    m = COUNT.search(committed_text)
    if m is None:
        print(f"cost-check: no count in {committed_path}", file=sys.stderr)
        return 2
    edited = committed_text[:m.start(2)] + str(int(m.group(2)) + 1) + committed_text[m.end(2):]
    caught = failures(edited, generated_text, manifests)
    if len(caught) != 1 + len(manifests):
        print("cost-check: negative control: a changed count was not detected by every comparison",
              file=sys.stderr)
        return 1
    print(f"negative control: {committed_path} with the count {m.group(2)} changed to "
          f"{int(m.group(2)) + 1} fails {len(caught)} of {len(caught)} comparisons")

    found = failures(committed_text, generated_text, manifests)
    for f in found:
        print(f"cost-check: {f}", file=sys.stderr)
    if found:
        print(f"Regenerate {committed_path} with the generator's `cost` command and commit it.",
              file=sys.stderr)
        return 1
    print(f"{committed_path} equals the generated cost and the member cost of "
          f"{len(manifests)} manifest(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

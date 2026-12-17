#!/usr/bin/env python3
"""Negative controls of feature_evidence.py.

Each test copies the files that the script reads from the repository (the current directory,
which must be the root) into a temporary directory, changes the copy in one way, and requires
the change to show as a gap or as a state other than passed. The baseline test requires the
cells that the controls change to be passed on the unchanged copy, so that a control cannot
pass merely because the cell was never passed.

Run from the root of the repository:  python3 -I tests/feature-evidence/test_feature_evidence.py
"""
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True  # leave no __pycache__ in the repository
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("feature_evidence", os.path.join(HERE, "feature_evidence.py"))
fe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fe)

ROOT = os.getcwd()
# The inputs of feature_evidence.py (its module docstring lists them).
INPUTS = [fe.IR, fe.MANIFEST, f"{fe.GEN}/Constructs", f"{fe.GEN}/expected/src/shaders/fixture",
          f"{fe.GEN}/expected/src/fixture", fe.RECORDS, fe.WESL_MUTANTS, fe.ADAPTER]
REV = "a" * 40
G9 = "gpu-test.fixture::guarded_div::guarded_div_rem.vectors"
ADV = "gpu-test.fixture::array_state::array_state_advance.vectors"


def text(p):
    with open(p, encoding="utf-8") as f:
        return f.read()


class Controls(unittest.TestCase):
    def setUp(self):
        if not os.path.exists(os.path.join(ROOT, fe.IR)):
            self.fail("run from the root of the repository")
        self.tmp = tempfile.mkdtemp(prefix="feature-evidence-")
        for p in INPUTS:
            src, dst = os.path.join(ROOT, p), os.path.join(self.tmp, p)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            (shutil.copytree if os.path.isdir(src) else shutil.copyfile)(src, dst)

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def edit(self, path, old, new, count=1):
        p = os.path.join(self.tmp, path)
        old_text = text(p)
        self.assertEqual(old_text.count(old), count, f"{path}: {old!r}")
        with open(p, "w") as f:
            f.write(old_text.replace(old, new))

    def record(self, change):
        p = os.path.join(self.tmp, fe.LAVAPIPE)
        r = json.loads(text(p))
        change(r)
        with open(p, "w") as f:
            json.dump(r, f, indent=2, sort_keys=True)

    def run_it(self, revision=REV, require_binding=False):
        return fe.derive(self.tmp, revision, require_binding)

    def cell(self, result, feat, col):
        return result["table"][feat]["cells"][col]

    def gaps(self, result, feat, col=None, fn=None):
        return [g for g in result["gaps"] if g[0] == feat and (col is None or g[1] == col)
                and (fn is None or g[2] == fn)]

    def test_baseline(self):
        r = self.run_it()
        for feat, col in [("array.return", "gpu-lavapipe"), ("array.store-in-place", "gpu-lavapipe"),
                          ("array.store-in-place", "gpu-mutants"), ("divrem.select-guard", "gpu-lavapipe"),
                          ("divrem.select-guard", "gpu-mutants"), ("abi.params.9", "gpu-lavapipe"),
                          ("abi.params.9", "gpu-mutants"), ("array.store-in-place", "rust-cpu"),
                          ("array.store-in-place", "wgsl-validate")]:
            self.assertEqual(self.cell(r, feat, col), "passed", (feat, col))
        self.assertFalse([g for g in r["gaps"] if g[0].startswith("op.")])
        self.assertFalse([g for g in r["gaps"] if g[3] in ("stale", "failed")])
        self.assertFalse(self.gaps(r, "divrem.select-guard", "partition"))

    def test_operation_without_evidence(self):
        self.edit(fe.IR, "  | rotl (a : Expr) (k : Nat)\n",
                  "  | rotl (a : Expr) (k : Nat)\n  | ror (a : Expr) (k : Nat)\n")
        self.assertTrue(self.gaps(self.run_it(), "op.ror"))

    def test_function_without_evidence(self):
        path = f"{fe.GEN}/expected/src/shaders/fixture/array_state.wesl"
        with open(os.path.join(self.tmp, path), "a") as f:
            f.write("\npublic fn array_state_peek(s0: u32, s1: u32, s2: u32, s3: u32) -> array<u32, 4> {\n"
                    "    return array<u32, 4>(s0, s1, s2, s3);\n}\n")
        r = self.run_it()
        for col in ("rust-cpu", "rust-mutants", "gpu-lavapipe"):
            self.assertTrue(self.gaps(r, "array.return", col, "array_state_peek"), col)

    def test_remove_only_gpu_run(self):
        self.record(lambda r: r.pop(G9))
        r = self.run_it()
        for feat in ("abi.params.9", "divrem.select-guard"):
            self.assertEqual(self.cell(r, feat, "gpu-lavapipe"), "untested", feat)
            self.assertTrue(self.gaps(r, feat, "gpu-lavapipe", "guarded_div_rem"))

    def test_remove_only_mutant_class(self):
        self.edit(fe.WESL_MUTANTS, '"param-order": 2, ', "")
        self.edit(fe.WESL_MUTANTS, '    out.append(("param-order"', '    0 and out.append(("param-order"', 2)
        self.record(lambda r: [r.pop(f"mutants-wesl.param-order.{k}") for k in ("mutants", "detected", "rejected")])
        r = self.run_it()
        self.assertEqual(self.cell(r, "abi.params.9", "gpu-mutants"), "untested")
        self.assertTrue(self.gaps(r, "abi.params.9", "gpu-mutants", "guarded_div_rem"))

    def test_record_without_defined_class_is_stale(self):
        self.record(lambda r: r.pop("mutants-wesl.param-order.mutants"))
        self.assertEqual(self.cell(self.run_it(), "abi.params.9", "gpu-mutants"), "stale")

    def test_swap_comparator(self):
        def swap(r):
            r.pop(ADV)
            r["conformance.array_state_advance vectors.items"] = "280"
            r["conformance.array_state_advance vectors.mismatched"] = "0"
        self.record(swap)
        r = self.run_it()
        self.assertEqual(self.cell(r, "array.store-in-place", "gpu-lavapipe"), "untested")
        g = self.gaps(r, "array.store-in-place", "gpu-lavapipe", "array_state_advance")
        self.assertTrue(g and "not an independent expectation" in g[0][4])

    def test_revision_change(self):
        self.record(lambda r: r.update(commit=REV))
        self.assertEqual(self.cell(self.run_it(REV), "array.return", "gpu-lavapipe"), "passed")
        r = self.run_it("b" * 40)
        for feat in ("array.return", "array.store-in-place", "abi.params.9"):
            self.assertEqual(self.cell(r, feat, "gpu-lavapipe"), "stale", feat)
            self.assertEqual(self.cell(r, feat, "gpu-mutants"), "stale", feat)

    def test_vectors_changed_since_record(self):
        path = f"{fe.GEN}/expected/src/fixture/array_state/vectors.txt"
        p = os.path.join(self.tmp, path)
        lines = text(p).split("\n")
        rows = [i for i, l in enumerate(lines) if l.strip() and not l.startswith("#")]
        del lines[rows[-1]]
        with open(p, "w") as f:
            f.write("\n".join(lines))
        self.assertEqual(self.cell(self.run_it(), "array.store-in-place", "gpu-lavapipe"), "stale")

    def test_unbound_record_with_require_binding(self):
        r = self.run_it(require_binding=True)
        self.assertEqual(self.cell(r, "array.return", "gpu-lavapipe"), "stale")
        self.assertEqual(self.cell(r, "array.return", "gpu-mutants"), "stale")

    def test_cpu_and_parse_evidence_do_not_fill_gpu(self):
        self.record(lambda r: [r.pop(k) for k in list(r) if k.startswith("gpu-test.fixture::")])
        p = os.path.join(self.tmp, fe.MANIFEST)
        m = json.loads(text(p))
        for c in m["claims"]:
            if c["claim"] == "fixture_gpu_matches_lean":
                c["status"] = "tested"  # a claim in the manifest must not fill a GPU cell
        with open(p, "w") as f:
            json.dump(m, f)
        r = self.run_it()
        for feat in ("array.return", "array.store-in-place", "divrem.select-guard", "abi.params.9"):
            self.assertEqual(self.cell(r, feat, "rust-cpu"), "passed", feat)
            self.assertEqual(self.cell(r, feat, "wgsl-validate"), "passed", feat)
            self.assertEqual(self.cell(r, feat, "gpu-lavapipe"), "untested", feat)
            self.assertEqual(self.cell(r, feat, "gpu-physical"), "untested", feat)

    def test_undetected_mutant_fails(self):
        self.record(lambda r: r.update({"mutants-wesl.guard-value.detected": "1"}))
        self.assertEqual(self.cell(self.run_it(), "divrem.select-guard", "gpu-mutants"), "failed")

    def test_missing_input_partition(self):
        path = f"{fe.GEN}/expected/src/fixture/guarded_div/vectors.txt"
        p = os.path.join(self.tmp, path)
        out = []
        for l in text(p).split("\n"):
            w = l.split()
            if l.strip() and not l.startswith("#") and int(w[8], 16) == 0:
                w[8] = "00000001"
                l = " ".join(w)
            out.append(l)
        with open(p, "w") as f:
            f.write("\n".join(out))
        self.assertTrue(self.gaps(self.run_it(), "divrem.select-guard", "partition", "guarded_div_rem"))


if __name__ == "__main__":
    unittest.main(verbosity=2)

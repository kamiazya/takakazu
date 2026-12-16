#!/usr/bin/env python3
"""Compare fresh GPU conformance records with committed ones, and run negative controls.

Records are the flat JSON objects written by tests/gpu-conformance/record.sh. Keys fall into
two categories:

  identity  date, host, rustc, adapter, driver-info, package.*, crate.*
  result    every other key

Subcommands (run with `python3 -I compare.py ...` from any directory):

  compare COMMITTED FRESH       per-key comparison; exit 1 if any result key differs or is
                                missing on either side (identity differences are reported only)
  stale RECORD...               flag each record whose driver identity is not the target
                                (default: Mesa 26.2.4, LLVM 22.1.2); exit 1 if any is stale
  controls RECORD...            negative controls on perturbed in-memory copies; exit 1 if a
                                control is NOT detected or the identical copy is flagged
  broken RECORD                 control of the controls: rerun `controls` with a comparison that
                                ignores result keys (a deliberately broken comparator); exit 0
                                only if at least one control then reports CONTROL FAILED
  report RECORDS_DIR FRESH_DIR OUT_JSON NAME...
                                compare, stale and controls for every NAME, written to OUT_JSON;
                                exit 1 if any control fails (result differences are data, not
                                an error of the report)
"""
import copy
import json
import os
import sys

IDENTITY_EXACT = {"date", "host", "rustc", "adapter", "driver-info"}
IDENTITY_PREFIXES = ("package.", "crate.")
TARGET_DRIVER = "Mesa 26.2.4"
TARGET_LLVM = "LLVM 22.1.2"


def category(key):
    if key in IDENTITY_EXACT or key.startswith(IDENTITY_PREFIXES):
        return "identity"
    return "result"


def load(path):
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict):
        raise SystemExit(f"{path}: not a JSON object")
    return data


def compare(committed, fresh):
    """Return a dict of per-category lists: equal, differ, only_committed, only_fresh."""
    out = {c: {"equal": [], "differ": [], "only_committed": [], "only_fresh": []}
           for c in ("identity", "result")}
    for key in sorted(set(committed) | set(fresh)):
        c = category(key)
        if key not in fresh:
            out[c]["only_committed"].append(key)
        elif key not in committed:
            out[c]["only_fresh"].append(key)
        elif committed[key] == fresh[key]:
            out[c]["equal"].append(key)
        else:
            out[c]["differ"].append({"key": key, "committed": committed[key], "fresh": fresh[key]})
    return out


def result_clean(cmp):
    r = cmp["result"]
    return not (r["differ"] or r["only_committed"] or r["only_fresh"])


def stale(record, driver=TARGET_DRIVER, llvm=TARGET_LLVM):
    """Reasons why record is not evidence for the target identity (empty list: not stale)."""
    reasons = []
    di = record.get("driver-info")
    ad = record.get("adapter")
    if di is None or driver not in di:
        reasons.append(f"driver-info {di!r} is not {driver}")
    if di is None or llvm not in di:
        reasons.append(f"driver-info {di!r} does not name {llvm}")
    if ad is None or llvm not in ad:
        reasons.append(f"adapter {ad!r} does not name {llvm}")
    if ad is None or not ad.startswith("llvmpipe"):
        reasons.append(f"adapter {ad!r} is not llvmpipe")
    return reasons


def flip_low_bit(value):
    """Flip bit 0 of a decimal or an 8-digit hex value, keeping its notation."""
    if len(value) == 8 and all(ch in "0123456789abcdef" for ch in value):
        return format(int(value, 16) ^ 1, "08x")
    if value.isdigit():
        return str(int(value) ^ 1)
    raise ValueError(f"not a number: {value!r}")


def controls(record):
    """Run the negative controls on one record. Return a list of {control, expected, observed, ok}."""
    rows = []

    def row(name, expected_flag, flagged):
        rows.append({"control": name, "expected_flagged": expected_flag, "flagged": flagged,
                     "ok": expected_flag == flagged})

    # Positive control: an identical copy compares clean.
    cmp = compare(record, copy.deepcopy(record))
    row("identical copy", False,
        not result_clean(cmp) or bool(cmp["identity"]["differ"]))

    result_keys = [k for k in sorted(record) if category(k) == "result"]
    numeric = [k for k in result_keys if record[k].isdigit()]
    mism = [k for k in numeric if k.endswith("mismatched")]
    hexes = [k for k in result_keys if k.startswith("observed.")]

    # A mismatch count changed by one bit (0 -> 1).
    if mism:
        k = mism[-1]
        p = copy.deepcopy(record)
        p[k] = flip_low_bit(p[k])
        cmp = compare(record, p)
        row(f"bit 0 of {k} flipped ({record[k]} -> {p[k]})", True,
            any(d["key"] == k for d in cmp["result"]["differ"]) and not result_clean(cmp))
    # One observed output word with a bit flipped (records that keep observed words).
    if hexes:
        k = hexes[0]
        p = copy.deepcopy(record)
        p[k] = flip_low_bit(p[k])
        cmp = compare(record, p)
        row(f"bit 0 of {k} flipped ({record[k]} -> {p[k]})", True,
            any(d["key"] == k for d in cmp["result"]["differ"]) and not result_clean(cmp))
    # A count other than a mismatch count, bit 0 flipped.
    others = [k for k in numeric if k not in mism]
    if others:
        k = others[0]
        p = copy.deepcopy(record)
        p[k] = flip_low_bit(p[k])
        cmp = compare(record, p)
        row(f"bit 0 of {k} flipped ({record[k]} -> {p[k]})", True,
            any(d["key"] == k for d in cmp["result"]["differ"]))
    # The driver identity changed to the CI target: an identity difference, and no longer stale.
    p = copy.deepcopy(record)
    p["driver-info"] = "Mesa 26.2.4-1ubuntu1~26.04.1 (LLVM 22.1.2)"
    cmp = compare(record, p)
    row("driver-info changed to Mesa 26.2.4", True,
        any(d["key"] == "driver-info" for d in cmp["identity"]["differ"]))
    # A result key deleted from the fresh side.
    if result_keys:
        k = result_keys[0]
        p = copy.deepcopy(record)
        del p[k]
        cmp = compare(record, p)
        row(f"result key {k} deleted", True, k in cmp["result"]["only_committed"])
    # Staleness against the target identity: the committed 25.2.8 record must be flagged, and a
    # copy carrying the full target identity must not be (the check is not always-on).
    row("committed record stale against Mesa 26.2.4 / LLVM 22.1.2", True, bool(stale(record)))
    p = copy.deepcopy(record)
    p["driver-info"] = "Mesa 26.2.4-1ubuntu1~26.04.1 (LLVM 22.1.2)"
    p["adapter"] = "llvmpipe (LLVM 22.1.2, 256 bits)"
    row("copy with the target identity not stale", False, bool(stale(p)))
    return rows


def report(records_dir, fresh_dir, out_json, names):
    rep = {"target": {"driver": TARGET_DRIVER, "llvm": TARGET_LLVM}, "records": {}}
    controls_ok = True
    for name in names:
        committed = load(os.path.join(records_dir, f"{name}.json"))
        entry = {"stale": stale(committed)}
        fresh_path = os.path.join(fresh_dir, f"{name}.json")
        if os.path.exists(fresh_path):
            cmp = compare(committed, load(fresh_path))
            entry["comparison"] = {
                "result_clean": result_clean(cmp),
                "result_equal": len(cmp["result"]["equal"]),
                "result_differ": cmp["result"]["differ"],
                "result_only_committed": cmp["result"]["only_committed"],
                "result_only_fresh": cmp["result"]["only_fresh"],
                "identity_equal": cmp["identity"]["equal"],
                "identity_differ": cmp["identity"]["differ"],
                "identity_only_committed": cmp["identity"]["only_committed"],
                "identity_only_fresh": cmp["identity"]["only_fresh"],
            }
        else:
            entry["comparison"] = "not run (no fresh record)"
        entry["controls"] = controls(committed)
        controls_ok &= all(r["ok"] for r in entry["controls"])
        rep["records"][name] = entry
    rep["controls_all_ok"] = controls_ok
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(rep, f, indent=1, sort_keys=True, ensure_ascii=False)
        f.write("\n")
    for name, e in rep["records"].items():
        c = e["comparison"]
        if isinstance(c, str):
            summary = c
        else:
            summary = (f"results {'equal' if c['result_clean'] else 'DIFFER'} "
                       f"({c['result_equal']} equal, {len(c['result_differ'])} differ, "
                       f"{len(c['result_only_committed'])}+{len(c['result_only_fresh'])} one-sided); "
                       f"identity differs on {[d['key'] for d in c['identity_differ']]}")
        n_ok = sum(r["ok"] for r in e["controls"])
        print(f"{name}: {summary}; stale vs target: {bool(e['stale'])}; "
              f"controls {n_ok}/{len(e['controls'])} as expected")
    print("controls all as expected:", controls_ok)
    return 0 if controls_ok else 1


def main(argv):
    global compare
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    cmd, args = argv[1], argv[2:]
    if cmd == "compare" and len(args) == 2:
        cmp = compare(load(args[0]), load(args[1]))
        json.dump(cmp, sys.stdout, indent=1, ensure_ascii=False)
        print()
        return 0 if result_clean(cmp) else 1
    if cmd == "stale" and args:
        any_stale = False
        for p in args:
            reasons = stale(load(p))
            any_stale |= bool(reasons)
            print(f"{p}: {'STALE: ' + '; '.join(reasons) if reasons else 'matches target'}")
        return 1 if any_stale else 0
    if cmd == "controls" and args:
        ok = True
        for p in args:
            for r in controls(load(p)):
                ok &= r["ok"]
                print(f"{p}: {r['control']}: flagged={r['flagged']} "
                      f"(expected {r['expected_flagged']}) {'ok' if r['ok'] else 'CONTROL FAILED'}")
        return 0 if ok else 1
    if cmd == "broken" and len(args) == 1:
        real = compare

        def ignores_results(a, b):
            out = real(a, b)
            out["result"] = {"equal": [], "differ": [], "only_committed": [], "only_fresh": []}
            return out

        compare = ignores_results
        try:
            rows = controls(load(args[0]))
        finally:
            compare = real
        failed = [r["control"] for r in rows if not r["ok"]]
        print(f"with a comparator that ignores result keys, {len(failed)} of {len(rows)} controls "
              f"report CONTROL FAILED: {failed}")
        return 0 if failed else 1
    if cmd == "report" and len(args) >= 4:
        return report(args[0], args[1], args[2], args[3:])
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))

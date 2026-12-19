# tool: p3 — evidence checker: classifies per-call execution-path records and decides what counts as GPU evidence
"""check_paths.py: research-only (P3). Reads record files (JSON lines: a header, then one record per call) written by
the harness, checks every record against the rules of PREREG.md, derives the path class independently of the
generated `path::class`, and counts:

  - rule violations per rule (a record with a violation is `invalid`; a run with any violation counts no evidence);
  - path classes;
  - claims not supported by the path (a claim of GPU execution on a call that was not dispatched AND read back);
  - GPU evidence: `device_read_back_used` records of a valid run whose runtime is a real device. A test double is
    reported as `harness_only`; a software adapter (wgpu device type Cpu, e.g. lavapipe) as environment-scoped.

usage: check_paths.py [--json OUT] <records.jsonl>...
exit: 0 no violation in any file, 1 a violation, 2 unreadable input.
"""
import json, sys
from collections import Counter

OTHER = {"device_lost", "too_large", "unknown_stage"}


def attempts(ev):
    """Split events at each entry: [(kind, why, [events])]."""
    out = []
    for e in ev:
        if e["e"] in ("gpu_entry", "cpu_entry"):
            out.append(("gpu" if e["e"] == "gpu_entry" else "cpu", e.get("why"), []))
        elif out:
            out[-1][2].append(e)
    return out


def check_record(r, facts):
    v = []
    ev = r.get("events", [])
    names = [e["e"] for e in ev]
    if not ev or names[0] not in ("gpu_entry", "cpu_entry") or names[-1] != "exit" or names.count("exit") != 1:
        v.append("frame")
    if names and names[-1] == "exit":
        x = ev[-1]
        if x["outcome"] != r["outcome"]:
            v.append("exit")
        elif x["outcome"] == "ok" and (x["len"] != r["out_len"] or x["digest"] != r["out_digest"]):
            v.append("exit")
    att = attempts(ev)
    for ai, (kind, why, a) in enumerate(att):
        last = ai == len(att) - 1
        an = [e["e"] for e in a]
        if kind == "cpu":
            if any(n in ("host_return", "dispatched", "read_back", "result_used", "device_error") for n in an):
                v.append("cpu-why")  # GPU events inside a CPU realisation
            if why in ("caller_chose", "no_device") and ai != 0:
                v.append("cpu-why")
            if why == "after_gpu_error":
                prev = att[ai - 1] if ai else None
                ended = prev and prev[0] == "gpu" and prev[2] and (
                    prev[2][-1]["e"] == "device_error"
                    or (prev[2][-1]["e"] == "host_return" and prev[2][-1]["reason"] in OTHER))
                if not ended:
                    v.append("cpu-why")
            continue
        hr = [e for e in a if e["e"] == "host_return"]
        dp = [e for e in a if e["e"] == "dispatched"]
        if hr and dp:
            v.append("host-vs-dispatch")
        for d in dp:
            if d["len"] < 1 or d["stages"] < 1 or (facts.get("length_preserving_before_segment") and d["len"] != r["in_len"]):
                v.append("dispatch-len")
        for h in hr:
            if h["reason"] == "empty_input" and r["in_len"] != 0:
                v.append("empty")
        # model error: only a host stage can fail (r2); with no fallible stage after a segment, no dispatch before it
        if last and r["outcome"] == "model_err":
            if not any(h["reason"] == "validation" for h in hr):
                v.append("model-error")
            elif dp and not facts.get("fallible_after_segment"):
                v.append("model-error")
        # every dispatch resolved by a readback or a device error; every readback matched to a dispatch
        open_d = None
        for e in a:
            if e["e"] == "dispatched":
                if open_d is not None:
                    v.append("dispatch-unresolved")
                open_d = e
            elif e["e"] == "read_back":
                if open_d is None or open_d["len"] != e["len"]:
                    v.append("readback")
                open_d = None
            elif e["e"] == "device_error":
                open_d = None
        if open_d is not None:
            v.append("dispatch-unresolved")
        # a used segment value must be the value read back (or the empty host answer)
        src = None
        for e in a:
            if e["e"] in ("read_back",) or (e["e"] == "host_return" and e["reason"] == "empty_input"):
                src = e
            elif e["e"] == "dispatched":
                src = None
            elif e["e"] == "result_used":
                if src is None:
                    v.append("used-without-readback")
                elif src["e"] == "read_back" and (src["len"] != e["len"] or src["digest"] != e["digest"]):
                    v.append("used-digest-mismatch")
                elif src["e"] == "host_return" and e["len"] != 0:
                    v.append("used-without-readback")
                src = None
        if last and r["outcome"] == "device_err":
            if not a or not (a[-2:-1] and (a[-2]["e"] == "device_error" or (a[-2]["e"] == "host_return" and a[-2]["reason"] in OTHER))):
                v.append("exit")
    return sorted(set(v))


def derive(r):
    att = attempts(r["events"])
    kind, why, a = att[-1]
    if kind == "cpu":
        return f"declared_cpu:{why}"
    hr = [e for e in a if e["e"] == "host_return"]
    if hr:
        x = hr[0]["reason"]
        return f"host_early:{x}" if x in ("validation", "empty_input") else f"host_early:other:{x}"
    names = [e["e"] for e in a]
    if "dispatched" in names and "read_back" in names and "result_used" in names:
        return "device_read_back_used"
    if "dispatched" in names and "read_back" not in names:
        return "dispatched_not_read"
    return "dispatched_not_used"


def claim_ok(claim, cls):
    if claim == "gpu":
        return cls == "device_read_back_used"
    if claim == "cpu":
        return cls.startswith("declared_cpu:")
    if claim.startswith("cpu:"):
        return cls == "declared_cpu:" + claim[4:]
    return False


def scope(hdr):
    # post-review fix: the build mark `p3_double` (Cargo feature set by assemble.sh double) must be present and false;
    # the adapter string and the runtime label are checked as well
    if hdr.get("p3_double") is not False or hdr.get("runtime") == "double" or str(hdr.get("adapter", "")).startswith("TEST DOUBLE"):
        return "harness_only (test double, or no build mark; not GPU evidence)"
    if hdr.get("runtime") != "device":
        return "no device"
    if "device type Cpu" in str(hdr.get("adapter", "")):
        return f"gpu_evidence, software adapter, environment-scoped: {hdr['adapter']}"
    return f"gpu_evidence, environment-scoped: {hdr['adapter']}"


def check_file(path):
    rows = [json.loads(l) for l in open(path, encoding="utf-8") if l.strip()]
    res = {"file": path, "violations": Counter(), "classes": Counter(), "claims_unsupported": Counter(),
           "rust_class_disagree": 0, "invalid_records": 0}
    if not rows or not rows[0].get("header"):
        res["violations"]["no-header"] += 1
        return res
    hdr, recs = rows[0], rows[1:]
    res["header"] = hdr
    facts = hdr.get("facts", {})
    ids = Counter(r.get("call") for r in recs)
    for i in range(hdr["calls"]):
        if ids[i] == 0:
            res["violations"]["missing"] += 1
    for i, c in ids.items():
        if c > 1 or not (isinstance(i, int) and 0 <= i < hdr["calls"]):
            res["violations"]["dup"] += 1
    for r in recs:
        v = check_record(r, facts)
        for x in v:
            res["violations"][x] += 1
        cls = "invalid" if v else derive(r)
        if v:
            res["invalid_records"] += 1
        elif r.get("class_rust") != cls:
            res["rust_class_disagree"] += 1
        res["classes"][cls] += 1
        if not claim_ok(r.get("claim", ""), cls):
            res["claims_unsupported"][f"{r.get('claim')} -> {cls}"] += 1
    valid = not res["violations"]
    res["valid_run"] = valid
    res["scope"] = scope(hdr)
    dru = res["classes"]["device_read_back_used"]
    res["device_read_back_used"] = dru
    res["gpu_evidence"] = dru if valid and res["scope"].startswith("gpu_evidence") else 0
    return res


def main(argv):
    out = None
    if argv[:1] == ["--json"]:
        out, argv = argv[1], argv[2:]
    results, bad = [], False
    for p in argv:
        try:
            r = check_file(p)
        except (OSError, ValueError, KeyError) as e:
            print(f"{p}: unreadable: {e}", file=sys.stderr)
            return 2
        results.append(r)
        bad |= bool(r["violations"])
        h = r.get("header", {})
        print(f"== {p}: fixture {h.get('fixture')} mode {h.get('mode')} control {h.get('control')} runtime {h.get('runtime')} "
              f"p3_double {h.get('p3_double')} stages {h.get('stages')}")
        print(f"   records {sum(r['classes'].values())} / expected {h.get('calls')}; valid run: {r['valid_run']}")
        print(f"   violations: {dict(sorted(r['violations'].items())) or 'none'} (invalid records {r['invalid_records']})")
        print(f"   classes: {dict(sorted(r['classes'].items()))}")
        print(f"   claims unsupported: {dict(sorted(r['claims_unsupported'].items())) or 'none'}")
        print(f"   rust class disagrees on valid records: {r['rust_class_disagree']}")
        print(f"   device_read_back_used {r['device_read_back_used']}; GPU evidence counted {r['gpu_evidence']} [{r['scope']}]")
    if out:
        ser = [{k: (dict(v) if isinstance(v, Counter) else v) for k, v in r.items()} for r in results]
        open(out, "w", encoding="utf-8").write(json.dumps(ser, indent=1, sort_keys=True) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

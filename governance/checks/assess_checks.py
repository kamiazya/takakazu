"""Check the assessment command (`lake exe assess`) against the hand assessments and the
negative controls.

1. The hand assessments of governance/records/assessments-64fbd82.md: for each section
   `## <result> → <destination>`, the command, run on the fixture of that result, must give
   every criterion the state of the record's table, the kind of the policy (from
   `lake exe policy-table`), and the record's outcome. A row "the other judged criteria"
   stands for every judged criterion that no other row names.
2. The dependency closures that explain the record's closure rows: binary32-real/rounding
   and prefix-xor/reference each reach packages shared-math does not allow. A unit's closure
   starts from the Lake requirements of the package that holds it and its own source
   imports, so prefix-xor/reference reaches evidentc through the package prefix-xor.
3. Determinism: the evidence and approvals in another order give the same bytes.
4. Negative controls: each edit of a positive case must fail for its intended reason (the
   state of one criterion, a structural problem, a stale approval, or exit status 2), and the
   positive cases must pass.

Every failure is an error (exit code 1), never a skipped check.

Usage: python3 assess_checks.py ASSESS RECORD POLICY_TSV FIXTURES_DIR
"""

import copy
import json
import re
import subprocess
import sys

assess, record, policy_tsv, fixtures = sys.argv[1:5]
failures = []


def fail(message):
    failures.append(message)
    print(f"FAILED: {message}", file=sys.stderr)


def run(doc, *flags):
    """Run the command on a document (a dict, or raw text); return (exit, stdout, stderr)."""
    text = doc if isinstance(doc, str) else json.dumps(doc)
    p = subprocess.run([assess, *flags, "-"], input=text, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def load(name):
    with open(f"{fixtures}/{name}.json") as f:
        return json.load(f)


def report(doc):
    code, out, err = run(doc)
    if code == 2 and not out:
        raise RuntimeError(f"the command rejected its input: {err.strip()}")
    return code, json.loads(out)


def states(rep):
    return {c["criterion"]: c["state"] for c in rep["criteria"]}


# The kind of every required criterion, from the policy data.
kinds = {}
for line in open(policy_tsv):
    fields = line.rstrip("\n").split("\t")
    if fields[0] == "kind":
        kinds[fields[1]] = fields[2]

# 1. The hand assessments.
STATES = {"gap (unknown)": "unknown", "supported": "met", "refuted": "refuted"}
sections = re.split(r"^## ", open(record).read(), flags=re.M)[1:]
assessed = 0
for section in sections:
    title = section.splitlines()[0]
    m = re.fullmatch(r"(\S+) → (\S+)", title)
    if not m:
        continue
    result, destination = m.groups()
    assessed += 1
    rows = {}
    others = None
    for row in re.findall(r"^\| (.+?) \| (\w+) \| ([^|]+?) \|", section, flags=re.M):
        name, kind, state = row
        if name in ("Criterion",) or set(name) <= {"-"}:
            continue
        state = STATES.get(state.replace("**", "").strip())
        if state is None:
            fail(f"{title}: cannot read the state of row {row}")
            continue
        if name == "the other judged criteria":
            others = (kind, state)
        else:
            rows[name.strip("`")] = (kind, state)
    outcome = re.search(r"^Outcome: (\w+)", section, flags=re.M)
    fixture = result.replace("/", "-")
    code, rep = report(load(fixture))
    if (rep["result"], rep["destination"]) != (result, destination):
        fail(f"{title}: the fixture {fixture} is about {rep['result']} → {rep['destination']}")
    got = states(rep)
    for criterion, state in got.items():
        if criterion in rows:
            kind, expected = rows[criterion]
        elif others is not None and kinds.get(criterion) == "judged":
            kind, expected = others
        else:
            fail(f"{title}: the record has no row for {criterion}")
            continue
        if kinds.get(criterion) != kind:
            fail(f"{title}: {criterion} is {kinds.get(criterion)} in the policy, {kind} in the record")
        if state != expected:
            fail(f"{title}: {criterion} is {state}, the record says {expected}")
    for criterion in rows:
        if criterion not in got:
            fail(f"{title}: the record names {criterion}, which the destination does not require")
    if not outcome or rep["outcome"] != outcome.group(1):
        fail(f"{title}: the outcome is {rep['outcome']}, the record says "
             f"{outcome.group(1) if outcome else 'nothing'}")
    if code != 1:
        fail(f"{title}: exit status {code}, expected 1 for an assessment with gaps")
    print(f"reproduced: {title}: {rep['outcome']}, {len(rep['gaps'])} gaps")
if assessed != 2:
    fail(f"expected 2 assessments in the record, found {assessed}")

# 2. The closures behind the record's closure rows.
for name, verdict, packages, exit_status in [
    ("binary32-real-rounding-closure", "forbidden", ["evident-std", "evidentc"], 1),
    ("prefix-xor-reference-closure", "forbidden", ["evident-std", "evidentc"], 1),
]:
    code, rep = report(load(name))
    if (code, rep["verdict"], rep["packages"]) != (exit_status, verdict, packages):
        fail(f"closure {name}: {code} {rep['verdict']} {rep['packages']}")
    else:
        print(f"closure: {name}: {verdict} {packages}")

# 3. Determinism.
for name in ["binary32-real-rounding", "prefix-xor-reference", "eligible"]:
    doc = load(name)
    other = copy.deepcopy(doc)
    other["evidence"].reverse()
    other.get("approvals", []).reverse()
    if run(doc) != run(other) or run(doc) != run(doc):
        fail(f"order: {name}: the report depends on the order of the evidence")
    else:
        print(f"order independent: {name}")

# 4. Negative controls, each an edit of the positive case `eligible`.
base = load("eligible")


def evidence(doc, claim):
    return next(e for e in doc["evidence"] if e["claim"] == claim)


def control(name, edit, check):
    doc = copy.deepcopy(base)
    edit(doc)
    if doc == base:
        fail(f"control {name} did not change the input")
        return
    code, out, err = run(doc)
    rep = json.loads(out) if out else None
    reason = check(code, rep, err)
    if reason:
        fail(f"control {name}: {reason}")
    else:
        print(f"caught: {name}")


def gap(criterion, reason, outcome, exit_status):
    """The control must fail with exactly one gap, on `criterion`, of `reason`."""
    def check(code, rep, err):
        if rep is None:
            return f"no report: {err.strip()}"
        gaps = [(g["criterion"], g["reason"]) for g in rep["gaps"]]
        if gaps != [(criterion, reason)]:
            return f"gaps {gaps}, expected [{criterion}: {reason}]"
        if (rep["outcome"], code) != (outcome, exit_status):
            return f"outcome {rep['outcome']} (exit {code}), expected {outcome} (exit {exit_status})"
        return None
    return check


def structural(fragment):
    def check(code, rep, err):
        if rep is None:
            return f"no report: {err.strip()}"
        if code != 2 or rep["outcome"] != "invalid":
            return f"outcome {rep['outcome']} (exit {code}), expected invalid (exit 2)"
        if not any(fragment in s for s in rep["structural"]):
            return f"structural {rep['structural']}, expected one mentioning {fragment!r}"
        return None
    return check


def rejected(fragment):
    def check(code, rep, err):
        if code != 2 or rep is not None:
            return f"exit {code}, expected the input to be rejected (exit 2, no report)"
        if fragment not in err:
            return f"rejected for {err.strip()!r}, expected {fragment!r}"
        return None
    return check


def approval(current):
    def check(code, rep, err):
        if rep is None:
            return f"no report: {err.strip()}"
        got = [a["current"] for a in rep["approvals"]]
        if got != [current] or (rep["outcome"], code) != ("eligible", 0):
            return f"approvals {got}, outcome {rep['outcome']} (exit {code})"
        return None
    return check


def positive(code, rep, err):
    if rep is None or (code, rep["outcome"], rep["gaps"], rep["structural"]) != (0, "eligible", [], []):
        return f"the positive case is not eligible: exit {code}, {err.strip() or rep}"
    if [a["current"] for a in rep["approvals"]] != [True]:
        return "the approval of the positive case is not current"
    return None


ASSURANCE = "common.semantic-assurance"
CLOSURE = "math.dependency-closure"


def set_field(claim, key, value):
    def edit(doc):
        evidence(doc, claim)[key] = value
    return edit


def drop(claim):
    def edit(doc):
        doc["evidence"].remove(evidence(doc, claim))
    return edit


def add_opposition(claim, keep_support):
    def edit(doc):
        e = copy.deepcopy(evidence(doc, claim))
        e.update(id="opposition", direction="opposes", status="refuted")
        if not keep_support:
            doc["evidence"].remove(evidence(doc, claim))
        doc["evidence"].append(e)
    return edit


def duplicate_id(doc):
    evidence(doc, CLOSURE)["id"] = evidence(doc, ASSURANCE)["id"]


def unknown_claim(doc):
    e = copy.deepcopy(evidence(doc, ASSURANCE))
    e.update(id="stray", claim="common.popularity")
    doc["evidence"].append(e)


def stale_approval(key, value):
    def edit(doc):
        doc["approvals"][0][key] = value
    return edit


control("positive case", lambda doc: doc.update(observations=["changes nothing"]), positive)
control("missing evidence", drop(ASSURANCE), gap(ASSURANCE, "unknown", "insufficient", 1))
control("tested where proven is required", set_field(ASSURANCE, "status", "tested"),
        gap(ASSURANCE, "insufficient", "insufficient", 1))
control("assumed where proven is required", set_field(ASSURANCE, "status", "assumed"),
        gap(ASSURANCE, "insufficient", "insufficient", 1))
control("class not accepted (attestation for a computed requirement)",
        set_field(CLOSURE, "class", "attestation"), gap(CLOSURE, "insufficient", "insufficient", 1))
control("refutation", add_opposition(CLOSURE, keep_support=False),
        gap(CLOSURE, "refuted", "refuted", 1))
control("conflicting supports", add_opposition(CLOSURE, keep_support=True),
        gap(CLOSURE, "conflicting", "conflicting", 1))
def empirical_opposition(doc):
    add_opposition(ASSURANCE, keep_support=True)(doc)
    doc["evidence"][-1]["class"] = "empirical"


control("opposition of a class the requirement does not accept", empirical_opposition,
        gap(ASSURANCE, "conflicting", "conflicting", 1))
control("scope mismatch", set_field(ASSURANCE, "scope", "another scope"),
        gap(ASSURANCE, "unknown", "insufficient", 1))
control("revision mismatch", set_field(ASSURANCE, "revision", {"commit": "f" * 40}),
        gap(ASSURANCE, "invalid-evidence", "invalid", 2))
control("evidence about another result", set_field(ASSURANCE, "subject", "example/other"),
        gap(ASSURANCE, "invalid-evidence", "invalid", 2))
control("unverified evidence", set_field(ASSURANCE, "validation", "unverified"),
        gap(ASSURANCE, "invalid-evidence", "invalid", 2))
control("duplicate evidence identifiers", duplicate_id, structural("not unique"))
control("duplicate evidence", lambda doc: doc["evidence"].append(copy.deepcopy(doc["evidence"][0])),
        structural("not unique"))
control("evidence about a claim the policy does not know", unknown_claim,
        structural("does not know"))
control("stale approval: another revision", stale_approval("revision", {"commit": "f" * 40}),
        approval(False))
control("stale approval: the previous policy version", stale_approval("policyVersion", 1),
        approval(False))
control("stale approval: another policy digest", stale_approval("policyDigest", "sha256:0"),
        approval(False))
control("stale approval: another evidence snapshot", stale_approval("evidenceSnapshot", "snapshot-0"),
        approval(False))
control("stale approval: another destination", stale_approval("destination", "model-kernel"),
        approval(False))
control("approval by an unauthorized actor", stale_approval("actor", "agent"), approval(False))
control("rejection is not approval", stale_approval("decision", "reject"), approval(False))
control("unknown schema", lambda doc: doc.update(schema="takakazu.placement.assessment-request/2"),
        rejected("unknown schema"))
control("unknown field", lambda doc: doc.update(policy={"version": 0}), rejected("unknown field `policy`"))
control("unknown field in evidence", set_field(ASSURANCE, "weight", 2), rejected("unknown field `weight`"))
control("missing field", lambda doc: doc.pop("scope"), rejected("missing field `scope`"))
control("unknown status", set_field(ASSURANCE, "status", "verified"), rejected("unknown value `verified`"))
control("unknown destination", lambda doc: doc.update(destination="mathlib"),
        rejected("unknown value `mathlib`"))
control("not JSON", lambda doc: doc.update(schema=None), rejected("expected a string"))

code, out, err = run("{not json")
if code != 2 or out or "not JSON" not in err:
    fail(f"control malformed text: exit {code}")
else:
    print("caught: malformed text")


# Dependency closures.
def closure_control(name, packages, roots, verdict, listed, exit_status, destination="shared-math"):
    doc = {"schema": "takakazu.placement.dependency-graph/1", "destination": destination,
           "roots": roots, "packages": [{"name": n, "requires": r} for n, r in packages]}
    code, out, err = run(doc)
    rep = json.loads(out) if out else None
    if rep is None or (code, rep["verdict"], rep["packages"]) != (exit_status, verdict, listed):
        fail(f"closure control {name}: exit {code}, {rep or err.strip()}")
    else:
        print(f"caught: {name}")


closure_control("cycle within the allowed packages",
                [("r", ["mathlib"]), ("mathlib", ["batteries"]), ("batteries", ["mathlib"])],
                ["r"], "allowed", [], 0)
closure_control("cycle through a forbidden package",
                [("r", ["a"]), ("a", ["b"]), ("b", ["a", "evidentc"]), ("evidentc", [])],
                ["r"], "forbidden", ["a", "b", "evidentc"], 1)
closure_control("cycle through the root",
                [("r", ["mathlib"]), ("mathlib", ["r"])], ["r"], "allowed", [], 0)
closure_control("incomplete graph", [("r", ["mathlib", "unlisted"]), ("mathlib", [])],
                ["r"], "incomplete", ["unlisted"], 2)
# The shared cores allow their own package, and only through what it requires: an experiment
# that requires evidentc (which requires evident) and nothing else is allowed for
# evidentc-core; mathlib or another experiment beside it is forbidden.
SHARED = [("evidentc", ["evident"]), ("evident", [])]
closure_control("evidentc-core: an experiment that requires evidentc only",
                [("e", ["evidentc"])] + SHARED, ["e"], "allowed", [], 0, "evidentc-core")
closure_control("evidentc-core: an experiment that also requires mathlib",
                [("e", ["evidentc", "mathlib"]), ("mathlib", ["batteries"]), ("batteries", [])] + SHARED,
                ["e"], "forbidden", ["batteries", "mathlib"], 1, "evidentc-core")
closure_control("evidentc-core: an experiment that also requires another experiment",
                [("e", ["evidentc", "other/package"]), ("other/package", ["evidentc"])] + SHARED,
                ["e"], "forbidden", ["other/package"], 1, "evidentc-core")
closure_control("evident-std-core: an experiment that requires evident only",
                [("e", ["evident"]), ("evident", [])], ["e"], "allowed", [], 0,
                "evident-std-core")
closure_control("evident-std-core: an experiment that requires evidentc",
                [("e", ["evidentc"])] + SHARED, ["e"], "forbidden", ["evidentc"], 1,
                "evident-std-core")
# Shared mathematics allows mathlib and evident (version 4), and still forbids evidentc, also
# when only evident would reach it.
closure_control("shared-math: an experiment that requires mathlib and evident",
                [("e", ["mathlib", "evident"]), ("mathlib", ["batteries"]), ("batteries", [])] + SHARED,
                ["e"], "allowed", [], 0)
closure_control("shared-math: an experiment that requires evidentc",
                [("e", ["mathlib", "evidentc"]), ("mathlib", [])] + SHARED,
                ["e"], "forbidden", ["evidentc"], 1)
closure_control("shared-math: an evident that required evidentc",
                [("e", ["evident"]), ("evident", ["evidentc"]), ("evidentc", [])],
                ["e"], "forbidden", ["evidentc"], 1)
code, out, err = run({"schema": "takakazu.placement.dependency-graph/1", "destination": "retain",
                      "roots": [], "packages": []})
if code != 2 or "no dependency-closure rule" not in err:
    fail(f"closure control destination without a rule: exit {code}")
else:
    print("caught: closure for a destination without a closure rule")

if failures:
    print(f"{len(failures)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("OK: assessments reproduced, controls caught")

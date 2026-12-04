#!/usr/bin/env python3
"""Record what a check observed, and verify the tested claims of manifests against it.

A claim of status `tested` names what was run: tool versions, platforms, numbers of inputs,
numbers of mismatches. The generator writes that text; this script makes sure the text says
what the check observed. A check writes a record, a flat JSON object of observed values,
built from the output of the tools it runs (`set`, `grab`, `grab-all`, `lock`), and then
verifies its manifests against the record and a rules file (`verify`). The manifest is not
regenerated from the record, so the generated text never depends on the machine that ran
the check; the check fails instead when the text and the record disagree.

Subcommands:

  set RECORD KEY VALUE
      Record VALUE under KEY (RECORD is created if missing). Recording a different value
      under a key that already has one fails, so a value recorded by several runs of a step
      must be the same in each.
  grab RECORD KEY LOG REGEX
      Record group 1 of REGEX, which must match at least one line of the file LOG, with the
      same value on every line it matches.
  grab-all RECORD PREFIX LOG REGEX
      For every line of LOG that REGEX matches (at least one), record each named group G
      other than `key` under PREFIX + (group `key`) + "." + G; and, for each G whose values
      are all integers, their sum under PREFIX + "total." + G.
  lock RECORD PREFIX LOCKFILE CRATE...
      Record the version of each CRATE in the Cargo.lock LOCKFILE under PREFIX + CRATE; the
      lock file must hold exactly one version of it. CRATE@V selects, among several versions,
      the one that starts with V (for example syn@2), and is recorded under PREFIX + CRATE. cargo runs with --locked, so these are
      the versions that were built.
  verify RECORD RULES MANIFEST...
      Check the claims of the manifests against the rules (below) and the records; exit
      code 1 on any failure.
  teeth RECORD RULES MANIFEST CLAIM OLD NEW
      Negative control: a copy of MANIFEST in which the text OLD of claim CLAIM (evidence or
      scope, exactly one occurrence) is replaced by NEW must fail `verify` on that claim.
  same COMMITTED NEW
      Compare two records, ignoring the key `date`; exit code 1 when they differ. A run
      script that cannot run in CI compares its fresh record with the committed one.
  self-test
      Check the messages of `verify` and the reading of CI's tool versions, on small files
      written to a temporary directory.

Rules file. One rule per line, `CLAIM<TAB>TEMPLATE`; blank lines and lines starting with
`#` are ignored. CLAIM is a claim id, or `ID/further` for the further supports of claim ID.
A line `[PATH]` starts a section whose rules apply only to the manifest whose path ends with
PATH.json (for example `[random/chip_word]`); rules before the first section apply to every
manifest. A line `record PREFIX PATH` adds the record at PATH (relative to the rules file,
typically a committed record of a run that CI cannot repeat) under PREFIX: its key K is
then PREFIX.K. TEMPLATE is one of:

  TEXT            TEXT with each {KEY} replaced by the recorded value must occur in the
                  evidence or the scope of every entry of the claim. A missing key fails.
  if:KEY TEXT     the same, when KEY is recorded; otherwise reported as not checked in this
                  run (for checks that only run with an option such as --exhaustive).
  @EXPERIMENT     the claim is passed through unchanged from the manifest of
                  experiments/EXPERIMENT, whose check verifies it; that experiment's rules
                  file must have a rule for it.
  !unrecorded WHY no record of the run exists; reported on every run, never counted as
                  verified. Only for an entry that is not tested (for example unknown, with
                  evidence that says the run was not recorded): on a tested entry it fails,
                  since a tested entry states what a recorded run observed.

Every tested entry (a claim of status tested, or a tested further support) must have at
least one rule; a rule must name a claim of a manifest it applies to (of any status).

Tool versions. The claims name the versions that CI runs with (`env` in
.github/workflows/experiments.yml) and its host. When a text that uses the recorded `rustc`,
`naga-cli` or `host` is not in a claim, and the same text with CI's values is, `verify`
says that the run used another tool, with both values and how to run with CI's, instead of
the general message. When the text with CI's values is not in the claim either, the general
message stays, with a note of the difference.

Usage: tested-claims.py {set,grab,grab-all,lock,verify,teeth,same,self-test} ...
"""
import json
import os
import re
import sys
import tempfile

PLACEHOLDER = re.compile(r"\{([A-Za-z0-9_.:/@ -]+)\}")


def load_record(path):
    if not os.path.exists(path):
        return {}
    with open(path) as f:
        return json.load(f)


def store(path, key, value):
    rec = load_record(path)
    value = str(value).strip()
    if not value:
        sys.exit(f"tested-claims: empty value for {key}")
    if key in rec and rec[key] != value:
        sys.exit(f"tested-claims: {key} already recorded as {rec[key]!r}, now {value!r}")
    rec[key] = value
    with open(path, "w") as f:
        json.dump(rec, f, indent=2, sort_keys=True)
        f.write("\n")


def grab(record, key, log, regex):
    with open(log) as f:
        found = [m.group(1) for m in map(re.compile(regex).search, f) if m]
    if len(set(found)) != 1:
        sys.exit(f"tested-claims: {regex!r} matches {len(found)} lines of {log} with the values "
                 f"{sorted(set(found))}, expected one value")
    store(record, key, found[0])


def grab_all(record, prefix, log, regex):
    pattern = re.compile(regex)
    n = 0
    totals = {}
    with open(log) as f:
        for line in f:
            m = pattern.search(line)
            if not m:
                continue
            n += 1
            for g, v in m.groupdict().items():
                if g != "key":
                    store(record, f"{prefix}{m.group('key')}.{g}", v)
                    totals.setdefault(g, []).append(v)
    if n == 0:
        sys.exit(f"tested-claims: {regex!r} matches no line of {log}")
    for g, vs in totals.items():
        if all(v.isdigit() for v in vs):
            store(record, f"{prefix}total.{g}", sum(map(int, vs)))


def lock(record, prefix, lockfile, crates):
    text = open(lockfile).read()
    for spec in crates:
        crate, _, major = spec.partition("@")
        versions = re.findall(r'^name = "' + re.escape(crate) + r'"\nversion = "([^"]+)"', text, re.M)
        versions = [v for v in versions if v.startswith(major + "." if major else "")]
        if len(versions) != 1:
            sys.exit(f"tested-claims: {lockfile} has {len(versions)} versions of {spec}, expected 1")
        store(record, prefix + crate, versions[0])


def parse_rules(path):
    records, rules = {}, []
    section = None
    for n, line in enumerate(open(path), 1):
        line = line.rstrip("\n")
        if not line.strip() or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            section = line[1:-1]
            continue
        if line.startswith("record "):
            _, prefix, rel = line.split(" ", 2)
            records[prefix] = os.path.join(os.path.dirname(path), rel)
            continue
        if "\t" not in line:
            sys.exit(f"{path}:{n}: expected CLAIM<TAB>TEMPLATE")
        claim, template = line.split("\t", 1)
        rules.append({"where": f"{path}:{n}", "section": section, "claim": claim, "template": template})
    return records, rules


def entries(manifest):
    """The claims of a manifest as (key, status, text): key is the id, or ID/further."""
    out = []
    for c in json.load(open(manifest))["claims"]:
        out.append((c["claim"], c["status"], c["evidence"] + "\n" + c["scope"]))
        for s in c.get("further_supports", []):
            out.append((c["claim"] + "/further", s["status"], s["evidence"] + "\n" + s["scope"]))
    return out


def applies(rule, manifest):
    s = rule["section"]
    return s is None or manifest.endswith("/" + s + ".json") or manifest == s + ".json"


def render(template, record):
    missing = [k for k in PLACEHOLDER.findall(template) if k not in record]
    if missing:
        return None, missing
    return PLACEHOLDER.sub(lambda m: record[m.group(1)], template), []


WORKFLOW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".github", "workflows",
                        "experiments.yml")
# The host of the CI runners, which no file states in a form to read.
PINNED_HOST = "x86_64 Linux"


def pinned_values(workflow=WORKFLOW):
    """What CI records under the keys that differ between machines, as
    {key: (value, how to run with it)}; the host only, when the workflow cannot be read."""
    pins = {"host": (PINNED_HOST, f"run the check on {PINNED_HOST}")}
    try:
        with open(workflow, encoding="utf-8") as f:
            text = f.read()
    except (OSError, ValueError):
        return pins
    for key, variable, how in (
            ("rustc", "RUST_TOOLCHAIN", "rustup toolchain install {v} --profile minimal, then run "
                                        "the check with RUSTUP_TOOLCHAIN={v}"),
            ("naga-cli", "NAGA_CLI_VERSION", "cargo install naga-cli --locked --version {v}")):
        m = re.search(rf"^\s*{variable}:\s*[\"']?([^\s\"'#]+)[\"']?\s*(#.*)?$", text, re.M)
        if m:
            pins[key] = (m.group(1), how.format(v=m.group(1)))
    return pins


def other_tools(template, record, pins):
    """The keys of the template whose recorded value is not CI's, each as a sentence with
    both values and how to run with CI's; and the template rendered with CI's values."""
    keys = [k for k in dict.fromkeys(PLACEHOLDER.findall(template))
            if k in pins and record[k] != pins[k][0]]
    sentences = [f"this run used {k} {record[k]}, but the claims are written for CI's {k} "
                 f"{pins[k][0]}. To run with it: {pins[k][1]}." for k in keys]
    return sentences, render(template, {**record, **{k: pins[k][0] for k in keys}})[0]


def verify(record_path, rules_path, manifests, quiet=False, partial=False, pins=pinned_values):
    # pins is called at most once, and only when a rendered text is not in its claim.
    """Returns the list of failures, each a string that starts with the claim id. With
    partial, MANIFESTS may be a part of the manifests that the rules are for: a rule that
    applies to none of them is skipped."""
    record = load_record(record_path)
    extra, rules = parse_rules(rules_path)
    failures, notes = [], []
    loaded = []
    for prefix, path in extra.items():
        if not os.path.exists(path):
            failures.append(f"record {prefix}: {path} does not exist")
        for k, v in load_record(path).items():
            record[f"{prefix}.{k}"] = v
    covered = set()
    checked = 0
    for rule in rules:
        hit = partial and not any(applies(rule, m) for m in manifests)
        for manifest in manifests:
            if not applies(rule, manifest):
                continue
            for key, status, text in entries(manifest):
                if key != rule["claim"]:
                    continue
                hit = True
                covered.add((manifest, key))
                t = rule["template"]
                label = f"{key} ({manifest})"
                if t.startswith("@"):
                    other = os.path.join(os.path.dirname(os.path.abspath(rules_path)), "..", t[1:],
                                         "tested-claims.txt")
                    if not os.path.exists(other):
                        failures.append(f"{label}: {rule['where']}: no rules file {other}")
                    elif not any(r["claim"] == key and not r["template"].startswith(("@", "!"))
                                 for r in parse_rules(other)[1]):
                        failures.append(f"{label}: {rule['where']}: {other} has no rule for {key}")
                    continue
                if t.startswith("!unrecorded"):
                    if status == "tested":
                        failures.append(f"{label}: {rule['where']}: tested, but the rule says no record of "
                                        f"the run exists; record the run, or lower the status")
                    else:
                        notes.append(f"NOT VERIFIED, no record of the run: {label}: "
                                     f"{t[len('!unrecorded'):].strip()}")
                    continue
                if t.startswith("if:"):
                    cond, t = t[3:].split(" ", 1)
                    if cond not in record:
                        notes.append(f"not checked in this run ({cond} not recorded): {label}: {t}")
                        continue
                text_expected, missing = render(t, record)
                if missing:
                    failures.append(f"{label}: {rule['where']}: no value is recorded for {', '.join(missing)}")
                elif text_expected not in text:
                    if not loaded:
                        loaded.append(pins())
                    sentences, with_ci = other_tools(t, record, loaded[0])
                    general = (f"{label}: {rule['where']}: the claim does not say what the check "
                               f"observed: expected the text {text_expected!r}")
                    if not sentences:
                        failures.append(general)
                    elif with_ci in text:
                        failures.append(f"{label}: {rule['where']}: {' '.join(sentences)} Do not edit "
                                        f"the claim to match this machine. (The text rendered from "
                                        f"this run, {text_expected!r}, is not in the claim.)")
                    else:
                        failures.append(f"{general}. The text with CI's values, {with_ci!r}, is not "
                                        f"in the claim either. Note: {' '.join(sentences)}")
                else:
                    checked += 1
        if not hit:
            failures.append(f"{rule['claim']}: {rule['where']}: no such claim in the manifests it applies to")
    tested = 0
    for manifest in manifests:
        for key, status, _ in entries(manifest):
            if status != "tested":
                continue
            tested += 1
            if (manifest, key) not in covered:
                failures.append(f"{key} ({manifest}): tested, but no rule of {rules_path} says which "
                                f"observed values it states")
    if not quiet:
        for n in notes:
            print(n)
        print(f"tested claims: {tested} entries in {len(manifests)} manifest(s); {checked} rule checks "
              f"against the record passed; {len(failures)} failure(s)")
        for f in failures:
            print("FAIL: " + f, file=sys.stderr)
    return failures


def teeth(record, rules, manifest, claim, old, new):
    data = json.load(open(manifest))
    hits = 0
    for c in data["claims"]:
        targets = [c] if c["claim"] == claim else []
        if claim.endswith("/further") and c["claim"] == claim[: -len("/further")]:
            targets = c.get("further_supports", [])
        for t in targets:
            for field in ("evidence", "scope"):
                hits += t[field].count(old)
                t[field] = t[field].replace(old, new)
    if hits != 1:
        sys.exit(f"tested-claims teeth: {old!r} occurs {hits} times in {claim} of {manifest}, expected 1")
    with tempfile.TemporaryDirectory() as d:
        # Keep the manifest's path suffix, which selects the sections of the rules.
        copy = os.path.join(d, os.path.relpath(os.path.abspath(manifest), "/"))
        os.makedirs(os.path.dirname(copy))
        with open(copy, "w") as f:
            json.dump(data, f)
        failures = verify(record, rules, [copy], quiet=True, partial=True)
    mine = [f for f in failures if f.startswith(claim + " ")]
    if not mine or len(mine) != len(failures):
        sys.exit(f"tested-claims teeth: {claim} with {old!r} replaced by {new!r}: expected failures of "
                 f"{claim} only, got {failures}")
    print(f"teeth: {claim} with {old!r} replaced by {new!r} fails verification: {mine[0]}")


def same(committed, new):
    a = {k: v for k, v in load_record(committed).items() if k != "date"}
    b = {k: v for k, v in load_record(new).items() if k != "date"}
    if a == b:
        print(f"the run observed what {committed} records (recorded {load_record(committed).get('date')})")
        return 0
    for k in sorted(set(a) | set(b)):
        if a.get(k) != b.get(k):
            print(f"{k}: recorded {a.get(k)!r}, observed {b.get(k)!r}", file=sys.stderr)
    print(f"the run differs from {committed}. If this run is the one to claim, copy {new} to "
          f"{committed}, update the claims that name it, and regenerate.", file=sys.stderr)
    return 1


def self_test():
    """The messages of verify (the general one with CI's tools, the one that names both
    versions when only the tools differ, the general one with a note when the claim is wrong
    as well), and the reading of CI's values from a workflow file."""
    pins = {"rustc": ("1.2.3", "use rustc 1.2.3"), "naga-cli": ("4.5.6", "use naga-cli 4.5.6"),
            "host": (PINNED_HOST, "use that host")}
    claim = {"claim": "c", "status": "tested", "scope": "on 12 inputs with rustc 1.2.3",
             "evidence": f"with rustc 1.2.3 on {PINNED_HOST}, naga-cli 4.5.6"}
    rules = ("c\twith rustc {rustc} on {host}\nc\tnaga-cli {naga-cli}\n"
             "c\ton {inputs} inputs with rustc {rustc}\n")
    ci = {"rustc": "1.2.3", "host": PINNED_HOST, "naga-cli": "4.5.6", "inputs": "12"}
    general = "the claim does not say what the check observed: expected the text "
    rustc = "this run used rustc 1.2.2, but the claims are written for CI's rustc 1.2.3. To run with it: use rustc 1.2.3."
    host = "this run used host arm64 Darwin, but the claims are written for CI's host x86_64 Linux."
    # (name, record, texts every failure has between them, texts none has, failures)
    cases = [
        ("the tools of CI and a true claim", ci, [], [], 0),
        ("the tools of CI and a wrong count", {**ci, "inputs": "13"},
         [general + "'on 13 inputs with rustc 1.2.3'"], ["this run used", "Note:"], 1),
        ("another rustc", {**ci, "rustc": "1.2.2"},
         [rustc + " Do not edit the claim", "'with rustc 1.2.2 on x86_64 Linux', is not in the claim",
          "'on 12 inputs with rustc 1.2.2', is not in the claim"], [general], 2),
        ("another naga-cli", {**ci, "naga-cli": "4.5.7"},
         ["this run used naga-cli 4.5.7, but the claims are written for CI's naga-cli 4.5.6. "
          "To run with it: use naga-cli 4.5.6. Do not edit"], [general, "rustc 1.2.3."], 1),
        ("another rustc and another host", {**ci, "rustc": "1.2.2", "host": "arm64 Darwin"},
         [rustc + " " + host], [general], 2),
        ("another rustc and a wrong count, in one rule", {**ci, "rustc": "1.2.2", "inputs": "13"},
         [general + "'on 13 inputs with rustc 1.2.2'. The text with CI's values, 'on 13 inputs "
          "with rustc 1.2.3', is not in the claim either. Note: " + rustc], [], 2),
    ]
    with tempfile.TemporaryDirectory() as d:
        paths = [os.path.join(d, n) for n in ("record.json", "rules.txt", "manifest.json")]
        with open(paths[1], "w") as f:
            f.write(rules)
        with open(paths[2], "w") as f:
            json.dump({"claims": [claim]}, f)
        for name, record, present, absent, count in cases:
            with open(paths[0], "w") as f:
                json.dump(record, f)
            calls = []
            failures = verify(*paths[:2], [paths[2]], quiet=True, pins=lambda: calls.append(1) or pins)
            got = "\n".join(failures)
            if (len(failures) != count or len(calls) != min(count, 1)
                    or any(p not in got for p in present) or any(a in got for a in absent)):
                sys.exit(f"tested-claims self-test: {name}: {len(calls)} readings of CI's values, "
                         f"unexpected failures {failures}")
        if "Do not edit" in "\n".join(verify(*paths[:2], [paths[2]], quiet=True, pins=lambda: pins)[1:]):
            sys.exit("tested-claims self-test: a wrong claim is reported as a difference of tools only")
        workflow = os.path.join(d, "workflow.yml")
        host_only = {"host": pins["host"][0]}
        for name, content, expected in (
                ("plain and quoted values", b'env:\n  NAGA_CLI_VERSION: 4.5.6  # naga\n  RUST_TOOLCHAIN: "1.2.3"\n',
                 {**host_only, "rustc": "1.2.3", "naga-cli": "4.5.6"}),
                ("invalid UTF-8", b"env:\n  RUST_TOOLCHAIN: 1.2.3\n\xff\n", host_only),
                ("no file", None, host_only)):
            if content is None:
                os.remove(workflow)
            else:
                with open(workflow, "wb") as f:
                    f.write(content)
            got = {k: v[0] for k, v in pinned_values(workflow).items()}
            if got != expected:
                sys.exit(f"tested-claims self-test: workflow with {name}: read {got}, expected {expected}")
    found = pinned_values()
    for key in ("rustc", "naga-cli", "host"):
        if key not in found:
            sys.exit(f"tested-claims self-test: no pinned value of {key} found in {WORKFLOW}")
    print(f"tested-claims self-test passed: {len(cases)} cases of verify, 3 of the workflow; CI's values: "
          + ", ".join(f"{k} {v[0]}" for k, v in sorted(found.items())))


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    cmd, args = argv[1], argv[2:]
    if cmd == "set" and len(args) == 3:
        store(*args)
    elif cmd == "grab" and len(args) == 4:
        grab(*args)
    elif cmd == "grab-all" and len(args) == 4:
        grab_all(*args)
    elif cmd == "lock" and len(args) >= 4:
        lock(args[0], args[1], args[2], args[3:])
    elif cmd == "verify" and len(args) >= 3:
        return 1 if verify(args[0], args[1], args[2:]) else 0
    elif cmd == "teeth" and len(args) == 6:
        teeth(*args)
    elif cmd == "same" and len(args) == 2:
        return same(*args)
    elif cmd == "self-test" and not args:
        self_test()
    else:
        sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

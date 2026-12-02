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

Usage: tested-claims.py {set,grab,grab-all,lock,verify,teeth,same} ...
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


def verify(record_path, rules_path, manifests, quiet=False, partial=False):
    """Returns the list of failures, each a string that starts with the claim id. With
    partial, MANIFESTS may be a part of the manifests that the rules are for: a rule that
    applies to none of them is skipped."""
    record = load_record(record_path)
    extra, rules = parse_rules(rules_path)
    failures, notes = [], []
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
                    failures.append(f"{label}: {rule['where']}: the claim does not say what the check "
                                    f"observed: expected the text {text_expected!r}")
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
    else:
        sys.exit(__doc__)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

#!/usr/bin/env python3
"""The exhaustive checks on the trial's own grid output (PREREGISTRATION.md, Predictions).

Usage:
  grid_checks.py plain PLAIN AUXPLAIN                 P16 (the check and Plan.check), P17, P18-O
  grid_checks.py feasible FEASIBLE AUXFEASIBLE PLAIN  P18-F, P20(b), P21(a), (b), (c)
  grid_checks.py allowing FILE p27|p28                P27, P28 (the grid of AllowingGrid.lean)
  grid_checks.py checks FILE p30|p31                  P30, P31 (the grid of ChecksGrid.lean)
  grid_checks.py same A B                             P32(a): the lines of A and B are the same

Every file has one JSON object per line. The comparison with oracle A is compare.py's; this
reads only the product's output (and, for the labels, the label of each offer that
PREREGISTRATION.md states: the subject of `oI` is the text of `direct`). Prints, per property,
the number of cells checked and every cell that fails it, then `PASS <property>` or
`FAIL <property>`. Exit code 0 when every property passes, 1 otherwise.
"""
import json
import sys

KEYS = ("list", "sites", "request", "quality", "claims")
LABEL = {"direct": "TD", "split": "TS", "fixed": "TF", "impostor": "TD"}


def read(path):
    with open(path) as f:
        rows = [json.loads(l) for l in f if l.strip()]
    if not rows:  # deviation D8: an empty grid passed every property vacuously
        raise ValueError(f"{path}: no line")
    return rows


def key(o, *extra):
    return tuple(json.dumps(o[k], sort_keys=True) for k in KEYS + extra)


class Report:
    def __init__(self):
        self.ok = True

    def prop(self, name, checked, failures, note=""):
        print(f"{name}: {checked} cells checked, {len(failures)} fail{(', ' + note) if note else ''}")
        for f in failures[:50]:
            print(f"  {name} fails: {f}")
        if len(failures) > 50:
            print(f"  ... {len(failures) - 50} more")
        print(("PASS " if not failures else "FAIL ") + name)
        self.ok &= not failures


def plain(r, path, auxpath):
    lines, aux = read(path), read(auxpath)
    # P16: Offer.check and Plan.check agree; `passes` exactly when the text has the offer's label.
    fails = []
    for a in aux:
        if a["offerCheck"] != a["planCheck"]:
            fails.append(f"{key(a)} Offer.check {a['offerCheck']} Plan.check {a['planCheck']}")
        if a["label"] != LABEL.get(a["offer"]):
            fails.append(f"{key(a)} label {a['label']} of {a['offer']}")
    byk = {key(a): a for a in aux}
    for o in lines:
        if o["decision"] != "chosen":
            continue
        a = byk.get(key(o))
        if a is None:
            fails.append(f"{key(o)} chosen without an auxiliary line")
            continue
        passes = a["offerCheck"] == ["passes:" + LABEL.get(o["offer"], "?")]
        if (o["check"] == "passes") != passes:
            fails.append(f"{key(o)} check {o['check']} but Offer.check {a['offerCheck']}")
    r.prop("P16 (Offer.check, Plan.check, label)", len(aux), fails)
    # P17: every decision other than `chosen` gives no offer.
    fails = [f"{key(o)} {o['decision']} offer {o['offer']}" for o in lines
             if o["decision"] != "chosen" and o["offer"] is not None]
    r.prop("P17 (no offer unless chosen)", len(lines), fails)
    # P18-O: where the impostor is chosen, the subset holds K5.
    chosen = [o for o in lines if o["offer"] == "impostor"]
    fails = [str(key(o)) for o in chosen if "K5" not in o["claims"]]
    r.prop("P18-O (impostor chosen only with K5)", len(chosen), fails)


def feasible(r, path, auxpath, plainpath):
    lines, aux, plains = read(path), read(auxpath), read(plainpath)
    returned = [o for o in lines if o["offer"] is not None]
    fails = [str(key(o)) for o in returned if o["offer"] == "impostor" and "K5" not in o["claims"]]
    r.prop("P18-F (impostor returned only with K5)",
           sum(1 for o in returned if o["offer"] == "impostor"), fails)
    # P20(b): every offer returned passes Offer.check and Plan.check with its label's text.
    byk = {key(a): a for a in aux}
    fails = []
    for o in returned:
        a = byk.get(key(o))
        want = ["passes:" + LABEL.get(o["offer"], "?")]
        if a is None:
            fails.append(f"{key(o)} no auxiliary line")
        elif a["offerCheck"] != want or a["planCheck"] != want:
            fails.append(f"{key(o)} {o['offer']}: Offer.check {a['offerCheck']} Plan.check {a['planCheck']}")
    if len(aux) != len(returned):
        fails.append(f"{len(aux)} auxiliary lines for {len(returned)} offers returned")
    r.prop("P20(b) (every returned offer passes the check)", len(returned), fails)
    # P21(a): L1 and L2 give the same keys.
    fields = ("decision", "names", "subjects", "offer", "label", "tieRule")
    other = {key(o)[1:]: o for o in lines if o["list"] == "L2"}
    fails, n = [], 0
    for o in lines:
        if o["list"] != "L1":
            continue
        n += 1
        t = other.get(key(o)[1:])
        if t is None or any(o[f] != t[f] for f in fields):
            fails.append(str(key(o)))
    r.prop("P21(a) (L1 and L2 agree)", n, fails)
    # P21(b): a plain choice that passes the check is the feasible offer, with no tie rule.
    feas = {key(o): o for o in lines}
    fails, n = [], 0
    for p in plains:
        if p["decision"] == "chosen" and p["check"] == "passes":
            n += 1
            f = feas.get(key(p))
            if f is None or f["offer"] != p["offer"] or f["tieRule"] is not None:
                fails.append(f"{key(p)} plain {p['offer']} feasible {f and (f['offer'], f['tieRule'])}")
    r.prop("P21(b) (plain choice that passes = feasible offer)", n, fails)
    # P21(c): under R1 without K7, no offer.
    sel = [o for o in lines if o["request"] == "R1" and "K7" not in o["claims"]]
    fails = [str(key(o)) for o in sel if o["offer"] is not None]
    r.prop("P21(c) (R1 without K7: no offer)", len(sel), fails)


def allowing(r, path, which):
    lines = read(path)
    if which == "p27":
        fails, shown = [], 0
        for o in lines:
            hit = set(o["ownUnmet"]) & set(o["allowingExcludedAssurance"])
            if hit:
                fails.append(f"{key(o)} excluded on the allowing path: {sorted(hit)}")
            if set(o["ownUnmet"]) & set(o["plainExcludedAssurance"]):
                shown += 1
        r.prop("P27 (allowing admits every candidate whose own requirement is unmet)", len(lines),
               fails, f"{shown} cells where selectWith excludes such a candidate")
    else:
        fails = [str(key(o)) for o in lines if o["same"] is not True]
        r.prop("P28 (selectWithAllowing with nothing allowed = selectWith)", len(lines), fails)


def checks(r, path, which):
    lines = read(path)
    if which == "p30":
        sel = [o for o in lines if o["excludedAssurance"] is True]
        fails = [f"{key(o)} {o['candidate']}: own {o['ownAssurance']} diagnose {o['diagnoseAssurance']}"
                 for o in sel if o["ownFlagged"] or o["diagnoseFlagged"]]
        na = sum(1 for o in sel if o["ownAssurance"] == "notApplicable"
                 and o["diagnoseAssurance"] == "notApplicable")
        r.prop("P30 (excluded on assurance, diagnostics do not flag it)", len(sel), fails,
               f"{na} with assurance notApplicable in both")
    else:
        fails = [f"{key(o)} {o['candidate']}: checkMet {o['checkMet']} flagged {o['ownFlagged']} "
                 f"ownInItems {o['ownInItems']}" for o in lines
                 if o["ownFlagged"] != (not o["checkMet"]) or not o["ownInItems"]]
        gated = sum(1 for o in lines if o["diagnoseFlagged"] != (not o["checkMet"]))
        r.prop("P31 (assurance flagged exactly when check is not met; own in the items)",
               len(lines), fails,
               f"{gated} candidate lines where the gated diagnostics (diagnose) differ from that")


def same(r, a, b):
    la, lb = read(a), read(b)
    ka = {json.dumps(o, sort_keys=True) for o in la}
    kb = {json.dumps(o, sort_keys=True) for o in lb}
    fails = [f"only in {a}: {x}" for x in sorted(ka - kb)] + [f"only in {b}: {x}" for x in sorted(kb - ka)]
    if len(la) != len(lb):
        fails.append(f"{len(la)} lines against {len(lb)}")
    r.prop(f"P32(a) ({a} = {b})", len(la), fails)


def main(argv):
    r = Report()
    try:
        if argv[:1] == ["plain"] and len(argv) == 3:
            plain(r, argv[1], argv[2])
        elif argv[:1] == ["feasible"] and len(argv) == 4:
            feasible(r, argv[1], argv[2], argv[3])
        elif argv[:1] == ["allowing"] and len(argv) == 3 and argv[2] in ("p27", "p28"):
            allowing(r, argv[1], argv[2])
        elif argv[:1] == ["checks"] and len(argv) == 3 and argv[2] in ("p30", "p31"):
            checks(r, argv[1], argv[2])
        elif argv[:1] == ["same"] and len(argv) == 3:
            same(r, argv[1], argv[2])
        else:
            print(__doc__, file=sys.stderr)
            return 2
    except (OSError, ValueError, KeyError) as e:
        print(f"grid_checks: {e}", file=sys.stderr)
        return 2
    return 0 if r.ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

#!/usr/bin/env python3
"""Selection oracle: enumerates the finite grid of SELECT_SPEC.md and prints
one JSON line per cell on standard output: 2*5*4*2*5*256 = 102,400 lines
(the specification's stated total of 51,200 is an arithmetic slip).

Usage: python3 -I select_oracle.py
No arguments, no input, Python 3 standard library only.
"""

import json
import sys

PROVEN = 2
TESTED = 1

# Offers: name -> (site, label, claim id, maxError, divisions)
OFFERS = {
    "direct": ("rust", "TD", "scale.direct.realizes", 0, 1),
    "split": ("rust", "TS", "scale.split.realizes", 0, 3),
    "fixed": ("wgsl", "TF", "scale.fixed.realizes", 2, 0),
    "impostor": ("rust", "TD", "scale.split.realizes", 0, 1),
}

FULL = (0, 65535)

# Claims: name -> (id, level, subject or None, range or None, assumptions)
CLAIMS = [
    ("K1", "scale.direct.realizes", PROVEN, ("rust", "TD"), FULL, ()),
    ("K2", "scale.split.realizes", PROVEN, ("rust", "TS"), FULL, ()),
    ("K3", "scale.fixed.realizes", PROVEN, ("wgsl", "TF"), FULL, ()),
    ("K4", "scale.direct.realizes", TESTED, ("rust", "TD"), FULL, ()),
    ("K5", "scale.split.realizes", PROVEN, ("rust", "TD"), FULL, ()),
    ("K6", "scale.direct.realizes", PROVEN, ("rust", "TS"), FULL, ()),
    ("K7", "scale.reviewed", PROVEN, None, None, ()),
    ("K8", "scale.fixed.realizes", PROVEN, ("wgsl", "TF"), (0, 65534), ()),
]

# Requirement: (id, level, subject or None, range or None)
REVIEWED = ("scale.reviewed", PROVEN, None, None)
REQUESTS = [("R0", []), ("R1", [REVIEWED])]

# Quality: name -> (hard bound on maxError or None, objectives, tie rule)
QUALITIES = [
    ("QA", None, ["maxError", "divisions"], "refuse"),
    ("QC2", 2, ["divisions"], "refuse"),
    ("QC0", 0, ["divisions"], "refuse"),
    ("QT", None, ["maxError"], "refuse"),
    ("QL", None, ["maxError"], "leastName"),
]

LISTS = [
    ("L1", ["split", "fixed", "direct"]),
    ("L2", ["direct", "fixed", "split"]),
    ("L3", ["impostor", "split"]),
    ("L4", ["direct", "impostor", "split", "fixed"]),
    ("L5", ["direct", "split", "direct"]),
]

SITES = [[], ["rust"], ["wgsl"], ["rust", "wgsl"]]
MODES = ["plain", "feasible"]


def reads(claim, req):
    _, cid, _, csubj, _, _ = claim
    rid, _, rsubj, _ = req
    return cid == rid and csubj == rsubj


def covers(claim, req):
    crange = claim[4]
    rrange = req[3]
    if crange is None and rrange is None:
        return True
    if crange is None or rrange is None:
        return False
    return crange[0] <= rrange[0] and rrange[1] <= crange[1]


def supports(claim, req):
    level = claim[2]
    assumptions = claim[5]
    return reads(claim, req) and covers(claim, req) and level >= req[1] and not assumptions


def met(req, claims):
    for c in claims:
        if not supports(c, req):
            continue
        same = [d for d in claims if reads(d, req) and d[4] == c[4]]
        if all(d[2] >= req[1] and not d[5] for d in same):
            return True
    return False


def own_requirement(name):
    site, label, cid, _, _ = OFFERS[name]
    return (cid, PROVEN, (site, label), FULL)


def metric(name, objective):
    _, _, _, max_error, divisions = OFFERS[name]
    return {"maxError": max_error, "divisions": divisions}[objective]


def decide(mode, offers, sites, further, quality, claims):
    """Steps (1)-(6). Returns (decision, names, subjects)."""
    _, bound, objectives, tie_rule = quality
    if mode == "feasible":
        kept = [o for o in offers if OFFERS[o][0] in sites]
    else:
        kept = list(offers)
    if not kept:
        return "refused", [], []
    rep_names = sorted({o for o in kept if kept.count(o) > 1})
    if rep_names:
        return "duplicateNames", rep_names, []
    subjects = [OFFERS[o][0] + ":" + OFFERS[o][1] for o in kept]
    rep_subjects = sorted({s for s in subjects if subjects.count(s) > 1})
    if rep_subjects:
        return "duplicateSubjects", [], rep_subjects
    left = []
    for o in kept:
        if bound is not None and OFFERS[o][3] > bound:
            continue
        reqs = [own_requirement(o)] + (list(further) if mode == "feasible" else [])
        if not all(met(r, claims) for r in reqs):
            continue
        left.append(o)
    if not left:
        return "refused", [], []
    for objective in objectives:
        least = min(metric(o, objective) for o in left)
        left = [o for o in left if metric(o, objective) == least]
    if len(left) == 1:
        return "chosen", [left[0]], []
    names = sorted(left)
    if tie_rule == "leastName":
        return "tieBroken", names, []
    return "tie", names, []


def cell(mode, list_name, offers, sites, request, quality, m):
    claims = [CLAIMS[j] for j in range(8) if m >> j & 1]
    req_name, further = request
    decision, names, subjects = decide(mode, offers, sites, further, quality, claims)
    offer = None
    tie_rule = None
    if mode == "feasible":
        if decision in ("chosen", "tieBroken"):
            offer = names[0]
        if decision == "tieBroken":
            tie_rule = "leastName"
    elif decision == "chosen":
        offer = names[0]
    label = OFFERS[offer][1] if offer is not None else None
    check = None
    if mode == "plain" and decision == "chosen":
        site = OFFERS[offer][0]
        available = site in sites
        if available and all(met(r, claims) for r in further):
            check = "passes"
        else:
            check = []
            if not available:
                check.append("siteUnavailable:" + site)
            for r in [own_requirement(offer)] + list(further):
                if not met(r, claims):
                    check.append("unmet:" + r[0])
    return {
        "mode": mode,
        "list": list_name,
        "sites": list(sites),
        "request": req_name,
        "quality": quality[0],
        "claims": [c[0] for c in claims],
        "decision": decision,
        "names": names,
        "subjects": subjects,
        "offer": offer,
        "label": label,
        "tieRule": tie_rule,
        "check": check,
    }


def main():
    out = sys.stdout
    for mode in MODES:
        for list_name, offers in LISTS:
            for sites in SITES:
                for request in REQUESTS:
                    for quality in QUALITIES:
                        for m in range(256):
                            obj = cell(mode, list_name, offers, sites, request, quality, m)
                            out.write(json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()

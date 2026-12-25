#!/usr/bin/env python3
"""Predictions of the supplementary trial (section 5 and S3), from the registered oracle's rules
and cell order only (no T, no Lean). Usage: python3 -I predict.py <path to policy_oracle.py>.

Mutations are modelled by hand, from the registered patches:
  M1  own allowed list of the plan check = union of all lists; selection unchanged.
  M6  Generated.adopted = [] (flat names []).
  M13 if a further requirement is asked: selection asks the own requirement allowing nothing and
      the further requirement allowing ["r"] (caller profile); the plan check is unchanged.
  SV  strict view `some []` in every cell with a record.
"""
import hashlib, importlib.util, sys

spec = importlib.util.spec_from_file_location("oracle", sys.argv[1])
O = importlib.util.module_from_spec(spec); spec.loader.exec_module(O)
R = O.Rules()

def names(adopted):
    out = []
    for _, ns in adopted:
        for a in ns:
            if a not in out: out.append(a)
    return out

def select_with(reqs_of, cs):
    admitted = [o for o in O.OFFERS if all(R.met(r, cs) for r in reqs_of(o))]
    if not admitted: return None
    for metric in ("maxError", "divisions"):
        if len(admitted) == 1: break
        best = min(o[metric] for o in admitted)
        admitted = [o for o in admitted if o[metric] == best]
    assert len(admitted) == 1
    return admitted[0]

def analyse(pi, di, ri, cs):
    pol = O.POLICIES[pi]
    sel = R.select(pol, cs)
    out = {"chosen": sel["decision"] == "chosen"}
    if out["chosen"]:
        o = O.OFFER[sel["offer"]]
        reqs = O.plan_requirements(pol, o)
        adopted = [[r, R.adopted(r, cs)] for r in reqs]
        # M1: own list = union of the lists
        lists = [pol["ownAllowed"]] + ([pol["further"]] if pol["further"] is not None else [])
        union = [a for xs in lists for a in xs]
        r0 = dict(reqs[0], allowed=union)
        out["M1_P2"] = R.adopted(r0, cs) != adopted[0][1]
        # M6: record names non-empty
        out["M6_P4"] = names(adopted) != []
    # M13
    out["M13_P4"] = False
    if pol["further"] is not None:
        def sel_reqs(o):
            rs = O.plan_requirements(pol, o)
            return [dict(rs[0], allowed=[]), dict(rs[1], allowed=["r"])]
        o = select_with(sel_reqs, cs)
        if o is not None:
            plan = R.plan(pol, o, cs)
            if "ok" in plan:
                rec = names([[r, R.adopted(r, cs)] for r in sel_reqs(o)])
                out["M13_P4"] = rec != names(plan["ok"]["adopted"])
    out["SV_S3"] = out["chosen"] and not O.is_strict(pol)
    return out

first = {}
count = {"chosen": 0, "SV_S3": 0, "refused": 0}
for pi, di, ri in O.cells():
    cs = O.cell_claims(O.D_LISTS[di], ri)
    a = analyse(pi, di, ri, cs)
    idx = O.cell_index(pi, di, ri)
    for k in ("M1_P2", "M6_P4", "M13_P4", "SV_S3"):
        if a.get(k): count[k] = count.get(k, 0) + 1
        if a.get(k) and k not in first:
            first[k] = (idx, pi, O.D_LISTS[di], ri)
    count["chosen"] += a["chosen"]; count["refused"] += not a["chosen"]
print("grid:", count)
for k, v in sorted(first.items()): print("first", k, v, "policy", O.POLICIES[v[1]],
    "D", [O.D_KINDS[i] if i != O.ABSENT else "absent" for i in v[2]], "R", O.R_KINDS[v[3]])
n, k, chosen, digest = O.subset()
sc = {"chosen": 0, "refused": 0}
for pi, di, ri in chosen:
    cs = O.cell_claims(O.D_LISTS[di], ri)[::-1]
    a = analyse(pi, di, ri, cs)
    sc["chosen"] += a["chosen"]; sc["refused"] += not a["chosen"]
    for k2 in ("M1_P2", "M6_P4", "M13_P4", "SV_S3"):
        if a.get(k2): sc[k2] = sc.get(k2, 0) + 1
print("subset:", n, k, digest, sc)

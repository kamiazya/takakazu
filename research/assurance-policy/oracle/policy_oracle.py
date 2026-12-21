#!/usr/bin/env python3
"""Oracle of the assurance-policy trial.

Written from section 4 of ../PREREGISTRATION.md (rules O1 to O14) and the fixture and grid of
its section 3 (with Amendment 0), before any implementation of the design. It does not call or
copy the library: it reimplements the reading of claims as the rules state it. Python 3,
standard library only. Run with `python3 -I`.

Commands:

  selftest   the oracle self-test of section 4: E1 to E13 on the oracle, then on the two
             weakened copies (O5's allowed test removed; O7 removed), each of which must fail
             exactly the cases the preregistration lists. Exit status 0 only if all hold.
  grid       one JSON line per cell of the grid of section 3, in the order of section 3, with
             the cell's inputs and the oracle's result. Written to standard output only.
  subset     the reverse-order subset of section 3 and Amendment 0: prints the number of cells
             whose two `D` records differ, the stride `k` and the SHA-256 of the subset list,
             then one JSON line per subset cell, evaluated with the claims in reverse order.

Where this transcription disagrees with a rule of the preregistration, the rule holds.
"""

import hashlib
import json
import math
import sys

# ---------------------------------------------------------------------------------------------
# Statuses and their order (O1)
# ---------------------------------------------------------------------------------------------

STATUSES = ("proven", "tested", "assumed", "unknown", "refuted")


def le(a, b):
    """O1: `a <= b` in the order of statuses."""
    if a == "refuted":
        return True
    if a == "unknown":
        return b != "refuted"
    if a == "tested":
        return b in ("tested", "proven")
    if a == "assumed":
        return b in ("assumed", "proven")
    if a == "proven":
        return b == "proven"
    raise ValueError("unknown status: %r" % (a,))


# ---------------------------------------------------------------------------------------------
# Claims and requirements
#
# A claim: {"id", "status", "assumptions", "subject", "range"}.
# A requirement: {"id", "level", "subject", "range", "allowed"}.
# A range is None or a list of [variable, lo, hi].
# ---------------------------------------------------------------------------------------------


def claim(id_, status, assumptions, subject, range_):
    return {"id": id_, "status": status, "assumptions": list(assumptions),
            "subject": subject, "range": range_}


def requirement(id_, level, subject, range_, allowed):
    return {"id": id_, "level": level, "subject": subject, "range": range_,
            "allowed": list(allowed)}


def carried(k):
    """O2."""
    return ([k["id"]] if k["status"] == "assumed" else []) + list(k["assumptions"])


def reads(r, k):
    """O3."""
    return k["id"] == r["id"] and k["subject"] == r["subject"]


def covers(r, k):
    """O4: both ranges absent; or both present and every constraint of `k`'s range has a
    constraint of `r`'s range on the same variable whose interval is inside it."""
    rr, kr = r["range"], k["range"]
    if rr is None and kr is None:
        return True
    if rr is None or kr is None:
        return False
    return all(any(v2 == v and lo <= lo2 and hi2 <= hi for (v2, lo2, hi2) in rr)
               for (v, lo, hi) in kr)


def same_range(a, b):
    """O6: both absent, or the same intervals."""
    if a is None or b is None:
        return a is None and b is None
    return [list(c) for c in a] == [list(c) for c in b]


class Rules:
    """The rules, with the two switches the self-test uses to build its weakened copies.
    The oracle proper is `Rules()`, both switches on."""

    def __init__(self, allowed_test=True, refutation=True):
        self.allowed_test = allowed_test
        self.refutation = refutation

    def good(self, r, k):
        """O5."""
        if not le(r["level"], k["status"]):
            return False
        if self.allowed_test and not all(a in r["allowed"] for a in carried(k)):
            return False
        return True

    def serves(self, r, k, cs):
        """O6."""
        return (reads(r, k) and covers(r, k) and self.good(r, k) and
                all(self.good(r, d) for d in cs
                    if reads(r, d) and same_range(d["range"], k["range"])))

    def refutes(self, r, k):
        """O7."""
        if not self.refutation:
            return False
        if not (reads(r, k) and k["status"] == "refuted"):
            return False
        rr, kr = r["range"], k["range"]
        if rr is not None and kr is not None:
            for (v1, lo1, hi1) in rr:
                for (v2, lo2, hi2) in kr:
                    if v1 == v2 and (hi1 < lo2 or hi2 < lo1):
                        return False
        return True

    def met(self, r, cs):
        """O8."""
        return (any(self.serves(r, k, cs) for k in cs) and
                all(r["level"] == "refuted" for k in cs if self.refutes(r, k)))

    @staticmethod
    def adopted(r, cs):
        """O9."""
        out = []
        for k in cs:
            if reads(r, k):
                for a in carried(k):
                    if a in r["allowed"] and a not in out:
                        out.append(a)
        return out

    def plan(self, pol, o, cs):
        """O11: `{"ok": {"code", "adopted"}}` or `{"refused": [requirement, ...]}`."""
        reqs = plan_requirements(pol, o)
        unmet = [r for r in reqs if not self.met(r, cs)]
        if unmet:
            return {"refused": unmet}
        return {"ok": {"code": code_of(o), "adopted": [[r, self.adopted(r, cs)] for r in reqs]}}

    def select(self, pol, cs):
        """O12: `{"decision": "refused"}` or `{"decision": "chosen", "offer", "metric"}`."""
        admitted = [o for o in OFFERS if "ok" in self.plan(pol, o, cs)]
        if not admitted:
            return {"decision": "refused"}
        if len(admitted) == 1:
            return {"decision": "chosen", "offer": admitted[0]["name"], "metric": None}
        for metric in ("maxError", "divisions"):
            best = min(o[metric] for o in admitted)
            admitted = [o for o in admitted if o[metric] == best]
            if len(admitted) == 1:
                return {"decision": "chosen", "offer": admitted[0]["name"], "metric": metric}
        # The fixture's values separate every pair of offers; a tie is outside the rules.
        raise AssertionError("tie after every objective: %r" % ([o["name"] for o in admitted],))

    def plain(self, pol, o, cs):
        """O14: the verdict of the plain check, O8 with every allowed list empty, for the
        code: `{"ok": code}` or `{"refused": [requirement, ...]}`."""
        reqs = [dict(r, allowed=[]) for r in plan_requirements(pol, o)]
        unmet = [r for r in reqs if not self.met(r, cs)]
        if unmet:
            return {"refused": unmet}
        return {"ok": code_of(o)}

    def cell(self, pol, cs):
        """Every field that P0, P1d, P2b, P3b and P4b compare, for one cell."""
        plans = {o["name"]: self.plan(pol, o, cs) for o in OFFERS}
        sel = self.select(pol, cs)
        if sel["decision"] == "chosen":
            # O13: the plan of the chosen offer, under the policy as given.
            g = plans[sel["offer"]]
            assert "ok" in g
            names = []
            for _, ns in g["ok"]["adopted"]:
                for a in ns:
                    if a not in names:
                        names.append(a)
            gen = {"ok": {"code": g["ok"]["code"], "policy": pol,
                          "adopted": g["ok"]["adopted"]},
                   "selectionAdopted": names}
        else:
            gen = {"refused": "selection"}
        strict_pol = strict_policy(pol)
        return {
            "selection": sel,
            "plans": plans,
            "generate": gen,
            # P0: the policy that `Offer.PolicySelected` and `Generated` state.
            "policy": pol,
            # P0: the selection record's strict view, `some []` exactly when the policy is
            # strict (every allowed list empty).
            "strictView": "some []" if is_strict(pol) else "none",
            # P1d (i): the plain check (O14) of each offer on the request of the policy.
            "strict": {o["name"]: self.plain(strict_pol, o, cs) for o in OFFERS},
        }


# ---------------------------------------------------------------------------------------------
# The fixture (section 3), with the texts of B0's `Examples`
# ---------------------------------------------------------------------------------------------

DIRECT_RUST = "pub fn scale(x: u32) -> u32 {\n    x.wrapping_mul(7u32) / 10u32\n}"
SPLIT_RUST = ("pub fn scale(x: u32) -> u32 {\n    (x / 10u32).wrapping_mul(7u32)"
              ".wrapping_add((x % 10u32).wrapping_mul(7u32) / 10u32)\n}")
FIXED_WGSL = "fn scale(x: u32) -> u32 {\n    return (x * 45875u) >> 16u;\n}"


def subject(site, text):
    return site + ": " + text


FULL = [["x", 0, 65535]]
HALF = [["x", 0, 32767]]

DIRECT_ID = "scale.direct.realizes"
REVIEW_ID = "scale.reviewed"

OFFERS = (
    {"name": "direct", "claim": DIRECT_ID, "site": "rust", "text": DIRECT_RUST,
     "maxError": 0, "divisions": 1},
    {"name": "split", "claim": "scale.split.realizes", "site": "rust", "text": SPLIT_RUST,
     "maxError": 0, "divisions": 3},
    {"name": "fixed", "claim": "scale.fixed.realizes", "site": "wgsl", "text": FIXED_WGSL,
     "maxError": 2, "divisions": 0},
)
OFFER = {o["name"]: o for o in OFFERS}


def code_of(o):
    return {"site": o["site"], "text": o["text"]}


# `Examples.claims` with every record of id `scale.direct.realizes` removed.
BASE = [
    claim("scale.split.realizes", "proven", [], subject("rust", SPLIT_RUST),
          [["x", 0, 4294967295]]),
    claim("scale.fixed.realizes", "proven", [], subject("wgsl", FIXED_WGSL), [["x", 0, 65535]]),
]


def policy(evidence, own_allowed, further):
    """`further` is None (no further requirement) or the allowed list of `reviewedAbout`."""
    return {"evidence": evidence, "ownAllowed": list(own_allowed),
            "further": None if further is None else list(further)}


def is_strict(pol):
    return not pol["ownAllowed"] and not pol["further"]


def strict_policy(pol):
    """The strict policy of the policy's request: every allowed list emptied."""
    return policy(pol["evidence"], [], None if pol["further"] is None else [])


def plan_requirements(pol, o):
    """O10."""
    reqs = [requirement(o["claim"], pol["evidence"], subject(o["site"], o["text"]), FULL,
                        pol["ownAllowed"])]
    if pol["further"] is not None:
        reqs.append(requirement(REVIEW_ID, "proven", "review", None, pol["further"]))
    return reqs


# ---------------------------------------------------------------------------------------------
# The grid (section 3, Amendment 0)
# ---------------------------------------------------------------------------------------------

POLICIES = [policy(e, own, fur)
            for e in ("proven", "tested")
            for own in ([], ["h"], ["g"], ["h", "g"])
            for fur in (None, [], ["h"], ["r"])]

D_KINDS = [(st, as_, subj, rng)
           for st in ("proven", "tested", "assumed", "unknown", "refuted")
           for as_ in ([], ["h"], ["g"], ["h", "g"])
           for subj in ("direct", "split")
           for rng in ("full", "half")]
ABSENT = len(D_KINDS)  # "absent", after the 80 kinds

R_KINDS = [None, ("proven", []), ("proven", ["h"]), ("proven", ["r"]), ("refuted", []),
           ("tested", [])]

# Zero, one or two `D` records, unordered, with repetition: the pairs `a <= b` of the 81
# values (the 80 kinds and "absent"), in lexicographic order. `(i, ABSENT)` is `[D_i]` and
# `(ABSENT, ABSENT)` is `[]`.
D_LISTS = [(a, b) for a in range(ABSENT + 1) for b in range(a, ABSENT + 1)]


def d_record(kind):
    st, as_, subj, rng = D_KINDS[kind]
    text = DIRECT_RUST if subj == "direct" else SPLIT_RUST
    return claim(DIRECT_ID, st, as_, subject("rust", text), FULL if rng == "full" else HALF)


def r_record(kind):
    st, as_ = R_KINDS[kind]
    return claim(REVIEW_ID, st, as_, "review", None)


def cell_claims(dlist, rkind):
    cs = list(BASE)
    cs += [d_record(i) for i in dlist if i != ABSENT]
    if R_KINDS[rkind] is not None:
        cs.append(r_record(rkind))
    return cs


def cells():
    """Every cell, in the order policy, then `D`-list, then `R` kind."""
    for pi in range(len(POLICIES)):
        for di in range(len(D_LISTS)):
            for ri in range(len(R_KINDS)):
                yield pi, di, ri


def cell_index(pi, di, ri):
    return (pi * len(D_LISTS) + di) * len(R_KINDS) + ri


def subset():
    """The reverse-order subset: the cells whose `D`-list has two different records, every
    `k`-th from the first, up to 1,000, with `k` the least integer at least
    `floor(n / 1000)` coprime to 6 (Amendment 0). Returns `(n, k, cells, sha256)`; the hash is
    of the lines `index,policy,a,b,r\\n` of the subset cells."""
    eligible = [(pi, di, ri) for (pi, di, ri) in cells()
                if D_LISTS[di][0] != D_LISTS[di][1] and ABSENT not in D_LISTS[di]]
    n = len(eligible)
    k = n // 1000
    while math.gcd(k, 6) != 1:
        k += 1
    chosen = eligible[::k][:1000]
    text = "".join("%d,%d,%d,%d,%d\n" % (cell_index(pi, di, ri), pi, D_LISTS[di][0],
                                          D_LISTS[di][1], ri) for (pi, di, ri) in chosen)
    return n, k, chosen, hashlib.sha256(text.encode()).hexdigest()


def line(rules, pi, di, ri, reverse=False):
    pol = POLICIES[pi]
    cs = cell_claims(D_LISTS[di], ri)
    if reverse:
        cs = cs[::-1]
    out = {"index": cell_index(pi, di, ri), "policyIndex": pi, "dList": list(D_LISTS[di]),
           "rKind": ri, "reversed": reverse, "claims": cs}
    out.update(rules.cell(pol, cs))
    return json.dumps(out, sort_keys=True, separators=(",", ":"))


# ---------------------------------------------------------------------------------------------
# Self-test: E1 to E13 (section 4, "Expected values, written now")
# ---------------------------------------------------------------------------------------------


def D(st, as_, subj, rng):
    text = DIRECT_RUST if subj == "direct" else SPLIT_RUST
    return claim(DIRECT_ID, st, as_, subject("rust", text), FULL if rng == "full" else HALF)


def R(st, as_):
    return claim(REVIEW_ID, st, as_, "review", None)


def P(e, own, fur):
    return policy(e, own, fur)


def own_req(pol, name):
    return plan_requirements(pol, OFFER[name])[0]


def further_req(pol):
    return requirement(REVIEW_ID, "proven", "review", None, pol["further"])


def chosen(res, name, metric):
    s = res["selection"]
    return s == {"decision": "chosen", "offer": name, "metric": metric}


def generated(res):
    return res["generate"].get("ok")


def refused_on(res, name, reqs):
    return res["plans"][name] == {"refused": reqs}


def adopted_is(pol, res, own, further):
    """The adopted names per requirement of the generated result: own first, then the
    further requirement if the policy asks it."""
    g = generated(res)
    if g is None:
        return False
    expect = [own] + ([further] if pol["further"] is not None else [])
    return ([ns for _, ns in g["adopted"]] == expect and g["policy"] == pol and
            res["generate"]["selectionAdopted"] == [a for ns in expect for a in ns])


def case_split_by_max_error(pol, res):
    return chosen(res, "split", "maxError") and generated(res) is not None


def e2(pol, res):
    return case_split_by_max_error(pol, res) and refused_on(res, "direct", [own_req(pol, "direct")])


def every_plan_refused_on_further(pol, res):
    return (res["selection"] == {"decision": "refused"} and
            all(refused_on(res, o["name"], [further_req(pol)]) for o in OFFERS))


CASES = [
    ("E1", P("proven", [], None), BASE + [D("proven", [], "direct", "full")],
     lambda pol, res: chosen(res, "direct", "divisions") and
     generated(res) is not None and generated(res)["code"] == code_of(OFFER["direct"]) and
     adopted_is(pol, res, [], None)),
    ("E2", P("proven", [], None), BASE + [D("proven", ["h"], "direct", "full")], e2),
    ("E3", P("proven", ["h"], None), BASE + [D("proven", ["h"], "direct", "full")],
     lambda pol, res: chosen(res, "direct", "divisions") and adopted_is(pol, res, ["h"], None)),
    ("E4", P("proven", ["g"], None), BASE + [D("proven", ["h"], "direct", "full")], e2),
    ("E5", P("proven", ["h"], []),
     BASE + [D("proven", ["h"], "direct", "full"), R("proven", ["h"])],
     every_plan_refused_on_further),
    ("E6", P("proven", [], ["h"]),
     BASE + [D("proven", ["h"], "direct", "full"), R("proven", ["h"])],
     lambda pol, res: case_split_by_max_error(pol, res) and adopted_is(pol, res, [], ["h"])),
    ("E7", P("proven", ["h"], None), BASE + [D("proven", ["h"], "split", "full")],
     lambda pol, res: case_split_by_max_error(pol, res) and
     refused_on(res, "direct", [own_req(pol, "direct")])),
    ("E8", P("proven", ["h", "g"], None),
     BASE + [D("proven", [], "direct", "full"), D("refuted", [], "direct", "full")],
     case_split_by_max_error),
    ("E9", P("proven", ["h"], None), BASE + [D("proven", ["h"], "direct", "half")],
     lambda pol, res: case_split_by_max_error(pol, res) and
     refused_on(res, "direct", [own_req(pol, "direct")])),
    ("E10", P("tested", ["h"], None), BASE + [D("assumed", [], "direct", "full")],
     lambda pol, res: case_split_by_max_error(pol, res) and
     refused_on(res, "direct", [own_req(pol, "direct")])),
    ("E11", P("proven", [], ["r"]),
     BASE + [D("proven", [], "direct", "full"), R("proven", ["r"])],
     lambda pol, res: chosen(res, "direct", "divisions") and
     generated(res) is not None and generated(res)["code"] == code_of(OFFER["direct"]) and
     adopted_is(pol, res, [], ["r"])),
    ("E12", P("proven", [], []),
     BASE + [D("proven", [], "direct", "full"), R("proven", ["r"])],
     every_plan_refused_on_further),
    ("E13", P("proven", [], None),
     BASE + [D("proven", [], "direct", "full"), D("refuted", [], "direct", "half")],
     lambda pol, res: case_split_by_max_error(pol, res) and
     refused_on(res, "direct", [own_req(pol, "direct")])),
]

# The weakened copies and the cases each must fail, and only those (section 4).
WEAKENED = [
    ("O5's allowed test removed", Rules(allowed_test=False),
     {"E2", "E4", "E6", "E5", "E12"}),
    ("O7 removed", Rules(refutation=False), {"E13"}),
]


def run_cases(rules):
    failed = []
    for name, pol, cs, expect in CASES:
        try:
            ok = bool(expect(pol, rules.cell(pol, cs)))
        except Exception as e:  # a crash is a failure of the case
            print("  %s raised %r" % (name, e))
            ok = False
        if not ok:
            failed.append(name)
    return failed


def o14_on_cases(rules):
    """O14 on the cases: under a policy with every list empty, O11 equals the plain check."""
    bad = []
    for name, pol, cs, _ in CASES:
        sp = strict_policy(pol)
        for o in OFFERS:
            p = rules.plan(sp, o, cs)
            mapped = {"ok": p["ok"]["code"]} if "ok" in p else p
            if mapped != rules.plain(sp, o, cs):
                bad.append((name, o["name"]))
    return bad


def selftest():
    ok = True
    failed = run_cases(Rules())
    print("oracle: %d of %d cases pass%s" % (len(CASES) - len(failed), len(CASES),
                                             "" if not failed else "; failed " + ", ".join(failed)))
    ok = ok and not failed
    bad = o14_on_cases(Rules())
    print("oracle: O14 on the cases: %s" % ("holds" if not bad else "differs on %r" % (bad,)))
    ok = ok and not bad
    for label, rules, must in WEAKENED:
        failed = set(run_cases(rules))
        good = failed == must
        print("weakened (%s): fails %s; must fail %s: %s" % (
            label, sorted(failed, key=lambda s: int(s[1:])), sorted(must, key=lambda s: int(s[1:])),
            "as registered" if good else "NOT as registered"))
        ok = ok and good
    print("self-test: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main(argv):
    cmd = argv[1] if len(argv) > 1 else "selftest"
    if cmd == "selftest":
        return selftest()
    if cmd == "grid":
        rules = Rules()
        out = sys.stdout
        for pi, di, ri in cells():
            out.write(line(rules, pi, di, ri) + "\n")
        return 0
    if cmd == "subset":
        rules = Rules()
        n, k, chosen_, digest = subset()
        print("cells with two different D records: %d" % n)
        print("stride k: %d" % k)
        print("subset cells: %d" % len(chosen_))
        print("subset sha256: %s" % digest)
        for pi, di, ri in chosen_:
            print(line(rules, pi, di, ri, reverse=True))
        return 0
    print("usage: policy_oracle.py [selftest|grid|subset]", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))

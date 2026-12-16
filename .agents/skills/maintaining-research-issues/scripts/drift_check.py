#!/usr/bin/env python3
"""Drift check for obsolete research-workflow instructions (#672).

Under the Evident and Evidentc architecture decision (#604) and branch-based
incubation (#589), research runs on a scoped branch with a draft pull request;
it does not require a new permanent `experiments/<name>` package on main or a
legacy experiment placement unit. This check flags sentences that still
instruct that route. It does not flag historical references to existing
experiments, migration work that moves or retires `experiments/`, the
placement policy as the admission route for durable results, or quoted old
text in a "Superseded:" note or block quote.

It is a heuristic reviewer aid, not a gate: read every finding.

Usage (stdlib only; run with python3 -I):
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan ITEMS.json [--overlay DIR]   # JSON list with number/body (GitHub issues API shape)
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan DIR                         # directory of <id>.md files
  ... scan ... --exclude 253,325                             # skip records reviewed as policy/migration history
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py self-test
Exit status: 0 = no findings / self-test passed, 1 = findings / self-test failed.
"""
import json, os, re, sys

# Sentences that set up research through the legacy experiment route.
POSITIVE = [
    ("experiment-first", r"\b(?:independent |scoped )?(?:research )?experiments? first\b"),
    ("scoped-experiment-route", r"\b(?:in|through|with) (?:a |an )?scoped (?:research )?experiments?\b"),
    ("start-with-experiment", r"\bstart with an? (?:scoped )?(?:research )?experiment\b"),
    ("new-experiment", r"\b(?:a|an|one) new experiment\b|\bnew experiments?/|\bat least one more experiment\b"),
    ("create-experiments-dir", r"\b(?:add|create|place it in|put it in)\b[^.;]{0,40}\b(?:experiment\b|`?experiments/)"),
    ("register-units", r"\bregister(?:s|ing)? (?:new |the |its )?(?:experiment |result |placement )+units?\b"),
    ("experiment-placement-policy", r"\b(?:follow|use)s? (?:the )?(?:existing )?experiment placement\b"),
    ("retain-as-experiment", r"\bretain(?:ed)? as an experiment\b"),
    ("preregistered-experiment", r"\bpre-?registered experiment\b"),
    ("independent-experiments-gate", r"\b(?:scoped as )?independent experiments? (?:demonstrate|precede|compare|first|before)\w*\b|\bscoped as independent experiments\b"),
]
# Context that makes a matched sentence non-prescriptive: negation, retirement,
# migration of existing experiments, or the #604 replacement wording.
NEGATIVE_CONTEXT = re.compile(
    r"\b(?:do not|don't|never|not as|not an?|not new|rather than|instead of|no (?:new|permanent)|"
    r"retir\w*|supersed\w*|instruct\w*|migrat\w*|moving|move[sd]?\b|obsolete|legacy route|without (?:a|an) new)\b",
    re.I)
POS = [(name, re.compile(rx, re.I)) for name, rx in POSITIVE]


def sentences(text):
    """Yield (sentence, quoted) pairs. Block quotes and paragraphs that are
    'Superseded:' notes, and text in double quotes or backtick spans, are quoted."""
    for para in re.split(r"\n\s*\n", text.replace("\r\n", "\n")):
        note = bool(re.match(r"\s*(?:\*\*|_)?(?:superseded|previous wording|old wording)\b", para, re.I))
        for line in para.split("\n"):
            quoted = note or line.lstrip().startswith(">")
            # drop inline quoted text ("...", “...”) so it cannot trigger
            line = re.sub(r"\"[^\"]*\"|“[^”]*”", " ", line)
            for s in re.split(r"(?<=[.;])\s+", line):
                if s.strip():
                    yield s.strip(), quoted


def check(text):
    out = []
    for s, quoted in sentences(text or ""):
        if quoted or s.rstrip().endswith("?"):
            continue  # quoted old text, or a question rather than an instruction
        for name, rx in POS:
            m = rx.search(s)
            if not m:
                continue
            # negation/migration context before or right after the match suppresses it
            window = s[max(0, m.start() - 80): m.end() + 40]
            if NEGATIVE_CONTEXT.search(window):
                continue
            out.append((name, s))
            break
    return out


def load(path, overlay=None):
    if os.path.isdir(path):
        items = []
        for f in sorted(os.listdir(path)):
            if f.endswith(".md"):
                items.append((f[:-3], open(os.path.join(path, f), encoding="utf-8").read()))
        return items
    data = json.load(open(path, encoding="utf-8"))
    items = [(str(x.get("number")), x.get("body") or "") for x in data]
    if overlay:
        items = [(n, open(os.path.join(overlay, n + ".md"), encoding="utf-8").read()
                  if os.path.exists(os.path.join(overlay, n + ".md")) else b) for n, b in items]
    return items


POS_EX = [
    "Research experiment first. Preserve existing semantics and proof boundaries.",
    "Independent research experiment first. Keep pure assurance semantics separate.",
    "Research experiments first; preserve Lean-core-only assurance.",
    "Keep core dependency and licensing boundaries, use the existing placement policy, and register new experiment units.",
    "Research in a scoped experiment first. Reuse existing admitted interfaces; register result units and follow the placement policy.",
    "Scoped experiment first. Require a concrete workload.",
    "Start with a scoped research experiment or assessment of existing results.",
    "Follow existing experiment placement, dependency and licensing policies.",
    "- A new experiment (for example `experiments/perf`) measures, for the generated functions, in its `check.sh`:",
    "- Place it in an experiment that may use Mathlib, since the shared library depends on Lean core only.",
    "A preregistered experiment and independent review establish the scope.",
    "Record whether to integrate with existing research or retain as an experiment.",
    "Done when each question has a recorded answer, backed by at least one more experiment.",
    "- Independent experiments precede any shared abstraction.",
    "Tracking issue; experiments first under existing placement and assurance policies.",
    "Create `experiments/graph-semantics` with its own lakefile and register its placement units.",
]
NEG_EX = [
    "The integer-prng experiment added a first contract layer (see #2).",
    "A theorem instantiates `Binary32Ops` with `ℝ` (as in `experiments/derive-rayleigh`).",
    "The storage-lowering experiment establishes a scoped loop-to-per-cell equivalence.",
    "Retire `experiments/` and `crates/evident-kernels/` only after all required dependencies and evidence are accounted for.",
    "This issue is about moving them into the shared compiler; `experiments/scalar-params` uses the shared definitions.",
    "Admit durable results only through independently reviewed, destination-specific pull requests under #604 and the applicable placement policy.",
    "Follow placement policy for actual admission; no mandatory runtime, new package or global redesign.",
    "Superseded: the earlier text said \"Research experiment first.\" and \"register new experiment units\".",
    "**Superseded:**\nResearch experiment first. Register new experiment units.",
    "> Research experiment first. Follow existing experiment placement policies.",
    "Do not add an `experiments/` directory or a placement unit for it.",
    "Reconcile existing experiment/result units before implementing.",
    "Keep exploratory code on a research branch and draft PR, not as a new permanent `experiments/` entry on main.",
    "Branch/Draft PR incubation under #589 replaces permanent experiment scaffolding once migration policy is adopted.",
    "Research first on a scoped research branch with a draft pull request; do not add a new `experiments/` directory or legacy experiment placement unit merely to conduct the research.",
    "Review primary literature and existing experiments, record hypotheses and negative controls.",
    "Inventory at a pinned revision all existing experiments, shared Lean packages, generated kernels and consumers.",
    "Replace experiment-placement gates with responsibility-based integration gates.",
    "#604 retires permanent `experiments/` on main, but open research issues still instruct agents to create legacy experiment packages and placement units.",
    "What makes an abstraction go through an experiment first?",
]


def self_test():
    ok = True
    for t in POS_EX:
        if not check(t):
            ok = False; print("MISSED positive:", t)
    for t in NEG_EX:
        r = check(t)
        if r:
            ok = False; print("FALSE positive:", t, "->", r)
    print(f"self-test: {len(POS_EX)} positive, {len(NEG_EX)} negative examples: {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


def main(argv):
    if len(argv) >= 1 and argv[0] == "self-test":
        return self_test()
    if len(argv) >= 2 and argv[0] == "scan":
        overlay = argv[argv.index("--overlay") + 1] if "--overlay" in argv else None
        exclude = set(argv[argv.index("--exclude") + 1].split(",")) if "--exclude" in argv else set()
        items = [(i, b) for i, b in load(argv[1], overlay) if i not in exclude]
        n = 0
        for ident, body in items:
            for rule, s in check(body):
                n += 1
                print(f"#{ident}\t{rule}\t{s[:200]}")
        print(f"scanned {len(items)} bodies; {n} finding(s)", file=sys.stderr)
        return 1 if n else 0
    print(__doc__); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

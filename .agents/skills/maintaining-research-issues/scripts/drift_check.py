#!/usr/bin/env python3
"""Drift check for obsolete research-workflow instructions (#672).

Under the Evident and Evidentc architecture decision (#604) and branch-based
incubation (#589), research runs on a scoped branch with a draft pull request;
it does not require a new permanent `experiments/<name>` package on main or a
legacy experiment placement unit. This check flags sentences that still
instruct that route. It does not flag historical references to existing
experiments, migration work that moves or retires `experiments/`, the
placement policy as the admission route for durable results, questions,
generic uses of "experiment", the approved replacement wording, or quoted old
text (block quotes, "Superseded:" notes, text in double quotes).

How it decides, per sentence (split on ". " and "; "):
  1. Skip quoted text, questions, and sentences with a history or meta cue
     (previously, earlier, historically, before #N, said, was moved,
     never created, instruct..., obsolete, drift).
  2. Match one of the POSITIVE phrase families below.
  3. Drop the match only when a negation or retirement cue (not, no, do not,
     rather than, instead of, without, retire, move, migrate, replace ...)
     stands in the same clause BEFORE it (no , ; : ( ) "but" or "then" in
     between). A negation after the match ("X experiment first, not a shared
     abstraction") does not suppress it.

It is a heuristic reviewer aid, not a gate: read every finding.

Known misses and false positives (accepted to keep the rules simple):
  - Any history cue anywhere in the sentence suppresses it, so
    "As previously agreed, add a new experiment" is missed.
  - Any negation/retirement word earlier in the same clause suppresses it,
    so "Move fast and create experiments/foo" is missed.
  - Only listed phrase families are seen: paraphrases such as "a sibling Lake
    package next to the other experiments", "the experiments tree" or "an
    entry in the units table" are missed, as are instructions split across
    sentences ("Create a package. It goes under experiments/.").
  - Only double quotes and block quotes count as quoting; old text in single
    quotes or after "Old text:" without a "Superseded:" paragraph is flagged.
  - Records that discuss the experiment policy itself in present tense (for
    example #253) are flagged; review them and pass --exclude.
  - Any admit/admission word in the sentence suppresses add-units, so
    "Create a result unit and admit it later." is missed.
  - An incubation sentence on a branch or under the placement policy is
    skipped unless it names a permanent entry, units, new/create/add/register
    or main; other wording ("keep it there for good") is missed.
  - Sentences that state a fact rather than an instruction can be flagged
    ("Results from experiments/foo are on main already.").
  - English text only; sentence splitting is naive.

Usage (stdlib only; run with python3 -I):
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan ITEMS.json [--overlay DIR]   # JSON list with number/body (GitHub issues API shape)
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan DIR                         # directory of <id>.md files
  ... scan ... --exclude 253,325                             # skip records reviewed as policy/migration history
  python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py self-test
Exit status: 0 = no findings / self-test passed, 1 = findings / self-test failed.
"""
import json, os, re, sys

# Words that may describe an experiment between an article and the noun.
_ADJ = r"(?:(?:new|permanent|separate|scoped|independent|dedicated|research|small|own|its|their|legacy|[\w-]+-using)\s+)*"
_EXP = r"`?experiments?\b/?"            # "experiment", "experiments", "experiments/"
_PATH = r"`?experiments/"               # a path under experiments/

# Sentences that set up research through the legacy experiment route.
# Each rule is one plain phrase family; read the finding, do not trust it.
POSITIVE = [
    ("experiment-first", r"\b(?:in |through |with |use |an? )?" + _ADJ + r"experiments? first\b"),
    ("prototype-in-experiments", r"\b(?:prototype|implement\w*|build|develop|write|put|place|keep|land|lives?|kept|stored?|"
                                 r"run|start|begin|do|work|study|research)\b[^.;,]{0,40}?\b(?:in|under|into)\s+(?:an?\s+|the\s+)?"
                                 + _ADJ + _PATH),
    ("scoped-experiment", r"\bscoped (?:research )?experiments?\b|\bscoped as independent experiments\b"),
    ("new-experiment", r"\b(?:a|an|one) new " + _ADJ + _EXP + r"|\bnew " + _ADJ + _PATH + r"|\bat least one more experiment\b"),
    ("create-experiment", r"\b(?:add|create|open|write|set up|spin up|make|start|place it in|put it in)\b[^.;]{0,40}?"
                          r"\b(?:experiment\b|" + _PATH + r")"),
    ("as-an-experiment", r"\bas an? " + _ADJ + r"experiment\b|\bretain(?:ed)? as an experiment\b"),
    ("own-experiment", r"\bown experiment|\bexperiment (?:package|directory|dir|folder|workspace|project)\b"),
    ("register-units", r"\bregister(?:s|ing)?\b[^.;]{0,40}?\b(?:(?:placement|experiment|result) units?|governance/units|placement table)"),
    ("experiment-placement-policy", r"\b(?:follow|use)s? (?:the )?(?:existing )?experiment placement\b"),
    ("preregistered-experiment", r"\bpre-?registered experiment\b"),
    ("independent-experiments-gate", r"\bindependent experiments? (?:demonstrate|precede|compare|first|before)\w*\b"),
    ("merged-to-main", r"\b" + _PATH + r"\S*[^.;]{0,40}\bmerged? (?:in)?to main\b"),
    ("experiments-on-main", r"\b" + _PATH + r"\S*[^.;]{0,40}\bon (?:the )?(?:main\b|default branch\b)"),
    ("add-units", r"\b(?:add|create|open|introduce)\w*\b(?:(?!\b(?:no|not|never)\b)[^.;]){0,40}?\b(?:placement|experiment|result) units?\b"),
]
POS = [(name, re.compile(rx, re.I)) for name, rx in POSITIVE]

# Negation or retirement that applies to the matched phrase: it must stand in
# the same clause (no , ; : between) BEFORE the match. "X first, not a shared
# abstraction" negates the abstraction, not the experiment, so it still counts.
NEGATION_BEFORE = re.compile(
    r"\b(?:do not|don't|does not|doesn't|never|not|no|nor|rather than|instead of|without|avoid\w*|"
    r"retir\w*|remov\w*|delet\w*|mov(?:e|es|ed|ing)|migrat\w*|replac\w*|supersed\w*|out of|stop\w*)\b", re.I)
# Whole-sentence cues that the sentence reports history or the drift itself
# rather than instructing anyone.
HISTORY = re.compile(
    r"\b(?:historically|previously|formerly|originally|earlier\b(?! than)|used to|before #\d+|until #\d+|"
    r"said|wrote|(?:was|were|had been) (?:moved|retired|removed|deleted|migrated|replaced|never created)|"
    r"never created|instruct\w*|obsolete|legacy route|drift)\b", re.I)
# Incubation on a branch under the placement policy in force (version 5 keeps the
# incubating result in experiments/<name>/ on that branch) is not drift.
INCUBATION = re.compile(r"\bincubat\w*\b", re.I)
INCUBATION_ROUTE = re.compile(r"\b(?:branch|placement policy)\b", re.I)
# ...unless the same sentence also sets up a permanent entry, a new package or units, or main.
INCUBATION_RISK = re.compile(r"\b(?:on main|main branch|default branch|permanent\w*|register\w*|new|creat\w*|add\w*|"
                             r"(?:placement|experiment|result) units?)\b", re.I)
# Adding result units at admission, through the placement policy, is the route in force.
ADMISSION = re.compile(r"\badmi(?:t|ts|tted|ssion)\b", re.I)
CLAUSE_BREAK = re.compile(r"[,;:()]|\bbut\b|\bthen\b", re.I)


def negated(sentence, start):
    """True when a negation/retirement cue sits in the same clause before `start`."""
    before = sentence[:start]
    breaks = list(CLAUSE_BREAK.finditer(before))
    clause = before[breaks[-1].end():] if breaks else before
    return bool(NEGATION_BEFORE.search(clause))


def sentences(text):
    """Yield (sentence, quoted) pairs. Block quotes and paragraphs that are
    'Superseded:' notes are quoted; text in double quotes is dropped."""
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
        if quoted or s.rstrip().endswith("?") or HISTORY.search(s):
            continue  # quoted old text, a question, or a historical/meta remark
        if INCUBATION.search(s) and INCUBATION_ROUTE.search(s) and not INCUBATION_RISK.search(s):
            continue  # incubation on a branch under the placement policy
        for name, rx in POS:
            if name == "add-units" and ADMISSION.search(s):
                continue
            if any(not negated(s, m.start()) for m in rx.finditer(s)):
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
    # adversarial positives from an independent review
    "Implement this as an experiment under `experiments/` with its own check.sh.",
    "Add a new experiment package for the graph semantics.",
    "Run the study in a dedicated experiment directory and register it in governance/units.",
    "Prototype in `experiments/graph-ir` first.",
    "Open a new experiment and add it to the placement table.",
    "Research experiment first, not a shared abstraction.",
    "Research experiment first; a public package is not implied.",
    "Create `experiments/foo` to migrate the existing scan lemmas.",
    "Scoped experiment; no universal DCE framework.",
    "Extend the PRNG through scoped experiments, rather than assuming a new universal state IR.",
    "The study lives in experiments/bitset and is merged to main once checks pass.",
    "Register a placement unit for the result.",
    "Each candidate gets its own experiment with a lakefile and check.sh.",
    "Write an experiment that may use Mathlib.",
    "Use an experiment first.",
    "Add the lemmas to a Mathlib-using experiment.",
    # more realistic positives
    "Put the prototype under `experiments/lowering` and add a placement unit.",
    "Spin up a new `experiments/` package for the benchmark.",
    "Keep the code in `experiments/fusion` until the abstraction is stable.",
    "Research experiment first, then promote the result to the shared library.",
    "Follow-up work is scoped as independent experiments before any shared abstraction or public packaging is adopted.",
    # from the second independent review
    "Add a placement unit for each lemma.",
    "Incubate it in experiments/ on main.",
    # from the final review
    "Incubate on a branch, then create a permanent `experiments/foo` entry and register its placement unit.",
    "Incubate it on a branch and add a placement unit for each lemma.",
    "Incubate it in experiments/foo on the main branch.",
    "Following the placement policy, incubate the study in a new experiments/ package.",
]
NEG_EX = [
    "It adds no `experiments/` directory, no placement unit and no CI job.",
    "Admission adds result units through the placement policy v5.",
    "When admitted, add placement units under the placement policy.",
    "On the research branch, keep the incubating result in experiments/foo/ with its unit, per placement policy v5.",
    "Incubation on the branch keeps the result in `experiments/<name>/` with its unit until the admission pull request.",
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
    # adversarial negatives from an independent review
    "The scan experiment showed a negative result.",
    "Earlier issues said: Research experiment first.",
    "Historically, research ran experiments first; #604 changed that.",
    "A numerical experiment contrasts sampled observations with a certified argument.",
    "The experiment of #147 was never created; this issue now uses tests/perf.",
    "Before #604, agents would add a new experiment per study.",
    "experiments/gpu-conformance was moved to tests/ in #650.",
    "Do they become tested claims, as in experiments/gpu-conformance?",
    "Superseded wording (kept for history): register new experiment units.",
    "#3 previously required at least one more experiment.",
    # approved replacement wording (both the "directory" and the "permanent ... on main" forms)
    "Research first on a scoped research branch with a draft pull request; do not add a new permanent `experiments/` entry on main or a legacy experiment placement unit merely to conduct the research.",
    "Do not add a new permanent `experiments/` entry on main or register new experiment placement units merely to conduct the research.",
    "Research first on a scoped research branch with a draft pull request; do not add new permanent `experiments/` entries on main or legacy experiment placement units merely to conduct the research.",
    "Scoped research branches with draft pull requests, not new permanent `experiments/` entries on main, precede any shared abstraction.",
    "Run it on a research branch and draft PR; do not create a legacy experiment placement unit merely to run the study.",
    # more realistic negatives
    "Rather than in a new `experiments/` package, prototype on a research branch with a draft pull request.",
    "Results from `experiments/integer-prng` show the bound holds.",
    "Lowerings for a model stay in the experiment that defines the model.",
    "Do not create a new experiment for this; use a research branch.",
    "Move `experiments/binary32-real` out of experiments/ into a shared Lean package.",
    "Reuse existing admitted definitions and related experiments.",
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

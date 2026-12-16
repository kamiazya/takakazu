---
name: maintaining-research-issues
description: Use when writing a research issue or an agent handoff, reviewing the backlog, or after an architecture or governance decision changes how research or integration is done (for example the retirement of permanent experiments/ in favour of research branches and draft pull requests). Gives the rule to cite the controlling decision instead of copying boilerplate, the decision-change checklist for finding and fixing superseded instructions in open issues, pull requests and skills, and a drift check that flags obsolete research-route wording without flagging historical references or migration work.
---

# Maintaining research issues

Open issues outlive the decisions they were written under. When a decision changes, their
instructions keep telling the next reader, often an agent, to follow the old route. This skill
keeps issue bodies, handoffs and skills consistent with the decision that currently controls
them. It does not change research scope, merge eligibility, assurance policy or required CI.

## Writing a research issue or a handoff

1. **Name the controlling decision.** Link the issue or document that currently decides how the
   work is done, and write the route in terms of it. For research today that is
   [branch-based incubation](https://github.com/kamiazya/takakazu/issues/589) and the
   [Evident and Evidentc architecture decision](https://github.com/kamiazya/takakazu/issues/604):
   a scoped research branch with a draft pull request that is not meant to merge;
   pre-registration of hypotheses, criteria and negative controls on the issue; pinned
   revisions, reproducible commands and results, negative ones included, in the linked issue
   and pull request; durable results admitted only through independently reviewed,
   destination-specific pull requests under #604 and `docs/placement-policy.md`. What is retired
   is a new *permanent* `experiments/` entry *on main* created merely to conduct research.
   Incubating a result for admission still follows the placement policy in force: version 5
   keeps it in `experiments/<name>/` on the incubating branch, with its unit, and the shared
   cores admit by incubation only. Do not write a route that contradicts the policy in force;
   where the decision and the policy still differ, link both and leave the change to the
   policy's own migration.
2. **Do not copy a workflow paragraph from an older issue.** Copy the research question and
   its criteria, not the process text around them. If you reuse wording, check it against the
   controlling decision first.
3. **Run the drift check on the new body** before posting (below). Read every finding.

## When a decision changes

Follow the [decision-change checklist](resources/checklist.md):
1. identify the instructions the decision supersedes;
2. find the affected open work;
3. audit dependent documents, templates and skills;
4. link the controlling decision from each updated record;
5. track the exceptions;
6. reconcile contradictions before closing the migration task.

## Drift check

```sh
python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py self-test
python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan ITEMS.json
python3 -I .agents/skills/maintaining-research-issues/scripts/drift_check.py scan DIR
```

- **Input:** `ITEMS.json` is a list of issues in the GitHub REST shape, with `number` and `body`. `DIR` holds `<number>.md` files; to check a draft body or a handoff note, save it as `0.md` in an empty directory.
- **What it flags:** sentences that still set up research through a new `experiments/` package or a legacy experiment placement unit.
- **What it does not flag:** historical references to existing experiments, migration work that moves or retires them, the placement policy as the admission route, incubation on a branch under that policy, questions, and quoted old text (block quotes, `Superseded:` notes).
- **It is a reviewer aid, not a gate.** It misses rephrasings it has no pattern for, and its examples come mostly from this repository's own wording, so a clean scan does not show that a body is consistent with the decision: read the bodies too. A finding is a sentence to read, and a record reviewed as policy or migration history can be skipped with `--exclude N,M`.
- **It knows only the experiment-placement decision.** For a different decision (for example a new evidence format), its patterns do not apply: run the checklist by reading, and add patterns and self-test examples only if the wording repeats across many items.

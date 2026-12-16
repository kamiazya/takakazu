# Decision-change checklist

Use this when an architecture or governance decision changes how work is done. Record each
step in the issue that carries the migration, so that a reviewer can check it.

1. **Name what is superseded.** Quote the old instruction (for example "research experiment
   first; register units") and link the decision that replaces it. Say which parts of the old
   text still hold; a decision usually replaces the route, not the requirements around it.
   Check the replacement against every document still in force (for example the placement
   policy) and keep the decision's own qualifiers ("permanent", "on main"); a replacement that
   is stricter than the decision is drift too.
2. **Find the affected open work.** List every open issue and pull request, of every label,
   that carries the old instruction. Page the API to the end (`per_page=100&page=N`) and record
   the snapshot time and the number of items read. Run the drift check and read every finding.
   Read bodies without a finding too when the old wording has many forms.
3. **Audit what agents and contributors read.** Check templates, skills, `AGENTS.md`, contributor
   documents (README, CONTRIBUTING, per-directory READMEs) and handoff notes. Protected policy,
   evaluator and required-CI files change only with the maintainer's approval, in their own
   pull request.
4. **Update with the smallest edit.** Replace only the superseded sentences. Keep hypotheses,
   proof obligations, licensing, assurance criteria and scope byte-identical. Link the
   controlling decision from every updated record. Use one reviewed replacement per family of
   identical boilerplate. Keep a copy of every original body so that an edit can be reverted.
5. **Keep what is not drift.** Historical references, migration tasks that move or retire the
   old structure, open pull requests (classify them, do not rewrite their bodies) and the
   policy that admits durable results are not drift.
6. **Track the exceptions.** List each record left unchanged on purpose, with the reason, and
   each unresolved case, with what decides it.
   When an old pull request is closed instead of updated, first record on it the branch, the
   head SHA and the commits, the results with their evidence status (proved, tested, argued,
   unverified), the stated caveats such as semantic differences, and the issue that tracks the
   re-evaluation; keep the branch. Closing the pull request does not close the re-evaluation.
7. **Verify and reconcile.** Re-read the updated bodies from the API, record exactly when that
   read happened and which items were opened or closed since the snapshot, run the drift check
   on them, and resolve any contradiction between the new decision and a document still in force
   before closing the migration task. Close it only after an independent review.

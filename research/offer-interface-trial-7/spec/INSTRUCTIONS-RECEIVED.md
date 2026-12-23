# Instructions received by the SPEC.md author

## Verbatim prompt

You are the independent author of a specification for a preregistered software trial. Your independence is the point: follow the source rules exactly.

Allowed sources — ONLY these two files, at commit d910ecf6e9e1c617027811609321d6432ef59016 of the git repository at /home/user/takakazu (run `git -C /home/user/takakazu fetch -q origin claude/integrated-architecture` then read with `git -C /home/user/takakazu show d910ecf6e9e1c617027811609321d6432ef59016:<path>`):
- research/integrated-architecture/README.md ("From a requirement to generated code: the integrated architecture of the Offer feature")
- research/integrated-architecture/IDENTITIES.md ("Three identities for realization candidates")
Also allowed: section 4.1, 4.3, 6.3 of /tmp/claude-0/-home-user/b6899ac9-329d-5406-bbb5-daa9f65d81b8/scratchpad/t7run/research/offer-interface-trial-7/PREREGISTRATION.md, only to learn what SPEC.md must contain and the grid dimensions (do NOT read other sections of it, they quote code).
FORBIDDEN: any other file in any repository, in particular anything under Evidentc/, std/, tests/, any diff, any PR body or GitHub content, other research files, docstrings. Do not use gh. Do not run Lean.

Write /tmp/claude-0/-home-user/b6899ac9-329d-5406-bbb5-daa9f65d81b8/scratchpad/t7spec/SPEC.md (create the directory) containing:
1. Behaviour statements in plain English about: the fit decision of a contract against a requested range and accuracy and sites (its outcomes and reasons); when a plan exists; the requirements an offer asks (code link and entry claim: claim id, required status, subject, domain); CandidateId and ImplId and their equality; ordering of candidates; selection with tie rules `refuse` and `leastName`; collecting offers and refusal of repeated candidate identities; feasible selection (profile, further requirements, reserved code-link claim id, missing objective); generation's refusal reasons and its record (support, dropped offers, merged). Only what the two sources state. Where the sources are silent or ambiguous, say "not stated" rather than guess.
2. Every sentence cites its source as `README.md:<line>` or `IDENTITIES.md:<line>` (line numbers in that commit's file).
3. A small set of hand-computed cells for a reference implementation's self-test (inputs and expected outputs, computed by hand from the statements), each citing the statements used.
4. Expected answers for the positive controls described in PREREGISTRATION.md section 6.3.
Do not paraphrase long runs: never copy 8 or more consecutive words from the sources except names of identifiers.

Also write t7spec/INSTRUCTIONS-RECEIVED.md: a verbatim copy of this prompt, and the list of files you actually opened (with commit). Return a short report: counts of statements, cells, controls; the list of "not stated" points; any source contradiction you found.

## Files actually opened

- `research/integrated-architecture/README.md` at `d910ecf6e9e1c617027811609321d6432ef59016` (via `git show`, saved as `t7spec/src/README.md`; all 917 lines read)
- `research/integrated-architecture/IDENTITIES.md` at `d910ecf6e9e1c617027811609321d6432ef59016` (via `git show`, saved as `t7spec/src/IDENTITIES.md`; all 249 lines read)
- `PREREGISTRATION.md` (scratchpad `t7run/research/offer-interface-trial-7/`, working copy, not a commit): only the heading list (`grep -n '^#'`, to locate sections) and lines 258-278 (section 4.1), 291-314 (section 4.3), 601-607 (section 6.3)

Also read (not a source): the project instructions `CLAUDE.md` of an unrelated repository shown automatically by the session. No other file, diff, PR body or GitHub content was opened; `gh` and Lean were not used. A Python check compared SPEC.md against the two sources for runs of 8 or more consecutive words and reported none.

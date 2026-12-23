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

Also read (not a source): the project instructions `CLAUDE.md` of an unrelated repository shown automatically by the session. No other file, diff, PR body or GitHub content was opened; `gh` and Lean were not used. Correction (Revision 1): the first version said that a Python check found no run of 8 or more consecutive words shared with the sources. That was wrong: the check kept punctuation inside its tokens and missed runs that the reviewer found. The revised check (lower-cased words of letters and digits only, punctuation ignored) found 10 runs in the first version; they were rephrased, and the check now reports none for the revised SPEC.md.

## Revision 1

Message received from the coordinator, verbatim:

> An independent review of your SPEC.md: accept with fixes. Please revise /tmp/claude-0/-home-user/b6899ac9-329d-5406-bbb5-daa9f65d81b8/scratchpad/t7spec/SPEC.md yourself, with the same source rules as before. One rule was missing from my first instructions and now applies: section 4.1 of the preregistration forbids "the proposed signatures of the rebuild plan". So a statement may not rest only on code blocks in README.md section 5.2 (for example lines 614-615, 670, 700-708). Cite prose lines instead (the reviewer suggests README.md:65, 452, 464), or mark the statement "reading" or "not stated".
>
> Findings, most serious first:
> 1. H17 cannot be built as the notes describe. One contract at one site cannot have both `fits h` and `unfit ¬h`. A collision needs two contracts with different domain predicates that share one marker (IDENTITIES.md:211-212), and you marked the marker's construction as not stated (B85). Either state in the inputs that two different domain predicates share a marker, and say the cell depends on B85, or remove H17 from the self-test.
> 2. H18 has two expected values, so it cannot be a self-test cell, yet P7 requires every cell H1-H25 to reproduce. Either fix one expected value on the plan's rule (B79, README.md:647-648) or remove H18 from P7. Call the other rule by the notes' own name, "Draft step 6" (README.md:867), not "F's interim rule".
> 3. H9 states the link's subject as subject(rust, M1), in the same class as the entry requirement's. The sources call the link subject provisional (README.md:627, your own B28). Make it "not stated".
> 4. B105, B106, B111, B99-B101 and part of B25 rest on the forbidden code blocks; apply the rule above. Also, B105's "otherwise a refusal of the selection" misses the proposed `GenerationRefusal.search` (README.md:159, 115).
> 5. B8, H4 and P3 claim a sufficient condition (completeness plus a witness outside gives notCovered). The notes give only a necessary one ("only when", README.md:583-584). Mark it "reading". Also write the domain predicate into the inputs, since witness 15 is outside the domain only if the predicate is [0,10].
> 6. H2 and P4 use site wgsl with language rust, and the site/language pairing is not stated (B58). Use language wgsl.
> 7. H16's entries differ only in their label, which is exactly the ambiguous case of your B84. So "entries of both kept" contradicts B84. Make the entries differ in something else, such as whether they have a proof.
> 8. Minor: mark B35 (SPEC lines 102-104) as "reading", since it is a chain of inferences. H22 needs its quality requirement stated (B72).
> 9. INSTRUCTIONS-RECEIVED.md line 28 is wrong. The reviewer found 6 runs of 8 or more words shared with the sources, for example "a tested ask also needs a link record" (IDENTITIES.md:111) and "the result has one offer per CandidateId the entries of offers" (README.md:642). Rephrase those runs, re-run your 8-word check, and correct the sentence.
>
> Do not change any statement to agree with F's code; you still may not read it. When you are done, append a "Revision 1" section to INSTRUCTIONS-RECEIVED.md that quotes this message verbatim, and reply with a list of what changed.
>
> Address this before completing your current task.

Files opened for Revision 1: only the saved copies of the two sources (`t7spec/src/README.md`, `t7spec/src/IDENTITIES.md`, same commit) and SPEC.md itself. No new file was opened, and F's code was not read.

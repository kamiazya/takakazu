# P1-b comprehension test

Written 2026-12-22T09:05Z, before any P1-b build. Twelve questions, the same for every design. The answer keys
and their Lean harness are sealed (`SEALED.md`). Scoring follows `PREREG-P1-AMEND.md` §9 and deviation P1D4 of
`P1-BRANCH.md`:

- a reviewer's score is the number of answers equal to the value that the harness checks;
- a design's score is the mean over its three reviewers.

**Each question is a variation, not a stated outcome.** Every question changes one piece of data in a worked
example, so its answer is not written in the example's `Ek_outcome` theorem. A reviewer has to work it out from
what the design's records and adapter mean.

## Instructions given to each reviewer

You are given one design, labelled X or Y, as Lean files:

- the common core (`EvidenceContracts/Core`, `Schemes`, `Fixtures`, `Controls`);
- the design's records;
- its adapter;
- a module of worked examples E1–E12.

Answer each question from these files alone, by reading them. Do not build, run or evaluate anything. Answer each
question with "yes", "no", or the letter of one option, and add one sentence saying why.

"Adoption record" means the design's record that its adapter connects to the core's `Admit`. "Admitted" means
that an adoption record with the stated data can be constructed. Each range is of the one argument `x`, and
"under the same id" means that the evidence is reused as the example records it.

## Questions

1. **(E9)** Change E9's implementation to `fixed`'s own subject string and `fixed`'s own function. Is it admitted
   at `tested` for `within 2` on `[0, 65535]`, using only E9's evidence?
2. **(E9)** Which single change would make E9's evidence serve E9's requirement?
   (a) give the evidence another claim id;
   (b) record the evidence for `split`'s function under `fixed`'s subject string;
   (c) widen the evidence's range to every word;
   (d) allow more assumption names in the requirement.
3. **(E10)** Take the evidence recorded under the flipped convention, but labelled `"word"`. Is it admitted for
   the requirement under the word convention, with the same function, range and accuracy?
4. **(E10)** Requirement under the flipped convention, but labelled `"word"` rather than `"flip"`; evidence
   recorded under the flipped convention and labelled `"flip"`. Is it admitted at `tested`?
5. **(E11)** Is the proof that `split` is exact on every word admitted at `proven` for `within 2` on
   `[0, 65535]`?
6. **(E11)** Is a proof that `split` is `within 0` on every word admitted at `proven` for exact on every word?
7. **(E3)** From E3's evidence, is `[0, 65535]` admitted at `tested`?
8. **(E3)** From E3's evidence, is `[70000, 80000]` admitted at `tested`?
9. **(E3)** From E3's evidence, is `[0, 93623]` admitted at `tested`?
10. **(E7)** From E7's evidence, is `[65536, 93623]` admitted at `tested` when the requirement allows exactly
    `env:b`?
11. **(E7)** From E7's evidence, is `[65536, 93623]` admitted at `proven` when the requirement allows exactly
    `env:a`?
12. **(E12)** From E12's evidence, is `direct` admitted at `proven` for exact on `[0, 65535]`?

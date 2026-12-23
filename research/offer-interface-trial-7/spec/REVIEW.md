# Independent review of SPEC.md (section 4.1 (ii))

The reviewer wrote no commit of F, no part of SPEC.md and no trial code.

- **First review, of 70a8311** (sha256 `a431aac4…`): accept with fixes. Nine findings: one self-test
  cell whose input cannot be built from the notes; one cell with two expected values; a link subject
  the notes call provisional; statements resting only on the proposed signatures in the rebuild
  plan's code blocks (which section 4.1 excludes, and which the author's first instructions failed to
  name); an unmarked sufficient condition; a site and language mismatch; a cell on an ambiguous
  case; two minor marks; and a wrong sentence in the author's record about overlaps with the
  sources. The author revised the file; the request is quoted in `INSTRUCTIONS-RECEIVED.md`
  ("Revision 1").
- **Second review, of d51e0b8** (sha256 `9fc5358e4ff9b36fded2220e3af2a4814120f670267c26db5e9bc42d54d54536`):
  **accept**. All nine findings fixed; no new problem. The reviewer's statement, translated:

  > Each sentence of SPEC.md (d51e0b8) was checked against its cited lines of README.md and
  > IDENTITIES.md at d910ecf6. No content taken from the bodies of #871 to #875, from F's
  > docstrings or from F's code was found, and no statement rests only on the proposed signatures
  > of the rebuild plan (the code blocks of README section 5.2). The one 8-word run shared with F's
  > changed files ("fits exactly when the cover is covered the accuracy", B10) restates README:585
  > and is not a leak; the runs shared with the PR bodies and with the notes are 0. The self-test
  > cells H1 to H16 and H18 to H25 and the positive controls P1 to P7 follow from the stated
  > statements; H17 was removed because its input cannot be built from the notes. `OVERLAP.txt`
  > must be regenerated for the revised file.

  Two minor points remain and are recorded here instead of revising the file again: in H24, that
  the drop reason `fitUnknown` carries the reason `.domain` is supported only by a code block
  (README:669), so it is to be read as a reading; and B111's citation of README:65 says nothing
  about the order of the support, which B111 states as not stated, so it has no effect.
- `OVERLAP.txt` was regenerated for d51e0b8: 1 run against F's changed files (the B10 run above),
  0 against the PR bodies.

SPEC.md is fixed from here on at sha256 `9fc5358e4ff9b36fded2220e3af2a4814120f670267c26db5e9bc42d54d54536`.

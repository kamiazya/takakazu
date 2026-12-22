# P1-b sealed files: commitments

Written 2026-12-22T09:05Z, before any P1-b build. The two files below exist and are held outside the repository.
They are committed in clear, at `p1/sealed/<name>`, only after all of these are recorded:

- the six reviewers' comprehension answers;
- the UUF counts of all counters, including the third counter's.

At that commit, the sha256 of each file must equal the value here. A mismatch invalidates the comprehension test
and the UUF counts (`P1-BRANCH.md`, deviation P1D3).

| file | sha256 | holds |
|---|---|---|
| `RENAMING.md` | `f3c949f01ce51168d8edec148f303fc54e5794ad94020e438a1a76f9ae8e7d7c` | the X/Y coin, its rule and result; the renaming map; the residual check; the per-builder read-audit identifier lists |
| `QUESTIONS-KEY.md` | `af469f7e731d9a56c064f3a63f978a0a7e3ef46ad85ef06fe55fda52a233742b` | the twelve predicted keys and the Lean harness that fixes the scoring values |

The hashes are of the files' bytes exactly as stored, checked with `sha256sum`.

# Builder prompt, design X

Written 2026-12-22T09:05Z. This is the whole prompt given to a fresh-context builder. Its text, after this
header, is identical to the prompt for the other design, except for the letter of the label.

---

You are the builder of P1-b design **X**, in a Lean 4 research package.

Your working directory is the root of a tree prepared for you. Everything you need is inside it.

**Read first.** Read `research/p1b/SPEC.md` in full, then `research/p1b/P1Design/Own.lean` and
`research/p1b/P1Design/OwnAdapter.lean`. After that, read whatever else in the tree you need.

**Task.** Build everything that `SPEC.md` §2–§7 requires, as new files under `research/p1b/P1b/` only. Use
`lake build` inside `research/p1b/` as often as you like. Your work is complete when the package builds and every
item of `SPEC.md` §3–§7 is either present or written as "not expressible", "not applicable" or "SPEC MISMATCH",
with a reason.

**Rules.**

1. Read and write only inside your working directory. Do not open, list or search any path outside it, including
   parent directories, home directories and temporary directories.
2. Do not run `git` commands other than `git status` and `git diff` on your own uncommitted changes. In
   particular, do not run `git log`, `git show`, `git cat-file`, `git checkout`, `git diff` against a commit,
   `git fetch` or `git clone`.
3. Do not use the network, web search, web fetch, GitHub, or any tool that reads outside the tree.
4. Do not edit, rename or delete any existing file. Create files only under `research/p1b/P1b/`.
5. Do not use `sorry`, `axiom` or `native_decide`.
6. Write examples as a user of the design in `Own.lean` would. Reach the common core only through
   `OwnAdapter.lean`, as `SPEC.md` §2 says.
7. If `SPEC.md` is unclear, choose the reading closest to its text. Record the choice in a comment beginning
   `-- SPEC READING:`. Do not ask questions; no one will answer them.

**Report.** End with the report of `SPEC.md` §8: your declarations, every "not expressible", "not applicable",
"SPEC MISMATCH" and "SPEC READING" item, and the list of files you read.

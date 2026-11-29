# Instructions for agents

- This repository is meant to be public. Write in English. Keep every document self-contained: do not link to, quote, or mention private repositories, private issue numbers, or internal discussions.
- Keep claims honest. Distinguish proven (with the theorem name), tested (with platform and inputs), assumed, unknown, and refuted. Do not present a test over finitely many inputs as a guarantee.
- Do not weaken a requirement to make a check pass. Report it as unmet.
- Do not commit generated build output (`.lake/`, `out/`). Record how to regenerate it instead.
- Write README and design documents about the intended final design and its principles, not about current status. Current status, progress and open questions belong in issues. A status line in a document goes stale and has to be maintained.
- The README may also be shown on package registries such as crates.io or npm, which do not render mermaid. Use images stored in this repository (`docs/assets/`, SVG with plain text labels and a white background) and real sample code and output. Keep image alt text descriptive. Take samples from code that actually runs, and update them when the code changes.
- Never put links to AI assistant sessions (for example `claude.ai/code/session_...` or a `Claude-Session:` trailer) in commit messages, pull requests, issues or files. They point to private conversations. Run `git config core.hooksPath .githooks` once per clone; the commit-msg hook strips such lines, and CI rejects pull requests that contain them.
- Keep runtime library files in a dedicated `runtime/` directory, separate from the generator's own source, so that it is obvious which files are the Runtime Library under the Output Exception. Fixed text hard-coded in the generator is not Runtime Library.
- Every file that takakazu copies into its output, or that is meant to be included in or linked with the output (templates, runtime library files), must start with `SPDX-License-Identifier: AGPL-3.0-only WITH LicenseRef-takakazu-output-exception`. Fixed text embedded in the generator's source is covered because the exception applies to takakazu as a whole.

# P1-b: counting unchecked user-written facts (UUF)

Written 2026-12-22T09:05Z, before any P1-b build. It fixes the definition, the classification table and the
procedure that `PREREG-P1-AMEND.md` §10 requires to be committed before building. The definition is the
amendment's, unchanged. This file adds only what is needed to apply it mechanically.

## 1. Definition (as committed in the amendment)

A **UUF** is a value written in an example's own declarations, for a field or argument of a design's record or
ask (strings, numbers, intervals, lists and functions), such that no theorem or field invariant of the design or
of P0's core relates it to another value.

**Checked**:

- a value produced by a definition (a computed subject, range or id);
- a value whose equality or implication to another value is a field of the record (for example `Bounds`,
  `covers`, `accuracy`, handle equality, or P0's `subject_eq`, `domain_eq` and `env_eq`);
- a value carried by a proof term.

**Unchecked**: a field that the core does not read at all. This includes B's `CandidateRealization.domain`,
`.accuracy` and `.claim` on P0's core.

## 2. Classes

Each written value gets exactly one class:

| class | meaning | UUF |
|---|---|---|
| `C1` | produced by a definition, including a reference by name to a declaration of the product, the core, the design or an earlier example | no |
| `C2` | related to another value by a field, a field invariant or a theorem of the design or the core | no |
| `C3` | a proof term, or a value carried only inside one | no |
| `U` | written into a field that neither the adapter nor the core reads | **yes** |
| `U0` | read, but related to nothing except itself (for example a claim id that the core copies from the evidence into the ask) | **yes** |

**Secondary count, reported but not used in the decision rule:** `C2*`. These are `C2` values whose only
relation is to another value that is itself `U`, `U0` or written by hand in evidence. An example is a subject
string equal to the evidence's subject string, when nothing ties either to the function (P0 K9). This count is
reported because P0 found the subject unchecked in this sense, while the committed definition counts it as
checked.

## 3. Classification table (fixed before building)

The table uses the designs' own names. The counters receive it renamed by the sealed map.

**Design B** (records in `DesignB.lean`, adapter `AdoptedE`).

| record.field | class when written by hand | reason |
|---|---|---|
| `CandidateRealization.name` | `U` | read by neither the adapter nor the core |
| `CandidateRealization.site` | `C2` | `CFit.site` |
| `CandidateRealization.subject` | `C2` (`C2*`) | handle equality in `Serves` |
| `CandidateRealization.claim` | `U` | unread on the core (committed) |
| `CandidateRealization.domain` | `U` | unread on the core (committed), although `CFit.covers` mentions it |
| `CandidateRealization.accuracy` | `U` | unread on the core (committed), although `CFit.accuracy` mentions it |
| `CandidateRealization.impl` | `C2` | handle equality in `Serves` |
| `AdoptedE.chosen` | its fields are counted one by one; `C1` if built by `toCandidate` | — |
| `AdoptedE.fit` | `C3` | proof |
| `AdoptedE.convName` | `U` | a label for records only (`EContract.convName`) |
| `AdoptedE.params` | `C2` | `Serves` key: parameter equality |
| `AdoptedE.bounds` | `C3` | `Bounds.inside` |
| `AdoptedE.level` | `C2` | `Admit` at that level |
| `AdoptedE.allowed` | `C2` | `Serves` key: environment inclusion |
| `AdoptedE.admit` | `C3` | proof |
| `Adopted.*` (RE form, if used) | as `AdoptedE`, with `adopted` and `proof` as `C3` | — |

**Design C′** (records in `DesignC2.lean`, adapter `LinkE`).

| record.field | class when written by hand | reason |
|---|---|---|
| `Impl'.name` | `U` | read by neither the adapter nor the core |
| `Impl'.subject` | `C2` (`C2*`) | handle equality in `Serves` |
| `Impl'.site` | `U` | `LinkE` holds no site relation; `reqOfLink` does not read it |
| `Impl'.run` | `C2` | handle equality in `Serves` |
| `LinkE.convName` | `U` | a label for records only |
| `LinkE.params` | `C2` | `Serves` key: parameter equality |
| `LinkE.bounds` | `C3` | `Bounds.inside` |
| `LinkE.level` | `C2` | `Admit` at that level |
| `LinkE.allowed` | `C2` | `Serves` key: environment inclusion |
| `LinkE.admit` | `C3` | proof |
| `Contract'.claim`, `.domain`, `.accuracy` (if written) | `U` | not used on the core |
| `Link'.*` (RE form, if used) | `covers`, `accuracy`, `site`, `proof` as `C3`; `contract` as above; the rest as `LinkE` | — |
| `Assured'.links` / `.adopted` (if used) | `C1` / `C3` | — |

**Shared, the same for both designs.**

| value | class | reason |
|---|---|---|
| `Evid` built with `runE`, `proofE` or `estimateE` | the call is `C1`; its arguments are classed one by one | — |
| a claim id string in evidence | `U0` | copied into the ask; P0's C admits under any id |
| an evidence text string (`ev`) | `U` | not read |
| an assumption name in evidence | `C2` | `env_eq`, and inclusion in `allowed` |
| an accuracy or interval in evidence | `C2` | `Serves` key |
| a status or `Kind` in evidence | `C2` | `proven_kind`, `estimate_unknown` |

A field that a builder adds to a design is not possible, because builders do not edit the design. A record type
that a builder defines in `P1b` is classed by the same rules, by the counters, and each class is recorded with its
reason.

## 4. Procedure

**Input.**

- Each design's `P1b` module, renamed by the sealed map, with the sections E1–E12 marked.
- The renamed classification table.
- Each counter receives one design at a time, and the two designs in an order set by the same sealed coin.

**Counters.**

- Two fresh-context counters, each blind to the design (as in `PREREG-P1-AMEND.md` §9).
- Each counts every example of both designs independently.

**Per example.** List every value written in that section's own declarations at a field or argument position of:

- a design record;
- an adapter record;
- an ask;
- an evidence builder.

For each value, record:

- the declaration;
- the field or argument;
- the value as written;
- its class;
- the table row or theorem behind the class.

Proof terms are listed once per field, as `C3`, and are not expanded.

**Aggregation.**

- `UUF(design) = Σ over E1–E12 of the number of U and U0 values`.
- `C2*` is summed the same way and reported beside it.

**Disagreement.**

- A value that the two counters classed differently goes to a third fresh-context counter, whose class is final.
- Agreement is reported as the raw percentage of values classed alike, before the third counter.

**Mechanical cross-check (reported only).** The number of field assignments in each design's example sections,
counted by:

```sh
awk '/^section E[0-9]+/,/^end E[0-9]+/' <P1b file> | grep -cE '^\s+[A-Za-z_][A-Za-z0-9_'\'']* :='
```

This is run on the renamed copy. The integrator reports it next to the counters' total of written values. A gap
of more than 25% between the two is reported as a threat to validity; it is not a correction.

**Decision use.** Only `UUF` enters the decision rule, at step 2 (`PREREG-P1-AMEND.md` §10), with a tie when
the difference is ≤ 2.

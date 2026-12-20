# Selection oracle: interface

## Command

    python3 -I select_oracle.py > grid.jsonl

No arguments, no input, no environment variables, Python 3 standard library only. Exit status 0.
Output: UTF-8, one JSON object per line, each line ended by `\n`, nothing else on standard output.

## Lines

One line per cell of the grid, 2 × 5 × 4 × 2 × 5 × 256 = **102,400 lines**, in this order of nesting
from outer to inner:

1. `mode`: `"plain"`, then `"feasible"`;
2. `list`: `"L1"` … `"L5"`;
3. `sites`: `[]`, `["rust"]`, `["wgsl"]`, `["rust","wgsl"]`;
4. `request`: `"R0"`, `"R1"`;
5. `quality`: `"QA"`, `"QC2"`, `"QC0"`, `"QT"`, `"QL"`;
6. claim subset `m` from 0 to 255; `Kj` is in the subset when bit `j-1` of `m` is set.

So the zero-based line number of a cell is
`((((mode·5 + list)·4 + sites)·2 + request)·5 + quality)·256 + m`, with each key replaced by its
position in the lists above.

Each line is `json.dumps(obj, sort_keys=True, separators=(",", ":"))` of an object with exactly
these keys:

| key | value |
|---|---|
| `mode` | `"plain"` or `"feasible"` |
| `list` | `"L1"` … `"L5"` |
| `sites` | the available sites, a list of `"rust"`, `"wgsl"` in that order |
| `request` | `"R0"` or `"R1"` |
| `quality` | `"QA"`, `"QC2"`, `"QC0"`, `"QT"` or `"QL"` |
| `claims` | the subset, a list of `"K1"` … `"K8"` in increasing number |
| `decision` | `"chosen"`, `"tieBroken"`, `"tie"`, `"refused"`, `"duplicateNames"` or `"duplicateSubjects"` |
| `names` | `chosen`: the one name; `tieBroken`, `tie`: the tied names, sorted; `duplicateNames`: the repeated names, each once, sorted; otherwise `[]` |
| `subjects` | `duplicateSubjects`: the repeated subjects as `"site:label"`, each once, sorted; otherwise `[]` |
| `offer` | feasible: the name for `chosen` and for `tieBroken` (the least tied name), else `null`; plain: the name for `chosen` only, else `null` |
| `label` | the text label of the offer in `offer`, else `null` |
| `tieRule` | feasible: `"leastName"` for `tieBroken`, else `null`; plain: always `null` |
| `check` | plain with `chosen`: `"passes"`, or a list of reasons (`"siteUnavailable:<site>"`, then `"unmet:<id>"` for each unmet requirement, own first); otherwise `null` |

## Model

The specification of the model is the text below, given verbatim to the oracle's author. Where it is
ambiguous, the reading taken is listed in `README.md`.

> **Offers** (name, site, text label, claim id, maxError, divisions): direct, rust, TD,
> "scale.direct.realizes", 0, 1; split, rust, TS, "scale.split.realizes", 0, 3; fixed, wgsl,
> TF, "scale.fixed.realizes", 2, 0; impostor, rust, TD, "scale.split.realizes", 0, 1. The
> subject of an offer is the pair (site, text label).
>
> **Claims** (id, level, subject, range, assumptions): K1 "scale.direct.realizes", proven,
> (rust, TD), [0, 65535], none. K2 "scale.split.realizes", proven, (rust, TS), [0, 65535],
> none. K3 "scale.fixed.realizes", proven, (wgsl, TF), [0, 65535], none. K4
> "scale.direct.realizes", tested, (rust, TD), [0, 65535], none. K5 "scale.split.realizes",
> proven, (rust, TD), [0, 65535], none. K6 "scale.direct.realizes", proven, (rust, TS),
> [0, 65535], none. K7 "scale.reviewed", proven, no subject, no range, none. K8
> "scale.fixed.realizes", proven, (wgsl, TF), [0, 65534], none. Levels: tested < proven.
>
> **Requirements.** A requirement has an id, a level, and optionally a subject and a range. A
> claim reads a requirement when it has the requirement's id and the same subject: both state
> none, or both state the same one. A claim covers a requirement when both state no range, or
> the requirement states a range and the claim states a range that contains it (a claim with no
> range does not cover a requirement with one, and a claim with a range does not cover a
> requirement with none). A claim supports a requirement when it reads it, covers it, its level
> is at least the requirement's, and it carries no assumption. A requirement is met by a set of
> claims when some claim C supports it and every claim that reads it over exactly the same range
> as C has at least the requirement's level and carries no assumption.
>
> The own requirement of an offer: its claim id, level proven, its subject, range [0, 65535].
> A request is R0 (no further requirement) or R1 (one further requirement: "scale.reviewed",
> proven, no subject, no range). In mode "feasible", an offer's requirements are its own
> requirement, then the further requirements of the request. In mode "plain", they are its own
> requirement alone.
>
> **Quality requirements** (hard bound, objectives in order, tie rule; lower is better on every
> metric): QA none, [maxError, divisions], refuse. QC2 maxError at most 2, [divisions],
> refuse. QC0 maxError at most 0, [divisions], refuse. QT none, [maxError], refuse. QL none,
> [maxError], leastName.
>
> **Offer lists**, in order: L1 [split, fixed, direct]; L2 [direct, fixed, split]; L3
> [impostor, split]; L4 [direct, impostor, split, fixed]; L5 [direct, split, direct].
> **Available sites**: [], [rust], [wgsl], [rust, wgsl].
>
> **One cell.** (1) In mode "feasible", keep the offers of the list whose site is available, in
> order; in mode "plain", keep every offer. If none is kept, the decision is "refused". (2) If
> two kept offers have one name, the decision is "duplicateNames"; else if two have one
> subject, "duplicateSubjects". (3) Each kept offer is excluded if its maxError violates the
> hard bound; otherwise it is excluded if one of its requirements is not met by the claims of
> the subset. (4) If none is left, "refused". (5) For each objective in order, keep the offers
> with the least value. (6) If one is left, "chosen"; if several, under leastName "tieBroken"
> with the least name, under refuse "tie".
>
> **The line**: see the table above. For "check": in mode "plain" with decision "chosen",
> "passes" when the offer's site is available and every further requirement of the request is
> met, and otherwise the list of reasons in this order: "siteUnavailable:<site>" when the site is
> not available, then "unmet:<id>" for each unmet requirement among its own requirement and the
> further requirements, own first; in every other case null.

## Self-test

    bash select_selftest.sh

Runs the oracle once and checks: exactly 102,400 lines; every line has exactly the 13 keys, is in
the canonical serialization, and sits at the line number given by the formula above; and 24 cells
whose expected lines were worked out by hand (each with its derivation as a comment) match
byte for byte. Exit status 0 when all pass.

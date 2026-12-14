import Governance

/-!
Prints the current policy as tab-separated lines, so that
`experiments/placement-policy/check.sh` can compare it with the tables of
`docs/placement-policy.md`:

- `admission<TAB>destination<TAB>mode`, for every destination, with the mode as in the
  Admission column of the document;
- `criterion<TAB>id<TAB>statement`, for every criterion, in order;
- `applies<TAB>destination<TAB>criterion<TAB>R|n/a`, for every destination and criterion;
- `kind<TAB>criterion<TAB>judged|computed|observed|assurance`, for every criterion that
  some destination requires: how its requirement is met, which is the same at every
  destination (`mixed` when it is not, and `other` when a requirement is of none of the
  kinds the document states; the check rejects both);
- `assurance<TAB>destination<TAB>statuses`, for every destination that requires
  `common.semantic-assurance`, with the statuses that meet it, comma-separated.
-/

open Governance
open Evident.Verification.Assurance (Status)

def statusName : Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

/-- Whether two lists hold the same elements, in any order, each once. -/
def sameSet {α} [BEq α] (a b : List α) : Bool :=
  nodup a && nodup b && a.length == b.length && a.all (b.contains ·)

def anyClass : List EvidenceClass := [.mechanical, .empirical, .attestation]

/-- How a requirement is met, as the document's list of kinds states it: a requirement is of
a kind only when it accepts exactly the classes, and is met by exactly the statuses, stated
for that kind. The statuses of the semantic assurance are compared by the assurance lines. -/
def kind (r : Requirement) : String :=
  if r.criterion.name == "common.semantic-assurance" then
    if sameSet r.accepts anyClass then "assurance" else "other"
  else if sameSet r.accepts anyClass && r.meetsWith == [.assumed] then "judged"
  else if r.accepts == [.mechanical] && r.meetsWith == [.proven] then "computed"
  else if sameSet r.accepts [.mechanical, .empirical] && r.meetsWith == [.tested] then
    "observed"
  else "other"

def main : IO Unit := do
  let p := V3.policy
  for d in p.destinations do
    IO.println s!"admission\t{d.destination.id}\t{d.admission.id}"
  for c in p.criteria do
    IO.println s!"criterion\t{c.id.name}\t{c.title}"
  for d in p.destinations do
    for c in p.criteria do
      let cell := if d.requirements.any (·.criterion == c.id) then "R" else "n/a"
      IO.println s!"applies\t{d.destination.id}\t{c.id.name}\t{cell}"
  for c in p.criteria do
    let kinds := (p.destinations.flatMap (·.requirements)).filter (·.criterion == c.id)
      |>.map kind |>.eraseDups
    match kinds with
    | [] => pure ()
    | [k] => IO.println s!"kind\t{c.id.name}\t{k}"
    | _ => IO.println s!"kind\t{c.id.name}\tmixed"
  for d in p.destinations do
    for r in d.requirements do
      if r.criterion.name == "common.semantic-assurance" then
        IO.println s!"assurance\t{d.destination.id}\t{", ".intercalate (r.meetsWith.map statusName)}"

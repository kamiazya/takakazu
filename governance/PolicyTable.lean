import Governance

/-!
Prints the current policy as tab-separated lines, so that
`experiments/placement-policy/check.sh` can compare it with the tables of
`docs/placement-policy.md`:

- `criterion<TAB>id<TAB>statement`, for every criterion, in order;
- `applies<TAB>destination<TAB>criterion<TAB>R|n/a`, for every destination and criterion;
- `kind<TAB>criterion<TAB>judged|computed|observed|assurance`, for every criterion that
  some destination requires: how its requirement is met, which is the same at every
  destination (`mixed` when it is not, which the check rejects);
- `assurance<TAB>destination<TAB>statuses`, for every destination that requires
  `common.semantic-assurance`, with the statuses that meet it, comma-separated.
-/

open Governance
open EvidentStd.Assurance (Status)

def statusName : Status → String
  | .proven => "proven"
  | .tested => "tested"
  | .assumed => "assumed"
  | .unknown => "unknown"
  | .refuted => "refuted"

/-- How a requirement is met, by the evidence classes it accepts and the statuses that meet
it, as the document names the kinds. -/
def kind (r : Requirement) : String :=
  if r.criterion.name == "common.semantic-assurance" then "assurance"
  else if r.accepts == [.mechanical] && r.meetsWith == [.proven] then "computed"
  else if r.accepts == [.mechanical, .empirical] && r.meetsWith == [.tested] then "observed"
  else if r.accepts.contains .attestation && r.meetsWith == [.assumed] then "judged"
  else "other"

def main : IO Unit := do
  let p := V0.policy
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

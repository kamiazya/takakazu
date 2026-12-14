"""Print the tables of docs/placement-policy.md in the line format of `lake exe policy-table`.

The output has one fact per line, tab-separated:

  admission  <destination>  <mode>        from the Admission column of "Destinations"
  criterion  <id>  <statement>            from the table of the section "Criteria"
  applies    <destination>  <id>  R|n/a   from the table of the section "Applicability"
  kind       <id>  <kind>                 from the list of "How a requirement is met"
  assurance  <destination>  <statuses>    from the table after that list

check.sh sorts both outputs and compares them, so the order of the lines does not matter
here. A table or list that cannot be found, or a row that does not parse, is an error
(exit code 2), never an empty result.

Usage: python3 governance/checks/doc_tables.py docs/placement-policy.md
"""

import re
import sys

KINDS = {
    "Judged": "judged",
    "Computed": "computed",
    "Observed": "observed",
    "Semantic assurance": "assurance",
}


def fail(message):
    print(f"doc_tables.py: {message}", file=sys.stderr)
    sys.exit(2)


def section(lines, heading):
    """The lines under a heading, up to the next heading of the same or a higher level."""
    level = len(heading) - len(heading.lstrip("#"))
    for start, line in enumerate(lines):
        if line.rstrip() == heading:
            break
    else:
        fail(f"heading not found: {heading}")
    body = []
    for line in lines[start + 1:]:
        match = re.match(r"^(#+) ", line)
        if match and len(match.group(1)) <= level:
            break
        body.append(line)
    return body


def table(lines, what):
    """The first Markdown table in lines, as a list of rows of cells, without the rule."""
    rows = []
    for line in lines:
        if line.startswith("|"):
            cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
            if all(re.fullmatch(r":?-+:?", cell) for cell in cells):
                continue
            rows.append(cells)
        elif rows:
            break
    if len(rows) < 2:
        fail(f"no table in {what}")
    width = len(rows[0])
    for row in rows:
        if len(row) != width:
            fail(f"a row of {what} has {len(row)} cells, the header {width}: {row}")
    return rows


def code(cell, what):
    match = re.fullmatch(r"`([^`]+)`", cell)
    if not match:
        fail(f"expected a single code span in {what}, got: {cell}")
    return match.group(1)


def main():
    if len(sys.argv) != 2:
        print("usage: doc_tables.py DOC", file=sys.stderr)
        sys.exit(2)
    with open(sys.argv[1], encoding="utf-8") as handle:
        lines = handle.read().splitlines()
    out = []

    destinations = table(section(lines, "## Destinations"), "Destinations")
    if destinations[0] != ["Destination", "What belongs there", "Admission"]:
        fail(f"unexpected header of Destinations: {destinations[0]}")
    for row in destinations[1:]:
        out.append(f"admission\t{code(row[0], 'Destinations')}\t{row[2]}")

    criteria = table(section(lines, "## Criteria"), "Criteria")
    if criteria[0] != ["Criterion", "Statement"]:
        fail(f"unexpected header of Criteria: {criteria[0]}")
    for row in criteria[1:]:
        out.append(f"criterion\t{code(row[0], 'Criteria')}\t{row[1]}")

    matrix = table(section(lines, "## Applicability"), "Applicability")
    if matrix[0][0] != "Criterion":
        fail(f"unexpected header of Applicability: {matrix[0]}")
    destinations = matrix[0][1:]
    for row in matrix[1:]:
        criterion = code(row[0], "Applicability")
        for destination, cell in zip(destinations, row[1:]):
            if cell not in ("R", "n/a"):
                fail(f"cell of {criterion} at {destination} is neither R nor n/a: {cell}")
            out.append(f"applies\t{destination}\t{criterion}\t{cell}")

    met = section(lines, "### How a requirement is met")
    found = set()
    for line in met:
        match = re.match(r"^- \*\*([^*]+)\*\* \(([^)]*)\)", line)
        if not match:
            continue
        name = match.group(1)
        if name not in KINDS:
            fail(f"unknown requirement kind: {name}")
        found.add(name)
        for item in match.group(2).split(","):
            out.append(f"kind\t{code(item.strip(), name)}\t{KINDS[name]}")
    if found != set(KINDS):
        fail(f"requirement kinds missing from the list: {sorted(set(KINDS) - found)}")

    assurance = table(met, "the assurance table")
    if assurance[0] != ["Destination", "Assurance that meets `common.semantic-assurance`"]:
        fail(f"unexpected header of the assurance table: {assurance[0]}")
    for row in assurance[1:]:
        out.append(f"assurance\t{code(row[0], 'the assurance table')}\t{row[1]}")

    print("\n".join(out))


if __name__ == "__main__":
    main()

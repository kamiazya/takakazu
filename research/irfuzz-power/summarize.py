"""Write results/summary.tsv: per mutant, its build outcome and every fuzz run's verdict.

Usage: python3 -I summarize.py STUDY_DIR
"""

import sys
from pathlib import Path

TAGS = ["s1r8000", "s2r8000", "s3r8000", "s1r24000"]


def fields(path: Path) -> dict:
    if not path.exists():
        return {}
    return dict(kv.split("=", 1) for kv in path.read_text().split())


def cell(f: dict) -> str:
    if not f:
        return "-"
    if f["verdict"] == "survived":
        return f"survived({f['seconds']}s)"
    first = f"@{f['first_round']}" if f["first_round"] != "-" else ""
    return f"killed:{f['step']}{first}({f['rejected']} progs,{f['seconds']}s)"


def main() -> None:
    here = Path(sys.argv[1])
    res = here / "results"
    index = [l.split("\t") for l in (here / "mutants" / "index.tsv").read_text().splitlines()[1:]]
    build = {l.split("\t")[0]: l.split("\t")[1:]
             for l in (res / "build.tsv").read_text().splitlines()[1:]}
    out = ["id\tclass\tbuild\tnoguard_build\t" + "\t".join(TAGS)]
    rows = [("base", "control", ["ok", "-"])] + [(i, c, build.get(i, ["?", "?"])) for i, c, *_ in index]
    for mid, cls, (b, nb) in rows:
        runs = []
        for tag in TAGS:
            f = fields(res / f"{mid}.{tag}") or fields(res / f"{mid}+noguard.{tag}")
            runs.append(cell(f))
        out.append("\t".join([mid, cls, b, nb] + runs))
    (res / "summary.tsv").write_text("\n".join(out) + "\n")
    print("\n".join(out))


if __name__ == "__main__":
    main()

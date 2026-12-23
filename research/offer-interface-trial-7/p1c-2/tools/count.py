#!/usr/bin/env python3
"""P1c-2 (PLAN.md v2, section 5): count, from the text of p3/ only, what the resource formula
needs. Reads files; runs, builds and elaborates nothing.

Usage: python3 -I count.py P3DIR            -- the counts, as tab-separated lines
       python3 -I count.py P3DIR --files    -- one line per Lean file

Rules (PLAN.md v2, section 5.2), fixed before any measurement:
- A Lean file's modules: `OfferTrial/<path>.lean` is module `OfferTrial.<path with dots>`.
- Imports: lines that begin with `import ` (only those before the first other code line count;
  Lean allows no import after it).
- A declaration starts at a line whose first word, after `@[...]` attributes and the modifiers
  private, protected, noncomputable, partial, unsafe, is one of KINDS. Its text runs to the line
  before the next declaration start, or a line beginning with `end `, `namespace `, `section`,
  or `#`, or the end of the file.
- A proof declaration: kind theorem, lemma or example; or any other kind whose text contains the
  word `by` or a command of CMDS. Every other declaration is a definition.
- A command: a line beginning with `#print axioms`, `#eval`, `#guard`, `#check` or `#reduce`.
  `#print axioms` lines are counted as print commands; the others as evaluating commands.
- Calibrated: a proof declaration of a module of the `main` package (package.py's TABLE: module
  `T7Fixtures`, main `T7Meta` at main) whose text contains no word of TACTICS, and whose every
  `simp only [...]` lists only lemmas of SIMP_LIST (the lemmas of P1c's group S). Every other proof
  declaration and every evaluating command is uncalibrated (PLAN.md v2, rule P).
"""
import re
import sys
from pathlib import Path

KINDS = ("theorem", "lemma", "example", "def", "abbrev", "instance", "structure", "inductive",
         "class", "opaque", "axiom")
MODS = ("private", "protected", "noncomputable", "partial", "unsafe")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:%s)\s+)*(%s)\b" % ("|".join(MODS), "|".join(KINDS)))
STOP = re.compile(r"^(end |namespace |section|#)")
CMD_PRINT = re.compile(r"^#print axioms\b")
CMD_EVAL = re.compile(r"^#(eval|guard|check|reduce)\b")
TACTICS = {"rfl", "cases", "obtain", "dsimp", "simp_all", "omega", "rw", "unfold", "induction",
           "refine", "subst", "funext", "native_decide", "split", "by_cases", "contradiction",
           "trivial", "show", "constructor", "nomatch", "nofun", "exists", "use", "apply", "calc",
           "ext", "generalize", "injection", "exfalso", "rcases", "rintro", "congr", "specialize",
           "simpa", "grind", "bv_decide", "norm_num", "linarith", "aesop", "match", "rewrite",
           "erw", "exact?", "assumption", "left", "right", "revert", "clear", "next", "case",
           "all_goals", "any_goals", "first", "repeat", "iterate", "skip", "sorry", "admit"}
SIMP_LIST = {"Assurance.failing", "List.filter_append", "List.map_map", "List.map_append",
             "Assurance.check", "List.filter_cons", "List.filter_nil", "List.all_cons",
             "List.all_nil", "Bool.and_true", "Bool.and_eq_true"}
MAIN_SIDE = {"OfferTrial/T7Fixtures.lean"}


def words(text):
    return set(re.findall(r"[A-Za-z_][A-Za-z_0-9?!.']*", text))


def calibrated(text):
    if (words(text) & TACTICS) or re.search(r"\bsimp\b(?!\s+only)", text):
        return False
    for lst in re.findall(r"simp only \[([^\]]*)\]", text):
        if not {x.strip() for x in lst.split(",") if x.strip()} <= SIMP_LIST:
            return False
    return True


def scan(path, rel):
    lines = path.read_text(encoding="utf-8").splitlines()
    imports, decls, prints, evals = [], [], 0, 0
    in_header, cur = True, None
    in_comment = 0
    for ln in lines:
        s = ln.strip()
        if in_comment or s.startswith("/-"):
            in_comment += s.count("/-") - s.count("-/")
            if in_comment < 0:
                in_comment = 0
            continue
        if in_header and ln.startswith("import "):
            imports.append(ln.split()[1]); continue
        if s and not s.startswith("--"):
            in_header = False
        m = DECL.match(ln)
        if m:
            cur = [m.group(1), [ln]]; decls.append(cur); continue
        if STOP.match(ln):
            cur = None
            if CMD_PRINT.match(ln): prints += 1
            elif CMD_EVAL.match(ln): evals += 1
            continue
        if cur is not None:
            cur[1].append(ln)
    out = {"file": rel, "lines": len(lines), "imports": imports, "defs": 0, "def_lines": 0,
           "proofs": 0, "proof_lines": 0, "calibrated": 0, "prints": prints, "evals": evals}
    for kind, body in decls:
        text = "\n".join(body)
        is_proof = kind in ("theorem", "lemma", "example") or re.search(r"\bby\b", text)
        if is_proof:
            out["proofs"] += 1; out["proof_lines"] += len(body)
            if rel in MAIN_SIDE and calibrated(text):
                out["calibrated"] += 1
        else:
            out["defs"] += 1; out["def_lines"] += len(body)
    return out


def runsh_list(runsh, var):
    m = re.search(r'^%s="([^"]*)"' % var, runsh, re.M | re.S)
    return m.group(1).replace("\\\n", " ").split()


def main():
    p3 = Path(sys.argv[1])
    lean = p3 / "lean"
    files = {}
    for f in sorted(lean.rglob("*.lean")):
        rel = str(f.relative_to(lean))
        files[rel] = scan(f, rel)
    if "--files" in sys.argv:
        for r in files.values():
            print("\t".join(str(r[k]) if k != "imports" else " ".join(r[k]) for k in
                            ("file", "lines", "defs", "def_lines", "proofs", "proof_lines",
                             "calibrated", "prints", "evals", "imports")))
        return 0
    runsh = (p3 / "run.sh").read_text(encoding="utf-8")
    base, tags = runsh_list(runsh, "LEAN_BASE"), runsh_list(runsh, "OUT_TAGS")
    outcome = runsh_list(runsh, "LEAN_OUTCOME")
    librows, outrows = runsh_list(runsh, "LIBRARY_ROWS"), runsh_list(runsh, "OUTPUT_ROWS")
    axioms = sorted(f for f in files if f.startswith("mains/axioms/"))
    mod = lambda m: f"OfferTrial/{m}.lean"

    def closure(targets, built):
        """Modules newly compiled by `lake build` of each target, in order (package modules)."""
        steps = []
        for t in targets:
            new, stack = [], [t]
            while stack:
                m = stack.pop()
                if m in built or mod(m) not in files:
                    continue
                built.add(m); new.append(m)
                for i in files[mod(m)]["imports"]:
                    if i.startswith("OfferTrial."):
                        stack.append(i[len("OfferTrial."):].replace(".", "/"))
            steps.append((t, new))
        return steps

    def tally(name, steps):
        n_new = sum(len(n) for _, n in steps)
        defs = sum(files[mod(m)]["defs"] for _, n in steps for m in n)
        dl = sum(files[mod(m)]["def_lines"] for _, n in steps for m in n)
        pr = sum(files[mod(m)]["proofs"] for _, n in steps for m in n)
        cal = sum(files[mod(m)]["calibrated"] for _, n in steps for m in n)
        ev = sum(files[mod(m)]["evals"] for _, n in steps for m in n)
        print(f"{name}\tlake_build_invocations\t{len(steps)}")
        print(f"{name}\tmodules_compiled\t{n_new}")
        print(f"{name}\tdefinitions\t{defs}\n{name}\tdefinition_lines\t{dl}")
        print(f"{name}\tproof_declarations\t{pr}\n{name}\tcalibrated_proofs\t{cal}")
        print(f"{name}\tevaluating_commands\t{ev}")

    print(f"p3\tlean_files\t{len(files)}")
    print(f"p3\tpackage_modules\t{sum(1 for f in files if f.startswith('OfferTrial/'))}")
    print(f"p3\tmains\t{sum(1 for f in files if f.startswith('mains/'))}")
    print(f"run.sh\tLEAN_BASE\t{len(base)}\nrun.sh\tOUT_TAGS\t{len(tags)}")
    print(f"run.sh\tLEAN_OUTCOME\t{len(outcome)}\nrun.sh\tLIBRARY_ROWS\t{len(librows)}")
    print(f"run.sh\tOUTPUT_ROWS\t{len(outrows)}\nrun.sh\taxioms_mains\t{len(axioms)}")
    tally("phase_m_wrappers", closure([f"Wrappers/{t}" for t in tags], set()))
    run1 = base + [f"Wrappers/{t}" for t in tags] + outcome + ["T7Grid", "Out/Base"] + \
        [f"Out/{t}" for t in tags]
    tally("run1_builds", closure(run1, set()))
    tally("run1_is_controls_main", closure(["T7Fixtures"], set()))
    print(f"run1\taxioms_print_commands\t{sum(files[a]['prints'] for a in axioms)}")
    for m in ["mains/T7Meta.lean", "mains/T7GridPrint.lean", "mains/out/F.lean"]:
        r = files[m]
        print(f"{m}\tdefinitions\t{r['defs']}\n{m}\tdefinition_lines\t{r['def_lines']}")
        print(f"{m}\tproof_declarations\t{r['proofs']}\n{m}\tevaluating_commands\t{r['evals']}")
    outs = [f for f in files if f.startswith("mains/out/")]
    print(f"run1\tout_mains\t{len(outs)}")
    print(f"run1\tout_main_definitions\t{sum(files[f]['defs'] for f in outs)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

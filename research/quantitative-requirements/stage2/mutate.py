#!/usr/bin/env python3
"""Apply each mutation to a copy of Quant2.lean, compile it, and require a failure.
A mutation whose text does not occur exactly once is an error of this script."""
import subprocess, sys, pathlib
here = pathlib.Path(__file__).resolve().parent
src = (here / "Quant2.lean").read_text()
M = [
 ("M1 drop the subject check", "    decide (s.subject = r.subject),\n", "    true,\n"),
 ("M2 range inclusion reversed", "    r.range.sub s.range,\n", "    s.range.sub r.range,\n"),
 ("M3 assumptions inclusion reversed", "    s.assumptions.all (r.allowed.contains ·),\n", "    r.allowed.all (s.assumptions.contains ·),\n"),
 ("M4 cross-measure comparison", "  [ decide (s.measure = r.measure),\n", "  [ true,\n"),
 ("M5 sampled evidence at proof level", "      Evidence I s .sampled\n", "      Evidence I s .proof\n"),
 ("M6 bound comparison reversed", "    decide (s.measure = .bits ∨ s.bound ≤ r.bound),\n", "    decide (s.measure = .bits ∨ r.bound ≤ s.bound),\n"),
 ("M10 bits bound compared", "    decide (s.measure = .bits ∨ s.bound ≤ r.bound),\n", "    decide (s.bound ≤ r.bound),\n"),
 ("M7 absolute accepts a non-finite result", "      isFinite (s.impl env x) && decide ((val (s.impl env x) - s.exact x).natAbs ≤ b)\n", "      decide ((val (s.impl env x) - s.exact x).natAbs ≤ b)\n"),
 ("M8 every evidence kind accepted", "    r.accepts.contains k ]\n", "    true ]\n"),
 ("M9 exhaustive without the same-environment premise", "      (hsame : ∀ env', (∀ a ∈ s.assumptions, env' a = true) →\n        ∀ x, (I s.subject).impl env' x = (I s.subject).impl env x)\n      (h : (points s.range).all", "      (h : (points s.range).all"),
 ("X1 ulpUnits subnormal 1 -> 2", "  if expField w.toBitVec = 0 then 1 else 2 ^ (expField w.toBitVec - 1)\n", "  if expField w.toBitVec = 0 then 2 else 2 ^ (expField w.toBitVec - 1)\n"),
 ("X2 ulpUnits ulpOf-style exponent 2^(E-1) -> 2^E", "  if expField w.toBitVec = 0 then 1 else 2 ^ (expField w.toBitVec - 1)\n", "  if expField w.toBitVec = 0 then 1 else 2 ^ (expField w.toBitVec)\n"),
 ("X3 points misses the last point", "  (List.range (i.hi - i.lo + 1).toNat)", "  (List.range (i.hi - i.lo).toNat)"),
 ("X4 sampled without hin", "  | sampled (env : Env) (pts : List Int) (hin : ∀ x ∈ pts, s.range.Mem x)\n", "  | sampled (env : Env) (pts : List Int) (hin : True)\n"),
 ("X5 relative accepts non-finite", "      isFinite (s.impl env x) &&\n        decide ((val", "      true &&\n        decide ((val"),
 ("X6 bits via boundedUlps 0", "  | .bits, _, x => Relation.exact.accepts (s.expected x) (s.impl env x)\n", "  | .bits, _, x => (Relation.boundedUlps 0).accepts (s.expected x) (s.impl env x)\n"),
 ("X7 Spec.Holds ignores assumptions", "def Spec.Holds (I : Interp) (s : Spec) : Prop :=\n  ∀ env : Env, (∀ a ∈ s.assumptions, env a = true) →", "def Spec.Holds (I : Interp) (s : Spec) : Prop :=\n  ∀ env : Env, True →"),
 ("X8 relDen 2^24 -> 2^23", "def relDen : Nat := 2 ^ 24\n", "def relDen : Nat := 2 ^ 23\n"),
]
bad = 0
for name, old, new in M:
    if src.count(old) != 1:
        print(f"{name}: pattern occurs {src.count(old)} times"); bad += 1; continue
    f = here / "mut" / "Quant2Mut.lean"
    f.parent.mkdir(exist_ok=True)
    f.write_text(src.replace(old, new))
    r = subprocess.run([str(here / "run.sh"), str(f)], capture_output=True, text=True)
    errs = [l for l in r.stdout.splitlines() if ": error" in l]
    if r.returncode == 0 and not errs:
        print(f"{name}: SURVIVED"); bad += 1
    else:
        mut = f.read_text().splitlines()
        decls = []
        for l in errs:
            n = int(l.split('Quant2Mut.lean:')[1].split(':')[0])
            d = next((x.split()[1] for x in reversed(mut[:n]) if x.startswith(('theorem ', 'def ', 'inductive ', 'structure '))), '?')
            if d not in decls: decls.append(d)
        print(f"{name}: killed, {len(errs)} errors in {', '.join(decls)}")
sys.exit(1 if bad else 0)

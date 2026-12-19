import subprocess, os, sys, time
# Usage: python3 -I mutate.py <lean-project-root>   (or set LEAN_ROOT); the root is where
# `lake env lean` resolves its packages, here a checkout with Lean core only on the path.
ROOT=(sys.argv[1] if len(sys.argv)>1 else os.environ.get("LEAN_ROOT"))
if not ROOT: sys.exit("usage: mutate.py <lean-project-root> (or LEAN_ROOT)")
D=os.path.dirname(os.path.abspath(__file__))
M=[
 ("M1 mul_fwd: drop cross term","ErrBudget.lean","Near (xt * yt) (x * y) (X * ey + Y * ex + ex * ey) := by","Near (xt * yt) (x * y) (X * ey + Y * ex) := by"),
 ("M2 mul_fwd: drop range on x","ErrBudget.lean","theorem mul_fwd {xt x yt y ex ey X Y : Rat} (hX : ab x ≤ X)","theorem mul_fwd {xt x yt y ex ey X Y : Rat} (hX : 0 ≤ X)"),
 ("M3 div_fwd: ey < m weakened to ey ≤ m","ErrBudget.lean","(hem : ey < m) (hx : Near xt x ex)","(hem : ey ≤ m) (hx : Near xt x ex)"),
 ("M4 div_fwd: drop m ≤ ab y","ErrBudget.lean","(hy0 : m ≤ ab y)\n","(hy0 : 0 ≤ ab y)\n"),
 ("M5 div_fwd: first-order denominator m*m","ErrBudget.lean","Near (xt / yt) (x / y) ((ex * m + X * ey) / (m * (m - ey)))","Near (xt / yt) (x / y) ((ex * m + X * ey) / (m * m))"),
 ("M6 sub_fwd: errors subtract","ErrBudget.lean","Near (xt - yt) (x - y) (ex + ey) := by","Near (xt - yt) (x - y) (ex - ey) := by"),
 ("M7 comp_budget: range only on exact value","ErrBudget.lean","(hlo : lo ≤ x - ex)","(hlo : lo ≤ x)"),
 ("M8 add_then_scale: drop rounding term δ₁","ErrBudget.lean","Near r (c * (x + y)) (ab c * (ex + ey + δ₁) + δ₂)","Near r (c * (x + y)) (ab c * (ex + ey) + δ₂)"),
 ("M9 mul_no_overflow: precondition on exact magnitudes only","ErrBudget.lean","(hM : (X + ex) * (Y + ey) ≤ M)","(hM : X * Y ≤ M)"),
 ("M10 abs_to_ulp: drop factor 8","Ulp.lean","(hb : 8 * e ≤ n * L)","(hb : e ≤ n * L)"),
 ("M11 binade_3ulp: claim ULPs add (within 2)","Ulp.lean","&& !withinUlp 2 r2 (mulE x c)","&& withinUlp 2 r2 (mulE x c)"),
 ("M12 enumeration pin: normal RN max 1 ULP","Ulp.lean","== (56, 56, 7, 121, 24)","== (56, 56, 8, 121, 24)"),
 ("M14 rn ties-to-odd","Ulp.lean","(if q % 2 = 0 then q else q + 1)","(if q % 2 = 0 then q + 1 else q)"),
 ("M15 rn ties-away","Ulp.lean","(if q % 2 = 0 then q else q + 1)","(q + 1)"),
 ("M16 clamp negative side saturates to +M","ErrBudget.lean","else if q < -M then -M else q","else if q < -M then M else q"),
 ("M17 maxFin 15","Ulp.lean","def maxFin : Int := 57344","def maxFin : Int := 61440"),
 ("M18 okMul drop inRange of second product","Ulp.lean","inRange p && inRange r1 && inRange exact && inRange (mulE r1 c) &&","inRange p && inRange r1 && inRange exact &&"),
 ("M19 faithful pin 19/8 -> 2 ULP","Ulp.lean","#guard maxMulMulFaithful true == 19","#guard maxMulMulFaithful true == 16"),
 ("M20 div_budget_iff: first-order bound","ErrBudget.lean","Near (xt / yt) (x / y) eout) ↔ (ex * m + X * ey) / (m * (m - ey)) ≤ eout","Near (xt / yt) (x / y) eout) ↔ (ex * m + X * ey) / (m * m) ≤ eout"),
 ("M13 cmul_budget_iff: drop ab c","ErrBudget.lean","Near (c * xt) (c * x) eout) ↔ ab c * ex ≤ eout","Near (c * xt) (c * x) eout) ↔ ex ≤ eout"),
]
env=dict(os.environ); env["PATH"]=os.path.expanduser("~/.elan/bin")+":"+env["PATH"]; env["MALLOC_ARENA_MAX"]="2"; env["LEAN_NUM_THREADS"]="3"
def idle():
    while subprocess.run(["pgrep","-x","lake"],capture_output=True).stdout or subprocess.run(["pgrep","-x","lean"],capture_output=True).stdout:
        time.sleep(5)
for name,f,a,b in M:
    s=open(os.path.join(D,f)).read()
    n=s.count(a)
    if n!=1: print(name,"MATCH COUNT",n); continue
    out=os.path.join(D,"mut",name.split()[0]+"_"+f)
    open(out,"w").write(s.replace(a,b))
    idle()
    r=subprocess.run(["lake","env","lean",out],cwd=ROOT,env=env,capture_output=True,text=True,timeout=900)
    errs=[l for l in r.stdout.splitlines() if ": error" in l]
    print(name, "rc=%d"%r.returncode, "KILLED" if r.returncode!=0 else "SURVIVED", (errs[0][len(out):][:110] if errs else ""))

#!/usr/bin/env python3
"""memrun.py LOG -- CMD...: run CMD in its own session, sample the total RSS of the session
every 0.5 s, kill the session if the total exceeds 8 GiB; append wall time and peak to LOG."""
import os, sys, time, signal, subprocess
log = sys.argv[1]; cmd = sys.argv[3:]
LIMIT = 8 * 1024 * 1024  # KiB
t0 = time.time()
p = subprocess.Popen(cmd, start_new_session=True)
sid = p.pid; peak = 0; peakmax1 = 0; killed = False
def total():
    s = 0; m = 0
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try:
            if os.getsid(int(d)) != sid: continue
            with open(f'/proc/{d}/status') as f:
                for line in f:
                    if line.startswith('VmRSS:'):
                        k = int(line.split()[1]); s += k; m = max(m, k)
        except (OSError, ProcessLookupError):
            pass
    return s, m
while p.poll() is None:
    s, m = total(); peak = max(peak, s); peakmax1 = max(peakmax1, m)
    if s > LIMIT:
        killed = True; os.killpg(sid, signal.SIGKILL); break
    time.sleep(0.5)
rc = p.wait()
dt = time.time() - t0
with open(log, 'a') as f:
    f.write(f"{' '.join(cmd)}\n  rc={rc} wall={dt:.0f}s peak_total_rss={peak/1048576:.2f}GiB peak_single={peakmax1/1048576:.2f}GiB killed={killed}\n")
sys.exit(rc)

"""Fresh build of everything GW.LEANFULL_AUDIT.Final depends on; only Mathlib objects are reused.
usage: rebuild.py OUTDIR [jobs]"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path
out = Path(sys.argv[1]).resolve(); jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 5
if out.exists() and any(out.iterdir()):
    sys.exit("Choose a new or empty output directory.")
if jobs < 1:
    sys.exit("Specify at least one build worker.")
imp = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.M)
deps, todo = {}, ["GW.LEANFULL_AUDIT.Final"]
src = lambda m: Path(*m.split(".")).with_suffix(".lean")
while todo:
    m = todo.pop()
    if m in deps: continue
    deps[m] = {d for d in imp.findall(src(m).read_text()) if src(d).is_file()}
    todo += deps[m]
pk = sorted(Path.cwd().glob(".lake/packages/*/.lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *pk])))
print(len(deps), "modules", flush=True)
for m in deps:
    t = src(m).read_text()
    if re.search(r"^\s*(axiom|unsafe|opaque)\b|native_decide|implemented_by|\bsorry\b|\badmit\b", t, re.M): print("LOOK", m, flush=True)
def build(m):
    o = out / src(m).with_suffix(".olean"); o.parent.mkdir(parents=True, exist_ok=True)
    tmp = o.with_suffix(".tmp"); r = subprocess.run(["lean", "-j1", "-o", str(tmp), str(src(m))], env=env, capture_output=True, text=True)
    if r.returncode == 0: tmp.rename(o)
    return m, r.returncode, r.stdout + r.stderr
done, run, bad, t0 = set(), {}, False, time.time()
with ThreadPoolExecutor(jobs) as ex:
    while len(done) < len(deps) and not (bad and not run):
        if not bad:
            for m in deps:
                if m not in done and m not in run and deps[m] <= done: run[m] = ex.submit(build, m)
        if not run: print("STUCK (cycle?)"); sys.exit(2)
        fin, _ = wait(run.values(), return_when=FIRST_COMPLETED)
        for m in [m for m, f in run.items() if f in fin]:
            _, rc, txt = run.pop(m).result()
            if rc: bad = True; print("FAILED", m, txt[-3000:], flush=True)
            else:
                done.add(m)
                if "declaration uses 'sorry'" in txt:
                    bad = True
                    print("SORRY", m, flush=True)
                if m.endswith("Audit.Final") or m.endswith("AUDIT.Final"): print(txt)
            if len(done) % 50 == 0: print(len(done), "done", int(time.time() - t0), "s", flush=True)
print("FAILED" if bad else "ALL BUILT", len(done), "of", len(deps), int(time.time() - t0), "s")
sys.exit(bad)

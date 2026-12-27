"""Linux-only differential build. Never used by scripts/verify.sh."""
import os, subprocess, sys, re, hashlib, pathlib, graphlib, concurrent.futures
from pathlib import Path
assert sys.platform == "linux"
base=Path(".lake/dev")
def src(m):
    return Path(m.replace(".","/")+".lean")
def obj(m):
    return (base / src(m)).with_suffix(".olean")
def sig(m):
    return obj(m).with_suffix(".key")
deps={}
def add(m):
    if m in deps: return
    d=set(re.findall(r"^(?:public )?import ((?:Mirror|Plaquette)\.\w+|Solution)$",src(m).read_text(),re.M))
    deps[m]=d
    for x in d: add(x)
for target in sys.argv[1:]:
    add(target if "." in target or target in {"Challenge","Axioms","Solution"} else "Mirror."+target)
def run(m):
    key=hashlib.sha256(src(m).read_bytes()+b"".join(sig(d).read_bytes() for d in sorted(deps[m]))).hexdigest()
    if sig(m).is_file() and obj(m).is_file() and sig(m).read_text()==key:
        return True
    obj(m).parent.mkdir(exist_ok=True,parents=True)
    res=subprocess.run(["lean","-j1","-DautoImplicit=false","-o",obj(m),src(m)],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (base/(m+".log")).write_text(res.stdout)
    if res.stdout or not m.startswith("Plaquette."):
        print(m,res.returncode,res.stdout[:6400],flush=True)
    if res.returncode==0:
        sig(m).write_text(key)
        return True
    return False
plan=graphlib.TopologicalSorter(deps)
plan.prepare()
fail=set()
jobs=min(4,max(1,int(os.environ.get("DEV_JOBS",2))))
tasks={}
ready=[]
built=0
with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
    while plan.is_active():
        ready.extend(sorted(plan.get_ready()))
        while ready and len(tasks)<jobs:
            m=ready.pop(0)
            if fail.intersection(deps[m]):
                fail.add(m)
                plan.done(m)
            else:
                tasks[pool.submit(run,m)]=m
        if tasks:
            for f in concurrent.futures.wait(tasks,return_when=concurrent.futures.FIRST_COMPLETED).done:
                m=tasks.pop(f)
                if not f.result(): fail.add(m)
                plan.done(m)
                built+=1
                if built%20==0: print("checked",built,"of",len(deps))
print("checked",built,"of",len(deps),"unavailable",len(fail))
sys.exit(bool(fail))

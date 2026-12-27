"""Rebuild from a clean source copy. Run as python3 -IB check.py."""
from pathlib import Path
import hashlib, importlib.util, json, os, re, subprocess, sys
if not __debug__:
    sys.exit("Run without -O.")
root = Path(__file__).resolve().parent
base = root/"formal"
spec = importlib.util.spec_from_file_location("rebuild",base/"rebuild.py")
engine = importlib.util.module_from_spec(spec)
spec.loader.exec_module(engine)
env = dict(os.environ,LEAN_NUM_THREADS="1",TMPDIR=str(root))
def run(cmd,here=root):
    p = subprocess.run(cmd,cwd=here,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    sys.stderr.buffer.write(p.stderr)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        sys.exit(p.returncode)
    return p.stdout
def py(*args):
    return run([sys.executable,"-IB",*args])
assert py("verify.py") == (root/"certificate.json").read_bytes()
print(py("replay.py","certificate.json").decode(),flush=True)
summary = py("formal/rebuild.py").decode()
print(summary,flush=True)
fresh = base/re.search("^PASS (clean-[-_a-z0-9]+)$",summary,re.M)[1]
work = fresh/"src"
lib = work/".lake/build/lib/lean"
deps = json.loads((fresh/"git.json").read_text())
env["LEAN_PATH"] = os.pathsep.join(map(str,[lib]+[engine.PACKAGES/n/".lake/build/lib/lean" for n in deps]))
env["TMPDIR"] = str(fresh)
def lean(*args):
    return run([str(engine.TOOLBIN/"lean"),"-j1","-M","1800","-DwarningAsError=true",*args],work)
(work/"Contract45.lean").write_bytes((base/"Contract45.lean").read_bytes())
for mod in ["Contract45","Audit45"]:
    obj = lib/(mod+".olean")
    assert not obj.exists()
    out = lean("-o",str(obj),mod+".lean")
    (fresh/(mod+".log")).write_bytes(out)
    replay = run([str(engine.TOOLBIN/"leanchecker"),"--verbose",mod],work)
    assert replay.strip() == ("replaying "+mod).encode()
    (fresh/("replay-"+mod+".log")).write_bytes(replay)
    print(replay.decode().strip())
assert (fresh/"Audit45.log").read_bytes()==(fresh/"axioms.log").read_bytes()
(work/"Target.lean").write_text("""import Contract45
#print Problem45.Contract
#check Problem45.checked
example : Problem45.Contract := Problem45.checked
#print axioms Problem45.checked
""")
target = lean("Target.lean")
engine.check_axioms(target.decode(),{"Problem45.checked"})
(fresh/"target.log").write_bytes(target)
print(target.decode())
for src in base.glob("*.lean"):
    assert (work/src.name).read_bytes()==src.read_bytes()
print(py("formal/controls.py",fresh.name).decode())
print("VERIFIED",fresh.name,flush=True)

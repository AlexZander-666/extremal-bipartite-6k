"""Adversarial checks. Reuse a verified clean build without editing its sources."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("do not use -O")
ROOT = Path(__file__).resolve().parent
RUN = (ROOT/sys.argv[1]).resolve()
assert RUN.parent == ROOT and RUN.name.startswith("clean-")
os.umask(0o077)
HERE = Path(tempfile.mkdtemp(dir=ROOT, prefix="control-"))
print("controls", HERE.name, "build", RUN.name)
spec = importlib.util.spec_from_file_location("rebuild",ROOT/"rebuild.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
for name in audit.MODULES:
    assert (RUN/"src"/(name+".lean")).read_bytes() == (ROOT/(name+".lean")).read_bytes()
lib = RUN/"src/.lake/build/lib/lean"
libs = [str(lib)] + [str(d) for d in sorted(audit.PACKAGES.glob("*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=":".join(libs), LEAN_NUM_THREADS="1", TMPDIR=str(HERE))
base = """import Family45
open Problem45 Finset
namespace Control
def splitStep (i : Fin 9) : Fin 9 := if i = 4 then 2 else if i = 8 then 5 else step i
def splitGraph : Graph 9 := Family.join 2 splitStep
def S : Finset (Fin 9) := {2,3,4}
"""
tests = {
    "Positive": ("example : size splitGraph = 42 := by decide +kernel\n"
                 "example : (S.biUnion splitGraph).card = 5 := by decide +kernel\n"
                 "example : (S.biUnion ring).card = 6 := by decide +kernel\n"
                 "example : ¬ Expansion 3 splitGraph := by\n"
                 "  intro h\n"
                 "  have hp := h S (by decide)\n"
                 "  exact (by decide +kernel : ¬ (min 9 (S.card+3) ≤ (S.biUnion splitGraph).card)) hp\n"
                 "example : ¬ Multi.Claim := Multi.refutation\n"),
    "SplitCycle": "example : 6 ≤ (S.biUnion splitGraph).card := by decide +kernel\n",
    "BadSign": "example : size (standard 3 9) = 4*12+6 := by decide +kernel\n",
    "DroppedEdge": "example : size (delete ring 2 2) = 42 := by decide +kernel\n",
    "BadDegree": "example : (nbr ring (.inl 0)).card ≤ 6 := by decide +kernel\n",
}
for name, text in tests.items():
    fn = HERE/(name+".lean")
    fn.write_text(base+text+"end Control\n")
    p = subprocess.run([str(audit.TOOLBIN/"lean"),"-j1","-M","1800",fn.name], cwd=HERE,env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,text=True)
    (HERE/(name+".log")).write_text(p.stdout)
    print(name, p.returncode, p.stdout[:135].strip(),flush=True)
    if name=="Positive":
        assert p.returncode == 0, p.stdout
    else:
        assert p.returncode != 0 and "decide" in p.stdout and "false" in p.stdout.lower(), p.stdout
# The axiom report reader must detect an unexpected dependency even on a continued line.
names={"test"}
good="'test' depends on axioms: [propext,\n Classical.choice, Quot.sound]"
audit.check_axioms(good,names)
for label, txt in [("external",good.replace("Quot.sound","sorryAx")),
                   ("truncated",good[:-1]),("missing",""),("duplicate",good+"\n"+good)]:
    try:
        audit.check_axioms(txt,names)
    except ValueError:
        print("REJECT",label)
    else:
        raise AssertionError(label)
# Keep the graph fixed, tamper with a deletion witness or a recorded total.
data=json.loads((ROOT.parent/"certificate.json").read_text())
for name in ("invalid_matching","missing_edge","false_total"):
    bad=copy.deepcopy(data)
    if name=="invalid_matching":
        bad[1]["delete_witnesses"][0][1][1]=bad[1]["delete_witnesses"][0][1][0]
    elif name=="missing_edge":
        bad[1]["delete_witnesses"].pop()
    else:
        bad[1]["n3"]-=1
    f=HERE/(name+".json")
    f.write_text(json.dumps(bad))
    p=subprocess.run([sys.executable,"-IB",str(ROOT.parent/"replay.py"),str(f)],
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (HERE/(name+".log")).write_text(p.stdout)
    assert p.returncode != 0 and "AssertionError" in p.stdout
    print("REJECT",name)
print("PASS")

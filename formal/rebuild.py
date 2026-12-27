"""Build the problem modules on a fresh tree, reusing only pinned external libraries."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit("do not use -O")

ROOT = Path(__file__).resolve().parent
PACKAGES = Path(os.environ.get("PACKAGES", Path.home() / "lean-workspace/jsp-lean/.lake/packages"))
MODULES = ["Graph45", "Cycle45", "Delete45", "Multi45", "Blocks45", "Standard45", "Family45"]
SRC = [m + ".lean" for m in MODULES] + ["Audit45.lean", "lean-toolchain", "lakefile.toml",
                                       "lakefile.offline.toml", "lake-manifest.json"]
HOME = Path.home()
TOOLBIN = Path(os.environ.get("TOOLBIN", HOME / ".elan/toolchains/leanprover--lean4---v4.33.1/bin"))
OK = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_axioms(text, names):
    # Lean can split the bracketed list across several lines.
    found = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        values = {v.strip() for v in values.split(",") if v.strip()}
        if name in found or not values <= OK:
            raise ValueError((name, sorted(values)))
        found[name] = values
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in found:
            raise ValueError(name)
        found[name] = set()
    if found.keys() != names:
        raise ValueError(("missing or extra axiom report", sorted(found.keys() ^ names)))
    return found


def verify():
    os.umask(0o077)
    run = Path(tempfile.mkdtemp(dir=ROOT, prefix="clean-"))
    print("fresh", run.name, flush=True)
    work = run / "src"
    work.mkdir()
    links = []
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env.update(PATH=f"{TOOLBIN}:"+env["PATH"], LEAN_NUM_THREADS="1", TMPDIR=str(run),
               XDG_CACHE_HOME=str(run/".cache"), GIT_OPTIONAL_LOCKS="0")
    deps = json.loads((ROOT/"lake-manifest.json").read_text())
    lib = work/".lake/build/lib/lean"
    lib.mkdir(parents=True)
    records = []

    def invoke(name, cmd, extra=None):
        tic = time.monotonic()
        proc = subprocess.run(cmd, cwd=work, env=env | (extra or {}), stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = run/(name+".log")
        log.write_text(proc.stdout)
        records.append(dict(command=cmd, log=log.name, returncode=proc.returncode,
                            wall_s=round(time.monotonic()-tic, 3)))
        (run/"commands.json").write_text(json.dumps(records, indent=2))
        print(name, proc.returncode, records[-1]["wall_s"], flush=True)
        if proc.returncode != 0:
            print(proc.stdout[-2200:], file=sys.stderr)
            raise RuntimeError(name)
        return proc.stdout

    for src in SRC:
        shutil.copyfile(ROOT/src, work/src)
        assert digest(work/src) == digest(ROOT/src)
    (run/"source.sha256").write_text("".join(f"{digest(ROOT/s)}  {s}\n" for s in SRC))
    assert (work/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in invoke("lean-version", ["lean","--version"])
    invoke("lake-version", ["lake","--version"])
    assert (work/"lakefile.toml").read_text().split("[[require]]")[0].strip() == \
           (work/"lakefile.offline.toml").read_text().strip()
    assert deps["packages"][0]["rev"] in (work/"lakefile.toml").read_text()
    # The online package descriptor is retained in the artifact. Only the offline overlay is
    # used by this script. No Lake operations run inside any shared dependency checkout.
    (work/"lake-manifest.json").rename(run/"pinned-manifest.json")
    (work/"lakefile.toml").rename(run/"pinned-lakefile.toml")
    shutil.copyfile(work/"lakefile.offline.toml", work/"lakefile.toml")
    try:
        checkouts = {}
        for d in deps["packages"]:
            name = d["name"]
            dep = PACKAGES/name
            def git(*args):
                return subprocess.check_output(["git","--no-optional-locks","-C",str(dep),*args],
                                               text=True, env=env).strip()
            sha = git("rev-parse", "HEAD")
            if sha != d["rev"] or git("status", "--short", "--untracked-files=no"):
                raise ValueError(f"dependency moved or dirty: {name}")
            checkouts[name] = sha
            for f in sorted((dep/".lake/build/lib/lean").glob("*")):
                if f.name.startswith("."):
                    continue
                # Refuse collisions. Only imported names are visible to the fresh build.
                if f.name.split(".")[0] in MODULES or (lib/f.name).exists():
                    raise ValueError(f"unexpected cache collision: {f.name}")
                (lib/f.name).symlink_to(f.resolve())
                links.append(lib/f.name)
        (run/"git.json").write_text(json.dumps(checkouts, indent=2, sort_keys=True)+"\n")
        assert not any((lib/(m+".olean")).exists() for m in MODULES)
        build = invoke("lake-build", ["lake","--no-cache","--no-ansi","--wfail","build"])
        for mod in MODULES:
            assert "Built " + mod in build
            assert (lib/(mod+".olean")).is_file() and not (lib/(mod+".olean")).is_symlink()
        envlean = {"LEAN_PATH":str(lib)}
        out = invoke("axioms", ["lean","-j1","-M","1800","Audit45.lean"], envlean)
        names = set(re.findall(r"^#print axioms (\S+)", (work/"Audit45.lean").read_text(), re.M))
        own = set()
        for m in MODULES:
            s = (work/(m+".lean")).read_text()
            assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", s)
            prefix = re.search(r"^namespace (\S+)",s,re.M)[1]
            own.update(prefix+"."+n for n in re.findall(r"^(?:@\[simp\] )?theorem (\w+)",s,re.M))
        assert own == names, sorted(own ^ names)
        dep = check_axioms(out, names)
        print("audited",len(dep),"theorems",sorted(set().union(*dep.values())),flush=True)
        for m in MODULES:
            log = invoke("replay-"+m, ["leanchecker","--verbose",m], envlean)
            assert log.strip() == "replaying "+m, log[:500]
        assert all(digest(work/s) == digest(ROOT/s) for s in SRC if s.endswith(".lean"))
        (run/"outputs.sha256").write_text("".join(f"{digest(lib/(m+'.olean'))}  {m}.olean\n"
                                                 for m in MODULES))
        r = resource.getrusage(resource.RUSAGE_CHILDREN)
        print("children: user", round(r.ru_utime,3), "sys", round(r.ru_stime,3),
              "max KiB", r.ru_maxrss, flush=True)
        print("PASS",run.name)
    finally:
        for f in links:
            if f.is_symlink():
                f.unlink()


if __name__ == "__main__":
    verify()

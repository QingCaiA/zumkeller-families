"""Clean-room compilation and kernel replay. Requires Python 3.10+ and the pinned packages."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import tempfile


def require(test, message):
    if not test:
        raise SystemExit(message)


root = Path(__file__).resolve().parent
os.chdir(root)
manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))
packages = root / manifest["packagesDir"]
tower = packages / "zumkellerTowers"
env = dict(os.environ, LEAN_NUM_THREADS="1")
env.pop("LEAN_PATH", None)


def run(*cmd, cwd=root, display=None):
    print("$", display or " ".join(map(str, cmd)), flush=True)
    result = subprocess.run(cmd, env=env, cwd=cwd, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf8")
    print(result.stdout, end="")
    print("exit", result.returncode, flush=True)
    require(result.returncode == 0, "Command failed")
    return result.stdout


def digest(path):
    p = root / path
    print(hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
          p.relative_to(root).as_posix())


version = run("lean", "--version")
require("4.19.0" in version and "6caaee842e94" in version, "Unexpected Lean build")
run("lake", "--version")
libs = []
for spec in manifest["packages"]:
    path = packages / spec["name"]
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    require(rev == spec["rev"], "Wrong revision for " + spec["name"])
    require(not subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=path),
            "Modified tracked files in " + spec["name"])
    print(spec["name"], rev)
    if path != tower:
        libs.append(str(path / ".lake/build/lib/lean"))

ordered = {}
forbidden = re.compile(r"\b(?:axiom|unsafe|sorry|admit|native_decide|run_tac|elab|macro|"
                       r"implemented_by|partial|extern|opaque|sorryAx)\b|ofReduce(Bool|Nat)")
def visit(module):
    if module in ordered:
        return
    owner = tower if module.startswith("ZTower.") else root
    source = Path(*module.split(".")).with_suffix(".lean")
    body = (owner / source).read_text(encoding="utf8")
    require(not forbidden.search(body), "Review required for " + module)
    for opt in re.findall(r"^set_option (.*)$", body, re.M):
        require(opt in {"maxRecDepth 4096 in", "maxHeartbeats 800000 in"}, "Unexpected " + opt)
    for dep in re.findall(r"^import ((?:ZTower|ZFamily)\S*)", body, re.M):
        visit(dep)
    ordered[module] = (owner, source)


visit("ZFamily")
own = {src for loc, src in ordered.values() if loc == root}
require(own == {Path("ZFamily.lean"), *Path("ZFamily").rglob("*.lean")}, "Unreachable project file")
public = []
for src in sorted(own):
    for name in re.findall(r"^theorem (\S+)", src.read_text(encoding="utf8"), re.M):
        public.append("ZFamily." + name)
audit = Path("Audit.lean").read_text(encoding="utf8")
for prefix in ("#check @", "#print axioms "):
    require(sorted(public) == sorted(re.findall("^" + prefix + r"(\S+)$", audit, re.M)),
            "Incomplete or duplicated statement list")
print(len(public), "public theorem signatures and axiom lists scheduled")
print("SHA-256 of proof inputs and drivers (LF)")
for filename in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py",
                 "Audit.lean", "Replay.lean", *sorted(own)]:
    digest(filename)

# Dependency views for both libraries contain only fresh outputs and the
# pinned external mathlib packages. No .olean from either project is reused.
with tempfile.TemporaryDirectory(dir=packages.parent, prefix="check-") as tmp:
    out = Path(tmp).resolve()
    env["LEAN_PATH"] = os.pathsep.join([str(out), *libs])
    for module, (cwd, source) in ordered.items():
        obj = out / source.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        run("lean", "-j1", "-DwarningAsError=true", "-o", obj, source, cwd=cwd,
            display="lean -j1 -DwarningAsError=true -o <fresh>/" +
            source.with_suffix(".olean").as_posix() + " " + source.as_posix())
    run("lean", "-j1", "-DwarningAsError=true", "Audit.lean")
    run("lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean", *ordered)
print("PASS")

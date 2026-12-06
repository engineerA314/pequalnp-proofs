"""Rebuild the L-clb-395 port with pinned sources and check the recorded statement."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
OAI = "3344da59991ed94f9ba711217b29c1d760badfa6"
WEIS = "eea4c995b8693f510be51cb685765864863046fb"
CSLIB = "254e30e6d4299c51323aaeaf5f51a4763b375d4a"
COMPLEXITY = "242879e6913ca3b29005f7c48536896983d2ad2f"
STATEMENT = "f526bccc100e8717b9adfdf212b1c7e15dabf64d14980744c04a4f8d79951f00"
TARGET = "PEqualNP.Outside.L_clb_395"
MODULE_FILE = Path("PEqualNP/Outside/L_clb_395.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FILES = {
    "CircuitLowerBound.lean": "8e33c378d6225b76a414e06cd55e385f00b6b820f3d274f025557ff4403a427b",
    "PEqualNP/Defs/CircuitLowerBounds.lean": "695e454d3e424e2cae4fa4677741681eac11de0462d0d9bc087a0e6a6ba03f69",
    "PEqualNP/Defs/MetaComplexity.lean": "863a9682c4e45a88aa71112f51d40cd2e308d2790acbcbcc4cf388cc8e8ce303",
}
DIRS = ["lean/OAI/LinearAlgebra/MatrixExponent", "lean/OAI/LinearAlgebra/TensorSpectrum"]


def run(cmd, cwd, *, capture=False):
    return sp.run(cmd, cwd=cwd, check=True, text=True, stdout=sp.PIPE if capture else None).stdout


def hashed(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected SHA-256 for {name}")
    return data


def repo(work, name, url, rev, paths, local):
    if local:
        dest = local.resolve()
    else:
        dest = work / name
        if not dest.exists():
            dest.mkdir()
            run(["git", "init", "-q"], dest)
            run(["git", "remote", "add", "origin", url], dest)
            run(["git", "sparse-checkout", "set", "--cone", *paths], dest)
            run(["git", "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", rev], dest)
            run(["git", "checkout", "-q", "--detach", rev], dest)
    if run(["git", "rev-parse", "HEAD"], dest, capture=True).strip() != rev:
        raise ValueError(f"{dest} must be at {rev}")
    run(["git", "diff", "--quiet", "HEAD", "--", *paths, "lean/lake-manifest.json"], dest)
    return dest


def setup(args, work, root):
    oai = repo(work, "openai-math", "https://github.com/openai/math.git", OAI, DIRS, args.openai)
    for f in DIRS:
        shutil.copytree(oai / f, root / Path(f).relative_to("lean"))
    weis = (args.weis_file.read_bytes() if args.weis_file else
            urlopen(f"https://raw.githubusercontent.com/danielweis/list-distinctness-circuits/{WEIS}/CircuitLowerBound.lean", timeout=60).read())
    (root / "CircuitLowerBound.lean").write_bytes(hashed(weis, FILES["CircuitLowerBound.lean"], "Weis"))
    for f, digest in FILES.items():
        if f.startswith("PEqualNP/"):
            target = root / f
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(hashed((PROJECT / "lean" / f).read_bytes(), digest, f))
    for stem in ("CircuitAdapter", "WeisPort"):
        shutil.copyfile(HERE / (stem + ".lean"), root / (stem + ".lean"))
    (root / MODULE_FILE).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(HERE / MODULE_FILE.name, root / MODULE_FILE)
    if args.toolchain == "4.36.0":
        mf = json.loads(hashed((PROJECT / "lean/lake-manifest.json").read_bytes(),
            "d0af863cde532caaef1b1bee0d63ec47100208e33e488309cb80abc88b8f1509", "OpenGoat manifest"))
        cs = repo(work, "cslib", "https://github.com/leanprover/cslib", CSLIB, ["Cslib"], args.cslib)
        co = repo(work, "complexitylib", "https://github.com/cslib-community/complexitylib", COMPLEXITY,
                  ["Complexity"], args.complexitylib)
        shutil.copytree(cs / "Cslib", root / "Cslib")
        shutil.copytree(co / "Complexity", root / "Complexity")
        run(["git", "init", "-q"], root)
        run(["git", "apply", "--check", str(HERE / "lean-4.36.patch")], root)
        run(["git", "apply", str(HERE / "lean-4.36.patch")], root)
        libs, direct = ["Cslib", "Complexity"], ["mathlib"]
    else:
        mf = json.loads((oai / "lean/lake-manifest.json").read_text())
        direct = ["mathlib", "cslib", "complexitylib"]
        deps = {"plausible", "LeanSearchClient", "importGraph", "proofwidgets", "aesop", "Qq", "batteries", "Cli"}
        mf["packages"] = [p for p in mf["packages"] if p["name"] in deps.union(direct)]
        mf["name"], libs = "port395", []
    pkgs = {p["name"]: p for p in mf["packages"]}
    cfg = [f'name = "{mf["name"]}"']
    for n in direct:
        p = pkgs[n]
        cfg += [f'[[require]]\nname = "{n}"\ngit = "{p["url"]}"\nrev = "{p["rev"]}"']
    for n in ["OAI", "PEqualNP"] + libs + ["CircuitLowerBound", "CircuitAdapter", "WeisPort"]:
        cfg += [f'[[lean_lib]]\nname = "{n}"']
    (root / "lakefile.toml").write_text("\n\n".join(cfg) + "\n")
    (root / "lake-manifest.json").write_text(json.dumps(mf, indent=2) + "\n")
    (root / "lean-toolchain").write_text(f"leanprover/lean4:v{args.toolchain}\n")
    if args.packages:
        pkgdir = args.packages.resolve()
        for n, p in pkgs.items():
            if run(["git", "rev-parse", "HEAD"], pkgdir / n, capture=True).strip() != p["rev"]:
                raise ValueError(f"preinstalled dependency {n} does not match the manifest")
        (root / ".lake").mkdir()
        (root / ".lake/packages").symlink_to(pkgdir, target_is_directory=True)


def check_statement(root, stmt):
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        posted = temp / "Posted395.lean"
        posted.write_text("import PEqualNP.Defs.MetaComplexity\n\ndef Posted395 : Prop :=\n" + stmt + "\n")
        run(["lake", "env", "lean", "--root=" + str(temp), "-o", str(posted.with_suffix(".olean")), str(posted)], root)
        audit = temp / "Audit.lean"
        audit.write_text(f"import Posted395\nimport {TARGET}\n\nexample : Posted395 := {TARGET}\n\n#print axioms {TARGET}\n")
        lp = run(["lake", "env", "printenv", "LEAN_PATH"], root, capture=True).strip()
        out = run(["lake", "env", "env", "LEAN_PATH=" + str(temp) + os.pathsep + lp, "lean", str(audit)], root, capture=True)
    print(out, flush=True)
    ax = re.search(re.escape(TARGET) + r"' depends on axioms:\s*\[([^\]]+)\]", out)
    if not ax or {s.strip() for s in ax.group(1).split(",")} != ALLOWED:
        raise ValueError("unexpected or missing axiom report")


def verify(root):
    for f, digest in FILES.items():
        if f.startswith("PEqualNP/"):
            hashed((root / f).read_bytes(), digest, f)
    for destination in [Path("CircuitAdapter.lean"), Path("WeisPort.lean"), MODULE_FILE]:
        if (root / destination).read_bytes() != (HERE / destination.name).read_bytes():
            raise ValueError(f"{destination} differs from the published port")
    stmt = (HERE / "posted-statement.txt").read_text().rstrip("\n")
    hashed(stmt.encode(), STATEMENT, "posted statement")
    src = (root / MODULE_FILE).read_text()
    if ("theorem " + TARGET + " :\n" + stmt + " := by\n") not in src:
        raise ValueError("the final theorem statement differs from the desk's pinned text")
    run(["lake", "env", "lean", "--version"], root)
    run(["lake", "build", f"+{TARGET}:olean"], root)
    check_statement(root, stmt)
    print(f"Running leanchecker --fresh {TARGET}", flush=True)
    run(["lake", "env", "leanchecker", "--fresh", TARGET], root)
    print(f"Verified {TARGET}, statement SHA-256 {STATEMENT}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--toolchain", choices=["4.36.0", "4.34.1"], default="4.36.0")
    p.add_argument("--work-dir", type=Path, help="new folder for sources and build")
    p.add_argument("--check-built", type=Path, help="rebuild and audit an already prepared workspace")
    for opt in ["openai", "weis-file", "cslib", "complexitylib", "packages"]:
        p.add_argument("--" + opt, type=Path, help="optional local source or package cache")
    a = p.parse_args()
    if a.check_built:
        verify(a.check_built.resolve())
        return
    if not a.work_dir:
        p.error("supply --work-dir with a new directory, or use --check-built")
    work = a.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=False)
    root = work / "build"
    root.mkdir()
    setup(a, work, root)
    run(["lake", "exe", "cache", "get"], root)
    verify(root)


if __name__ == "__main__":
    main()

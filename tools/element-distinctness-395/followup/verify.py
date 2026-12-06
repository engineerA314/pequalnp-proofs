"""Build and replay the follow-up results in a separate Lean workspace."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import replay as base

NATIVE = ("Wiring", "Problem", "OneHot", "Rank", "Protocol", "Front", "Bridge", "Incidence", "Native")
FULL = NATIVE + ("Transfer", "Table", "Padded", "Slice", "SparseTransfer", "All")
PREFIX = "PEqualNP.Research395."
NATIVE_DECLS = (
    "Native.shared_wiring", "Native.inequality_matrix", "Separate.oneHot_width",
    "DisjointRank.full_rank", "Communication.interaction_width", "Communication.interaction_bits",
    "Front.reads_le", "Front.values_congr", "Front.shared_reads", "Front.shared_gates",
    "Front.split_ED", "Front.native_shared_lower",
    "Incidence.decoder_size", "Incidence.decoder_fan", "Incidence.decoder_eval", "Incidence.hit_code",
)
EXTERNAL_DECLS = (
    "transfer", "Table.canonical_lower", "Table.total_lower",
    "Padded.all_lengths", "Padded.not_linear_SIZE", "Slice.monotone", "Slice.middle_lower",
    "Incidence.incidence_cost", "Incidence.crown_encoder_lower",
)
MANIFEST = "d0af863cde532caaef1b1bee0d63ec47100208e33e488309cb80abc88b8f1509"


def make_native(root, packages):
    # This workspace lists only OpenGoat and Mathlib. External proofs cannot be imported.
    mf_bytes = base.hashed((base.PROJECT / "lean/lake-manifest.json").read_bytes(), MANIFEST, "OpenGoat manifest")
    mf = json.loads(mf_bytes)
    mathlib = next(p for p in mf["packages"] if p["name"] == "mathlib")
    (root / "lake-manifest.json").write_bytes(mf_bytes)
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (root / "lakefile.toml").write_text(
        'name = "pequalnp"\n[[require]]\nname = "mathlib"\n'
        + f'git = "{mathlib["url"]}"\nrev = "{mathlib["rev"]}"\n'
        + '[[lean_lib]]\nname = "PEqualNP"\n')
    for f, digest in base.FILES.items():
        if f.startswith("PEqualNP/"):
            dest = root / f
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(base.hashed((base.PROJECT / "lean" / f).read_bytes(), digest, f))
    if packages:
        packages = packages.resolve()
        for p in mf["packages"]:
            if base.run(["git", "rev-parse", "HEAD"], packages / p["name"], capture=True).strip() != p["rev"]:
                raise ValueError(f"package pin differs for {p['name']}")
        (root / ".lake").mkdir()
        (root / ".lake/packages").symlink_to(packages, target_is_directory=True)


def stage(root, mods):
    dest = root / "PEqualNP/Research395"
    dest.mkdir(parents=True, exist_ok=True)
    for m in mods:
        f = m + ".lean"
        src = (HERE / f).read_bytes()
        if (dest / f).exists():
            if (dest / f).read_bytes() != src:
                raise ValueError(f"{dest/f} differs from this checkout. Use a fresh workspace.")
        else:
            (dest / f).write_bytes(src)


def check_sources(root, mode):
    for m in NATIVE:
        for dep in re.findall(r"^import (\S+)$", (HERE / (m + ".lean")).read_text(), re.M):
            if dep.startswith("Mathlib.") or dep.startswith("PEqualNP.Defs."):
                continue
            if dep not in {PREFIX + n for n in NATIVE}:
                raise ValueError(f"unexpected dependency of the native result {m}: {dep}")
    if mode == "full":
        base.hashed((root / "CircuitLowerBound.lean").read_bytes(), base.FILES["CircuitLowerBound.lean"], "Weis")
        for f in [Path("CircuitAdapter.lean"), Path("WeisPort.lean"), base.MODULE_FILE]:
            if (root / f).read_bytes() != (base.HERE / f.name).read_bytes():
                raise ValueError(f"the starting port differs for {f}")
    for f, digest in base.FILES.items():
        if f.startswith("PEqualNP/"):
            base.hashed((root / f).read_bytes(), digest, f)


def check(root, mode):
    check_sources(root, mode)
    mods = NATIVE if mode == "native" else FULL
    stage(root, mods)
    mod = PREFIX + mods[-1]
    base.run(["lake", "env", "lean", "--version"], root)
    base.run(["lake", "build", "+" + mod + ":olean"], root)
    if mode == "full":
        stmt = (base.HERE / "posted-statement.txt").read_text().rstrip("\n")
        base.hashed(stmt.encode(), base.STATEMENT, "posted L-clb-395")
        base.check_statement(root, stmt)
    names = ["OpenGoat395.Research." + s for s in NATIVE_DECLS + (EXTERNAL_DECLS if mode == "full" else ())]
    with tempfile.TemporaryDirectory() as temp:
        audit = Path(temp) / "AuditResearch395.lean"
        audit.write_text("import " + mod + "\n" + "\n".join("#print axioms " + n for n in names) + "\n")
        reported = base.run(["lake", "env", "lean", str(audit)], root, capture=True)
    print(reported, flush=True)
    for name in names:
        n = re.escape("'" + name + "'")
        match = re.search(n + r" depends on axioms:\s*\[([^\]]*)\]", reported)
        if match:
            axioms = {s.strip() for s in match.group(1).split(",") if s.strip()}
        elif re.search(n + r" does not depend on any axioms", reported):
            axioms = set()
        else:
            raise ValueError("missing axiom report for " + name)
        if not axioms <= base.ALLOWED:
            raise ValueError(f"unexpected axioms for {name}: {axioms}")
    print("Running leanchecker --fresh " + mod, flush=True)
    base.run(["lake", "env", "leanchecker", "--fresh", mod], root)
    print(f"Fresh kernel replay passed for {mod}. Audited {len(names)} declarations.", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode", choices=["native", "full"], default="native")
    ap.add_argument("--toolchain", choices=["4.36.0", "4.34.1"], default="4.36.0")
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("--work-dir", type=Path, help="new folder for dependencies and an isolated build")
    group.add_argument("--prepared", type=Path, help="dedicated, already prepared Lake workspace")
    for n in ["openai", "weis-file", "cslib", "complexitylib", "packages"]:
        ap.add_argument("--" + n, type=Path, help="optional pinned local source or Lake package cache")
    a = ap.parse_args()
    if a.mode == "native" and a.toolchain != "4.36.0":
        ap.error("native mode uses the OpenGoat toolchain 4.36.0")
    if a.prepared:
        root = a.prepared.resolve()
        if (root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v" + a.toolchain:
            ap.error("the prepared workspace uses a different toolchain")
    else:
        work = a.work_dir.resolve()
        work.mkdir(parents=True, exist_ok=False)
        root = work / "build"
        root.mkdir()
        if a.mode == "native":
            make_native(root, a.packages)
        else:
            base.setup(a, work, root)
        if not a.packages:
            base.run(["lake", "exe", "cache", "get"], root)
    check(root, a.mode)


if __name__ == "__main__":
    main()

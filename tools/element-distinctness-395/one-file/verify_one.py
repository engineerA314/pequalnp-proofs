"""Replay the generated files on native imports and, separately, with just the OpenAI core."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build_one
base = build_one.base
PIN = "d0af863cde532caaef1b1bee0d63ec47100208e33e488309cb80abc88b8f1509"


def run(native, paths, args, reject=False):
    # Lake selects the pinned toolchain. Replace its library path completely inside
    # the child. No previous port, CSLib or Complexitylib object is on this path.
    cmd = ["lake","env","sh","-c",'export LEAN_PATH="$1"; shift; exec "$@"',"_",
           os.pathsep.join(map(str,paths))] + list(map(str,args))
    pr = subprocess.run(cmd,cwd=native,capture_output=True,text=True)
    out = pr.stdout + pr.stderr
    if reject:
        if pr.returncode == 0 or "unknown module prefix 'OAI'" not in out:
            raise RuntimeError("stock control did not reject specifically the absent OAI module: " + out)
        print("Stock control rejected the exact file because OAI is not an approved module.",flush=True)
    elif pr.returncode:
        raise RuntimeError(out)
    elif "declaration uses `sorry`" in out:
        raise RuntimeError(out)
    return out


def verify(a):
    st, full, d = (x.resolve() for x in [a.native,a.full,a.work_dir])
    d.mkdir(parents=True,exist_ok=False)
    if (st/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise ValueError("expected OpenGoat Lean 4.36.0")
    mf = json.loads(base.hashed((st/"lake-manifest.json").read_bytes(),PIN,"OpenGoat manifest"))
    for f,digest in base.FILES.items():
        if f.startswith("PEqualNP/"): base.hashed((st/f).read_bytes(),digest,f)
    aux=d/"core"; aux.mkdir(); obj=full/".lake/build/lib/lean/OAI"
    if not (obj/"LinearAlgebra/MatrixExponent/BatchDescent/Hard.olean").is_file():
        raise ValueError("prepare the parent port with its pinned OAI sources first")
    (aux/"OAI").symlink_to(obj,target_is_directory=True)
    pkgroot=st/".lake/packages"; libs=[]
    for row in mf["packages"]:
        pkg=pkgroot/row["name"]
        got=subprocess.check_output(["git","rev-parse","HEAD"],cwd=pkg,text=True).strip()
        if got!=row["rev"]: raise ValueError("unexpected package revision for "+row["name"])
        lib=pkg/".lake/build/lib/lean"
        if lib.is_dir(): libs.append(lib)
    out=d/"PEqualNP/Outside";out.mkdir(parents=True)
    (d/"PEqualNP/Defs").symlink_to(st/".lake/build/lib/lean/PEqualNP/Defs",target_is_directory=True)
    stock=[d,*libs]; core=[aux,*stock]
    print(run(st,stock,["lean","--version"]).strip(),flush=True)
    for mode,n in build_one.NAMES.items():
        txt=build_one.render(mode,full/"CircuitLowerBound.lean",full/"OAI")
        f=out/(n+".lean"); f.write_text(txt)
        if len(txt.encode())>524288: raise ValueError("generated file exceeds 512 KiB")
        if mode=="exact": run(st,stock,["lean","--root="+str(d),f],reject=True)
        run(st,core if mode=="exact" else stock,["lean","--root="+str(d),"-o",f.with_suffix(".olean"),f])
        print(f"{mode} {len(txt.encode())} bytes, sha256 {hashlib.sha256(txt.encode()).hexdigest()}",flush=True)
    stxt=(HERE.parent/"posted-statement.txt").read_text().strip()
    f=d/"Posted395Type.lean"
    f.write_text("import PEqualNP.Defs.MetaComplexity\ndef Expected395 : Prop :=\n"+stxt+"\n")
    run(st,stock,["lean","--root="+str(d),"-o",f.with_suffix(".olean"),f])
    for tag,paths,names in [("stock",stock,["Clb395Simulation","Clb395Transfer"]),("core",core,["L_clb_395"])]:
        mod="Test395"+tag.capitalize(); f=d/(mod+".lean")
        names=["PEqualNP.Outside."+n for n in names]
        text="".join("import "+n+"\n" for n in names)
        if tag=="core": text+="import Posted395Type\nexample : Expected395 := PEqualNP.Outside.L_clb_395\n"
        text+="".join("#print axioms "+n+"\n" for n in names)
        f.write_text(text); report=run(st,paths,["lean","--root="+str(d),"-o",f.with_suffix(".olean"),f])
        for n in names:
            need="'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if need not in report: raise ValueError(report)
            print(need,flush=True)
        if not a.no_fresh:
            run(st,paths,["leanchecker","--fresh",mod])
            print("Fresh kernel passed with "+tag+" imports.",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("native","full","work-dir"):
        ap.add_argument("--"+n,required=True,type=Path)
    ap.add_argument("--no-fresh",action="store_true",help="only elaborate and audit; skip the fresh kernel")
    verify(ap.parse_args())

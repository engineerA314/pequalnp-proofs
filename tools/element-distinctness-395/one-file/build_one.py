"""Build the three review artifacts from the pinned sources recorded by the parent port."""
import argparse
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import replay as base

NET = "OAI.LinearAlgebra.MatrixExponent"
MODULES = ("ListBounds", "Network", "FunctionNetwork", "Diagram/Permute",
           "CompareExchange", "AdjacentDuplicates", "Distinctness")
HASHES = {'ListBounds': '3ae9dc9515db9b5584db20029fcebb97c71ffe7b2546ef6c185346a957e7e898', 'Network': '23c0b3a1fd27ce01fd44b65a7eabd1ba0a61f6106f860ce2d9eb9a15bab2821e', 'FunctionNetwork': '249d28cfec317875e3bee60c933737accd050ca731a7ec6739d1957b1079062e', 'Diagram/Permute': '0a59038cd7f5e71773cb281001edac986327edc5712a44c469d38446f37f5311', 'CompareExchange': 'adb37b49742a6d347a66475a723d3400f2b7608f2aad30d19cf4fc4ac3136ad8', 'AdjacentDuplicates': '1e9aaeb590cb3facf49b4b932f4eddaa6e0d3d4908d9831708636369dd785ccf', 'Distinctness': '60b931622c44ee6d8b7b4f8fec9393c8a00551f254719a89a6236db09c2e63b8'}
NAMES = {"simulation": "Clb395Simulation", "conditional": "Clb395Transfer", "exact": "L_clb_395"}


def tidy(s):
    # These pinned inputs use no comment delimiters in string literals in the selected sections.
    i, depth, out = 0, 0, []
    while i < len(s):
        v = s[i:i+2]
        if v == "/-":
            depth += 1
            out.append(" ")
            i += 2
        elif depth and v == "-/":
            depth -= 1
            i += 2
        elif depth:
            if s[i] == "\n": out.append("\n")
            i += 1
        elif v == "--":
            e = s.find("\n", i)
            i = len(s) if e == -1 else e
        else:
            out.append(s[i])
            i += 1
    if depth: raise ValueError("unterminated block comment")
    s = "\n".join(ln.rstrip() for ln in "".join(out).splitlines() if not ln.startswith("import "))
    return re.sub(r"\n[ \t]*\n(?:[ \t]*\n)+", "\n\n", s).strip()


def between(s, a, b):
    if s.count(a) != 1 or s.count(b) != 1:
        raise ValueError(f"source anchors changed: {a}, {b}")
    return s.split(a, 1)[1].split(b, 1)[0]


def render(mode, weis, oai):
    src = base.hashed(weis.read_bytes(), base.FILES["CircuitLowerBound.lean"], str(weis)).decode()
    st = (HERE.parent / "posted-statement.txt").read_text().rstrip("\n")
    base.hashed(st.encode(), base.STATEMENT, "posted statement")
    name = "PEqualNP.Outside." + NAMES[mode]
    aux = name + "_aux"
    ns = NET if mode == "exact" else "NetModel"
    im = ["Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics", "Mathlib.Algebra.Field.ZMod",
          "Mathlib.Logic.Equiv.Fin.Basic", "PEqualNP.Defs.MetaComplexity"]
    mods = []
    if mode == "exact":
        im.append(NET + ".BatchDescent.Hard")
        widths = []
        for mod, first, end in (
                ("CompareExchange","@[simp] theorem wd_word","/-- Lexicographic"),
                ("AdjacentDuplicates","theorem wd_tree","private def edge"),
                ("Distinctness","theorem wd_lists","variable (F : Type)")):
            path = oai / "LinearAlgebra/MatrixExponent" / (mod + ".lean")
            v = base.hashed(path.read_bytes(), HASHES[mod], str(path)).decode()
            widths.append(first + between(v, first, end))
        widthbody = tidy("\n".join(widths)).replace("wd_word", "widthWord").replace("wd_tree","widthTree").replace("wd_lists","widthLists").replace("@[simp] ", "")
        mods.append("namespace Bounds\nopen " + NET + "\n" + widthbody + "\nend Bounds")
    else:
        for f in MODULES:
            path = oai / "LinearAlgebra/MatrixExponent" / (f + ".lean")
            v = base.hashed(path.read_bytes(), HASHES[f], str(path)).decode()
            v = between(v, "namespace " + NET, "end " + NET)
            if f == "ListBounds":
                v = "open Filter\n\n" + between(v, "/-- A list contains", "def Seed").split("-/",1)[1] + "def ManyList" + between(v, "def ManyList", "def Compression")
            if f in ("CompareExchange", "AdjacentDuplicates", "Distinctness"):
                first,last = {"CompareExchange": ("@[simp] theorem wd_word", "/-- Lexicographic"),
                              "AdjacentDuplicates": ("theorem wd_tree", "private def edge"),
                              "Distinctness": ("theorem wd_lists", "variable (F : Type)")}[f]
                v = first + between(v, first, last)
            mods.append("namespace NetModel\n" + tidy(v) + "\nend NetModel")
    body = "namespace Binary\n" + between(src, "namespace CircuitLowerBound", "/-- **Main theorem.**") + "\n"
    body += "def tleaf" + between(src, "def tleaf", "/-! ### The lower bound")
    body=body.replace("theorem computes_of_ed", """def rowBits {m k : ℕ} (x : Fin (m*k) → Bool) (i : Fin m) (j : Fin k) : Bool :=
  x (finProdFinEquiv (i,j))

theorem computes_of_ed""")
    body=body.replace("elementDistinctness (2 ^ w) (2 * w) y", "decide (Function.Injective (rowBits y))").replace("Cslib.BitString.block y","rowBits y").replace("  unfold elementDistinctness\n","")
    if mode == "exact":
        body = body.replace("wd_lists w 1", "Bounds.widthLists w 1")
    mods.append(tidy(body.replace(NET, ns))+"\nend Binary")
    for f in ("CircuitAdapter", "WeisPort"):
        v=(HERE.parent/(f+".lean")).read_text()
        v=v.replace("namespace OpenGoat395","namespace NativeCircuit").replace("end OpenGoat395","end NativeCircuit")
        v=re.sub(r"\bCircuitLowerBound\b","Binary",v)
        mods.append(tidy(v))
    connect=(HERE/"Connect.lean.in").read_text().replace("@@NETWORK@@",ns).replace("@@STATEMENT@@",st)
    if mode=="simulation": connect=connect.split("/-- A single-list",1)[0]
    mods.append(tidy(connect))
    if mode == "exact":
        final="theorem "+name+" :\n"+st+" :=\n  "+aux+".transfer ("+aux+".oneList_of_many ("+NET+".BatchDescent.manyList (ZMod 2)))"
    elif mode == "conditional":
        final="theorem "+name+" (networkLowerBound : "+aux+".OneList) :\n"+st+" :=\n  "+aux+".transfer networkLowerBound"
    else:
        final=f"""theorem {name} (w : ℕ) (hw : 0 < w) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hf : PEqualNP.MetaComplexity.FanInTwo C) (hd : {aux}.NativeED w C) :
    ∃ m : ℕ, m ≤ 2 * (2*w*2^w) + 6*C.size + 10 ∧ {aux}.NetModel.Realizes (ZMod 2) w 1 m :=
  {aux}.simulate w hw C hf hd"""
    return "\n".join("import "+_ for _ in im)+"\n\nnamespace "+aux+"\n\n"+"\n\n".join(mods)+"\n\nend "+aux+"\n\n"+final+"\n"


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("mode", choices=NAMES)
    a.add_argument("--weis", type=Path, required=True)
    a.add_argument("--oai", type=Path, required=True, help="path to the pinned OAI directory")
    a.add_argument("--output", type=Path, required=True)
    x=a.parse_args()
    result = render(x.mode, x.weis, x.oai)
    with x.output.open("x",encoding="utf-8") as fh:
        fh.write(result)

if __name__=="__main__": main()

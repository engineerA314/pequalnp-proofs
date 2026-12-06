"""Write a single self-contained Lean file for a proposed statement. No desk or network calls."""
import argparse
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
WIRING = """(n m : ℕ) (A C : PEqualNP.CircuitLowerBounds.Circuit)
    (p : Fin m → Fin (n+A.size)) (ha : PEqualNP.MetaComplexity.FanInTwo A)
    (hc : PEqualNP.MetaComplexity.FanInTwo C) :
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧
      D.size = A.size + C.size ∧ ∀ x : List Bool, x.length = n →
        D.eval x = C.eval (List.ofFn (fun i => (A.wires x).getD (p i).val false))"""
RANK = """(k t : ℕ) (ht : 2 ≤ t) :
    (Matrix.of (fun f g : Fin k → Fin t => if (∀ i, f i ≠ g i) then (1 : ℚ) else 0)).rank = t^k"""


def bundled(kind, name):
    if kind == "shared-front":
        modules = ("Problem", "OneHot", "Rank", "Protocol", "Front", "Bridge")
    else:
        modules = ("Wiring", "Incidence")
    aux = name + "_aux"
    imports, bodies = [], []
    for stem in modules:
        src = (HERE / (stem + ".lean")).read_text()
        keep = []
        for line in src.splitlines():
            if line.startswith("import "):
                if not line.startswith("import PEqualNP.Research395.") and line not in imports:
                    imports.append(line)
            else:
                keep.append(line)
        body = re.sub(r"/-.*?-/", "", "\n".join(keep), flags=re.S)
        bodies.append(body.replace("OpenGoat395.Research", aux).strip())
    if kind == "shared-front":
        source = (HERE / "Bridge.lean").read_text()
        args = source.split("theorem native_shared_lower ", 1)[1].split(" :=\n", 1)[0]
        wrapper = f"""namespace {aux}
open Communication Front PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
theorem _root_.{name} {args} :=
  Front.native_shared_lower v l r s A hf left right out ok hs
end {aux}"""
    else:
        wrapper = f"""namespace {aux}
open Incidence PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
theorem _root_.{name} {{l r : ℕ}} (es : List (Fin l × Fin r)) (b : Bool) :
    ∃ C : Circuit, FanInTwo C ∧ C.size = 2*es.length+1+(if b then 1 else 0) ∧
      ∀ (i : Fin l) (j : Fin r),
        C.eval (List.ofFn (fun a : Fin l => decide (a=i)) ++
                List.ofFn (fun a : Fin r => decide (a=j))) =
          (if b then !(decide ((i,j) ∈ es)) else decide ((i,j) ∈ es)) := by
  refine ⟨decoder (pairs es) b, decoder_fan _ _, ?_, ?_⟩
  · simp [decoder_size,pairs]
  · intro i j
    change (decoder (pairs es) b).eval (Incidence.code i j) = _
    rw [decoder_eval (pairs es) b (Incidence.code i j) (by simp [Incidence.code]),hit_code]
end {aux}"""
    return "\n".join(imports) + "\n\n" + "\n\n".join(bodies + [wrapper]) + "\n"


def render(kind, name):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", name):
        raise ValueError("expected a dotted Lean identifier")
    if kind in ("shared-front", "incidence-decoder"):
        return bundled(kind, name)
    stem, ns = {
        "shared-wiring": ("Wiring", "OpenGoat395.Research"),
        "one-hot": ("OneHot", "OpenGoat395.Research.Separate"),
        "matrix-rank": ("Rank", "OpenGoat395.Research.DisjointRank"),
    }[kind]
    raw = (HERE / (stem + ".lean")).read_text()
    imports = [line for line in raw.splitlines() if line.startswith("import ")]
    body = raw.split("namespace " + ns + "\n", 1)[1].rsplit("end " + ns, 1)[0]
    body = re.sub(r"/-.*?-/", "", body, flags=re.S).strip()
    aux = name + "_aux"
    if kind == "shared-wiring":
        signature = WIRING
        proof = f"  exact ⟨{aux}.splice n m A C p, {aux}.splice_fan p ha hc,\n    {aux}.splice_size n m A C p, {aux}.splice_eval A C p⟩"
    elif kind == "one-hot":
        signature = raw.split("theorem oneHot_width ", 1)[1].split(" := by", 1)[0]
        proof = f"  exact {aux}.oneHot_width v l r left right dec ok"
    else:
        signature = RANK
        proof = f"""  have h : Matrix.of (fun f g : Fin k → Fin t => if (∀ i, f i ≠ g i) then (1 : ℚ) else 0) =
      {aux}.mat k t := by
    ext f g
    exact ({aux}.mat_apply f g).symm
  rw [h, {aux}.full_rank k t ht]"""
    return "\n".join(imports) + f"\n\nnamespace {aux}\n{body}\nend {aux}\n\ntheorem {name} {signature} := by\n{proof}\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("kind", choices=["shared-wiring", "one-hot", "matrix-rank", "shared-front", "incidence-decoder"])
    ap.add_argument("--name", required=True, help="the declaration name to use in this local file")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    result = render(args.kind, args.name)
    if args.output:
        with args.output.open("x") as out:
            out.write(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()

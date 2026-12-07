"""Construct and verify upper-bound witnesses for individual 8 by 8 one-hot tables."""
import argparse
from itertools import combinations
from pathlib import Path
import re


def groups(profiles, offset):
    buckets = {}
    for i, profile in enumerate(profiles):
        buckets.setdefault(profile, []).append(i + offset)
    return sorted(buckets.items())


class Circuit:
    def __init__(self):
        self.gates = []
        self.cache = {}

    def gate(self, op, *pins):
        if len(pins) == 1 or (len(pins) == 2 and pins[0] == pins[1]):
            return pins[0]
        key = op, tuple(sorted(pins))
        if key not in self.cache:
            assert len(pins) <= 2 and all(0 <= i < 16 + len(self.gates) for i in pins)
            self.cache[key] = 16 + len(self.gates)
            self.gates.append(key)
        return self.cache[key]

    def union(self, xs):
        xs = list(xs)
        if not xs:
            return None
        w = xs[0]
        for v in xs[1:]:
            w = self.gate("or", w, v)
        return w

    def run(self, i, j):
        x = [k == i for k in range(8)] + [k == j for k in range(8)]
        for op, pins in self.gates:
            x.append((all if op == "and" else any)(x[k] for k in pins))
        return x[self.out]


def transposed(rows):
    return tuple(sum(((rows[i] >> j) & 1) << i for i in range(8)) for j in range(8))


def make(rows, trans, order, split):
    g = Circuit()
    rg = groups(rows, 8 if trans else 0)
    cg = groups(transposed(rows), 0 if trans else 8)
    gp = [(rg[k][0], g.union(rg[k][1])) for k in order]
    output = []
    for _, cols in cg:
        v = cols[0] - (0 if trans else 8)
        chosen = [k for k,(row,_) in enumerate(gp) if (row >> v) & 1]
        if not chosen: continue
        group_column = g.union(cols)
        if len(chosen) == len(gp):
            output.append(group_column)
            continue
        blocks = []
        for first,last in ((0,split),(split,len(gp))):
            part = g.union(gp[k][1] for k in chosen if first<=k<last)
            if part is not None: blocks.append(part)
        pattern_row = g.union(blocks)
        output.append(g.gate("and", pattern_row, group_column))
    g.out = g.union(output)
    if g.out is None: g.out = g.gate("or")
    return g


def crown(rows):
    missing = [255 ^ row for row in rows]
    if len(set(missing)) < 8 or any(x == 0 or x & (x-1) for x in missing):
        return None
    g = Circuit()
    # At a promised input, at least two groups are active iff the selected
    # row and column are not matched. Subtrees track at least one and at least two.
    layer = [(g.gate("or", i, 8 + (v.bit_length()-1)), None) for i,v in enumerate(missing)]
    while len(layer) > 1:
        nxt = []
        for (l,lt),(r,rt) in zip(layer[::2],layer[1::2]):
            both = g.gate("and",l,r)
            two = g.union(w for w in (lt,rt,both) if w is not None)
            one = g.gate("or",l,r) if len(layer)>2 else None
            nxt.append((one,two))
        layer = nxt
    g.out = layer[0][1]
    return g


def solve(rows):
    rows=tuple(rows)
    if len(rows)!=8 or any(type(x) is not int or not 0<=x<256 for x in rows):
        raise ValueError("expected eight row masks in 0..255")
    best=crown(rows)
    for trans,profiles in [(False,rows),(True,transposed(rows))]:
        n=len(set(profiles)); k=n//2
        for half in combinations(range(n),k):
            order=half+tuple(i for i in range(n) if i not in half)
            trial=make(profiles,trans,order,k)
            if best is None or len(trial.gates)<len(best.gates): best=trial
    if not all(best.run(i,j)==bool(rows[i] & (1<<j)) for i in range(8) for j in range(8)):
        raise AssertionError("constructed circuit does not compute the table")
    if min(len(set(rows)),len(set(transposed(rows))))<=5:
        assert len(best.gates)<=31
    return best


def lean(rows, g, name):
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*",name): raise ValueError("expected a simple Lean name")
    if len(g.gates)>32: raise ValueError("this circuit does not certify a 32-gate upper bound")
    base="PEqualNP.Outside."+name
    s="import PEqualNP.Defs.Represents\n\nnamespace "+base+"_aux\n"
    s+="open PEqualNP.CircuitLowerBounds\n"
    s+="def row : List Nat := ["+",".join(map(str,rows))+"]\n"
    s+="def table (i j : Fin 8) : Bool := (row.getD i.val 0).testBit j.val\n"
    s+="def gateList : List Gate := [\n  "+",\n  ".join("⟨."+op+",["+ ",".join(map(str,pins))+"]⟩" for op,pins in g.gates)+"]\n"
    s+="def circuit : Circuit := ⟨gateList,"+str(g.out)+"⟩\n"
    s+="theorem witness_size : circuit.size = "+str(len(g.gates))+" := by decide\n"
    s+="end "+base+"_aux\n\n"
    s+="set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\n"
    s+="theorem "+base+" : PEqualNP.Represents.RepSizeAtMost "+base+"_aux.table 32 := by\n"
    s+="  refine ⟨"+base+"_aux.circuit, ?_, ?_, ?_⟩\n"
    s+="  · intro gate hg\n    simp only ["+base+"_aux.circuit, "+base+"_aux.gateList, List.mem_cons, List.not_mem_nil, or_false] at hg\n"
    if g.gates:
        s+="    rcases hg with "+" | ".join(["rfl"]*len(g.gates))+" <;> simp\n"
    else:
        s+="    exact False.elim hg\n"
    s+="  · decide\n  · decide\n"
    return s


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rows",nargs=8,help="eight hexadecimal row masks; bit j is column j")
    ap.add_argument("--name",default="ExampleEight")
    ap.add_argument("--lean",type=Path,help="write a standalone Lean witness if the constructed size is at most 32")
    a=ap.parse_args(); rows=tuple(int(x,16) for x in a.rows);g=solve(rows)
    print(f"{len(g.gates)} gates; all 64 cells matched; upper bound only")
    if a.lean:
        proof=lean(rows,g,a.name)
        with a.lean.open("x") as f:f.write(proof)


if __name__=="__main__": main()

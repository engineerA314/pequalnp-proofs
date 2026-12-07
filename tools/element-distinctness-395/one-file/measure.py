"""Measure the union of source spans referenced by the original, pinned proof."""
from collections import defaultdict
import argparse
from pathlib import Path
import re


def footprint(root, path):
    spans=defaultdict(list)
    modules=set()
    count=unranged=0
    for line in path.read_text().splitlines():
        module, _, span = line.split("\t")
        modules.add(module)
        count+=1
        if span=="-":
            unranged+=1
            continue
        spans[module].append(tuple(map(int,re.split("[:-]",span))))

    whole=used=0
    for module,ranges in spans.items():
        src=root/(module.replace(".","/")+".lean")
        raw=src.read_bytes()
        whole+=len(raw)
        source=raw.decode("utf-8")
        offsets=[0]
        for line in source.splitlines(keepends=True):
            offsets.append(offsets[-1]+len(line))
        intervals=sorted((offsets[a-1]+b,offsets[c-1]+e) for a,b,c,e in ranges)
        left,right=intervals[0]
        for a,b in intervals[1:]:
            if a<=right:
                right=max(right,b)
            else:
                used+=len(source[left:right].encode("utf-8"))
                left,right=a,b
        used+=len(source[left:right].encode("utf-8"))
    return (f"external and port constants {count}, OAI modules {sum(m.startswith('OAI.') for m in modules)}, "
            f"constants without reported spans {unranged}, whole files with reported spans {whole} bytes, "
            f"union of referenced spans {used} bytes")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("port",type=Path)
    ap.add_argument("traces",type=Path)
    a=ap.parse_args()
    for tag in ("full","hard","bridge","layout"):
        print(tag, footprint(a.port,a.traces/(tag+".tsv")))

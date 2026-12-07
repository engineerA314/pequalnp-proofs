# The one-file request for L-clb-395

This directory responds to [the request for the exact desk statement](https://github.com/open-goat/pequalnp-proofs/discussions/217569#discussioncomment-20184220). The [original port](../README.md) is the starting point. We tested the one-file requirement separately from the mathematics. The official status of [L-clb-395](https://data.pequalnp.com/data/lemma/L-clb-395.1e608b290056.json) remains the project's decision.

## What one file can establish

| Generated artifact | Direct dependencies | Conclusion |
| --- | --- | --- |
| `simulation` | OpenGoat definitions and Mathlib | An actual native fan-in-two circuit of size `s` deciding the posted row-major predicate yields an exact single-list trivalent network over the two-element field of size at most `2N + 6s + 10`, for every `w ≥ 1`. No network hardness premise. |
| `conditional` | OpenGoat definitions and Mathlib | If these single-list networks require more than `kN` for every fixed `k` and all sufficiently large widths, the **exact posted Boolean-circuit conclusion** follows. This premise is about tensor networks and contains no Boolean circuit. |
| `exact` | OpenGoat definitions, Mathlib and **one external module** | Unconditional proof of the posted statement. The additional module is OpenAI's `OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard`. The file is 34,209 UTF-8 bytes. |

The first two files can be checked in the stock environment. The third checks after exposing the compiled OpenAI modules. It imports no Weis, CSLib, Complexitylib or earlier port module. The pinned stock environment rejects it with `unknown module prefix 'OAI'`. We did not send that file to the upstream checker as a solution. The extra import is outside the [allowed set](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/CONTRIBUTING.md). A conditional theorem cannot close L-clb-395 either.

The construction uses Daniel Weis's [circuit-to-network proof](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/CircuitLowerBound.lean) and OpenAI's [many-list lower bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean). [build_one.py](build_one.py) reads the pinned sources locally and checks their hashes. [Connect.lean.in](Connect.lean.in) gives the additional native simulation, the specialization to one list over the two-element field and the deduction of the desk statement. In particular, the single-list lower bound at `k = 6c+12` contradicts a Boolean circuit of at most `cN` gates. The sole extra module in the exact file supplies that mathematical lower bound.

## Why simply copying the original proof does not fit

On the [unchanged previous port](https://github.com/engineerA314/pequalnp-proofs/commit/bbe9340ca8fe645f13b33433688e410aeb21fe6f), [TraceUsed.lean](TraceUsed.lean) follows constant references in theorem types and kernel proof terms and stops at Mathlib, Lean and the native definitions. It found 12,658 reachable external and port constants across 191 OpenAI modules and a small number of other modules. This includes automatically generated constants. Merging overlapping source ranges associated with these constants gave **2,948,015 UTF-8 bytes** using [measure.py](measure.py). The per-file limit is **524,288 bytes**. Ranges could not be recovered for every generated declaration. This measures this proof's source footprint. It says nothing about the minimum length of a different proof.

To repeat this measurement, run the following in the prepared Lean 4.36.0 port with this directory available as `$TOOLS`.

```sh
mkdir -p /tmp/ed395-trace
CLB395_DIAGNOSTIC_DIR=/tmp/ed395-trace lake env lean "$TOOLS/TraceUsed.lean"
python3 "$TOOLS/measure.py" "$PWD" /tmp/ed395-trace
```

## A smaller result for the suggested 8 by 8 test

[Clb395FiveProfiles.lean](Clb395FiveProfiles.lean) proves the following in the project's actual `RepSizeAtMost` model with fan-in-two AND and OR gates. For **every** 8 by 8 Boolean table, if it has **at most five distinct rows or at most five distinct columns, at most 31 gates suffice**. All $2^{40}$ choices for the five row patterns are allowed, as are all assignments of eight rows to these patterns. Transposing a representation preserves its gate count.

The proof first chooses five row representatives, adding indices when there are fewer distinct rows. It merges the remaining three row wires into their classes with three OR gates. Splitting five class labels into groups of two and three, it takes five further OR gates to make every nonempty subset available within each group. For each column, at most two gates combine its subsets and intersect with that column's input wire. Seven OR gates combine the column answers. The total is `3 + 5 + 16 + 7 = 31`. Empty subsets are handled explicitly, and every wire produced by the construction is a real input or earlier gate.

A witness to [L-meta-171470](https://data.pequalnp.com/data/lemma/L-meta-171470.1dd2e7825047.json) must therefore have **at least six distinct rows and six distinct columns**. The general case in that row and [its opposite L-meta-171471](https://data.pequalnp.com/data/lemma/L-meta-171471.f4d7fb872d30.json) is unresolved here. The five-profile theorem is a separate statement. It has no official desk ID.

[eight.py](eight.py) constructs and tests certificates for individual tables. All 64 entries are checked before emitting a file. The five [Lean witnesses](examples) include the 8 by 8 crown with 27 gates, the seven-point Fano incidence matrix with an extra matched pair with 29, the binary inner-product table with 30, and a table with eight distinct row patterns and eight distinct column patterns with 32. Each file checks the actual number of gates and proves representation under the 32-gate cap. No minimality is claimed.

## Reproduction

Use OpenGoat's pinned Lean 4.36.0 and its Mathlib manifest. Build the native definitions in the project's `lean/` folder and prepare the original dependencies using the [parent replay program](../replay.py). Then run the following from this directory, replacing the example checkout paths.

```sh
python3 -B ../replay.py --toolchain 4.36.0 --work-dir /tmp/ed395-parents
(cd /path/to/pequalnp-proofs/lean && lake exe cache get && lake build +PEqualNP.Defs.Represents:olean)
python3 -B verify_one.py --native /path/to/pequalnp-proofs/lean \
  --full /tmp/ed395-parents/build --work-dir /tmp/ed395-single-file
python3 -B -m unittest -q test_eight
```

[verify_one.py](verify_one.py) assembles and builds the three files. Its native search path contains only the pinned Mathlib packages and the house definitions. The second search path adds only the compiled OpenAI directory. The program independently elaborates the posted type, checks the final theorem against it, audits the transitive axioms and runs `leanchecker --fresh`. It checks that the stock control really rejects the external import. The verifier's diagnostic commands are separate from all proof files.

To check the finite theorem, run `lake env lean /path/to/Clb395FiveProfiles.lean` in the same OpenGoat `lean/` directory. Each file in `examples/` can be checked the same way. The following command builds a witness for a table with eight distinct row and column patterns.

```sh
python3 -B eight.py ba 73 4f d0 0b df a8 33 --name MyTable --lean /tmp/MyTable.lean
```

The local [verification record](verification.txt) includes the source pins, hashes, kernel results and the observed stock rejection.

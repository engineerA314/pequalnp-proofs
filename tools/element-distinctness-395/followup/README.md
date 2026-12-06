# Element distinctness, shared gates and one-hot tables

Consider `2^w` words of `2w` bits. Write `N = 2w · 2^w` for the total number of input bits. The [starting result](../README.md) ports [Weis's circuit corollary](https://github.com/danielweis/list-distinctness-circuits/tree/eea4c995b8693f510be51cb685765864863046fb) of the [OpenAI list-distinctness theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) to OpenGoat.

## What a shared front end costs

Split the words evenly between two parties. A native fan-in-two circuit with `g` gates can read the whole input. Both parties receive every gate value. Each then chooses one active location using its own half and those shared values. The final Boolean table on the two locations is arbitrary. Let `L` and `R` be its numbers of rows and columns. Correctness is required only when each half, by itself, contains distinct words.

For **every** `w ≥ 1` and every `s` with `min(L,R) ≤ 2^s`, the following holds.

```text
(w + 1) · 2^(w − 1) ≤ number of distinct raw input bits read by the shared gates + s
                     ≤ 2g + s
```

Thus polynomial one-hot width requires a linear number of shared gates. Repeated references to a raw input count once in the first inequality. Gates may be shared arbitrarily. Local computations after the shared circuit and the final lookup are free in this model. This result leaves open the possibility of a linear-size shared encoder. It supplies neither a superlinear front-end bound nor a lower bound for unrestricted wire cuts.

- [Front.lean](Front.lean) proves the bound for the original OpenGoat evaluator, including missing and forward wires. Publishing each distinct raw input bit named by a gate lets both parties reconstruct every gate value.
- [Protocol.lean](Protocol.lean) proves the underlying tradeoff for an adaptive deterministic protocol of depth `d`. Each leaf can have different local encoders and a different terminal table. The bound is `2^((w+1)·2^(w−1)) ≤ 2^d · min(L,R)`. With no communication, **both** one-hot widths must be exponential.
- [Rank.lean](Rank.lean) exhibits an inverse over the rationals for the matrix indexed by `f,g : Fin k → Fin t` whose entry is one exactly when they differ at every coordinate. Its rank is `t^k` for `t ≥ 2`. The restriction takes `k = 2^(w−1)` and `t = 2^(w+1)`, with word `(i,f(i))` at position `i`. One protocol leaf contributes at most `min(L,R)` to the rank. [OneHot.lean](OneHot.lean) also gives a short counting proof of the weaker no-communication bound `2^(N/4)`.
- [Bridge.lean](Bridge.lean) checks that the two input halves concatenate to exactly the row-major distinctness predicate from the desk. **This entire argument checks with Mathlib and the original OpenGoat definitions alone.**

The proof uses the classical deterministic communication rank method. Fixed-cardinality set disjointness already has known deterministic lower bounds. See [Håstad and Wigderson, Theorem 1.1](https://theoryofcomputing.org/articles/v003a011/v003a011.pdf#page=2) and [Sherstov's account of the rank method](https://web.cs.ucla.edu/~sherstov/pdf/mfcs-disjointness.pdf). The contribution here is the explicit one-hot width and native shared-gate accounting, together with machine-checked reductions. The communication statements assume exact deterministic computation.

## A stronger result for the crown and sparse incidence tables

The [project has studied the one-hot crown](https://github.com/open-goat/pequalnp-proofs/discussions/42172), the square table with precisely its diagonal entries missing. Here we allow AND, OR and NOT gates everywhere. We bound the reduction into the whole family of these tables. The optimal size of any one finite monotone crown circuit is a separate question.

Suppose a native circuit of size `g` outputs the **entire** row and column one-hot vectors by selecting any of its input or gate wires, with repetitions allowed. On every binary source input it must produce a valid pair and preserve the distinctness answer. If the target table can be specified by listing `q` edges **or** `q` missing edges, then for every constant `c` and all sufficiently large widths,

```text
c · N < g + 2q + 2.
```

[Incidence.lean](Incidence.lean) builds a native decoder. It detects whether any listed pair has both endpoint bits active, using exactly `2q+1` gates, and one further NOT when the list describes missing edges. [SparseTransfer.lean](SparseTransfer.lean) composes the actual encoder and decoder and applies L-clb-395. The table dimensions do not enter this inequality. This gives the following consequences.

- If the number of edges or nonedges is `O(N)`, every such complete encoder is **superlinear** in the source length.
- The `m × m` crown has just `m` nonedges. If `m ≤ a·N` for a fixed `a`, every correct complete encoder eventually needs more than `c·N` gates, for every fixed `c`. This rules out a linear-cost, linear-width reduction to this named family.
- The linear bound above still applies to an **arbitrary** final table, even with free local postprocessing. Here the complete encoder pays for its two output vectors and every possible input must be mapped correctly. These are different models.

## What inherits the circuit lower bound

[Wiring.lean](Wiring.lean) composes a front circuit of `a` gates with a back circuit of `b` gates. Any input or gate wire of the first circuit may feed any number of inputs of the second. The result has **exactly `a + b` gates**, with the original semantics for invalid references. [Transfer.lean](Transfer.lean) gives a reusable consequence of L-clb-395. If an encoder uses at most `B·N` gates, produces at most `A·N` bits, lands in the target promise on **every** source input, and preserves the answer, then the target inherits the superlinear lower bound. The proof uses the source constant `cA+B` to obtain target constant `c`.

| Application | Formal conclusion | Construction |
| --- | --- | --- |
| [Functional dependency of a table](Table.lean) | Testing “equal keys imply equal payloads” needs superlinear size in the full table length `3w·2^w`. Correctness on the single canonical payload column already suffices. | Copy keys verbatim. Put each row's binary index in its payload, using two shared constant gates for the whole table. |
| [Every large input length](Padded.lean) | A single total language needs more than `c·n` gates at **every sufficiently large integer** `n`, for every `c`. In OpenGoat it is outside `SIZE (fun n => c*n)`. | Read the largest complete canonical instance that fits. Ignore the suffix. Consecutive canonical lengths differ by a factor of at most four after width one. |
| [One fixed Hamming layer](Slice.lean) | There is an explicit monotone predicate requiring superlinear fan-in-two circuits even if they need only be correct on the middle layer of `2N` bits, with exactly `N` ones. | Encode `x` as `(x, not x)` using `N` NOT gates. Take the coordinatewise upward closure of the accepted encodings. They form an antichain, so the answer on each encoded input is unchanged. |

The middle-layer target is a constructed monotone function. A transfer to OpenGoat's clique predicate would still need a graph encoding, a proof of the required edge count and a proof of correctness. Padding gives an all-length theorem for the stated padded language alone. All the circuit-size bounds above are compatible with polynomial size.

## Reproduce or reuse

From this directory, run one of the following in a **new** work directory with Python 3.9+, Git and Elan. The native run downloads only the pinned OpenGoat Mathlib environment. The full run also fetches the pinned Weis, CSLib, Complexitylib and OpenAI proof sources.

```sh
python3 -B verify.py --mode native --work-dir /tmp/ed395-native
python3 -B verify.py --mode full --toolchain 4.36.0 --work-dir /tmp/ed395-full436
python3 -B verify.py --mode full --toolchain 4.34.1 --work-dir /tmp/ed395-full434
```

Each command builds the modules, audits the named theorems against Lean's standard axiom allowlist, and runs `leanchecker --fresh` on the full import closure. `--packages` can reuse a cache at matching Git revisions. `--prepared` accepts a dedicated replay workspace. The aggregates are [Native.lean](Native.lean) and [All.lean](All.lean). See the [recorded tool versions, axiom reports and kernel checks](verification.txt).

For an individually reusable proof, [standalone.py](standalone.py) exports a single Lean file with only the necessary Mathlib and native definition imports. The choices are `shared-front`, `incidence-decoder`, `shared-wiring`, `one-hot` and `matrix-rank`. The following commands export the all-width front-end bound and the small incidence decoder.

```sh
python3 -B standalone.py shared-front --name Example395.Front --output /tmp/Front.lean
python3 -B standalone.py incidence-decoder --name Example395.Decoder --output /tmp/Decoder.lean
```

These example names are local. A desk submission requires a posted unit whose exact statement and imports match. The fork and its kernel replays do not confer the project's official `checked` label.

## Two questions for follow-up

1. **Can a named OpenGoat incidence family admit a linear-size shared encoder?** First eliminate targets with a linear-size decoder on valid inputs. In particular, the crown and any table with only linearly many edges or nonedges are excluded by [SparseTransfer.lean](SparseTransfer.lean). For a remaining candidate, specify the target relation, prove that every source input produces one valid row and one valid column, and count the actual circuit for both labels. Having many edges and nonedges alone is insufficient. [Front.lean](Front.lean) excludes a sublinear shared front for polynomial width. [Transfer.lean](Transfer.lean) also needs linear total encoded length and linear total encoding cost. The free local maps of the communication argument must be implemented and counted for that positive reduction.
2. **Can the middle-layer construction respect a specific graph predicate?** Give an explicit map to the house edge-bit ordering and fix the number of edges on both yes- and no-inputs. A working map to the clique slice with linear length and preprocessing would give a new application. The formal result in [Slice.lean](Slice.lean) provides the fixed-weight encoding to test first.

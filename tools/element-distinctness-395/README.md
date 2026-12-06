# Element distinctness in OpenGoat circuits

This port proves the [posted statement of L-clb-395](https://data.pequalnp.com/data/lemma/L-clb-395.1e608b290056.json) using OpenGoat's original `Circuit.eval`, `Circuit.size` and `FanInTwo`. For every natural constant `c`, for every sufficiently large `w`, any such circuit that decides distinctness on **every** input consisting of `2^w` words of `2*w` bits has more than `c*N` gates, where `N = 2*w*2^w`.

The mathematical lower bound is due to the [OpenAI list-distinctness theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean) and [Daniel Weis's Boolean-circuit corollary](https://github.com/danielweis/list-distinctness-circuits/blob/eea4c995b8693f510be51cb685765864863046fb/CircuitLowerBound.lean). The new proofs connect their circuit and word layouts to [OpenGoat's definitions](https://github.com/open-goat/pequalnp-proofs/tree/cce66d5278fa50bf4204c62d537f758f81a376ba/lean/PEqualNP/Defs).

## Proof

1. [CircuitAdapter.lean](CircuitAdapter.lean) proves that a valuation satisfying the input and gate equations agrees with OpenGoat's sequential evaluator. A gate with zero, one or two predecessors uses the corresponding truth table. A missing wire or one that refers forward contributes `false`. Shared wires keep their original numbers. The same file proves that the posted row-major list indexing expresses injectivity of the word blocks.
2. [WeisPort.lean](WeisPort.lean) translates an OpenGoat circuit with `n > 0` inputs and `s` gates to a Weis binary circuit with exactly `s + 1` gates. The extra gate supplies `false` if the specified output is out of range. Every original gate, including every NOT, is counted once. The lemma `OpenGoat395.toBinary_eval` proves equality of the outputs for every input.
3. [L_clb_395.lean](L_clb_395.lean) declares the theorem in the module `PEqualNP.Outside.L_clb_395`. It applies Weis's `superlinear` with constant `c + 1`. From `(c + 1)*N < s + 1` and `N ≥ 1` it follows that `c*N < s`. Taking the width threshold at least one supplies the positive input length used in the translation.

## Reproduce

Run the following commands in this directory with Python 3.9 or newer, Git and [Elan](https://github.com/leanprover/elan) installed. Each command needs a new writable directory, network access and space for the Mathlib cache.

```sh
python3 replay.py --toolchain 4.36.0 --work-dir /tmp/clb395-opengoat
python3 replay.py --toolchain 4.34.1 --work-dir /tmp/clb395-weis
```

The first command uses OpenGoat's pinned Lean and Mathlib. The [compatibility patch](lean-4.36.patch) updates 19 files from the [Apache-2.0 licensed OpenAI source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/LICENSE) in the temporary build. It supplies changed Mathlib arguments and induction-case names, makes inferred types explicit, adds a tactic import and raises one elaboration limit. The second command uses Weis's original toolchain and the original sources of its dependencies. Both commands use the same three port files and check the SHA-256 of the two unmodified OpenGoat definition files and of Weis's original file before building. Weis's file, CSLib and Complexitylib are unchanged on both toolchains. The [replay program](replay.py) pins every dependency revision.

The program builds the final declaration and reads the [posted statement](posted-statement.txt) in a separate Lean module importing only OpenGoat definitions. It then checks that the declaration has this type, inspects its transitive axioms, and runs `lake env leanchecker --fresh PEqualNP.Outside.L_clb_395` to replay the full import closure into a fresh Lean kernel environment. The posted text has SHA-256 `f526bccc100e8717b9adfdf212b1c7e15dabf64d14980744c04a4f8d79951f00`, without a trailing newline.

## Verification record

On 6 December 2026, the final module built on both pinned toolchains. The separately elaborated statement accepted the final theorem on both. Its transitive axiom list was exactly `propext`, `Classical.choice` and `Quot.sound`.

| Toolchain | Mathlib revision |
| --- | --- |
| OpenGoat · Lean 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Weis · Lean 4.34.1 | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

## Follow-up research

[Shared front-end lower bounds, the crown obstruction, fixed-weight inputs and other applications](followup/README.md) are available with a stock OpenGoat/Mathlib replay and standalone proof exports.

## Project status

This is an external verification artifact. The [official desk entry](https://pequalnp.com/desk/row?gap=L-clb-395) and [contribution rules](https://github.com/open-goat/pequalnp-proofs/blob/cce66d5278fa50bf4204c62d537f758f81a376ba/CONTRIBUTING.md) govern the project's `checked` label. The port depends on OpenAI's Lean development, Weis's corollary, CSLib and Complexitylib. As of 6 December 2026 the desk did not offer L-clb-395 for assignment, and those dependencies are outside the one-file submission's permitted imports.

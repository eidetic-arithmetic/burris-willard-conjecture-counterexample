# A counterexample to the Burris–Willard conjecture

Jason Gray.

**Two distinct primitive positive clones on 33 points agree through
arity 35.** One is the full centralizer of 17 unary maps. A single
binary test commutes with every member of that centralizer with fewer
than 36 inputs and fails on an explicit 36-input operation.

[Read the paper](paper.pdf) · [Proof audit](PROOF-AUDIT.md) · [Lean guide](lean/README.md)

## The construction

Consider a grid of six rows and six columns. A list of 35 pairs
misses a cell. Separate shifts of the row and column alphabets move
that missing cell to a chosen hole. Five boxes certify exactly the
allowed pairs there. Their left and right incidences, with one shared
point, cost 17 + 17 − 1 = 33 states.

The full grid has no missing cell. Its two coordinate lists activate
two signals, while all 36 row tests return bottom. This witnesses a
failure of commutation. Because the binary test preserves every
shorter graph, the 36-input operation has no primitive positive
definition from those graphs.

Theorem A gives first failure at `mn` on every set of at least
`2(m+n)+9` points, for `m,n ≥ 2`. In particular the conjectured
cutoff fails for every carrier size from 33 onward. No claim of
minimality is made. Theorem B shows that the logarithm of the uniform
centralizer degree is asymptotic to `k log k`.

## What the formal proofs cover

Lean proves the counterexample on 33 points, including the two-clone
and primitive positive statements. It also proves a separate example
on 135 points with first failure at 144. The general rectangular
construction and the asymptotic estimates have written proofs.
The [audit](PROOF-AUDIT.md) maps the results to declarations.

## Reproduce the checks

Use Python 3.10 or later, Bash, GNU Coreutils, `diff`, `latexmk`
with a standard TeX Live installation, and `elan` for Lean 4.36.0.
The Lake project pins Mathlib v4.36.0. The proof modules import only
the Lean standard library and each other. The initial Lake build
requires network access for any missing pinned packages.

```sh
bash verify.sh
```

The command checks the file hashes, rebuilds the PDF, checks finite
examples, compiles and replays the Lean modules, compares the axiom
report, and compares every entry of the finite operation tables with
a separate Python construction. For a quick check with Python alone,
run `python3 checks/incidences.py`.

## Credit and licensing

Assisted by OpenAI Astra and Anthropic Claude.

The [MIT license](LICENSE) covers the code. The manuscript and PDF
use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

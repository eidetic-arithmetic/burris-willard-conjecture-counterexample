# Proof audit

## What the counterexample says

The [paper](paper.pdf) uses positive finite arities. A primitive positive
definition may use equality, graphs of the given operations, finite
conjunction, and existential quantification. No extra parameters are
supplied. This is the setting of Burris and Willard,
[Proposition 3 and the paragraph following Corollary 4, p. 429](https://math.uwaterloo.ca/~rdwillar/documents/Publications/pp-finite.pdf#page=3).
The test is against every operation in the full centralizer. Snow's
[Theorem 3.1](https://jwsnow.github.io/research/primitive.pdf) uses
the short term operations of a specified algebra. The crossed
coordinate lists occur there.

## Statement map

| Claim | Certificate | Scope |
| --- | --- | --- |
| The five boxes cover the required relation and use the stated incidences | [Carrier](lean/Carrier.lean) · `Compact.safety`, `pick_ok`, `edge_ok`, `edge_inverse` | Two data alphabets of size six |
| Every shorter operation commutes | [Passage](lean/Passage.lean) · `Compact.all_short` | Quantifies over operations, for every arity below 36 |
| A 36-place operation commutes with all generators and fails the test | [Failure](lean/Failure.lean) · `Compact.H_central` and `Compact.H_fails` | Constructed from translated coordinate lists |
| The short part fails to generate under double centralization | [Conclusion](lean/Conclusion.lean) · `Compact.counterexample` | Full centralizer on `Fin 33` |
| No pp definition from arities through 33 | [Definitions](lean/Definitions.lean) · `Compact.burris_willard` | Direct induction on formulas, including witnesses |
| Two distinct pp clones agree through 35 | [Definitions](lean/Definitions.lean) · `Compact.two_clones` | Includes closure under projections and substitution |
| A separate 135-point example first fails at 144 | [Centralizer](lean/Centralizer.lean) · `MissingRow.counterexample` | Six boxes, two distinct signal letters, five sorts |
| General rectangular construction, all sizes from 33, and Theorem B | [Paper](paper.pdf), Sections 2–5 | Written arguments |

For 33 points the graph of the 36-ary witness uses 37 variables,
including its output. `PP` represents definable relations. An atom
can take arbitrary variable indices, including repeated variables.
An existential quantifier adds its witness at index zero. The pp
argument only needs the direction that an operation preserving all
the input graphs preserves every pp definition from them.

## Reproducibility

The [audit file](lean/Audit.lean) covers all 134 named theorems in the
nine proof modules. The root module imports both constructions.
The [recorded report](lean/AXIOM-AUDIT.txt) uses only subsets of
`propext`, `Classical.choice`, and `Quot.sound`. The
[verification script](lean/verify.py) checks report coverage and
each dependency list, replays the modules with `leanchecker`, and
regenerates the operation tables. The proof uses kernel reduction
for finite identities. No results from Python enter the proofs.

The [pair model](checks/incidences.py) compares 17 unary tables and
one binary table on 33 states, giving **1,650 entries**. It checks all
83,521 lists for the four-input witness on 17 states and all translated
grid tests in six square and rectangular examples. The separate
[tree and six-box checks](checks/centralizer.py) exercise small examples
of the tree of flags, the shared names, and the equalizer construction.
Their [expected output](checks/centralizer-report.txt) records the sizes.
Those checks illustrate the constructions. The asymptotic proof is in
the paper.

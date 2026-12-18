# Two Lean checks

Both Std developments are tagged `[WITNESS-CHECK]` and `[FIDELITY-FINITE-SHADOW]` under the repository convention. They certify the finite statements detailed here. They do not certify the general estimates or the other chapters.

## The exact stream price

[StreamStep.lean](StreamStep.lean) proves the finite residual inequalities for the sharp stream threshold in [Which words could have done the work?](../Eidetics-Which-Words-Could-Have-Done-the-Work.pdf). The theorem is `StreamStep.finite_drop`. The integer `score` is the untruncated expression in (WX31). Flags 0, 1 and 2 stand for the open flag and the two restricted modes. Kernel evaluation covers every allowed count vector with both relevant parities of the remaining budget. The conversion of a schedule to the integer state, monotonicity outside this finite range and construction of attaining schedules are written proofs in the manuscript.

## The square with one missing row

This is a Lean 4 proof of the counterexample on 135 states in [The arity of a centralizer](../Eidetics-The-Arity-of-a-Centralizer.pdf). It proves the failure of the Burris–Willard conjecture directly in terms of commuting operations. It does not formalize the asymptotic estimates.

With Lean 4.19.0 on the path, run `python3 verify.py` in this directory. Alternatively set the environment variable `LEAN` to the full executable path. Only Lean and its standard library are needed for the proof. The Python driver compiles from the sources in an empty temporary directory, uses `--trust=0`, treats warnings as errors and checks the printed axiom list. A [record of one run](run.txt) is included.

## What to inspect

Start with [Centralizer.lean](Centralizer.lean). A family is a predicate on operations indexed by arity. `star` restricts the commuting operations to positive arity. `through` truncates a family by arity. `Generators` is the family of unary maps specified in [SquareTables.lean](SquareTables.lean).

The theorem `MissingRow.counterexample` asserts all of the following.

1. Every generator is unary.
2. The family `F` is its full centralizer and is fixed by double centralization.
3. The binary test commutes with every member of `F` of arity at most 143.
4. The operation `H` belongs to `F` at arity 144 and fails to commute with this test.
5. The double centralizer of the part of `F` of arity at most 135 differs from `F`.

The theorem `strict` exhibits the same omission of `H` at every bound below 144. These statements use an explicit predicate on matrices. The proof requires no appeal to a correspondence between clones and definable relations.

## Where the size goes

All operations act on `Fin 135`. The common point is 0. The nonzero parts of the five sorts occupy the following intervals.

| Sort | Interval | Size including 0 |
| --- | --- | ---: |
| Data and distinguished letters | 1–14 | 15 |
| Answer | 15 | 2 |
| Choice of box | 16–20 | 6 |
| Left incidence | 21–77 | 58 |
| Right incidence | 78–134 | 58 |

The two special data-sort letters have local indices 1 and 2. The twelve cyclic data letters have local indices 3 through 14. All powers of the cyclic shift are used in the generators. Commuting with the shift implies commuting with each power.

[Short.lean](Short.lean) proves the universal statement by counting a list of 144 distinct cells, shifting the missing cell and combining the two incidence witnesses. [Long.lean](Long.lean) constructs `H` on the entire carrier, proves that it commutes with all the maps and exhibits its failure on the 144 rows. The chosen ordinary box always excludes the zero data letter on the left. Its other exclusion is chosen using the possibility of a left projection. This fixes the tie allowed in the written proof.

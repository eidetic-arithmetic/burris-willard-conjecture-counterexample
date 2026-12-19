# The finite centralizers in Lean

The proof sources use Lean 4.36.0 and its standard library. The Lake
manifest also pins Mathlib v4.36.0. The proof uses no Mathlib imports.
Run `python3 verify.py` from this directory to build, check the recorded
axiom report, replay the modules with `leanchecker`, and export the
33-element tables. For all checks, run `bash verify.sh` at the repository root.

## Reading the 33-point example

- `Carrier.lean` defines the finite sets, five boxes, 17 unary operations,
  and binary test. The left side is `false`. In the eight-letter alphabet
  0 is bottom, 1 is the signal, and 2 through 7 are the six data letters.
  The labels in order are Z, Y, T, P, and Q.
- `Passage.lean` proves that an arbitrary operation in the full
  centralizer of arity less than 36 commutes with the test. It reuses
  only the natural-number list counting lemma `MissingRow.cover_count`
  from the other example.
- `Failure.lean` constructs the 36-place witness and proves all unary
  commutations and the failed binary commutation.
- `Conclusion.lean` proves `Compact.counterexample` in matrix notation.
- `Definitions.lean` gives pp formulas using equality, graph atoms with
  arbitrary variable slots, truth, conjunction, and existential witnesses.
  Its main results are `Compact.burris_willard` and `Compact.two_clones`.
  The graph of a 36-ary operation has 37 slots, including its output.

## Reading the 135-point example

`SquareTables.lean`, `Short.lean`, `Long.lean`, and `Centralizer.lean`
give the separate six-box construction with first failure at 144.
Its main result is `MissingRow.counterexample`.

`Centralizers.lean` imports both proofs. `Audit.lean` reports the axioms
of all 134 named theorems. `Tables.lean` prints finite tables for an
independent comparison and is outside the proof dependency graph.

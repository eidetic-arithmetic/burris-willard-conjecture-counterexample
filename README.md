# A Counterexample to the Burris–Willard Conjecture

**Work in progress.** This repository holds the drafts, notes, and checks written so far. It is not a finished paper, and nothing here has been refereed or independently verified.

Jason Gray.

## What the drafts claim

On a set with 9m + 27 elements there is a finite family of unary operations whose centralizer is not determined by its operations of arity below m^2. At m = 12 this gives 135 elements, with the first failure at arity 144. Burris and Willard (Proc. AMS, 1987) conjectured that the centralizer of any family on a k-element set is determined by its operations of arity at most k, and Behrisch (arXiv 2011.09027, 2020) still treats it as open. The drafts also give a written proof of the upper bound k^k and the asymptotics log c(k) = (1 + o(1)) k log k.

## Status

- A light reading of the full proof found no error. This is not a verification.
- Lean 4.19 (core and Std, no Mathlib) states the finite counterexample, and a text count finds no `sorry`. It has not been built here.
- A Python check rebuilds the construction at m = 2 and m = 3.

## Still to do

- Match the statement to Burris and Willard's own wording.
- Write the standalone paper.
- Port the Lean to Lean 4.36 with Mathlib v4.36.0, and build it.

## What is here

- `checks/`: 2 files
- `drafts/`: 1 files
- `drafts/sections/`: 2 files
- `lean/`: 7 files

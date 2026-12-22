# V88 · Checks on the linear span of the arithmetic arrays

[Claim](linearspan.md) · [Common eigenvalues](threespectra.md) · [Build directions](lean/README.md)

## 1 · What is mechanized

* [RankOneWord](lean/V88/RankOneWord.lean) and [WordLine](lean/V88/WordLine.lean) prove the factorization criterion under cyclic symmetry, deduce the three-term relation and test the sum of two boundary points. In the formal convention `m` counts letters **after** the first one.
* [PairUpdate](lean/V88/PairUpdate.lean) proves determinant updates and the rank of the single outer product. The reduction of the three matrices to those forms, the rank drops and the limiting constants are by hand.
* [GapPolynomial](lean/V88/GapPolynomial.lean) checks the consequences of the three-term recurrence for two or three adjacent coefficients. [SparseCuts](lean/V88/SparseCuts.lean) checks the scalar rank-loss estimate, summation under a budget and exclusion of a uniform additive constant. The recurrence for the given polynomials, simultaneous bases, prime bookkeeping and counterexample families are hand arguments.

## 2 · Reproducible tests

Run `python3 -B diagnostics/paired88.py` for 738 checks or add `--all-pairs` for 5,959. [Source](../../diagnostics/paired88.py). All assertions use exact arithmetic. The last five lines before the summary are illustrative floating-point evaluations of the strict thresholds in [the pencil](pencil.md) and [the sign-preserving example](pencilsigns.md), in that order. They are outside the assertion counts.

* At $2\le m\le10$ or through 24, expand the channel polynomials, test every index of the recurrence and check the vanishing pattern in all three cuts. For each of the two directions select a power of two avoiding zeros in the table or any eigenvalue. Check nonfactorization, full support and the binomial tail sum. Small lengths are included to test identities even when a tail estimate is uninformative.
* Through $m=3$ or 4 respectively, independently build the balanced blocks and compare their determinants by exact fraction-free elimination and ranks modulo $11,13,17,19,23,29,31$ against the eigenvalue formulas. At $m=2$ also reconstruct each entire array from actual signed color determinants by rational interpolation, checking integrality, absolute determinant and modular ranks. No inference for all primes follows from the sample.

## 3 · Handoff

In [the block argument](threespectra.md) check independence and the multiplicity subtraction before using a common rational basis. In the prime estimates check bounded content, primes excluded with the length fixed and possible simultaneous loss of multiple eigenspaces. Separate the sign on a word from the sign of the fixed permutation of slots.

The next restriction to test is a positive combination of genuine nondegenerate arrays. Sign constraints alone leave that question open.

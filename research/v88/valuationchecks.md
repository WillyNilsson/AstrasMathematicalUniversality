# V88 · Checks for the determinant comparison

[Result and assumptions](calculus.md) · [Lean runner](lean/README.md)

## 1 · What is mechanized

* [MinorTerm](lean/V88/MinorTerm.lean), [BasisPrice](lean/V88/BasisPrice.lean) and [ThresholdMinor](lean/V88/ThresholdMinor.lean) prove the exchange over a field with a nonarchimedean absolute value. They include obtaining coordinates, choosing a term of the expanded determinant, the upper bound against any old expression of the indicated length, and attainment for every best basis. Use $|\cdot|_v^\lambda$ in these statements. The old optimum is an explicit hypothesis. The new row is nonzero.
* [Extrusion](lean/V88/Extrusion.lean) checks exact linear growth from convexity, two bounds with the same slope and one-sided comparison of successive increments. [DyadicLaw](lean/V88/DyadicLaw.lean) proves the infinite series for every positive threshold including a remainder estimate.
* [HingePrefix](lean/V88/HingePrefix.lean) proves the two maxima for sorted orders, using an arbitrary monotone extension after the rank. [TentRows](lean/V88/TentRows.lean) proves positivity and injectivity of the triangular transform on sequences. Neither claims a Smith normal form theorem or identification with tensor values.

All steps identifying actual pressures with integrals, extending fields, using the external results and interpreting the polynomials are hand arguments. No result here relies on a claimed novelty search or upgrades the verified Astra list.

## 2 · Reproducible tests

Run `python3 -B diagnostics/valued88.py` for 1,830 checks or add `--all-pairs` for 8,302. [Source](../../diagnostics/valued88.py), seed 880040. The deterministic counts include the displayed categories of comparisons and exclude setup assertions.

* At primes 2, 3 and 5, ranks one to four, enumerate all old bases, compute coefficient orders by replacement, compare **all** maximizing choices, and separately enumerate every new basis. Read the value again from a scaled rectangular matrix by eliminating local unit pivots and compare its prefixes with all minors.
* On four two-by-two input matrices per prime, including genuine rank loss and bad reduction, build actual exterior and symmetric sectors with two sites. The wedge uses determinants including the signs reordering individual colors. The symmetric array uses integer binomial coefficients. Group both by degrees and compare exact rational exponentials of individual values and of sums with the two-site unsplit formula. Use scalar rate and distance one, exponents in units $\log p$. The short run uses one to three copies, the longer also four. All exterior degrees are retained. For symmetric coefficients test through total degree four. These are finite checks, with no numerical inference of a limit.
* For the tent integrate on each of the two active pieces by composite Simpson quadrature, 600 subintervals per piece. Check absolute error below $10^{-10}$. Recover all multiplicities in both six-bit lists from numerical values with absolute tolerance $10^{-7}$ before rounding and require exact integers after rounding. Check the first separating threshold on the half-integer grid through 21. The ideal window calculations on that grid use exactly representable halves. Check dyadic tails on eight positive scales using relative tolerance $10^{-12}$, and integrated tails with absolute tolerance $10^{-12}$.

## 3 · Handoff

Check the sector-wise compensation for a multiplier of negative valuation before summing signals. Check the calibrated bound on the segment slope without assuming local homogeneity. At a tie in the power formula verify that the whole excess vanishes near zero, since equality at zero alone is insufficient. In the window argument retain the original independent labels, subtract the zero baseline first, and specify whether $b\lambda_b$ tends to zero or remains positive.

The next test is to remove optimization over degrees. Agreement on every weighted supremum only forces the same closed concave envelope. A proof for each prescribed near-boundary sector needs an integral construction that keeps those degrees, including when a coefficient vanishes by cancellation.

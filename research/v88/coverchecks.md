# V88 · Checks for the change-of-variable argument

[Transformation](changes.md) · [Common comparison](allcovers.md) · [Reconstruction](readmarks.md)

## 1 · What is formalized?

Use the [separate comparison build](lean/README.md), which retains the original statement conventions from the [four-by-four criterion](fourchecks.md). The following are the five additional Lean modules.

| Module | What is proved |
|---|---|
| [CoverRank](lean/V88/CoverRank.lean) | Ranks of the three actual regroupings over any field for a nonzero pair, and the designated determinant over a commutative ring |
| [CoverFiber](lean/V88/CoverFiber.lean) | Finite sums in formulas (5) and (6) from the degree, counting and speed identities, preservation of the one-mark caps, composition arithmetic and rescaling of the excess |
| [CoverScore](lean/V88/CoverScore.lean) | Equality of the systems of upper bounds in (9) for any comparison level, including the zero test, **assuming** the finite coverage, ramification and missing-height hypotheses in the statements |
| [CoverRead](lean/V88/CoverRead.lean) | Corrected measurements, the finite sum bound underlying (12), a one-sided noise estimate and order reflection given arbitrarily many probes with disjoint remaining fibers |
| [CoverSubstitute](lean/V88/CoverSubstitute.lean) | Postcomposition identities and nonvanishing at the standard three points, the five extra equations and their disjointness for parameters in the stated interval over characteristic zero |

The primary claims over all covers and number fields combine the formal arithmetic with hand proofs. In particular the geometry of the covers, factorization at almost all primes, the height limits, cardinalities of fibers, Riemann–Hurwitz, number-field extension and simultaneous realization have **not** been proved in Lean here.

## 2 · Additional computation

Run `python3 -B diagnostics/covers88.py` for 1,415 checks. Add `--all-pairs` for 16,673. [Source](../../diagnostics/covers88.py). Only integer and rational operations are used.

* The longer run checks 13,455 ranks by separate elimination on the signed exterior array over the full projective lines of the prime fields through 211. This includes coinciding marks in small characteristic.
* The 1,218 score comparisons use rational points, powers, polynomial translations, a degree-four cover and degree-sixteen composites. Check the two endpoints $\tau=0,1$ of the interval containing the true $\tau$. The expression to be bounded is affine in that parameter. Projective polynomial gcds, including orders at infinity, compute ramification without using a list of complex roots. Equality cases use total mass below, at and above two, with the archimedean contact assigned at different marks.
* For 225 pairs of recovery maps in (11) and the archimedean construction, check the selected fibers and their disjointness from the extra fibers. There are 1,775 pairwise disjointness comparisons between the remaining factors of the maps. The examples include infinity, $X^2-2Y^2$, $X^3-2Y^3$, and a mixed-degree list.

The computations do not assume the existence of arithmetic sequences with every synthetic input. In particular the over-budget data are checks of the detection identity only.

## 3 · Handoff

For independent review check the following places where assumptions would change the conclusions.

1. For (9), scale each discrepancy **before** taking the supremum. The limit in each reading uses a fixed map. Keep both the finite error from bad primes and the possibly nonvanishing archimedean subtraction in their respective places.
2. Check that the postcomposition keeps all branch values over the first three points while avoiding the two zeros of the chosen determinant at every archimedean limit. The enclosing cover may depend on the profile.
3. For (12), distinguish the map-dependent correction from the arithmetic input. The ordered comparison needs a mass bound on the profile providing the upper bound. Infinite artificial mass is allowed in (9).
4. The statements concern normalized marked-line measurements. They cannot identify finite-place laws on arbitrary tensors. The next question is whether several **fixed** incomplete representations can preserve all the deficit coordinates with a uniform error bound.

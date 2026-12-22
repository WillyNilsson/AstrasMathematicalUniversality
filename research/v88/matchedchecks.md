# V88 · What is checked for the simultaneous matching

[The comparison](matched.md) · [Failure at a single prime](localfailure.md) · [Separate Lean build](lean/README.md)

## 1 · A theorem over any commutative ring

In [MatchTest](lean/V88/MatchTest.lean), `V88.Match.pair_test` takes two finite row lists in a module, over a commutative ring. Its input is a positive integer $D$ taking either row list into the span of the other by multiplication. Its output is two row lists with the respective spans unchanged and equal sums for **every** row observable satisfying $f(mx)=m^r f(x)$ at natural integers, for $r=1,2,3$. The theorem allows the target to be an arbitrary commutative semiring in the given universe. The constructed lists in the proof do not depend on the target. [MatchWeights](lean/V88/MatchWeights.lean) uses Mathlib's four-square theorem. [MatchRows](lean/V88/MatchRows.lean) proves preservation in both directions. The row ordering on the second side differs by a permutation from (25).

This formalizes the algebra used for simultaneous matching. For instance an entry of a Gram matrix is a sum over rows of the observable $\overline{\sigma(x_i)}\sigma(x_j)$ of degree two. That application, the orthogonal identification at infinity, the translation to the individual source definitions and the local obstruction in (28) are hand steps. In particular no new instance of the abc estimate is registered as verified.

## 2 · Independent calculations

[The reproducible test](../../diagnostics/match88.py) runs with `python3 -B diagnostics/match88.py` (375 controls) and `--all-pairs` (2,209 controls on the specified grid). The seed is 880251. It compares all entries of the Gram matrices, including off-diagonal entries, on integral and Gaussian integral inputs. The first three entrywise absolute moments use relative tolerance $10^{-13}$. The small Gaussian coordinates and their Gram products are exactly representable. For the rational lattice check the gcd of two-rowed minors gives the index. Comparing the old list, the new list and their union checks actual equality of the row modules. Separate local elimination reads the orders at 2, 3, 5 and 7.

In the longer run the power sums are checked through $D=128$. Eighty pairs of integral inputs and eighty pairs over Gaussian integers give 160 Gram, 480 moment, 160 lattice and 640 local checks. There are also 640 checks of (28) at $k=1,\ldots,80$ with $q=3/5,2/3,1,2$ and $C=1,3^7$, and one check of opposite local signs. We read the orders from the three actual cuts and compute the rounded comparisons by additivity. The floors use exact integer powers. Local power sums are rational and the final bound allows absolute error $10^{-10}$. No logarithmic approximation is used to decide a floor.

## 3 · Handoff

Check that the distinguished point alone is enlarged and that the row contractions at infinity need not be the integral maps used at the finite places. For (27) first verify the sign using $(2),(3)$ and then the factor of four in (28). The new question is how much information is available from **orders** on these matched pairs, particularly for a given finite law on more than two sites.

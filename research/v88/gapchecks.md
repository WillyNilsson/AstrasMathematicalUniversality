# V88 · Checks for direct sums and law recovery

[Two signs](sumgap.md) · [The inverse problem](gaplaw.md) · [Reproduction](lean/README.md)

## 1 · What is in the separate Lean build

* [GapSoft](lean/V88/GapSoft.lean) proves the strict tangent inequality for $\log(1+e^x)$ and the approximation by $\max(x,0)$.
* [GapLaw](lean/V88/GapLaw.lean) proves Jensen and its equality case for a probability measure with integrable scalar input and response. The input in (32) is the scaled difference of prices.
* [GapUpper](lean/V88/GapUpper.lean) proves (33) and (34) from the stated inequalities between the relative exponential readings. It also checks the quadratic error term.
* [GapApprox](lean/V88/GapApprox.lean) bounds the difference between the scaled Jensen gap and the curve at the chosen threshold. Its parameter $k$ is the power divided by the positive width. Rounding the threshold in (35) is the further Lipschitz step in the text.
* [GapPeak](lean/V88/GapPeak.lean) proves the peak bound using a pointwise inequality before integration. It gives the location error multiplied by the height.
* [GapTail](lean/V88/GapTail.lean) integrates a bounded sequence converging to the indicator of a strict upper ray. [GapRecover](lean/V88/GapRecover.lean) proves equality of two real probability measures with the same curve when the first peak is positive, the first moments exist and one finite bound controls both absolute deviations and the distance between the means. This works with arbitrary, possibly atomic probability measures in that class.

The translation of the actual price laws, attainment and compactness, the joint recovery argument, the area identity and the Wasserstein estimate are hand steps. This check does not imply that either source uses a nonconstant law.

## 2 · Numerical and exact controls

Run `python3 -B diagnostics/gap88.py` (1,521 controls) or append `--all-pairs` (5,293). The [script](../../diagnostics/gap88.py) uses eight equiprobable values with integer support in $[-6,6]$, including point masses, equal means, repeated values and small exceptional probabilities. Seed 880262 supplies additional bounded inputs. This is a scalar test of the formulas. It does not construct local prices on all tensors.

The extended run checks 96 nonconstant curves and a constant one. The peak and area are recovered exactly. One-sided differences count the strict tail with the left endpoint excluded. The tests include 2,496 chord and tail controls, 1,152 threshold approximations with power through 100, 1,200 checks on the two signs and the bounds, 240 distance checks, eleven recoveries of a deterministic shift from a random reference, and one comparison of two couplings. Rational arithmetic is used for the curves, areas, distributions and distance inequality. Exponentials, log sums, sign equalities and approximate thresholds allow absolute tolerance $10^{-12}$.

## 3 · Handoff

Use a **single sample** for each product and a separate fresh choice only when the model explicitly maximizes on a new tensor. Check the different conventions for the width in the last row of the sign table. A signed discrepancy requires numerical local readings. It is not the sign of a global margin. Next ask whether optimized finite-place values can be transferred by an explicit input operation even if the maximizing functions themselves differ.

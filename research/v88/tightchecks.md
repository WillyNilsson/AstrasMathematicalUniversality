# V88 · Checks for the common scalar Gram matrix

[Construction](tight.md) · [Earlier pair checks](matchedchecks.md) · [Reproduction](lean/README.md)

## 1 · What is formal

* [TightIdentity](lean/V88/TightIdentity.lean) proves (53) using finite sums over a commutative ring and two arbitrary additive maps out of an abelian group. Keeping both orders avoids division by two.
* [TightWeights](lean/V88/TightWeights.lean) constructs the lists and proves the observation formula with arbitrary semiring target, and the quadratic identity with arbitrary commutative ring target.
* [TightSpan](lean/V88/TightSpan.lean) proves equality of spans for each selected sublist provided the integer $D$ times each coordinate generator belongs to that span.
* [TightFamily](lean/V88/TightFamily.lean) gives one existential theorem `V88.Tight.simultaneous`. The arrays for every sublist are chosen **before** the observations and target rings.
* [TightGram](lean/V88/TightGram.lean) proves the entrywise Gram formula for the constructed lists with the product indexing of an integral basis and the columns. The maps on entries need only preserve addition.

The arithmetic specialization to a number field, choices of basis and integer, conversion to isometries, and the optimization consequence are hand steps.

## 2 · Additional checks

Run `python3 -B diagnostics/tight88.py` for 1,535 controls or add `--all-pairs` for 6,137. [This test](../../diagnostics/tight88.py) uses seed 880252, integer arithmetic and the earlier generator for the twelve weights. It builds the lists for each of four subsets of each row pool. Each subset contains the rows $D\mathbf e_j$ so membership of extra rows follows from divisibility. The common weights are applied in the full integer coordinate space.

The larger run has 5,696 entry checks against the predicted scalar matrix, 160 row counts, 160 generator and divisibility checks, 120 comparisons of the three power sums on each primitive row ray and one counterexample using Gaussian units. The last calculation uses exactly representable small coordinates. No numerical tolerance is used. These are controls on the algebra, with no numerical solver for a local price.

## 3 · Handoff

For use with the binary measurements, include the two wire rows as separate coordinates of the frame. The rank hypothesis concerns the coefficient matrix on that frame. The entire direct sum need not be of full column rank on all of its other legs. Check the dependence of the value at infinity on the frame before optimizing. In particular equal Gram matrices alone do not rule out a dependence on the rule.

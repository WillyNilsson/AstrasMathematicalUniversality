# V88 · Exact-loss handoff

[Statement](frequency.md) · [Proof](frequencyproof.md) · [Common optimizer](frequencyjoint.md)

## 1 · What is formal

The [separate joint track](lean/README.md) uses real upper bounds throughout, so lack of a finite upper bound represents infinite loss. The reference prices, positive join widths and compact family of loss functions are inputs. Each leaf loss is continuous in the choice at fixed radius, nonnegative and nondecreasing in the radius.

| Files | Content |
|---|---|
| [WeightLimit](lean/V88/WeightLimit.lean), [WeightSlope](lean/V88/WeightSlope.lean) | Continuity, order and both tangent estimates |
| [WeightExact](lean/V88/WeightExact.lean), [WeightRise](lean/V88/WeightRise.lean) | Equality of all upper cuts, monotonicity on the full tree |
| [WeightCompact](lean/V88/WeightCompact.lean), [WeightOptimal](lean/V88/WeightOptimal.lean) | Compact selection at a threshold before and after the linear formula |
| [WeightRound](lean/V88/WeightRound.lean), [WeightCut](lean/V88/WeightCut.lean), [WeightResult](lean/V88/WeightResult.lean) | Rounding with zeros, both directions, common integer products in `V88.Stable.products` |
| [WeightTogether](lean/V88/WeightTogether.lean), [WeightZero](lean/V88/WeightZero.lean) | Joint attainment of separate optima and zero loss |
| [WeightExample](lean/V88/WeightExample.lean) | Strict log-price separation in the diagonal example |

The identification of the formal inputs with tensors and local prices, the sum over places, residue-field equivalence and diagonal specialization are hand arguments. The [local existence and anchoring inputs](anchors.md) and [loss calculation](pinderivative.md) remain dependencies of the corresponding claims. We do not claim priority, nonuniqueness of tensor prices, or that all such geometries are arithmetic.

## 2 · Diagnostics

Run `python3 -B diagnostics/frequency88.py --large`. Among 1,800 artificial finite families, 743 exhibit a common optimum on the chosen leaves and 1,057 a strict gap. The script compares a direct expansion of all output paths with 5,385 recursive charge calculations, checks 9,000 rounded products and 90 diagonal pairs by exact arithmetic, and separately tests finite and diverging losses at 1,445 radii and weights. The last part uses 60-decimal-digit arithmetic, a monotonicity allowance of $10^{-40}$ and a final error check of $2\cdot10^{-8}$ at radius $10^8$. The artificial families are numerical controls. They are not asserted to come from tensor geometries.

## 3 · Handoff

At a fixed expression, check the use of two radii in §1 of [the proof](frequencyproof.md). The decision can depend on the expression even when the schedule is independent of the place. An internal join at width zero would take a maximum. An arbitrary fixed tangent there need not compute the loss. For two equal reference values and leaf losses 2 and 0, the maximum chooses the second leaf at every finite radius. Treat the whole zero-width join as one input.

A next question is what data recover a distribution of first-order losses. A fixed expression retains only averages at first order for a given law. A growing power inside a direct sum can instead keep a nonlinear function of the losses in the limit.

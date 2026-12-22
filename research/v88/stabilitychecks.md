# V88 · Stability checks and handoff

[Statement](stability.md) · [Proof](stabilityproof.md) · [Several places](stabilitybudget.md)

## 1 · Formal coverage

In the [separate joint track](lean/README.md), namespace `V88.Stable`, the input comparison is (41), a real inequality. The theorems below do not assume convergence at a specified rate.

| Files | Content |
|---|---|
| [RayJoin](lean/V88/RayJoin.lean), [RayTree](lean/V88/RayTree.lean) | Tangent at positive and zero widths, inductive tree evaluation and weights |
| [RayGate](lean/V88/RayGate.lean), [RayThreshold](lean/V88/RayThreshold.lean) | Alternative (42) and choice of thresholds |
| [RayUniform](lean/V88/RayUniform.lean), [RayFree](lean/V88/RayFree.lean) | One common precision from pointwise convergence on a finite catalogue, and an order conclusion from fixed supplies |
| [RayBudget](lean/V88/RayBudget.lean), [RayMass](lean/V88/RayMass.lean) | Threshold from bounded unscaled losses, nonnegative coefficients of the charge |
| [RayRound](lean/V88/RayRound.lean), [RayProduct](lean/V88/RayProduct.lean) | Rounding and the implication from product tests to the tree bound |
| [RayFactor](lean/V88/RayFactor.lean) | Exponential form and finite factor from (43) |

The slope price and its dominance, local specialization, order of selection at the finite places, square equivalences and geometric examples are hand results. The one-place theorem relies on [the local convexity and existence argument](anchors.md) and [the explicit grid](deepproof.md). The several-place theorem starts from the specified product bound on the same homogeneous geometry. No claim is made for an arbitrary choice of geometric price. The additional route through fixed supplies cites Eto with the external input described in [§3](stability.md).

## 2 · Controls

Run `python3 -B diagnostics/stability88.py --large`. This checks 2,050 tree nodes, 212,361 admissible tuples in the scalar bound, 5,508 adaptive choices of multiplicities and 750 evaluations of the diagonal example. There are 976 strict joins and 3,020 equalities at the precision boundary within those counts. The first three parts use exact rationals or integers. Diagonal evaluations use 55-decimal-digit arithmetic with absolute tolerance $10^{-45}$. For example, on $N$ letters with $N-1$ coefficients of valuation cost $b$, the tested expression is $r[\log N-\log(1+(N-1)e^{-b/r})]$. The computation tests inequalities at finite radii. It supplies no limit proof.

## 3 · Handoff

Check that the large-scale limit is taken on each fixed leaf before choosing the linear precision, and that (45) concerns each **product**. A natural next question is whether the entire arithmetic loss of a direct sum can be recovered as a limit of losses on products, including when a single maximizing price for all inputs is unavailable. This would test the same functional beyond the numerical budget of (44).

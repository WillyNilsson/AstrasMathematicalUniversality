# V88 · Formal scope and controls for order recovery

[Order theorem](ordercut.md) · [Proof](orderproof.md) · [Interpretation](orderhull.md) · [Lean runner](lean/README.md)

## 1 · Lean

| Module | Verified calculation in the separate proof build |
|---|---|
| [OrderRate](lean/V88/OrderRate.lean) | The cubic factorization and exact log inequality in (55). |
| [OrderLog](lean/V88/OrderLog.lean) | Bounds for the three deficits using $\log t\le t-1$ and the scalar exponential inequality. |
| [OrderScale](lean/V88/OrderScale.lean) | Selected and unselected estimates, the factor $1/6$ and (62) under the specified scalar assumptions. |
| [OrderCompact](lean/V88/OrderCompact.lean) | The increasing-objective compact selection step, also applicable to [the all-prime hand argument](allprimes.md). |
| [OrderDecision](lean/V88/OrderDecision.lean) | Equivalence of the comparisons and a simultaneous tuple under the abstract density and uniform bound hypotheses. |
| [OrderDense](lean/V88/OrderDense.lean) | Asymptotic density of the thresholds at positive rational spacings for any diverging scale and positive fixed log cost. |

The tensor realizations, the integral basis application in [the previous construction](tight.md), the weighted sums over places, and the passage to laws, convex hulls and source definitions remain hand arguments. The proof does not claim that a program can evaluate either optimized margin or recognize every true infinite family of inequalities in finite time.

## 2 · Controls

Run `python3 -B diagnostics/ordercut88.py` for 1,025 controls, or add `--all-pairs` for 4,237. [The program](../../diagnostics/ordercut88.py) uses 80 decimal digits. The larger run includes 300 golden-ratio tests around and at the threshold. Ties use absolute tolerance $10^{-55}$ and strict signs use the explicitly scaled $10^{-6}$ margin in the code. There are also 288 local bounds, 3,600 selected and unselected penalty checks and 36 totals with one-sided absolute tolerance $10^{-50}$. The 12 order controls use rational spacings with denominator $10^{18}$ and check both the bit and a five percent separation. One integer example reverses optimized scores after adding a common rule-dependent value.

The actual matrix inputs use $\operatorname{diag}(1,2^3)$ and $\operatorname{diag}(1,3^7)$ at distances $1/2$ and $1$. Stacking the rows of $p^n I$ gives local orders $0,\min(n,e)$ at $p$ for exponent $e$. The two-place computation uses the normalized direct sums and those forced values. The synthetic wire deficits test the numerical inequalities only. No unpinned arithmetic optimizer was simulated.

## 3 · Review handoff

Inspect the placement of the auxiliary rank-two factor **outside** the direct sums in (58). The upper bound for the first side uses a normalized tuple. For lower bounds its extra wire can only add to the deficit. The reference side attains its exact known cost. Check (61) also where $s_n$ is a unit. Finally check the quantifiers in (59) before using the recovered scores in (63) or (64).

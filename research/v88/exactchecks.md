# Exact sign width · replay and handoff

[Statement](exact.md) · [Proof](exactproof.md) · [Joint track](lean/README.md)

## 1 · Theorems in Lean

Sixteen modules use Lean 4.36 with the joint dependencies pinned in the replay script. The end statements are `V88.ExactSupport.signs` for the finite inequality on arbitrary orthogonal sign tables and `V88.ExactSupport.four_exact` for the four-index conclusion with $2r$ bits. The latter uses `V88.Relabel.Label` from [WalshArray](lean/V88/WalshArray.lean). Each leg stores some upper bound on the absolute values of its entries, automatic for a finite set. No restriction on those numbers occurs in the inequality.

| Modules | What to check |
|---|---|
| [ExactProd](lean/V88/ExactProd.lean), [ExactRows](lean/V88/ExactRows.lean), [ExactColumn](lean/V88/ExactColumn.lean), [ExactBalance](lean/V88/ExactBalance.lean) | The one-column decrease, the diagonal lower bound and the use of an infimum for every $q>1$. |
| [ExactEnergy](lean/V88/ExactEnergy.lean), [ExactProject](lean/V88/ExactProject.lean), [ExactComponent](lean/V88/ExactComponent.lean), [ExactRank](lean/V88/ExactRank.lean), [ExactRead](lean/V88/ExactRead.lean) | Quadratic estimates, projection away from a row function, pairing estimate by induction on a separated expansion and removal of $q$. |
| [ExactPoly](lean/V88/ExactPoly.lean), [ExactMonomials](lean/V88/ExactMonomials.lean), [ExactJoint](lean/V88/ExactJoint.lean) | Choosing patterns at the diagonal, the common monomial index set and the bound given bounded solutions. |
| [ExactCramer](lean/V88/ExactCramer.lean), [ExactBasis](lean/V88/ExactBasis.lean) | The determinant bounds and a bounded solution for any consistent system with integral entries of magnitude at most one. |
| [ExactSign](lean/V88/ExactSign.lean), [ExactWalsh](lean/V88/ExactWalsh.lean) | The sign theorem and its four-leg instance. The two wires are read in exchanged order to reuse the existing column orthogonality identity. |

The logarithmic and asymptotic readings, the translation to the shared-zero convention, and the application to unpaired bits are hand arguments. The mathematical bound has no numerical inputs.

## 2 · Controls

Run `python3 -B diagnostics/exact88.py` for 811 checks or `python3 -B diagnostics/exact88.py --large` for 6,310. The [script](../../diagnostics/exact88.py) uses seed 880267 and exact integers and fractions. The expanded run covers 110 positive and 450 eliminated entries, 39 inconsistent unfiltered columns, 299 balanced matrices, 3,942 individual column improvements and 1,470 quadratic tests. The counts measure checks and events in the same data, not independent samples.

The controls include opposite, cancelling copies with one row-scaling sequence starting at $2^{512}$ in magnitude. In the two-bit signed construction, three of the four unfiltered columns have inconsistent sign equations. Restriction to the polynomial support always passes. The balancing check starts by taking out the leading binary exponent of each positive diagonal, then uses the elementary decrease. The cap of 5,000 updates is a test failure threshold only. There is no uniform iteration bound in the theorem.

## 3 · Handoff

Check that the coefficients of the column polynomials use a single space of row variables, that the support implication is one-way, and that near balancing can be used without convergence of the individual scalings. A corresponding real-error theorem would need a quantitative replacement for support. A congruence version would have to cope with high carries as well. Test next whether the diagonal obstruction in [Eto v2, Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=62) itself survives **both** errors, before admitting separate relabellings again.

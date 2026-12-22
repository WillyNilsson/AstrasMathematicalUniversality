# V88 · Checks for prescribed sectors

[Theorem](sector.md) · [Lean runner](lean/README.md) · [Final packing step](sectorbasis.md)

## 1 · Verification scope

[DemandRank](lean/V88/DemandRank.lean) and [DemandPick](lean/V88/DemandPick.lean) give the linear representatives theorem from the dimension inequalities. [DemandColor](lean/V88/DemandColor.lean) realizes each color in its own coordinate in a direct sum. [DemandMix](lean/V88/DemandMix.lean) derives the rank inequalities from an arbitrary real fractional covering by independent sets of total integral weight $m$. It gives $m$ independent lists and proves they are bases when the token count is $m$ times the dimension. Theorems `V88.Demand.rado`, `color` and `pack` work over an arbitrary field, including finite fields.

The valuation-ring change of coordinates, token duplication, linear programming and closure, rounding cost, integer transportation and actual spectral comparisons are hand arguments. The ordinary and valuated pressure formulas are needed to identify (1) with integrals. The error proof needs only the indicated price rules and the sector identities.

## 2 · Controls

[Source](../../diagnostics/sector88.py). Run `python3 -B diagnostics/sector88.py` for 4,217 checks or append `--all-pairs` for 35,960. Fixed seed 880041. Exact arithmetic is used except for the limiting dual comparisons.

* For ranks two and three at 2, 3 and 5, compute integral least expenditures on **every** demand reachable by repetition of bases for each small instance. On divisible demands verify existence and exact scaling of the minimum after dividing by two or three. This catches failure of integer packing without choosing an LP solver or enumerating its vertices.
* Split every finite sector of the test families at every intermediate length and check both the projection and sum bounds in exact rational exponentials. Use up to three copies, or four in the long test. Keep all exterior totals and symmetric total tap degree through four. Check that the coefficient $[xy]\,(x+y)(x-y)$ vanishes in one copy. With two copies and the same totals one may project to $x$ from the first tap in the first copy and $-y$ from the second in the second copy.
* The two-site control uses the identity and the rows $(1,1),(1,1+p^e)$ at unit separation and scalar rate one. With half a degree per leg per copy the exterior dual is $2\log(1+p^{-e/2})$. The two identity legs have equal scores, as do the other two, by symmetry and convexity. Balancing the opposite pair gives the expectation of $(|Z|-e\log(p)/2)_+$ for a logistic projection $Z$. In the power calculation with both coordinate intercepts zero and other intercepts $-a$, $a>0$, the dual is the infimum of $a-\log(1-e^{-a})-\log(1-e^{-a}p^{-e})$. Solve the stationary equation with $q=p^e$ to obtain $e^a=(1+q+\sqrt{q^2-q+1})/q$. The script uses absolute tolerance $10^{-12}$, checking that equation and the finite-sector upper bound with a loose lower sanity bound on these small instances. These checks do not infer convergence numerically.

## 3 · Handoff

Check that taking $n$ copies **before** splitting removes the last short block, that the integer blocks are kept fixed along a subsequence, and that mass escaping to large symmetric degrees is treated as a flow even with zero limiting length. The constant in (2) is generous. No optimality claim is intended.

The next application is a rank-two list with four labels. Its three pairs of complementary minors satisfy a signed addition relation. A balanced prescribed sector allows one to compare these three products at every valuation with the same totals. The issue is to tell loss of rank from the cost of restoring it.

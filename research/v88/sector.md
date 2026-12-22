# V88 · Fixing the same degrees for all prices

**Status.** Hand theorem with [the independent selection step in Lean](sectorchecks.md). The analytic inputs for evaluating the limiting expression are the [ordinary and local pressure formulas](calculus.md). The proof of the error bound uses the sector operations directly.

Agreement after optimizing the scores could conceal disagreement on the actual sectors. Here a single sector can be prescribed in advance for every place and every witness, including sectors on the boundary of the degree region.

## 1 · Notation and claim

Take either construction of [the determinant comparison](calculus.md). Write $s$ for the number of degree legs, $r$ for the ambient rank in the exterior problem or number of rows in the symmetric problem, and $\Delta$ for half perimeter of the actual placements. Use $r\ge1$. Let $c(n,k)$ be the price of the sector with $n$ copies and total degree vector $k\in\mathbb N^s$ **without** its score. Use $-\infty$ when the sector vanishes. The field, coordinates, placements and price are fixed. Use an ordinary whole-plane price or a finite-place price as in [the statement](calculus.md). In the ordinary case use $\alpha=0$ on nonzero coefficients.

* For [exterior sectors](localwedge.md), feasibility means $k/n$ belongs to the convex hull of basis incidence vectors.
* For [symmetric sectors](localpowers.md), take unmarked linear taps without labels or phase. Feasibility means that there is a nonnegative real flow from taps to rows along nonzero coefficients with the prescribed tap and row totals. Require $n\ge r$ for this part. The degree totals themselves can be arbitrarily large.

Use free scores $t$ on **all** degree legs. On a row the intercept in the power formula is minus the corresponding score. Define
$$
 \Phi(t)=\sup_{m\ge1,j}\frac{c(m,j)+t\cdot j}{m},\qquad
 L(y)=\inf_{t\in\mathbb R^s}\{\Phi(t)-t\cdot y\}.
 \tag{1}
$$
In the exterior case $\Phi$ is the logistic expectation with the determinant cost. In the symmetric case it is the Bose integral with the exact finite domain specified in [localpowers](localpowers.md), and $+\infty$ is allowed outside. A strictly finite choice exists. Attainment of the infimum in (1) is unnecessary.

For all feasible totals in the indicated ranges, the sector is nonzero and, writing $K_0=\sum_i k_i$, $h=\lceil\log_2 n\rceil$,
$$
 \boxed{0\le nL(k/n)-c(n,k)
 \le s\Delta\left[1+\big(1+(s+1)h+r\big)\log(1+K_0)\right].}
 \tag{2}
$$
One may omit $r$ on the exterior side. Width zero gives exact equality. With $K_0=O(n)$ the error is $O(\log^2(n+1))$ for fixed placements and format. The constants in (2) do **not** depend on the determinant orders, the prime or the local price.

Thus even if the sector is fixed before the choice of a particular local witness or a probability law, its price per copy agrees to vanishing error at the stated densities. This statement concerns prices with the same calibration on the same field. In the ordinary setting the leading term depends on the bases of the list over that field. Their sets may change upon reduction.

## 2 · Why a rounding argument is needed

A weighted supremum gives the closed concave envelope. It need not price an individual sector. In the example $[xy]\,(x+y)(x-y)$ the coupling of single degrees is feasible and the coefficient vanishes. A least-cost continuous coupling would miss the cancellation. To pass to the true price we use three operations.

1. [Split and recombine](sectorround.md) while controlling the loss by the logarithm of the number of possible degree tables. Sparsify the remaining fractional lists after every split. Only logarithmically many splits cost anything along a branch.
2. [Pack the last exterior requests](sectorbasis.md) on the face of least valuation by finding actual independent representatives over the residue field. This incurs zero valuation loss, including at a small prime.
3. [For powers](sectorbasis.md), reserve enough copies to place all loads of any one row in the same copy. There is then no multinomial loss. The cost of releasing these copies accounts for the $r$ term.

Existence for feasible $k$ follows already from the terminal constructions applied to the full input. In the exterior case pack $n$ bases. In the symmetric case send a feasible integral transportation plan one row per copy. The reverse feasibility implications follow from a nonzero entry by expansion. Hence the lower bound in (2) follows immediately from (1). The upper bound is the content of the next two notes.

[Checks and review handoff](sectorchecks.md)

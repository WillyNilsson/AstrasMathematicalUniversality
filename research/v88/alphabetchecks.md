# V88 · The score limit is sharp

[Main theorem](alphabet.md) · [Integral operations](readings.md) · [Basis correction](scorefields.md) · [Lean](lean/README.md)

## 1 · What goes wrong above the threshold?

Keep two independent uniform symbols $x,y$ at the origin and report the three forms $x,y,x+y$ at the **same second position**, at distance $d>0$. Give all three the same multiplier $u$ with $t=-\lambda\log |u|_v>0$. The proposed independent-set formula would give exactly $2g_{p,t}(d)$ by [oneletter (1)](oneletter.md), since all three weights coincide and the rank is two.

In fact the price is strictly higher as soon as $t>c=\lambda\log p/(p-1)$. Write $X=w(x)$ and $Y=w(y)$ as in [readings](readings.md). In the lattice of row functions on the $p^2$ inputs, the first two reports already supply a full lattice with basis $X^iY^j$ for $0\le i,j<p$, by Vandermonde independence. This lattice is closed under multiplication by the monic reductions. The third report includes the row
$$
 X+Y+(\pi/u)XY .
$$
For $t>c$ it is outside that lattice by uniqueness of the basis expansion. Thus the enlarged lattice contains the old one strictly. In particular no integral linear output map from the first two readings can supply the third.

Here is why strict containment forces a strict price increase. Both lattices lie in the same integral free module of dimension $p^2$ over a discrete valuation ring. Modulo a uniformizer to any power $j$, the image of the smaller lattice is a submodule of the image of the larger one. The number of Smith exponents below $j$ is the dimension over the residue field of the subspace killed by the uniformizer in that image. Hence no sorted exponent has increased. The sum of the exponents is the colength, which strictly decreases. At least one exponent must decrease. The direct sum formula at $d>0$ is strictly decreasing in each of the costs. This proves sharpness for every prime. It does not show disagreement of witnesses. All witnesses still give the same answer on two sites by Smith reduction.

## 2 · Two bits and their parity

When $p=2$, the input functions $1,x,y,xy$ form an integral basis in digit representatives. The three reports generate the same lattice as
$$
 1,\quad u x,\quad u y,\quad u^2xy,\quad 2u xy .
$$
Indeed $x\mathbin{\mathrm{xor}}y=x+y-2xy$ and every remaining row is a product of at least two such scaled digits, hence already included. The costs are $0,t,t,\min(2t,t+\lambda\log2)$. At $d=\lambda=1$ and $u=4$, the actual exponential price is $1+2/4+1/8=26/16$ while the independent-set continuation gives $(1+1/4)^2=25/16$.

The extra term can be seen with only two positions and **without changing the dependence relation or the geometry**. This gives a reason to compare integral multiplication tables as well as ranks when searching for a larger common theory.

## 3 · Checks and handoff

The following Lean pieces use the replay in [the joint workspace](lean/README.md).

* [ReducePowers](lean/V88/ReducePowers.lean) and [ColumnMaps](lean/V88/ColumnMaps.lean) prove the existence of ring matrices for copying and shearing the columns, under the displayed addition identity. No inverses of differences are used in that reduction. The last theorem derives the identity from a multiplicative character equation and cancellation. The cyclotomic specialization is by hand.
* [SteepLine](lean/V88/SteepLine.lean) proves the floor location, interpolation and active-threshold algebra for real data. [Greedy](lean/V88/Greedy.lean) constructs one independent sublist which spans every threshold prefix and expresses each column by columns with at least its weight.
* [TailCount](lean/V88/TailCount.lean), [Clip](lean/V88/Clip.lean) and [Optimal](lean/V88/Optimal.lean) prove finite comparisons of weights from counts. [RequireColumn](lean/V88/RequireColumn.lean) and [DeleteContract](lean/V88/DeleteContract.lean) prove the pivot identity for the actual greedy optima on linear lists. Mandatory inclusion of the nonzero pivot with relative weight zero represents contraction. The global correspondence with arithmetic prices, angular limits, analytic measure, estimate (4) and the score conversion remain by hand.

Run `python3 -B diagnostics/alphabet88.py` or add `--all-pairs`. The [script](../../diagnostics/alphabet88.py) reports 18,464 or 85,344 tests, including the following independent checks.

* Arithmetic in $\mathbb Z[T]/\Phi_p(1+T^3)$ for $p=2,3,5,7$ tests addition for all symbol pairs at four scores, including both endpoints. Monic reduction is checked by exact evaluation.
* Greedy elimination is compared with enumeration by Laplace expansion of minors. Lists contain repeated columns, negative weights and ties. Other controls test the supply by higher-width reports and the lower and upper rank bounds. The two-bit example is checked by computing gcds of **all** minors for $u=2^k$, $0\le k\le6$.
* For [the prime conversion](scorefields.md), a fixed rank-two list on the line has rational breakpoints of its upper envelope. Integrate its two rays by summing the elementary hinge formulas and compare the two sides including the residual. Over 144 controls the largest absolute discrepancy was below $4\cdot10^{-15}$ with acceptance threshold $10^{-11}$. This numerical test includes zero scores and a loop. It is separate from the proof.

For review, check the use of **one** common signal through the translations in (2) of [readings](readings.md), the submodular comparison for a whole block, and the score restriction in [levels §2](levels.md). The cost of the new full record is bounded before passing to the angular limit. Heights, score and placement play different roles in that proof.

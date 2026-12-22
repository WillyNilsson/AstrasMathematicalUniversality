# V88 · Testing the whole curve

[Statement](twoletters.md) · [Exterior comparison](exteriorbridge.md) · [Intersection step](bothsides.md) · [Lean replay](lean/README.md)

## 1 · Checks against tempting simplifications

**Equal integrated separation.** Set $\lambda=1$ over $2$ with the binary sign table. Take $X=\{(0,0),(0,1)\}$ and $Y=\{(2,0),(2,1)\}$. Compare just the extra interaction, after subtracting both shared labels. On the half quadrant $0\le\theta\le\pi/2$ use
$$
 A(\theta)=(2\cos\theta-\sin\theta)_+,\qquad
 C(\theta)=(\sqrt5-1)\cos\theta .
$$
By reflection the extra interaction is $\int_0^{\pi/2}f(A)\,d\theta$ in the first case, and the same expression with $C$ for two points at distance $\sqrt5-1$. The integrals of $A$ and $C$ alone are both $\sqrt5-1$. But $A>C$ at zero, with just one interior crossing followed by $A<C$ until the endpoint. Both functions decrease up to the crossing, and each stays below the crossing height afterwards. Subtract from $f$ a supporting line at that height. The remaining convex function is nondecreasing above the height and nonincreasing below it. The integral with $A$ is strictly larger. Indeed on a positive interval $A=0<C$, and $f$ is not affine from zero through the crossing height. This last assertion follows from the logistic representation, since $f(s)>0$ at every $s>0$ but $f(s)/s\to0$ at zero. Equivalently, on this interval any supporting slope at the crossing exceeds the secant slope from zero to $C$.

**Equal group order.** Take two single points with distance $d>0$ at a place over $2$ in a field containing $i$. For the two-bit group the Smith costs are $(0,a,a,2a)$ with $a=\lambda\log 2$. For the cyclic group of order four they are $(0,a/2,3a/2,2a)$. To see the latter, switch the four monomials of degree $j=0,\ldots,3$ to $\prod_{0\le k<j}(z-i^k)$. The evaluation matrix is triangular. In each column the diagonal entry divides every entry by the alternating valuations of $1-i^k$ for $k=1,2,3$. The two middle exponentials contribute strictly more for the cyclic group by strict convexity. Yet the large-scale limiting loss is $a$ for both by [bothsides §3](bothsides.md).

**A shared variable is essential.** The two-sided example at the end of [exteriorbridge](exteriorbridge.md) separates maximum from minimum. [Recoverprofile §1](recoverprofile.md) gives a separate counterexample to angular uniqueness when the near-zero hypothesis is dropped.

## 2 · What is actually checked?

* [ProbeLoss](lean/V88/ProbeLoss.lean) checks that the discrepancy between the sum of separate gains and the joint gain is nonnegative and increases on replacing each item by a stronger one. It assumes diminishing returns. It also checks the direction of the inequality for replacing a set by a superset in the second argument.
* [Multipliers](lean/V88/Multipliers.lean) checks the consequences of the cosine recurrence and of the discrete bounds in the extrusion argument.
* [Intersections](lean/V88/Intersections.lean) checks the outward point identity in projection, the alternating minimum identity and the error propagation for one-sided bounds. The alternating recursion is applied to terms indexed by sublists. Its algebra is also valid after taking expectations, by linearity.

The mixing, convexity, angular decomposition, integration, recovery of the density and application to actual tensors remain hand arguments. No priority claim. In particular the probe comparisons and the noninteger exponent method come from OpenAI's SAC. The point needing special attention for a copied second label is the dependence on all previously retained legs in [bothsides §1](bothsides.md).

## 3 · Reproduction

Run `python3 -B diagnostics/profile88.py` or add `--all-pairs`. The [script](../../diagnostics/profile88.py) reports 10,332 or 39,011 cases. It checks matched-seed transformations on cyclic groups, signed subset identities with ties, the outward point implication and nonzero multipliers in exact arithmetic. It also composes the inverse integral and the angular integral at 15 distances and scores, with 192 or 512 midpoint samples per variable. Maximum absolute discrepancies in these 15 controls were below $4.3\cdot10^{-8}$ and $2.4\cdot10^{-11}$ respectively, with acceptance threshold $2\cdot10^{-6}$. The parallel segments gave about $0.638505$ against $0.558167$ for the point pair at the finer mesh. These numerical tolerances are regression controls. No numerical claim about an arbitrary price is used to prove an identity.

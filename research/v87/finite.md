# V87 · Exact comparison with finitely many copies

OVERLAP-087, COUPLED-087, OPTIMAL-087. **Research proof for review.** Start here for the main mathematical comparison. The [Lean build](lean/README.md) includes the two-report theorem in §4 and the six-pair test. Sections 1–3 and 5–7 are hand proofs.

**Idea.** Place a full record at one point and different reports about it at other points. Several reports may belong on the same side of a cut without being available together anywhere on that side. Give the records a few carefully chosen extra copies. The reports can now meet at exactly the places needed to charge for their **joint** information. We can bound the cost in both directions. The missing information needed to reconstruct the whole record proves the converse.

**Sources and scope.** The inspiration for the geometric step is the proof of [OpenAI, ERH, Theorem 6.3, pp. 40–41][erh]. It adds a common polytope to make minima of support functions convex for the baseline of additive masks. See also [Arithmetic tensor geometry, Appendix A][atg] on segment extrusion and projection orders for abelian codes. We use the two operations in [translation.md, §2](translation.md), in particular the ordinary copying bound in [OpenAI, Proposition 3.5][tap] and [AAC, `size_refineByFibres_le_mul_exp_sub`][tell]. We do not assume that nonlinear functions of additive shares can be computed without a loss. The argument here uses intersections where every input is locally available. It makes no claim of historical priority.

## 1 · What is copied and what is paid for?

Let $i$ range over a finite nonempty set $I$ of size $m$. Put $i$ at $0$ and reports $f_j(i)$ at distinct nonzero points $x_j$ of a real plane, $j\in J$. Combine reports at coincident sites and ignore additional deterministic reports at zero. Write $T$ for the sum of these distinct basis entries with coefficient one. Given a nonempty convex polygon $Z$ containing zero, allow also a segment or a point. At each vertex $z$ make a copy of the entire configuration, translated by $z$. Thus $T^Z$ is
$$
\sum_{i\in I}\ \bigotimes_{z\in\operatorname{vert} Z}
\left(e_i\text{ at } z\ \otimes
      \bigotimes_j e_{f_j(i)}\text{ at } z+x_j\right).
$$
There is **one sum**. Independent repetitions would have one sum per vertex and a different value. Registers at the same place can be grouped.

Use a geometric log price $P$ of [translation.md](translation.md) and its shared-label width $V$. In the Euclidean case $V=W$. In the AAC case $V=V_F$ for a homogeneous geodesic functional $F$ over the integers of a number field. Use natural logarithms. Telling a symbol with $r$ possible values to a region $B$ when already held everywhere on $A\subseteq B$ costs at most
$$
(V(B)-V(A))\log r.
$$
Only vertices and finitely many additional points will ever be used. Having the same symbol at the vertices makes it available at any specified point of their convex hull at zero cost. Local deterministic maps and erasures are free. We retain at least one complete index so that distinct terms stay distinct whenever we erase registers.

Write $u_j(g)=\max(0,g\cdot x_j)$ for the support of $[0,x_j]$. Write $h_Z$ for the support of $Z$. Say $Z$ satisfies the required convexity condition if
$$
h_Z+\min_{j\in C}u_j\quad\text{is convex for every nonempty } C\subseteq J. \tag{1}
$$
This condition is on the geometry alone. An explicit choice, independent of all reports and of the norm, is
$$
Z=\sum_{i<j}[0,x_i-x_j]. \tag{2}
$$
The sum is Minkowski addition in any fixed ordering of the indices. For the empty sum take $\{0\}$.

**Proof of (1) for (2).** Fix $C$ and put $a_j=g\cdot x_j$. Drop the convex summands of $h_Z$ from pairs not entirely in $C$. Up to a linear term the remainder is $\sum_{i<j\text{ in }C}\max(a_i,a_j)$. Add $\min_{j\in C}a_j$. For $|C|\ge2$ the coefficients on the increasingly sorted numbers are now $1,1,2,\ldots,|C|-1$. They are nondecreasing. By rearrangement the sum is the maximum over all permutations of a linear form, hence convex. The singleton case adds a linear form. Finally
$$
h_Z+\min_j u_j=\max(h_Z,h_Z+\min_j a_j)
$$
with both minima here restricted to $C$. This proves (1).

## 2 · Turn geometric cuts into local operations

Given (1), put
$$
B_j=Z+[0,x_j],\qquad
K_C=\bigcap_{j\in C} B_j,\qquad
L_C=\operatorname{conv}\bigg(Z\ \cup\bigcup_{j\notin C} K_{C\cup\{j\}}\bigg).
$$
These are nonempty polytopes and $Z\subseteq L_C\subseteq K_C$. The support of $K_C$ is **exactly** $h_Z+\min_{j\in C}u_j$. To justify this, a convex homogeneous piecewise linear function with finitely many pieces is the maximum of the linear forms on its full-dimensional pieces. They support it by convexity. Thus it is the support of a polytope. The body with the minimum support lies in every $B_j$ for $j\in C$, and every point of the intersection obeys all its supporting inequalities. This proves equality.

Let $w_C$ denote the weight of the cut with exactly the reporting sites in $C$ on the side opposite zero, as defined in [latin.md, §1](latin.md). For an even representing measure $\sigma$ one has
$$
\begin{aligned}
V(K_C)-V(L_C)
 &=\int\left[\min_{j\in C}u_j-\max\big(\{0\}\cup\{u_j:j\notin C\}\big)\right]_+\,d\sigma \\
 &=w_C. \tag{3}
\end{aligned}
$$
The first equality computes the support of $L_C$ by taking a maximum. The second integrates the length of the interval of positive cut thresholds with that precise set of reports. Even atoms of the directional measure are allowed. Also, with $U=\operatorname{conv}(Z\cup\bigcup_j B_j)$,
$$
V(U)=V(Z)+\sum_C w_C.
$$
The right hand side uses **only the original sites** for its cut weights.

The original and translated copies of report $j$ in $T^Z$, together with the complete records on $Z$, let us make the report available at any finite list of points in $B_j$. Indeed $B_j$ is the convex hull of $Z$ and $Z+x_j$. We may preselect all the vertices needed later.

## 3 · The matching bounds

Write $f_C=(f_j)_{j\in C}$, $n_C=|f_C(I)|$ and $d_C=\max_y|f_C^{-1}(y)|$ on its image. For every system above,
$$
\boxed{\quad
\sum_C w_C\log(m/d_C)\ \le\ P(T^Z)-V(Z)\log m\
\le\ \sum_C w_C\log n_C .\quad} \tag{4}
$$
When every positive-weight projection has equal nonempty fibre sizes the two bounds agree. In particular they agree for transitive reports and for every single word type.

**Upper bound.** Start with the shared label on $Z$, paying $V(Z)\log m$. Process all nonempty subsets in decreasing order of size. To process $C$, tell the tuple $f_C$ to $K_C$. It is already known on $Z$, and on each $K_{C\cup\{j\}}$ because larger tuples have been sent there. This puts it on $L_C$ for free. By (3) the increase is at most $w_C\log n_C$. At the end every singleton has its required copies. Discard the extra data.

**Lower bound.** Start with $T^Z$. Process subsets in the same order, this time making the full label known on each $K_C$. It is already known on $L_C$. At $K_C$ the receivers have all the reports $f_C$. Fix an enumeration within every fibre. The number of the label in its fibre takes at most $d_C$ values. Send this number from $L_C$ at cost at most $w_C\log d_C$. At every receiving point the tuple and the number now recover $i$. At the end the complete label can be shared throughout $U$. Its price $V(U)\log m$ gives the left side of (4). In both constructions a zero-weight step may still be performed. Dropping it from the construction without checking what is needed later would create a gap.

For the OpenAI finite-place comparison prices, the geometric price of the reduction and the geometric characteristic-zero price bound the price of this integral tensor from below and above, respectively, by [ERH, (4.5)][sandwich]. Both geometric endpoints obey (4), with identical counts and Euclidean weights. The inequalities therefore hold at every such place and scale as well.

## 4 · One extra copy for any two reports

Take two locations $x,y$. Put $a=\nu(x)$, $b=\nu(y)$, $c=\nu(x-y)$ and $\alpha=(a+b-c)/2$. Copy the configuration just once by $d=x-y$. Let the two reports be $X,Y$. The original $X$ and the new $Y$ meet at $x$. If they jointly determine $i$, we now have the complete label at $0,d,x$. The first report is required at $d+x$ and the second at $y$. This is an actual arrangement of five sites before coincidences.

Assume $X,Y$ have equal-sized nonempty fibres separately, and jointly determine $i$. Take the alphabets to be their images. For any homogeneous AAC functional as above, and any OpenAI plane price at the trivial absolute value with its own Euclidean lengths,
$$
\boxed{P(T^{[0,d]})=\frac{a+b+c}{2}\log m+
                     (a-\alpha)\log|X|+(b-\alpha)\log|Y|.} \tag{5}
$$
In this display $|X|$ and $|Y|$ count distinct report values. The width of the complete triangle is $(a+b+c)/2=c+\alpha$. Adding the first outer point gives a parallelogram of width $c+a$, and adding the second alone one of width $c+b$. The union of the two parallelograms has hull of width $c+(a+b+c)/2$. Thus the two separate increases add exactly. This also follows from (4). In the Lean proof the complementary indices are supplied by two arbitrary bijections $I\simeq X\times D$, $I\simeq Y\times E$.

* [`Region.size`](lean/V87/Region.lean) and [`FiniteRegion.size`](lean/V87/FiniteRegion.lean) prove the matching inequalities from the actual copying lemmas in both libraries.
* [`Region.duplicate_size`](lean/V87/Window.lean) and [`FiniteRegion.duplicate_size`](lean/V87/FiniteWindow.lean) prove the required geometry and the two price identities, including degeneracies.
* [`Coupled.transfer`](lean/V87/Coupled.lean) identifies the OpenAI price with the combined AAC log sizes for **any** simultaneous calibration of the three lengths. Existence of a finite positive calibration follows from [translation.md, §4](translation.md) by hand. The proof of (5) for arbitrary nontrivial comparison valuations via (4.5) is separate.

**Six pairs.** Let the labels be $(i,j)$ with $i,j\in\{0,1,2\}$ and $i\ne j$. Each site gets its own symbol. Every row and column has size two. There is no binary digit of the second symbol that, with the first symbol, identifies the pair. Such a digit would have to distinguish every two of the three possible symbols. Yet (5) gives the exact answer
$$
\frac{a+b+c}{2}\log 6+c\log3 .
$$
[`Coupled.six` and `no_bit`](lean/V87/Coupled.lean) check the OpenAI calculation and the failed coding shortcut. On the right triangle with unit legs, subtracting $\sqrt2\log6$ leaves $2\log3-(1-1/\sqrt2)\log(3/2)$, about $2.0784665967$ in natural units. The unmodified six-pair tensor remains a distinct question. [The local obstruction](seam.md) explains why grouping long words still cannot give the reversible joining rule from [the segment argument](latin.md).

## 5 · Arbitrary reports by fixed word counts

For any law $\mu$ on $I$, let $H$ denote Shannon entropy in natural units, and put $G_V(\mu)=\sum_C w_C H_\mu(f_C)$. The limiting fixed-type price from [mixture.md, §2](mixture.md) satisfies
$$
\boxed{\Phi_Z(\mu)=V(Z)H(\mu)+G_V(\mu).} \tag{6}
$$
In fact, for rational $\mu$ and a compatible word length $n$, replace the labels by all words of that type. For **each** joint report its projected words form one whole type class and its fibres have equal sizes. This follows by coordinate permutations, transitive on the projected type class. Formula (4) is exact already for those finite counts. Divide by $n$ and use the multinomial estimate to get (6). Continuity covers real $\mu$.

By subadditivity of placements for geometric prices, copying the entire type by $Z$ raises its price by at most $V(Z)$ times the log size of the type class. Split the positions into the original locations repeated at each vertex and a list placing each record at that vertex alone. The second list shares the complete index, while duplicating at the original locations is reversible. Consequently
$$
\Phi_{\{0\}}(\mu)\ge G_V(\mu),\qquad
\Phi_{\{0\}}(\mu)-G_V(\mu)
=\Phi_{\{0\}}(\mu)+V(Z)H(\mu)-\Phi_Z(\mu). \tag{7}
$$
The inequality holds at finite comparison places too, by applying it to the reduction. The identity follows directly by substitution. For the [reversible tables](latin.md) and their suitable uniform laws, the segment argument with (2) gives equality of the initial and stripped prices. This provides a shorter route to the conclusion of that note. For two reports (7) needs **only one** displacement.

For an unrestricted unit tensor, the actual answer is
$$
P(T^Z)=\max_\mu\{ V(Z)H(\mu)+G_V(\mu)\}. \tag{8}
$$
On the OpenAI side, if the summands have fixed nonzero coefficients $a_i$, add $\sum_i\mu_i c_i$ inside the maximum for $c_i=P(a_i)$. This uses [the type identity](mixture.md), factoring out the fixed scalar on each type. It does not apply the reduction inequality to nonunit coefficients. Equation (8) gives one finite optimization regardless of the number of copies. It is an exact characterization, without an assertion of efficient numerical solution.

**Calibration and information.** For (2) the same rotated AAC planes and weights that match all original distances match $V(Z)$ too. For a different $Z$ include its edge vectors in the finite calibration. By (3) and [the cut identity](translation.md), the calibrated fixed-type prices add to the Euclidean one at every $\mu$. Thus (8) can be evaluated by maximizing their weighted sum with a **common** law. In particular for the constant-fibre case in (4), uniform maximizes every term and the actual prices themselves add after calibration. Separate optimization can fail for other data, as [the nested example](translation.md) explains.

For a uniform presentation the quantity $G_V$ is also the sum of the cut weights times the diagonal AAC arithmetic pairings of the joint reports. This follows from [sampling.md](sampling.md). The same arbitrary reading prime works for all the cuts. Rational laws can use repeated slots and real laws follow by continuity of the numbers. This step is logically different from comparing the two tensor constructions in §4.

**The earlier large-distance proof.** [spread.md](spread.md) uses local encoders to get the limiting answer. Equations (6)–(8) improve that result. The polytope there contains (2) as a Minkowski summand up to translation for all sufficiently large $t$ (already $t\ge1/4$ with the normalization there). Thus its corrected fixed-type value is **exactly constant** beyond a finite distance, even for atomic directional measures. Adding a further polytope preserves (1). The asymptotic error at fixed type can be dropped entirely in that range.

For the actual optimized value take $tZ$ with $t\ge1$, $V(Z)>0$. Let $u$ be uniform on $I$, let $q_C$ be the image law of $f_C$ under $u$, and put
$$
d_i=c_i+\sum_C w_C\log\frac1{q_C(f_C(i))},\qquad
\bar d=\frac1m\sum_i d_i .
$$
Here $c_i=0$ for the unit tensor. As in [spread.md, §6](spread.md), cross entropy against $q_C$ bounds the report term by its tangent. With $T_*=tV(Z)$ the Gibbs formula gives
$$
0\le P(T^{tZ}(a))-T_*\log m-\bar d
\le T_*\log\left(\frac1m\sum_i e^{(d_i-\bar d)/T_*}\right)
\le \frac{(\max d_i-\min d_i)^2}{8T_*}. \tag{9}
$$
The lower bound tests at uniform. The last bound integrates the variance estimate for a bounded variable under exponential reweighting. Equality on the **left** occurs exactly when all $d_i$ coincide. Indeed these values give the directional derivative at the uniform law on zero-sum perturbations, since the entropy of the complete label has zero such derivative there. If two values differ, moving a little mass to the larger one improves the objective strictly. Otherwise the tangent bound is exact. This distinction between fixed counts and free optimization matters even when (1) holds.

## 6 · The least width required by (1)

Here is a planar construction with a sharp cost **for this geometric condition**. It does not minimize over arbitrary tensor transformations. Take the usual Euclidean unit circle to parametrize directions, also for a non-Euclidean wire norm $\nu$. For each outward normal $n$ for which at least two distinct sites have the same **positive** projection, set
$$
\ell_n=\max_{i\ne j:\ n\cdot x_i=n\cdot x_j>0}\|x_i-x_j\|_2,\qquad
b_n=\ell_n R_{\pi/2}n.
$$
There are only finitely many such $n$, at most one per pair. A positive tie means the line through the two sites avoids zero. Opposite normals may be required by different pairs.

**Criterion.** A polygon $Z$ satisfies (1) if and only if its counterclockwise boundary has an edge at every required normal $n$ of Euclidean length at least $\ell_n$. A segment is counted with its two opposite traversals.

To check this, vary the direction through $n$ along $n+s R_{\pi/2}n$. The jump in slope of $h_Z$ from left to right is the Euclidean length of its exposed edge, or zero at a single exposed point. Indeed the active linear forms on the two sides pick out the minimum and maximum tangent coordinates in that face. When $\min_{j\in C}u_j$ is positive, it has a downward jump equal to the tangent range of the minimizing sites. This range is at most $\ell_n$ and the largest required jump is attained by taking the extreme pair alone. At a zero minimum there is no downward jump, since the nonnegative function vanishes there. These are all the tests for convexity of the piecewise linear homogeneous function. On a line not through zero the slope change at each crossed ray is the tested jump multiplied by the absolute transverse speed. On a line through zero convexity holds from nonnegativity. This also handles degenerate configurations.

**Sharp price.** Sort the vectors $b_n$ by angle with one additional closing vector $-\sum_n b_n$, omitting that vector if zero. Chain them in that order. This gives a convex polygon $Z_*$ up to translation, allowing collinear consecutive edges to merge. Indeed for any edge the signed distances of subsequent vertices from its line first increase and then decrease back to zero, by the circular order and closure. Hence the entire path lies on its left. A collinear chain yields a segment. Translate the result to contain zero. If the list is empty, take a single point. Then
$$
\boxed{\min_{Z\text{ satisfying }(1)} V(Z)
=V(Z_*)=\tfrac12\left(\sum_n\nu(b_n)+\nu\left(\sum_n b_n\right)\right).} \tag{10}
$$
Every qualifying boundary contains the required vectors as subsegments. Its remaining pieces sum to the closing vector and their total norm is at least its norm by the triangle inequality. The construction realizes that bound by [the polygon width identity](translation.md). Thus the *same* shape minimizes cost for every one of these norms. There are at most $\binom{|J|}{2}+1$ translated configurations, with one included in the empty case. With two noncollinear sites this gives exactly the segment of §4. If all sites are collinear with the origin no extra copy is necessary.

## 7 · What still requires testing?

* For a right triangle of unit legs, is the original six-pair price exactly $2.0784665967\ldots$ or strictly larger? It is at most $2\log3$ by sending the symbols separately. The transitive action of the permutations of the three symbols makes the uniform law optimal at both placements. Thus any saving over the full wire allowance $\sqrt2\log6$ for the one translation would give a strict lower bound on the original excess.
* Can (1) be weakened **for given reports**, retaining the exact value without requiring every support minimum to be convex? For example redundant and nested reports can already be cheaper to handle.
* Can the information exposed by deleting labels, as in [polygon.md](polygon.md), recover the residual in (7)? That would distinguish a failure of the initial equality from the separate-optimization effect in (9).

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=40
[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[tell]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L149-L174
[sandwich]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

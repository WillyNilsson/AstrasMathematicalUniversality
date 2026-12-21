# V88 · The cost of an unknown spread shape

INRADIUS-088. Hand proof. This computes a worst case in the [multilinear estimate](operator.md), also used with [squared entries](combined.md). It makes no claim that every extremizing shape actually arises in AAC spreading. We use natural logarithms and distinguish the entropy $\mathcal H$ of a distribution from the geometric price $H$.

**Result.** Replace every vertex of a placement by the entropy of what it sees. Draw a curve whose radius of curvature on that vertex's normal arc is that entropy, closing the curve with one straight edge. The radius of the largest disk inside the resulting body is exactly the entropy credit guaranteed against every choice of spread. A segment or a triangle always suffices for the worst spread. The [isosceles calculation](exponent.md) gives a sharp power law. [Independent motions](movable.md) use additional information about the geometric price.

## 1 · A plane identity

Write $g=g_\phi=(\cos\phi,\sin\phi)$, $Jg=(-\sin\phi,\cos\phi)$. Let $\mu$ be a nonnegative finite measure on the circle with $\int g\,d\mu=0$. We need only a piecewise constant density plus finitely many atoms. Form a closed curve by integrating $Jg\,d\mu$ in increasing circular order, filling an atom with a straight segment. Denote its convex hull by $K_\mu$. A point or segment is allowed. The curve has supporting normal $g_\phi$ at its point of angle $\phi$, since the projection on $g_\phi$ decreases on the next semicircle and increases on the remaining semicircle. Its support $h$ thus satisfies $h+h''=\mu$ as measures on angle space. In detail the supporting point $X$ gives $h=X\cdot g$ and $h'=X\cdot Jg$ between atoms, since the increments of $X$ are tangential. Differentiating gives the density, and each jump of $h'$ is the atom mass.

Use compact convex $D$ of width $W(D)=\frac12\int h_D(g)\,d\phi=1$. This means perimeter two for polygons and length one for segments. For a polygon the measure $\sigma_D=h_D+h_D''$ consists of its edge lengths at their outward normals, so $\int g\,d\sigma_D=0$ and its total mass is two. A segment has two opposite masses equal to its length. Circular integration by parts gives
$$
B(D,\mu):=\frac12\int h_D(g)\,d\mu
=\frac12\int h_{K_\mu}(g)\,d\sigma_D .
\tag{1}
$$
This follows by integrating on the finitely many smooth pieces with the derivative jumps included, or by smoothing one support function first. In particular $B$ is translation independent in both arguments.

Let $r(K)$ be the radius of a largest disk contained in $K$, and $R(K)$ that of a smallest disk containing $K$. Then
$$
\boxed{\quad\min_D B(D,\mu)=r(K_\mu),\qquad \max_D B(D,\mu)=R(K_\mu).\quad} \tag{2}
$$
For either disk, integrate the support inequality in (1). Linear terms integrate to zero. This bounds all polygonal $D$, hence all $D$ by approximation in uniform support distance, with rescaling to width one. To attain the bounds, observe
$$
 r(K)=\max_z\min_g(h_K(g)-z\cdot g),\qquad
 R(K)=\min_z\max_g(h_K(g)-z\cdot g).
$$
The extrema in $z$ exist by compactness after discarding large $|z|$. At an optimum the active normals have zero in their convex hull. Otherwise a direction strictly separating them from zero gives a small improving motion, by compactness also on the complement of a neighborhood of the active set. Select at most three active normals with positive weights adding to two and weighted sum zero. Two give a unit segment perpendicular to these normals. Three noncollinear ones are the edge normals of a triangle obtained by the same integration in angle order with edge lengths those weights. This produces equality in (1) in either case. Translate $D$ to include zero if desired.

We will also use a consequence for a closed polygonal path with some circular pieces. Its cost is half the integral of $h_D$ evaluated on the outward normal times arclength, using the clockwise rotation of the oriented tangent as normal. A straight shortcut costs at most the replaced part by subadditivity of the homogeneous support function. If the extreme points of a path occur in counterclockwise order, taking its convex hull by shortcuts thus gives a lower bound. Keeping the order is important for asymmetric $D$.

## 2 · The exact cost for arrays

Let $E_i$ be the outward normal arcs as in [operator §1](operator.md). For numbers $a_i\ge0$, let $a(g)=a_i$ on $E_i$, $v=\int a(g)g\,d\phi$. Write $\delta[u]$ for mass $|u|$ at $u/|u|$ and zero measure for $u=0$. Define
$$
\mu(a)=a(g)\,d\phi+\delta[-v],\qquad r(a)=r(K_{\mu(a)}).
$$
Given $D$ of width one and $e\in D$, the weights are $\theta_i=\frac12\int_{E_i}h_{D-e}(g)\,d\phi$. They add to one and
$$
\max_{e\in D}\sum_i\theta_i a_i
=\frac12\left(\int h_D(g)a(g)\,d\phi+h_D(-v)\right)
=B(D,\mu(a)).
\tag{3}
$$
In particular $r(a)$ is monotone in each $a_i$, homogeneous, and adding a common $c\ge0$ increases it by $c$. These facts follow directly from the weights and (2).

Let $A$ be a nonnegative nonzero finite array. On its positive support take a law $q$, with marginal $q_i$ at each site. Put $a_i(q)=\mathcal H(q_i)$, $\Phi(q)=\mathbb E_q\log A+\mathcal H(q)$. Then
$$
\boxed{\quad
\max_D\min_{e\in D}\log M_{\theta(D,e)}(A)
=\max_q \{\Phi(q)-r(a(q))\}.\quad} \tag{4}
$$
Indeed at fixed $\theta$, the log-sum formula followed by maximizing each $\mathbb E_q\log p_i$ over probability laws $p_i$ gives
$$
\log M_\theta(A)=\max_q \{\Phi(q)-\textstyle\sum_i\theta_i a_i(q)\}.
$$
One may take strictly positive $p_i$ and pass to suprema. This handles zero masses and the convention at exponent zero. The expression in braces is concave in $q$, since the entropy difference is a convex combination of conditional entropies. It is continuous and affine in $e$.

For clarity, the minimum over $e$ and maximum over $q$ interchange by compact convex minimax. An elementary proof takes any $t$ strictly below the minimum of the maxima. Finitely many laws $q_j$ suffice to have some value above $t$ at every $e$, by compactness. The compact convex image of $e$ in the vector of their values is disjoint from the closed box of vectors with all entries at most $t$. Strict separation gives nonnegative weights of sum one for which the weighted value is everywhere above $t$. The mixture of the $q_j$ does at least as well by concavity. Let $t$ increase. With the interchange, the result for fixed $D$ is $\max_q(\Phi(q)-B(D,\mu(a(q))))$. Now the two maxima commute. Use (2) and (3), noting that $r$ is Lipschitz in the maximum norm by the weights. This proves (4), including attainment by a segment or triangle. Different individual worst shapes give simultaneous upper bounds. The common shape in the actual comparison can give stricter joint bounds.

## 3 · When is a power norm always sufficient?

For a fixed allowed support $S$ and $1\le p\le\infty$ the following are equivalent.

* For every array $A\ge0$ on $S$ and every normalized $D$, $\min_e M_{\theta(D,e)}(A)\le\|A\|_p$.
* For every law $q$ on $S$, $r(a(q))\ge (1-1/p)\mathcal H(q)$.

For sufficiency apply (4) and the log-sum formula to $A^p$, or take the limit at infinity. For necessity use $A=q^{1/p}$ on the positive support of $q$ and zero elsewhere, with $A=1$ there for $p=\infty$. This has norm one. Evaluate (4) at $q$. Requiring every allowed entry to be positive gives the same conclusion by approximation.

**A sufficient condition for $p=2$.** With at least two exposed vertices, suppose any two distinct such vertices determine the entry. Then $a_i+a_j\ge\mathcal H(q)$ for every exposed pair. Some $e$ has all $\theta_i\le1/2$. In fact each arc is contained in a semicircle, and one can make the opposite semicircle weight at least $1/2$ by (2)–(3) applied to its indicator. Its curve is a half disk with inradius $1/2$. Thus none of the disjoint relatively open subsets of $D$ given by $\theta_i>1/2$ can be all of $D$, and they cannot cover the connected body. At the chosen $e$ the weighted entropy is at least half the total, by placing up to half the weight on each of the two smallest entropies.

**Checking opposite vertices alone fails.** On a regular hexagon let alternate sites read the same trit and the others the same independent bit. Opposite sites determine the entry. For the uniform law the density of curvature is $\log 2$ plus $\log(3/2)$ on three alternating arcs of length $\pi/3$. Its first moment vanishes. After subtracting the disk part, the unit version of this latter curve consists of three unit circular arcs centered on the vertices of an equilateral triangle of side one. Indeed their chords have length one and each center is the third vertex. By threefold symmetry an incenter is at the triangle center, and the inradius is $1-1/\sqrt3$. Hence
$$
r(a)=\log2+(1-1/\sqrt3)\log(3/2)<\tfrac12\log6.
$$
This defeats the original absolute-entry norm test at $p=2$. The actual tensor is a product of two shared labels, for which the arithmetic loss vanishes. This separates failure of one estimate from failure of the desired price comparison.

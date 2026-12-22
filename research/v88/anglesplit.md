# V88 · Dividing an interaction among the directions of a polygon

[Statement](twoletters.md) · [List identities](attachments.md) · [Identifying the density](recoverprofile.md) · [Second side](bothsides.md)

## 1 · An additive decomposition for each polygon

Use $R(X,Y)$ and $k$ from [attachments](attachments.md). For a regular even polygon $P$ centered at zero write $p$ for a vertex and $\Gamma_p$ for its closed normal arc. Use $P$ for its vertex set in sums of sets. Put $K_{p,t}=t(P-p)$. Only the convex hull of a set of direct readings matters. The hulls of $K_{p,t}$ increase with $t$. Define
$$
 I_p(X,Y)=\lim_{t\to\infty}R(X+K_{p,t},Y).
$$
The limit exists by nonnegativity and (2) of [attachments](attachments.md). We claim
$$
 R(X,Y)=\sum_{p\in P} I_p(X,Y).
\tag{1}
$$

To see this, start with the direct readings at $X+tP$, and attach one character test on $Y+tp$ for each vertex $p$. Their **joint** increment is exactly $R(X,Y)$ by extrusion of the list and of the direct readings alone. By diminishing returns the sum of the increments computed separately is at least this. After translation, the individual increments are $R(X+K_{p,t},Y)$.

Fix any $y\in Y$. The difference between the sum of individual increments and the joint one is at most that difference for direct readings at $y+tp$. Indeed order the vertices and apply the inequality for $I(J;K\mid\mathcal A)$ in [attachments §2](attachments.md) at each step, with $K$ all the preceding items. Each test is supplied by its direct reading. For direct readings the difference equals
$$
 k\int\left(\sum_p d_{p,t}(u)-\max_p d_{p,t}(u)\right)d\sigma(u),
\quad
 d_{p,t}(u)=\big[u\cdot y-h_X(u)+t(u\cdot p-h_P(u))\big]_+ .
$$
For almost every $u$ only the exposed vertex can have positive limiting $d_{p,t}$. All are uniformly bounded on the circle. Dominated convergence proves (1).

In particular, for **any** $y\in Y$ we have
$$
 0\le I_p(X,Y)\le k\int_{\Gamma_p}[u\cdot y-h_X(u)]_+\,d\sigma(u).
\tag{2}
$$

## 2 · Keep just one vertex of the old support

Suppose $x\in X$ maximizes $u\cdot x$ on $X$ for every $u$ of $\Gamma_p$. Then
$$
 I_p(X,Y)=I_p(\{x\},Y).
\tag{3}
$$
In fact the increase of the increment when replacing $X+K_{p,t}$ by $\{x\}+K_{p,t}$ is nonnegative. It is at most the corresponding increase of the increment of a direct reading at $y\in Y$ by the same interaction inequality. The latter increase tends to zero since the two integrals of the form (2) for the direct reading are now equal. If the maximizing point changes inside a cell we can ignore that cell at cost $O(\sigma(\Gamma_p))$ by (2), for fixed $X,Y$. For a fixed finite set the number of such cells stays bounded as the regular polygon is refined.

## 3 · One test at a point

Set $H_p(v)=I_p(\{0\},\{v\})$. This is convex in $v$, being a pointwise finite limit of convex functions. The subtracted seed width is zero for a singleton. From (2) we have $0\le H_p(v)\le k\int_{\Gamma_p}(u\cdot v)_+d\sigma$. Thus
$$
 H_p(v+d)-H_p(v)\le k\int_{\Gamma_p}(u\cdot d)_+\,d\sigma.
\tag{4}
$$
Indeed use convexity to bound the left hand side by $(H_p(v+t d)-H_p(v))/t$ for $t\ge1$, and use the upper bound as $t\to\infty$. Applying (4) also to $-d$ bounds the absolute difference by the integral of the absolute projection times $k$.

For a regular $N$-gon with $N$ even let $u_p$ be the central normal. Define a function for $u$ in the cell $\Gamma_p$, ignoring endpoints,
$$
 f_N(u,s)=H_p(s u_p)/\sigma(\Gamma_p),\qquad s\in\mathbb R.
$$
It is zero for $s\le0$, convex, nondecreasing and $k$-Lipschitz in $s$. For fixed $v$ and $u\in\Gamma_p$, (4) shows
$$
 \left|H_p(v)-\sigma(\Gamma_p) f_N(u,u\cdot v)\right|
 \le O(k\,\|v\|\,\sigma(\Gamma_p)/N).
\tag{5}
$$
For the estimate, the difference vector $v-(u\cdot v)u_p$ projects with absolute value at most $O(\|v\|/N)$ on **every** direction of the cell.

## 4 · A common subsequence, without assuming rotation invariance

Use a diagonal subsequence of regular polygons along which $f_N(\cdot,s)$ converges weak-star in $L^\infty(S^1)$ for every rational $s$. The bounds are uniform at each such $s$, and $L^1(S^1)$ is separable. The countable monotonicity, Lipschitz and rational convexity inequalities pass to the limit almost everywhere by testing against nonnegative functions. Outside one null set extend in $s$ by continuity to obtain $f_u(s)$ with the same bounds. For every bounded measurable $a(u)$ we then have
$$
 \lim_N\int f_N(u,a(u))\,d\sigma=\int f_u(a(u))\,d\sigma
\tag{6}
$$
along this subsequence, by uniform approximation with finite-valued rational functions. In particular we need no consistent choice of limits under subdivisions of the polygons.

Apply (1), (3), (5) and (6) with $Y=\{y\}$, discarding the bounded number of exceptional cells as in §2. Translation gives
$$
 R(X,\{y\})=\int f_u(u\cdot y-h_X(u))\,d\sigma(u).
\tag{7}
$$
With $X=\{0\}$ the left hand side is the two-site value $g(\|y\|)$, independent of direction. It remains to deduce that the **density** is independent of direction. Rotational symmetry of the two-site value alone does not justify replacing an individual price by its rotation average. The [next step](recoverprofile.md) uses the rate of decay at zero.

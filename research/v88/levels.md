# V88 · Reading the rank at every height

[Statement](alphabet.md) · [Diminishing returns and interpolation](readings.md) · [The independent case](oneletter.md)

Translate $a$ to zero. First suppose every score satisfies $0<t_i<c$. Our argument uses the steep comparison in [OpenAI's SAC Proposition 8.5][steep]. See also its [Proposition 11.11][forms] for linear forms on lifted variables in a rescaled limit system. Here the reports are integral columns on an actual finite alphabet at fixed rate. We compare **two independent sets** at every height and then shrink the arcs. No lattice of all probes or existence of meets is required.

## 1 · What is gained between two heights?

Fix $b$ as in [readings §2](readings.md), set $e=e_b$, $\Gamma=\Gamma_b$ and write
$$
 A_h(T)=h e+T K_b,\qquad
 L_h(\mathcal L)=\lim_{T\to\infty}R(A_h(T);\mathcal L).
$$
We take $h\ge0$. For $h<j$, the limit of the residual with the **union** $A_h(T)\cup A_j(T)$ is exactly $L_j$. It is at most $L_j$ by diminishing returns. Conversely, for each fixed $T$, that union lies in the convex hull of $A_j(T')$ for some sufficiently large $T'$. Indeed every vector in $A_h(T)-j e$ has strictly negative dot product with every normal in $\Gamma$, so is inside the tangent cone, as in [bothsides §1](bothsides.md). Free full copies and diminishing returns give the other bound.

Thus $L_h-L_j$ is a limit of interactions of the reports with the new full records, conditional on the old full records. It is nonnegative, at most $r\log p\,(j-h)$ by the cost of the new full records, and it increases on replacing the reports by stronger ones. The cost bound uses $W(A_h(T)\cup A_j(T))-W(A_h(T))=j-h$, since the hull of the union is the Minkowski sum with a segment. For a comparison of strengths, it suffices that for every sufficiently large $T$ the stronger list supplies the weaker one for free at $A_h(T)$, since by diminishing returns it does so in the union too. Apply the symmetric interaction inequality of [attachments §2](attachments.md). In particular $h\mapsto L_h$ is Lipschitz. It vanishes when $h$ is large enough that every report position lies strictly below the full record in all directions of the arc.

## 2 · Two greedy choices at a fixed height

For unit $u\in\Gamma$ put $n(u)=u/(u\cdot e)$. Let $d_i^-,d_i^+$ be the minimum and maximum on the arc of
$$
 d_i(u)=\left(\frac{n(u)\cdot y_i-h}{t_i}\right)_+ .
$$
Order the positive $d_i^-$ decreasingly, breaking ties arbitrarily. Keep a form if it lies outside the span of those kept before it. This gives a sublist of independent reports, hence a **lower** bound on $L_h-L_j$ by §1.

For the upper bound, fix $\eta>0$. Run the same greedy rule with $d_i^++\eta$, including the terms with $d_i^+=0$. Retain the selected forms but change their positions and scores to
$$
 ((h+c(d_i^++\eta))e,\ c).
\tag{1}
$$
This list supplies **all** the original reports with $A_h(T)$ for large $T$. To see this take a form $l_k$. It is a linear combination of retained forms $l_i$ with $d_i^+\ge d_k^+$, including itself if it was selected. Ignore zero forms. For each of these $i$ there is a point $w$ such that
$$
 y_k=(1-t_k/c)w+(t_k/c)(h+c(d_i^++\eta))e .
$$
For each $u\in\Gamma$,
$$
 (1-t_k/c)(n(u)\cdot w-h)
   =n(u)\cdot y_k-h-t_k(d_i^++\eta)\le -t_k\eta .
$$
Thus the full record at $w$ is available for large $T$. By [readings (4)](readings.md) the retained form can be read at $y_k$ with score $t_k$ for free. Obtain the desired linear combination there by integral maps. Do this for every $k$, retaining all old reports. Only finitely many points $w$ are needed. Any auxiliary readings can then be discarded. By §1 this proves an **upper** bound on $L_h-L_j$ using the independent list (1).

## 3 · Passing to thin layers

For $z$ with direction in $\Gamma$, put $v=z\cdot e>0$. For an independent fixed list of reports at $(y_i,t_i)$, [oneletter §2](oneletter.md) gives the right-hand rate of decrease at $h$ as
$$
 \int_{\arg z\in\Gamma} v\,
     \#\{i:z\cdot y_i-hv>t_i\}\,d\nu_p(z).
\tag{2}
$$
Indeed each difference quotient is bounded by $v$ and has this pointwise limit. For (1) the reports are chosen using $h$ and held fixed while $j$ decreases to $h$.

Greedy selection preserves the rank of every prefix. At each $z$ in the arc, the selected lower list has at least $\operatorname{rk}\{l_i:d_i^->1/v\}$ active reports, since this whole threshold prefix of the selected list is active. The upper list has exactly $\operatorname{rk}\{l_i:d_i^++\eta>1/v\}$ active. Let $\eta\downarrow0$. The finitely many levels $v=1/d_i^+$ for positive $d_i^+$ have measure zero by the marginal density. Thus at almost every $h$,
$$
 \int_{\arg z\in\Gamma} v\,\operatorname{rk}\{l_i:d_i^->1/v\}\,d\nu_p
 \ \le -L'_h(\mathcal L)\le\
 \int_{\arg z\in\Gamma} v\,\operatorname{rk}\{l_i:d_i^+>1/v\}\,d\nu_p .
\tag{3}
$$
The extrema on the arc depend continuously on $h$, so the bounds are measurable regardless of greedy tie choices.

## 4 · Removing the arcs

Integrate (3) from $h=0$ to a common large $H$. It suffices to take $H>2\max_i\|y_i\|$ for even regular polygons with at least four sides. The empty list is immediate. Absolute continuity gives $L_0$ in the middle. Sum over the arcs. By [readings (2)](readings.md) the middle sum is the actual price of $U_0$.

As the mesh tends to zero, $e$ tends to the unit direction of $z$, $v$ to $\|z\|$ and both threshold sets become
$$
 \{i:z\cdot y_i-t_i>h\|z\|\}
$$
except at finitely many $h$ for each $z\ne0$. Use the bound $r\|z\|$ on the finite height interval and dominated convergence. Thus the price equals
$$
 \int \int_0^\infty \operatorname{rk}\{l_i:z\cdot y_i-t_i>s\}\,ds\,d\nu_p(z).
$$
The inner integral is exactly the maximum weight of an independent sublist. Every independent sublist has at most the indicated count above every positive threshold. Running greedy in decreasing order of positive weights attains them all at once. This proves [alphabet (4)](alphabet.md).

For $0\le t_i\le c$ at endpoints, pass to finite extensions with available interior parameters converging to the requested ones. Extend the original price, retaining the original tensor at each step. [Readings (3)](readings.md) bounds the difference of the two prices by $(p-1)\sum_i|\Delta t_i|$, also a bound on the difference of the integrals. This proves the claimed formula for the original price. It also identifies all limits through available parameters.

[steep]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=84
[forms]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=111

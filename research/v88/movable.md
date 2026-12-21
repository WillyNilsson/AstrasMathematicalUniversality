# V88 · Moving the observers independently

MOTION-088. Hand argument. The geometry below applies to either global price of [V87](../v87/translation.md) with the stated symmetric-copy rule. For its application to finite places we use the hypotheses of [arithmetic](arithmetic.md) for the original mass or of [square](square.md) for the modified mass. It improves [the six-pair estimate](sixloss.md).

## 1 · Subgradients and the spread

Let $T$ at distinct sites $x_i$ have a finite sample presentation with a symmetry preserving all weights and partitions and acting transitively on the $R_i$ labels at each site. A group of such symmetries is meant, with transitivity separately on each alphabet. Put $a_i=\log R_i$. Assume $T\ne0$. Let $H$ be the homogeneous convex global log price, considered as a function of the whole placement $x$ for this fixed tensor. It is finite and continuous, by the movement bound. Choose any subgradient $d=(d_i)$, so
$$
 H(y)\ge H(x)+\sum_i d_i\cdot(y_i-x_i).
$$
Such a vector exists by support of a finite convex function. Homogeneity and translation invariance give $\sum_i d_i\cdot x_i=H(x)$ and $\sum_i d_i=0$. Define
$$
 b_i=\frac12\int_{E_i} g\,d\phi,\qquad
 u_i=d_i-a_i b_i,\qquad
 \mu_d=a(g)\,d\phi+\sum_i\delta[2u_i],
 \quad a|_{E_i}=a_i
 \tag{1}
$$
using the notation of [inradius](inradius.md). In particular $\int g\,d\mu_d=0$.

Let $l\downarrow0$ and let $Z_l$ be compact sets of width $l$ translated to contain zero. Suppose $D_l=l^{-1}\operatorname{conv}Z_l$ converge to $D$ in Hausdorff distance. Then
$$
\boxed{\quad\liminf_{l\downarrow0}
 \frac{H(T^{Z_l})-H(T)}l
 \ge B(D,\mu_d)
 =\frac12\int a(g)h_D(g)\,d\phi+\sum_i h_D(u_i).\quad} \tag{2}
$$
This strengthens the common-translation credit of [operator §3](operator.md) since $\sum_i h_D(u_i)\ge h_D(\sum_i u_i)$.

**Proof.** Choose $e_i\in l^{-1}Z_l$ maximizing $u_i\cdot e_i$ **separately**. These points are bounded by one since the diameter is at most the width in our normalization. Start with one copy per site at $y_i=x_i+l e_i$. Its cost is at least $H(T)+l\sum d_i\cdot e_i$. Add the copies at $x_i+Z_l$ in decreasing order of $a_i$, retaining the initial $y_i$ there. The group still preserves every partition after each addition. Use the [symmetric-copy lower bound][gain] with the previous union of sites as containing set. For $g\in E_j$ the final support is already attained by the time site $j$ has been copied. All support increments are nonnegative, so their weighted sum there is at least
$$
 a_j\left(x_j\cdot g+l h_{D_l}(g)-\max_i (x_i+l e_i)\cdot g\right).
$$
For each such $g$ outside the ties, the maximum uses $j$ for all sufficiently small $l$, uniformly in the chosen $e_i$. After division by $l$, replacing the maximum by $(x_j+l e_j)\cdot g$ makes a bounded error tending to zero almost everywhere. Integrate and use dominated convergence. The resulting linear terms in $e_i$ combine into $\sum_i u_i\cdot e_i=\sum_i h_{D_l}(u_i)$. This proves (2). The proof applies along any sequence. If $e_i$ were constrained to agree, the last sum would collapse to the single support evaluation in (3) of [inradius](inradius.md).

## 2 · Two constraints from copying

First, if one site knows a full label of log cardinality $b$ and every other label is a function of it, then $R(K_{\mu_d})\le b$. Indeed a common spread costs at most $bW(Z)$ extra by splitting the placement of the repeated slots into its original positions and the pure displacement positions. At the latter each displacement sees the complete label. Use joint subadditivity as in [V87 (7)](../v87/finite.md), first on finite sets and then by supremum. Apply (2) to $Z=lD$ for each normalized $D$ and take the maximum in [inradius (2)](inradius.md). This constrains the price itself, independently of local arithmetic comparisons.

Second, suppose a site at $0$ already knows the symbol at $x_i\ne0$. For every vector $v$,
$$
\boxed{\quad u_i\cdot v\le\frac{a_i}2
\int_{\{g\cdot x_i>0\}\setminus E_i}(g\cdot v)_+\,d\phi .\quad} \tag{3}
$$
Tell that symbol also at $x_i+t v$, $t>0$. Starting from the original placement, the upper cost of the new copy is at most $a_i$ times the width increase from $[0,x_i]$ to $\operatorname{conv}\{0,x_i,x_i+t v\}$, by the [ordinary copying rule][copy]. The limit after division by $t$ is $\frac{a_i}2\int_{g\cdot x_i>0}(g\cdot v)_+\,d\phi$. Instead start with the site moved to $x_i+t v$. Its price is at least $H(T)+t d_i\cdot v$. Add back the old site $x_i$ by [symmetric copying][gain]. The additional lower cost per $t$ tends to $\frac{a_i}2\int_{E_i}(-g\cdot v)_+\,d\phi$, using all occupied sites for the previous containing set. These are the same final tensor. Both limits follow by taking the differences of supports, bounded after division by $t$ by $\|v\|$, and ignoring ties. Subtract and use $s_+-(-s)_+=s$ on $E_i$ to get (3). No derivative of the price was assumed to exist.

## 3 · Passing to the same arithmetic laws

In the [original](operator.md) or [modified](combined.md) simultaneous comparison write $j=1$ or $2$ respectively. For every transitive integral array as in §1 one can include, for every subgradient,
$$
\sum_{v\nmid\infty} n_v(H(T)-\mathbb E P(T))
\ \le\ \lambda h_{j,\infty}(T)-\frac{\lambda}{j} B(D,\mu_d).
\tag{4}
$$
Here $h_{j,\infty}(T)=\sum_{w\mid\infty}n_w\log\|T\|_{j,w}$. The normalized $D$ in (4) is the same one as in the multilinear comparison for that mass. Thus the guaranteed credit includes $r(K_{\mu_d})$. Selecting a different subgradient for a different test is allowed.

To check the order of quantifiers, take $J$ increasing through finite sets of primes of the field with $s=\sum_{v\in J}n_v\to\infty$. At each $J$ take the common $Z$ of width $l=\lambda/(js)$, as in [arithmetic (3)](arithmetic.md) or [square (1)](square.md). Before passing to a limit impose for each transitive test the **exact** charge
$$
 \lambda h_{j,\infty}(T)-s(H(T^Z)-H(T)).
$$
The product and separation proof of [operator §4](operator.md) applies to these alongside all its other tests. For these additional tests use whole powers and no type block, so the exact charge adds on the product by additivity of spread prices and the archimedean norms. Normalize the shapes, keep a convergent subnet alongside the laws, and apply (2) to bound the limsup of the charges. The bounded error proof of (2) is uniform by the measure of the directions with original support gap at most $2l$, so also works for subnets. Nonnegativity on integral inputs lets us pass first for fixed finite subsums on the left. The inequalities in (4) are closed for fixed $d$ and continuous in $D$, so passage up the field tower and to all scales is as in [arithmetic §7](arithmetic.md). The same subgradient works on a ray of positive dilations. This obtains all inequalities jointly in each construction of the laws. It does not assert that every family of laws from another proof satisfies them.

[gain]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L191-L240
[copy]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L149-L174

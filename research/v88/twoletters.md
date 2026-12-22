# V88 · The entire local price of a character table on two sets of sites

**Status.** Hand theorem for review. Starting from a single finite-place price before domination, we derive a formula using only the two-site matrix data and the spatial separation profile. We use [OpenAI's mixing and probe arguments][sac] and a version of [zonotope extrusion][atg]. A directional inversion step adapted from SAC Lemma 7.13 is needed because the individual price is not assumed to be rotation invariant.

[Submodularity](attachments.md) · [Localizing by direction](anglesplit.md) · [Recovering the profile](recoverprofile.md) · [Applying it to both sides](bothsides.md) · [Exterior powers](exteriorbridge.md) · [Controls and review](profilechecks.md)

## 1 · Inputs

Fix a number field with a nontrivial finite place $v$ over $p$, normalized as in [localorbit](localorbit.md). Fix $\lambda>0$ and any one whole-plane log price $P$ with the finite-place algebraic rules in that note, **before** imposing any global upper bound, optimality or probability law. In particular it has the scalar rule $\lambda\log|\cdot|_v$, integral point monotonicity and the prescribed direct sums. Use natural logs. Joint convexity, translation invariance and movement are as in [primegap §2](primegap.md). For finite nonempty position lists $X,Y$ and finite abelian groups $G,H$, let $B:G\times H\to K^\times$ be a bicharacter. Consider
$$
 T_B(X,Y)=\sum_{x\in G,\ y\in H} B(x,y)[x]_X[y]_Y ,
$$
where $[x]_X$ means a standard basis copy of $x$ at every point of $X$. Repetitions and overlapping positions are allowed. A single conditional value $y$ is copied on the **whole** of $Y$. Giving each point of $Y$ an independent symbol is a different tensor.

Write $u=(\cos\theta,\sin\theta)$, $d\sigma=d\theta/2$, and
$$
 h_X(u)=\max_{x\in X}u\cdot x,\qquad
 W(X)=\int h_X\,d\sigma,\qquad
 a_{XY}(u)=\left(\min_{y\in Y}u\cdot y-h_X(u)\right)_+.
$$
This width is half perimeter. The separation is oriented, with $Y$ above $X$. A segment of length one has width one.

Take the nonzero invariant factors $s_i$ of the matrix $(B(x,y))$ over the local valuation ring and set $\ell_i=-\lambda\log|s_i|_v$. For $d>0$ define
$$
 g(d)=d\log\sum_i e^{-\ell_i/d},\qquad g(0)=0.
$$
All $\ell_i$ are nonnegative and at least one is zero. This is the actual two-point price by integral Smith reduction and the direct sum rule. Define $f(0)=0$ and for $s>0$
$$
 f(s)=\frac{2}{\pi}\frac{d}{ds}
       \int_0^s\frac{r\,g(r)}{\sqrt{s^2-r^2}}\,dr .
\tag{1}
$$

## 2 · Result

For every price as above,
$$
 \boxed{P(T_B(X,Y))= W(X)\log|G|+W(Y)\log|H|
           +\int_{S^1} f(a_{XY}(u))\,d\sigma(u).}
\tag{2}
$$
In particular all individual prices at the same place and rate agree here. On a given field the answer for this input is the same at all places over the same rational prime by the primary decomposition below. A nontrivial valuation gives a nonlinear profile. The formula includes the crossing case, where both convex hulls meet and the angular term vanishes. For a trivial valuation use $f(s)=s\log\operatorname{rank} B$ by [the ordinary cut formula](stabilizer.md).

In the binary case $B(x,y)=(-1)^{xy}$ and $v\mid2$, put $a=\lambda\log 2$. Then $g(d)=d\log(1+e^{-a/d})$. Let $Z$ be the isotropic random vector of [ATG Theorem B.1][logistic], whose projection onto every unit vector has the standard logistic distribution. The **whole extra term** in (2) is
$$
 \mathbb E\left(\min_{y\in Y}Z\cdot y-\max_{x\in X}Z\cdot x-a\right)_+ .
\tag{3}
$$
Thus the same random vector that occurs for scores on exterior powers in ordinary tensor geometry gives a finite-place interaction on repeated labels. Here it is derived from the matrix and the spatial laws. This comparison does not imply equality of entire global or local witnesses.

## 3 · Reductions

Split off the kernels on either side by choosing sections of the quotients. The two unused labels give the corresponding independent shared-label prices. On the quotients the pairing is perfect, with equal orders and dual groups. In the matrix, the repeated rows or columns are removable by integral additions, leaving exactly the nonzero Smith factors of the quotient matrix. Primary factors of the perfect pairing are independent products. Their two-site log prices add, and the transform (1) is linear.

For prime-to-$p$ alphabets of common order $q$, Fourier inversion is integral in both directions. The geometric value on every placement is the local value by [primegap](primegap.md), with the ordinary rank gain $q$ exactly on cuts separating the two full supports. Equivalently the extra term is $\log q\int a_{XY}\,d\sigma$. This agrees with (1) for $g(r)=r\log q$. At a fixed prime the perfect pairing is determined up to permutations by the group. Invariant factors can be computed on cyclic factors using a primitive root of each cyclic order. Its choice only permutes rows, and changing the place permutes the corresponding roots by a cyclotomic automorphism. This gives the asserted independence over a rational prime.

It remains to handle a perfect pairing on $p$-groups of common order $q>1$. The matrix reduces to the all-ones matrix of rank one. Thus $\ell_1=0$ and $\ell_i>0$ for $i>1$. In particular $g(r)/r$ decays exponentially in $1/r$ at zero. This fact will remove a possible angular ambiguity in [the inversion](recoverprofile.md). The case of a one-letter group is immediate.

[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=99
[logistic]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97

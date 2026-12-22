# V88 · Linear symmetric coefficients with arbitrary bad reduction

[Result and notation](calculus.md) · [Threshold](pricedbasis.md) · [Dyadic conversion](bothstatistics.md)

## 1 · Statement

Use [OpenAI ERH §§7.1–7.5][erh] without labels, markers or phase. Fix coordinate rows $Y_i$ at $B_i(z)=\sigma_i+x_i\cdot z$ and taps $L_j(Y)=\sum_i c_{ji}Y_i$ at $A_j(z)=b_j+a_j\cdot z$. The entry in each copy is
$$
 [Y^d]\prod_j L_j(Y)^{m_j}.
$$
In $n$ copies keep the complete words of exponents with prescribed totals $D_i,M_j$ at each leg. Their score is $\sum_j b_j M_j-\sum_i\sigma_i D_i$. Let $R$ be the supremum of price plus score divided by $n$ over all these nonzero sectors and all $n\ge1$. This equals ERH Definition 7.1 by repetition of any fixed sector since we have no marker.

Include the coordinate rows and the tapped forms as vectors in (1) of [the common formula](calculus.md), using their positive pairs. Then, for the isotropic measure $\nu$ on the punctured plane having unit projection tails $\nu\{z:e\cdot z>t\}=1/(e^t-1)$ for $t>0$,
$$
 R=\int\left(f(z)-\sum_i B_i(z)\right)d\nu(z).
 \tag{1}
$$
This is finite **if and only if** every nonzero $c_{ji}$ satisfies
$$
 b_j\le\sigma_i+\alpha(c_{ji}),\qquad
 b_j=\sigma_i+\alpha(c_{ji})\ \Longrightarrow\ a_j=x_i .
 \tag{2}
$$
For a chart in a general list with row basis $B$, express all other vectors in $B$. Each new minor determinant is divided by $\det B$ in changing frames. Thus the integrand in original notation is $f-f_B$.

## 2 · Integral coefficients with strict unadjusted gaps

First take integral coefficients with $b_j<\sigma_i$ for each nonzero coefficient. For total tap degree $d$ the total row degree is $d$ also. Expansion into monomials gives a score at most $-\delta d$ with $\delta>0$ fixed. Integral entries have nonpositive scalar price. Moving each leg back from a common point adds at most a constant times $\log\binom{n+d}{n}$, hence $O(n\log(2+d/n))$. This proves finiteness, and continuity on this open domain follows by convexity. The integrand vanishes locally uniformly near zero by determinant expansion along used row coordinates. Its growth at infinity is at most linear. The integral is therefore continuous there too.

We use ERH Lemmas 7.2, 7.4 and 7.6 for integral operations. The cost of the old rows is included with its **negative** sign. Duplicating a tap, tapping a row at its own pair and taking sums at a common pair are free. The first uses addition of requested degrees, the second shifts a coefficient index and the last uses integral binomial expansion with polynomially many choices of totals. The downward hull follows by convexity as in [the threshold argument](pricedbasis.md). For any $\gamma\ne0$, replacing a tap by $\gamma L$ shifts its intercept by $\alpha(\gamma)$ at no net cost, since a sector scales by $\gamma^{M}$. This is an equality on each sector, including when $\gamma$ is a nonunit or a denominator. For an extra copy first duplicate then rescale. The restriction that sum maps be integral is unchanged.

With one row and all taps equal to that row, every nonzero coefficient is one. The two bounding homogeneous geometries of [the slope argument §2](primegap.md) give the same answer by ordinary ERH Theorem 7.8, in the original and the residue fields. This proves (1) in this case. Independent such systems add by products.

## 3 · Extrusion for an individual local price

Fix an affine $D$ with $D(0)<0$. Add taps of every old form **including the coordinate rows** at its pair translated by $tD$, retaining all old pairs. Write $F(t)$ for the pressure for $t\ge0$. This is convex and $F(0)=R$. At integer $n$ it includes all layers $0,\ldots,n$ for free by interpolation. With
$$
 d_*=r\int D_+\,d\nu
$$
we have $nd_*\le F(n)\le U+nd_*$ for $n\ge1$. For the lower bound keep only the translated coordinate taps and rows. For the upper bound apply the large-scale ordinary geometry to the integral array and ERH Theorem 7.8 over $K$. All nontrivial translated taps satisfy the required strictness. In the ordinary calculation each basis can use the best translate of each form, giving the stated slope with a finite constant $U$.

As in ERH Lemma 7.9, $F(n+1)-F(n)\le F(1)-F(0)$. For clarity, in Lemma 7.6 take the preceding layer as a model with fresh variables at its translated coordinate pairs. Its forms are the old linear taps at their translated pairs. All of these, including the coordinate signals, are available there in the actual context. The new taps in the model are exactly copies of the list a further $D$ away. The model pressures are translates of $F(0),F(1)$, finite, with translated scores canceling by degree balance. This uses integral coefficients. The local proof of Lemma 7.6 translates the independent variables, restores the old forms and then fixes their total degree to keep only the new constant terms. None of these operations inverts a nonunit.

The [convexity argument](lean/V88/Extrusion.lean) now gives $F(1)-F(0)=d_*$. The same increase occurs on the right of (1). This works successively for any finite sum of such positive parts, since the enlarged systems preserve integral coefficients and strict gaps.

## 4 · From the pivot to equality

Insert a form $u$ at $A$ and form $g,Z$ as in [the threshold argument](pricedbasis.md). The pressure difference is unchanged by the common extrusion, while the enlarged old system supplies $u$ on $Z+g$. For generic intercepts this is affine near zero and $g(0)>A(0)$ by the coordinate representation. Use its affine piece at zero as the row pair in a one-variable model. The other essential pieces are old taps of that variable, and the new taps are the pieces of $Z+A$. They all have strictly lower intercepts. In ERH Lemma 7.6 the supplied signal is the original integral $u$ and the model taps have coefficient one. This bounds the increase from above by the difference of the one-row answers,
$$
 \int(\max(Z+g,Z+A)-(Z+g))\,d\nu=\int(A-g)_+\,d\nu .
$$
The pivot lemma identifies this with the increase of (1). Continuity removes the genericity restriction.

Start from the coordinate rows alone and insert the taps. Then for each $L_j$ insert, for each used $i$, a tap of $Y_i$ at $A_j-\alpha(c_{ji})$. These taps have strict gaps and make $L_j$ redundant, both as a supplied signal and by determinant expansion. The final independent coordinate systems give equality. The integral minus the pressure is nondecreasing from zero to zero, proving (1).

## 5 · Intrinsic gaps, including the boundary

If $b_j<\sigma_i+\alpha(c_{ji})$ whenever $c_{ji}\ne0$, pass if needed to a finite Galois extension at a chosen place, extending $P$ by [local extension](localorbit.md). One may realize arbitrarily fine valuation steps this way by adjoining roots of a uniformizer and taking a Galois closure. Replace
$$
 \sigma_i'=\sigma_i+\alpha(\rho_i),\quad b_j'=b_j+\alpha(\gamma_j),\quad
 c_{ji}'=\gamma_j c_{ji}/\rho_i .
$$
Each sector is multiplied by $\prod_j\gamma_j^{M_j}/\prod_i\rho_i^{D_i}$, canceling the score change. Each determinant excess over the row basis is likewise unchanged. Choose $\sigma_i'$ just above zero and $b_j'$ just below zero with all differences smaller than the minimum original slack. Then all $c_{ji}'$ are integral and all raw inequalities strict. This proves the intrinsic strict case.

For weak inequalities decrease all $b_j$ by $\epsilon>0$ and let $\epsilon\downarrow0$. Suprema of rates commute with this increasing limit, and monotone convergence applies on the integral side. Each basis excess is bounded above by a sum of single-coordinate excesses $A_j-B_i-\alpha(c_{ji})$ from one determinant term. Under (2) all such terms are nonpositive near zero, so the integral is finite. If equality holds with different positions, the corresponding single replacement gives a positive part of a nonzero linear function at zero, with infinite integral by the projection tail. Finally any strict violation makes the integral infinite near zero and the price infinite already by taking arbitrarily high powers using just that coefficient. This proves both directions, including ties.

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=45

# V88 · Two integer boxes and one height of minors

[Geometric application](matrixread.md) · [Sharp coefficient](matrixsharp.md) · [Checks](matrixreadchecks.md)

This is a hand proof using elementary lattice volume. The bound also covers rectangular outputs, unequal coordinate sizes and zero rank. We make no priority claim for the lattice estimate.

## 1 · Statement

For a list $\beta$ of positive integers put $B_\beta=\prod_j\{0,\ldots,\beta_j-1\}$. Let $M$ be an $m$ by $n$ integer matrix of rational rank $k$, $\beta$ of length $n$, $\gamma$ of length $m$. Let $g$ be the positive gcd of its $k$ by $k$ minors. Then
$$
 \boxed{\quad
 |M B_\beta|\ |M^\top B_\gamma|
 \ \le\
 \sum_{\substack{|I|=k\\|J|=k}}
   \frac{|\det M_{I,J}|}{g}
   \prod_{i\in I}\gamma_i\prod_{j\in J}\beta_j .\quad} \tag{32}
$$
The left side counts distinct images, with no multiplicity. For $k=0$ both sides equal 1 by the empty determinant convention. Taking square matrices with both maps injective on the equal boxes of side $b+1$ gives the left part of (31).

## 2 · Two integer lattices

Take $k>0$. Choose a nonsingular $k$ by $k$ minor $P=M_{I_0,J_0}$. Set $X=P^{-1}M_{I_0,*}$, $Y=M_{*,J_0}P^{-1}$. Then $M=YPX$ since the selected columns span and the selected rows determine their coefficients. Both $X$ and $Y^\top$ contain the identity columns.

Use the lattices $\Lambda_X=X\mathbb Z^n$ and $\Lambda_Y=Y^\top\mathbb Z^m$ in $\mathbb R^k$. Each contains $\mathbb Z^k$ and is contained in $d^{-1}\mathbb Z^k$ for a common denominator $d$. Take basis matrices $A_X,A_Y$ with columns generating the respective lattices. The two indices over $\mathbb Z^k$ are $d_X=1/|\det A_X|$ and $d_Y=1/|\det A_Y|$ by the lattice determinant formula. Now
$$
 M=V^\top C U,\qquad
 U=A_X^{-1}X,\qquad V=A_Y^{-1}Y^\top,\qquad
 C=A_Y^\top P A_X.
$$
Both $U,V$ are integral and their columns generate $\mathbb Z^k$. The matrix $C$ is integral because every entry pairs two integer linear combinations of columns under the bilinear pairing defined by $P$, and $YPX=M$ is integral.

The two surjections $U,V$ have integral right inverses, obtained by lifting the standard basis vectors. Consequently the gcd of their maximal minors is one, by Cauchy–Binet applied to each matrix times its right inverse. The $k$ by $k$ minors of $M$ are exactly the products $\det V_I\det C\det U_J$, indexed by $I,J$ independently. Thus
$$
 g=|\det C|=\frac{|\det P|}{d_Xd_Y}. \tag{33}
$$
In particular the gcd is counted just once.

## 3 · Counting image points by volume

The number of images under $M$ is $|X B_\beta|$, as $YP$ is injective. For a fixed coset of $\mathbb Z^k$ in $\Lambda_X$, place a translate of $[0,1)^k$ at each distinct image in that coset. The boxes are disjoint, and all lie in $X\prod_j[0,\beta_j]$ because $X$ contains the identity columns. The volume is
$$
 \operatorname{vol}_k\left(X\prod_j[0,\beta_j]\right)
 =\sum_{|J|=k}|\det X_J|\prod_{j\in J}\beta_j .
$$
For completeness this formula follows by adding the generating segments one at a time. Adding $[0,v]$ to a compact convex set increases volume by $\|v\|$ times the $(k-1)$-volume of its orthogonal projection onto $v^\perp$, by integrating the lengths of its parallel slices. A zero segment contributes zero. Induction on the number of segments and dimension gives exactly the new determinants containing $v$, by expanding along $v/\|v\|$. The one-dimensional base case is addition of lengths and the empty sum of segments is a point.

Multiply the volume by $d_X$ to bound $|MB_\beta|$. Apply the same proof with $Y^\top$ to the other box, multiply the two bounds and use (33) together with $\det M_{I,J}=\det Y_I\det P\det X_J$. This proves (32).

## 4 · Where the absolute values enter

Let $\xi$ be the vector of all maximal minors. The logarithm of the central expression in (31) is exactly
$$
 \log\|\xi\|_1+\sum_{p\ \mathrm{prime}}\log\|\xi\|_{p,\infty}
 =\log\|\xi\|_1-\log g,\qquad |p|_p=p^{-1}.
$$
Each finite summand is the negative of the $p$-valuation of $g$ times $\log p$. If $k_p=\operatorname{rank}_{\mathbb F_p}(M\bmod p)$, then $v_p(g)\ge k-k_p$ by Smith normal form. Thus (31) in particular implies
$$
 2(r-k)\log(b+1)+\sum_p(k-k_p)\log p
 \le\log{r\choose k}+k\log(BH)
$$
when $BH>0$ and $M$ is the chosen square of size $r$ and rank $k$. The exact term $\log g$ retains higher powers as well. This is a classical height on the line of maximal minors. It is not a construction of compatible tensor prices or a claim that two arithmetic laws have the same local values.

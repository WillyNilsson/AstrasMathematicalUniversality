# V87 · A missing measurement in five dimensions

PROBE-087. Proof draft with exact checks in [geometry87.py](../../diagnostics/geometry87.py). This is a finite-dimensional test for [the question about charges](charges.md), with the ordinary Euclidean norm on the list of relative elementary divisors. No identification of these examples with points in the abstract AAC model is assumed.

**Result.** Two weighted flags over the rationals give two rays at every place. Even with their two directed charge profiles at every finite prime, the heights of the individual flag steps, and the full geometry at the real place, one cannot in general reconstruct their distance at an intermediate depth. The ambiguity survives rescaling. A single further **fixed rational line** resolves the family below. There is also a finite recovery rule for arbitrary pairs of split flags.

## 1 · How to read the calculation

At a prime $p$ use $\nu(p)=1$ and $\nu(0)=+\infty$. Let $w_1\ge\cdots\ge w_n$, $W_k=w_1+\cdots+w_k$, $w(I)=\sum_{i\in I}w_i$. Use the standard basis with weights $-w$ for $x$ and the columns of $M\in\mathrm{GL}_n(\mathbb Z)$ with weights $w$ for $y$. At integral times $s,t\ge0$ the two lattices have basis matrices $\operatorname{diag}(p^{s w_i})$ and $M\operatorname{diag}(p^{-t w_j})$ for integral weights. Use additive valuation units throughout the local calculation.

Write $S_0=0$ and $S_k$ for the sum of the $k$ largest **negatives** of the Smith exponents of the relative matrix. The determinantal divisor formula gives
$$
S_k=\max_{|I|=|J|=k}\{s\,w(I)+t\,w(J)-\nu(\det M_{I,J})\}
=(s+t)W_k-L_k.
\tag{1}
$$
Indeed left and right multiplication by invertible integral matrices preserve the fractional ideal of $k$-minors, by Cauchy–Binet in both directions. Compute that ideal on a diagonal matrix. In particular $L_0=L_n=0$. Define
$$
D(s,t)^2=\sum_{k=1}^n(S_k-S_{k-1})^2.
\tag{2}
$$
These are the conventions for the extended building of $\mathrm{GL}_n$. One can equivalently use (1)–(2) as elementary formulas. Rational parameters work by clearing denominators in a totally ramified extension and dividing valuations by the ramification index. Real parameters follow by continuity, or directly from the finite maxima. The statements about distances need only (1)–(2).

Suppose all $L_k$ are bounded, as happens if the leading principal minors are nonzero. Put $c^2=\sum_i w_i^2>0$. Both rays have speed $c$. The charge $B(y,sx)$ in the sign convention of [the comparison](charges.md) is $-\lim_{t\to\infty} c(D(s,t)-ct)$. Define the excess $f_x(s)=c^2s+B(y,sx)$ and analogously $f_y(t)$. Expanding (2) and summing by parts gives
$$
D^2=c^2(s+t)^2-2(s+t)\sum_{k<n}(w_k-w_{k+1})L_k
+\sum_{k=1}^n(L_k-L_{k-1})^2 .
\tag{3}
$$
Hence $f_x(s)=\sum_{k<n}(w_k-w_{k+1})L_k(s,\infty)$ and there is a reversed formula for $f_y$. Existence of the indicated limits follows from (1), a finite minimum of affine functions with nonnegative slopes for $L_k$. At the same time (3) explains the possible loss of information. **The reading skips indices with a repeated weight. The distance still uses them.**

## 2 · An explicit family

Fix $p=5$, $m\ge1$, $0\le j\le m$ integral and put
$$
C=5^{2m},\qquad A+iB=5^{2m-j}(-3+4i)^j,\qquad d=2m-j.
$$
Here $A,B$ are integers. The letter $B$ without arguments in this example is a matrix entry. We have $A^2+B^2=C^2$ and $\nu_5(A)=d\le\nu_5(B)$. For the valuation note that $(-3+4i)^2\equiv4(-3+4i)\pmod5$, and handle $j=0$ directly.

Take $w=(1,0,0,0,-1)$ and the matrix
$$
M=\begin{pmatrix}
C&A&B&C&1\\
1&0&0&0&0\\
0&1&0&0&0\\
0&0&1&0&0\\
0&0&0&1&0
\end{pmatrix}.
$$
Its determinant is one. The two proper nontrivial subspaces of $y$ are the line spanned by $v=(C,1,0,0,0)$ and the hyperplane with normal $n=(-1,C,A,B,C)$. Both representatives are primitive. Their squared Euclidean Plücker norms are $1+C^2$ and $1+3C^2$. The corresponding heights are half the natural logs of these numbers. The steps for $x$ are coordinate spaces of height zero. Rotation in coordinates three and four sends $(A,B)$ to $(C,0)$ while fixing $x$ and the line of $y$. This is an orthogonal identification of the **whole pair of real flags** preserving the basepoint. It gives identical distances and readings in the real symmetric space. The rotation need not be integral at 5.

At any finite prime other than 5 the leading minors are units, giving $L_k=0$. At 5 the full answer is
$$
\begin{aligned}
L_1&=\min(s,2t,2m),\\
L_2=L_3&=\min(s,t,d),\\
L_4&=\min(2s,t,2m).
\end{aligned}
\tag{4}
$$
Here are details. Every nonzero minor either uses only the bottom four rows and is a signed unit, or uses the first row and equals up to sign the one entry left after matching the other rows to their columns. For $k<5$ every $W_k=1$. For $k=1$ the candidates for the minimum are $2m,s,t+d,2t$ up to domination. Since $d\ge m$, the third is redundant. For $k=4$ the candidates are $2m,2s,s+d,t$. This also follows by taking complementary entries of $M^{-1}$.

For $k=2,3$ the rows of weight one contain row 1 and omit row 5. The columns of weight one contain column 1 and omit column 5. Minors from these choices have minimum valuation $d$, as one can leave column 2 unmatched. All other choices pay at least $s$ or $t$. To attain $s$ use the bottom rows matching columns $1,\ldots,k$. To attain $t$ use rows $1,\ldots,k$ and columns $1,\ldots,k-1,5$. This proves (4) for all real times.

In either direction the excess is therefore
$$
f(u)=\min(u,2m)+2\min(u,m).
\tag{5}
$$
The values on each individual ray follow from speed. Homogeneity in the direction gives the entire charge table restricted to the two rays. Also their generic inner product is $-2$ because the flags are opposite, as the nonvanishing leading minors show. Formula (3) gives the same generic limit. At $s=t=2m$ the **five** relative coordinates are
$$
(2m,j,0,-j,-2m),\qquad D(2m,2m)^2=8m^2+2j^2.
\tag{6}
$$
For $m=1$ compare the first rows $(25,25,0,25,1)$ and $(25,-15,20,25,1)$. Their squared distances are **8 and 10**. In the second case the two extra coordinates cancel in the total but contribute two units to the sum of squares.

Take $m\to\infty$ with $j/m\to\theta\in[0,1]$, multiply the times by $m$ and divide distances, excesses and heights by $m$. At 5 the rescaled (4) has $d/m\to2-\theta$. The common rescaled (5) is independent of $m$ and the squared distance at rescaled time 2 ranges over $[8,10]$. Each nonzero flag height divided by $m$ tends to $2\log 5$. At the real place the two configurations are already isometric for each $m$. One can take $m=k!$ here. The ambiguity therefore persists in a scaled limit with finite normalized heights.

In fact the scalar product bound for references on these two rays is asymptotically saturated by the prime 5 alone. The total step height is $\frac12\log((1+C^2)(1+3C^2))=4m\log 5+O(1)$ and the largest excess at 5 is $4m$. On the generic line spanned by the two opposite directions any two opposite inputs of magnitudes $\alpha,\beta$ in units of $x,y$ give a gain equal to $\min(\alpha,\beta)$ times the excess of the reference. For inputs of the same sign it vanishes. This checks the restricted product bound. No claim about a product inequality for arbitrary reference arrays is required here.


## 3 · One extra question, then a general recovery rule

Use the **same** additional direction $z$ in every member, the line of $e_3$ with weight $+1$ and weight zero on the quotient. In the basis for $y$, $M^{-1}e_3=(0,1,0,0,-A)$. Consequently
$$
B(z,ty)=-\max(0,t-d),\qquad -B(z,2m\,y)=j.
\tag{7}
$$
In particular the distance squared in (6) is the baseline $8m^2$ plus twice the square of this single reading. The restriction on the directions in §2 matters.

Here is a general proof and inversion. For any unimodular $M$ and any $k$-subset $I$ use $z_I$ of weight $+1$ on the $I$-coordinate plane of $x$'s basis and zero on the quotient. Then
$$
-B(z_I,ty)=\max_{|J|=k}\{-t\,w(J)-\nu(\det (M^{-1})_{J,I})\}.
\tag{8}
$$
In the relative matrix from $ty$ to $r z_I$ exactly those $k$ columns carry the exponent $-r$. For sufficiently large $r$, the first $k$ relative coordinates are $r+O(1)$ and the rest $O(1)$. This follows by maximizing the slopes of each minor size, since any subset of the columns is independent. The sum of the first $k$ is $kr$ plus the right side of (8). When taking the square root in (2), multiplication by the speed $\sqrt k$ yields exactly that constant for the Busemann function. This proves (8) including the sign.

Now use complements, or reverse the relative matrix in (1). Inversion negates and reverses the relative coordinates, so the top $k$ of the inverse sum to $S_{n-k}-S_n$. Taking its minors gives
$$
\boxed{\quad S_{n-k}(s,t)=S_n(s,t)+
\max_{|I|=k}\{-s\,w(I)-B(z_I,ty)\}.\quad}
\tag{9}
$$
Here $S_n=(s+t)\sum_i w_i$. In particular no asymptotic passage in the *reference* $t$ is needed. The probes depend on $x$'s basis alone. At a fixed $t$, at most $2^n-2$ such values determine **all** $s$ by (9) and (2). The rule also works for distinct weight lists on the two flags by using the corresponding weights in each term. It makes no assertion about the minimum number of probes. Equivalently one can take the probes on $y$'s side and use $S_k=\max_J(t\,w(J)-B(z^y_J,sx))$ directly.

**Stability.** If the additional charges each have error at most $\epsilon$, every estimated $S_k$ has error at most $\epsilon$. The two endpoints are exact. Thus $D$ has error at most $\sqrt{4n-6}\,\epsilon$ for $n\ge2$ by the reverse triangle inequality. The first and last coordinates cost at most $\epsilon$ each and the others at most $2\epsilon$.

## 4 · Why the full set of rational directions is different

In the classical building at integral times, the whole rational charge table already determines the distance as the supremum of differences of unit-speed charges. Indeed two rational lattices at a prime admit a common splitting basis over $\mathbb Q$ by Smith reduction over $\mathbb Z_{(p)}$. In that apartment choose the unit direction of the segment, extended as a ray. The flag at infinity is rational. Its ray from the standard origin has the same Busemann differences as the parallel one through the segment. This gives distance, and the reverse bound is 1-Lipschitz continuity. For zero distance no direction is needed. Equivalently the differences can be computed by the change of determinant norms of the steps in the common basis. For each initial coordinate span, the change is the partial sum of the changes of the diagonal exponents. Weighting by successive jumps gives the unit scalar product with their vector of changes. Normalization of the flag at the origin cancels in the difference.

Thus [the least compatible distance](charges.md) agrees with the building distance when this full supply of directions is available. The elementary recovery formula (9) does not require finding the common basis. The AAC model contains abstract lattices with a prescribed reduction map. This argument supplies no general lifting theorem for that map. Deciding which test directions lift there is the remaining representation question.

## 5 · A second example with different blocks

Here is the earlier six-dimensional calculation, retained as an independent check. All blocks have determinant one. Use the same rule for $-w$ and $w$ in each block. Direct sums add squared distances and charges.

* System I uses $w=(1,0,-1)$ with columns $(4,3,0),(0,1,1),(-1,0,1)$, plus the identity in dimension three with $w=(1,0,0)$.
* System II uses three two-dimensional blocks. Twice use $w=(1,0)$ with columns $(2,1),(1,1)$. Once use $w=(0,-1)$ with columns $(4,5),(-1,-1)$.

Both weight lists sort to $(1,1,0,0,0,-1)$. The squared Plücker norms of the two proper steps of $y$ are respectively $25,41$ in both systems. For I compute the plane normal $(3,-4,4)$. For II use orthogonal blocks and take products. At 2, the nontrivial block of I has $L_1=\min(s,2t,2)$ and $L_2=\min(2s,t,2)$ by inspection of its minors. The identity block has no loss. The blocks of II have $L_1=\min(s,t,h)$ with $h=1,1,2$ respectively. All other primes have zero loss. Both profiles at 2 in either order are $\min(s,2)+2\min(s,1)$. At $s=t=2$ I gives $8+16=24$, while II gives $10+10+8=28$. In this example II attains the upper envelope of [the profile bound](profiles.md) after scaling to unit speed. It is a sum of rank-two comparisons and translations, as is also seen by substituting the three $L_1$ into (3). The five-dimensional construction above additionally matches the entire real configuration.

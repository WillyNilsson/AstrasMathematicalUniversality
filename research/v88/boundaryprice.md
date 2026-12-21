# V88 · The arithmetic needed only on the boundary

[Statement](individual.md) · [Grid](dualgrid.md) · [Application](tilebound.md)

## 1 · One minimal functional below the given one

Choose the number field $K$ and $F$ of [individual §1](individual.md). The following input suffices. There is a homogeneous ordinary log price $H\le F$ on **all** placed tensors, with the same Euclidean metric, satisfying for each fixed placement the [residual inequality](reverse.md)
$$
 \sum_v n_v c_v(T)\ge0 .
\tag{1}
$$
Use absolute sums at infinity and maximum norm at finite places. For clarity $c_v(T)$ is the infimum over $\eta>0$ of the lower limit in $k$ of the normalized log error to an array of $H$-value at most $k(H(T)-\eta)$ in approximating $T^{\otimes k}$ over $K$. Zero is an admissible subtraction. Finite sums in (1) must include all infinite and denominator places.

Here is the input chain. Use the equivalence with AAC [on all finite supports](modular.md), choosing the linear coordinates of [rigidity](rigidity.md) so the wire norm is the curved normalization. Take an AAC minimum below the given functional with the same distances, by [Tower.below](lean/V88/Tower.lean). [AAC's minimality theorems][aac] give homogeneity and `ObeysLiouville`. [Minorant](lean/V88/Minorant.lean) packages the choice, the unpinned test and domination of the actual field price. The deduction of (1) is the implication 1 to 2 in [bidirectional](bidirectional.md), using the absolute sum. Neither the Frobenius upgrade nor selection of an archimedean law is necessary here. We use joint convexity, translation invariance and equality-label values for $H$ as in [rigidity](rigidity.md) and [ETG][etg].

Alternatively take as input any such $H$ satisfying the unlabelled product inequality with Frobenius in place of absolute sum. Only the estimates in §2 use (1). In particular this path applies directly to the given $H$ of a complete adelic comparison by [reverse](reverse.md). It requires $H\le F$ on the tested coefficients if estimates are to be stated with $F$.

## 2 · Two rows with fractional ideals

Work along a sequence indexed by a size $n\to\infty$. The placement and all alphabets may change with $n$. Suppose its width $W_n=o(n)$. Let the nonzero integral ideal-boundary tensor $B$ have absolute sum $e^{o(n)}$ or less at every infinite place. Suppose
$$
 B=A+E+V
$$
over $K$. All three tensors have absolute sum at most $e^{O(n)}$ at all infinite places, with
$$
 \|E\|_{1,z}\le \exp(ne_z+o(n)),\qquad
 V\in\mathfrak j_n\ \text{entrywise}
$$
for a fractional ideal. Put $\ell(\mathfrak j)=d^{-1}\log N\mathfrak j$, using the multiplicative fractional norm. Assume
$$
 \ell(\mathfrak j_n)\ge ng+o(n),\qquad
 \ell(\mathcal O_K+\mathfrak j_n)\ge ng_-+o(n).
$$
If $\sum_z n_z e_z<g_-$ and $\sum_z n_z\max(e_z,0)<g$, then
$$
 A\ne0,\qquad H(B)\le H(A)+O(W_n)
\tag{2}
$$
eventually. When $V=0$ we need only $\sum_z n_z e_z<0$. These conclusions use no estimate on denominators of $A$.

Use the following two rows separately, omitting a zero target.

| Target $T$ | Approximant $D$ | $T-D$ | Entry ideal for $T$ | Exponents $b_z$ on the error |
|---|---|---|---|---|
| $B-V$ | $A$ | $E$ | $\mathcal O_K+\mathfrak j_n$ | $e_z$ |
| $V$ | $-A$ | $B-E$ | $\mathfrak j_n$ | $\max(e_z,0)$ |

Thus in each row with ideal $\mathfrak i_n$ there is some $\xi>0$, independent of $n$, with
$$
 \sum_z n_z b_z+\xi\le \ell(\mathfrak i_n)/n.
\tag{3}
$$
In the case $V=0$ use just the first row with ideal $\mathcal O_K$. From (1) and the upper bounds on finite residuals using subtraction zero,
$$
 \sum_{z\mid\infty} n_z c_z(T)\ge\ell(\mathfrak i_n).
\tag{4}
$$
If $D=0$, subtraction zero at infinity gives a contradiction for all large $n$. This proves $A\ne0$ also at width zero, where (2) follows immediately.

For $W_n>0$ set $R(X)=\exp(H(X)/W_n)$ with $R(0)=0$. This is multiplicative and subadditive under ordinary sums. Fix $n$ sufficiently large. We give uniform constants by the argument of [window §2](window.md). Take $C>0$ independent of $n$ so that $\|D\|_{1,z}\le e^{Cn}$ and $|b_z|\le C$ for all $z$. Fix $0<t<1$ with $2Ct<\xi/4$. In
$$
 T^k=(D+(T-D))^{\otimes k}
$$
retain words with more than $tk$ copies of $D$. Call the sum $U_k$. At place $z$ the omitted mass has upper exponent per copy at most
$$
 \log2 + n(b_z+2Ct)+o(n).
$$
Indeed each of the at most $2^k$ words uses at most $tk$ factors whose exponent per $n$ is increased by at most $2C+o(1)$. The weighted average is strictly below $\ell(\mathfrak i_n)$ for all large $n$. On the other hand [collecting equal ordered subsets](retention.md) gives
$$
 R(U_k)\le R(T)^k\left(\frac{1+2R(D)/R(T)}{2^t}\right)^k .
$$
If the parenthesis were less than one, $H(U_k)$ would have a fixed positive gap per copy at this $n$, contradicting (4) by letting $k$ grow. Hence
$$
 R(T)\le\frac{2}{2^t-1}R(D).
$$
The constant works for every large $n$. Add the two rows using scalar invariance on $-A$. Taking logs yields (2). The same proof works with Frobenius throughout. The auxiliary power limit $k\to\infty$ is taken separately for each fixed $n$, before going to large boxes.

## 3 · Why the two strict inequalities are separate

Smallness of $E$ on average need not give the same smallness for $B-E$. At the places where $E$ decays, the latter can have exponent zero. Also a fractional ideal with positive log norm can have denominators. For example over $\mathbb Q$ the ideal $(3/2)\mathbb Z$ has log norm $\log(3/2)$ and its sum with $\mathbb Z$ has log norm $-\log2$. Charging the full positive norm to the first row would give an invalid comparison. The displayed hypotheses allow for both effects.

[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L97-L134
[etg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25

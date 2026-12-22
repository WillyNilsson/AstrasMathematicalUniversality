# V88 · Detecting the full product inequality at arbitrary large ideals

**Status.** Hand theorem for review, using the [distance test](window.md). The set of sites and the price are fixed throughout. No rational descent, Euclidean extension of the geometry or binary extraction is needed.

## 1 · A test using a single residue ring at each size

Use the hypotheses and notation of [window §1](window.md). Fix a nonzero proper ideal $\mathfrak a$ of $O_K$, and put $g=\log|O_K/\mathfrak a|/[K:\mathbb Q]$. Let $1\le s\le g$. Use **all** the finite formats on the sites with at most $e^s$ entries and all integral pairs $X,B$ of the same format satisfying
$$
 X\ne0,\qquad X\equiv B\pmod{\mathfrak a},\qquad
 A(X)\le e^{g-1},\qquad A(B)\le e^{g+s}.
\tag{1}
$$
Define $E(\mathfrak a,s)$ as the maximum of $\log R(X)-\log R(B)$ in this finite test. Nonzero entries of $\mathfrak a$ have house at least $e^g$, so $B$ cannot vanish. A one-entry pair of ones witnesses $E\ge0$.

**Dichotomy.** For the product inequality $\mathcal P$ of [window (1)](window.md),

* If $\mathcal P$ holds then $E(\mathfrak a,s)\le\log(33(1+s))$.
* Otherwise there are $\epsilon>0$ and $s_0$ such that $E(\mathfrak a,s)\ge\epsilon s$ for **every** $g\ge s\ge s_0$, including every ideal with such $g$.

In particular, choose **any** sequence of such ideals with $g\to\infty$ and **any** real sizes $s\to\infty$ with $s\le g$. Then $\mathcal P$ holds if and only if $\liminf E(\mathfrak a,s)/s=0$. One may use a power of one specified prime ideal, or take distinct prime ideals to the **first** power, however sparse. For $K=\mathbb Q$ one may use any prescribed sequence of integers $M\to\infty$ and, for example, $s=\log\log M$. Formats then use at most $\log M$ entries and the larger norm is bounded by $M\log M$. This includes the case of one large prime per test.

The two caps in (1) use the maximum of the chosen embedding norms. The distinction between that maximum and a weighted mean will matter for the one-rate statement below.

## 2 · Proof

Under $\mathcal P$, take $Y=X-B$ and $D=-B$ in [window (3)](window.md). They meet those hypotheses if $Y\ne0$. Thus $R(X)\le R(Y)+R(B)\le (32(1+s)+1)R(B)$. For $Y=0$ the two values agree. This bound is independent of the bit length of the modulus, which can be much larger than $s$.

For the converse, a failure provides, for every sufficiently large $m$, one of the pairs $Y,D$ constructed in [window §3](window.md). After changing the constants,
$$
 A(Y-D)\le e^{-cm},\quad
 R(D)\le e^{-cm}R(Y),\quad 0\ne Y\text{ integral},\quad
 aD\text{ integral},\quad 1\le a\le e^{Cm},\quad
 A(D)\le e^{Cm}
\tag{2}
$$
for $c>0$, $C\ge1$ independent of $m$, with at most $e^{Cm}$ entries and $a$ a rational integer. Use $m=\lfloor s/(8C)\rfloor$.

Choose $0\ne Q\in\mathfrak a$ with house $\le C_K e^g$ by the same lattice argument as [window (6)](window.md), this time with equal radii. Round its integral basis coordinates to the nearest multiples of $a$, obtaining $M\in aO$ with house of $Q-M$ at most $C_K a$ after enlarging the field constant. In particular $M\ne0$ eventually by the lower bound on the house of $Q$. Set
$$
 X=QY-MD,\qquad B=-MD.
$$
Both are integral and $X-B\in\mathfrak a$ entrywise. Also
$$
 A(X)\le C_K e^{g-cm}+ C_K e^{2Cm},\qquad
 A(B)\le C_K(e^g+e^{Cm})e^{Cm}.
$$
Since $g\ge s$ the required caps hold for large $s$. These bounds include wildly unbalanced ideals and split primes. Scalar invariance gives
$$
 R(X)\ge R(Y)-R(D),\qquad R(B)=R(D),\qquad
 \frac{R(X)}{R(B)}\ge e^{cm}-1.
$$
This proves the claimed lower bound, uniformly in the choice of ideal. No lift of a residue geometry is involved.

## 3 · One rate at a specified ideal, with the exact field weight

Now let $R$ be an ordinary spectral point on the fixed sites, so in addition it is additive on direct sums and monotone under local $K$-linear maps. Fix **one** nonzero proper ideal $\mathfrak b$ and write $b=\log|O/\mathfrak b|/d>0$. This time use
$$
 h(X)=\sum_{w\mid\infty} n_w\log N_w(X),\qquad
 k(X)=\lfloor h(X)/b\rfloor+1
$$
for nonzero integral arrays. The one-rate rule is as follows.

> Whenever nonzero integral arrays $S,T$ admit at every length $n\ge1$ a single zero-one local image of $T^n$ congruent to $S^n$ modulo $\mathfrak b^{nk(S)}$, one has $R(S)\le R(T)$.

This rule is equivalent to $\mathcal P$. The same is true with $\log A(X)$ in place of $h(X)$. In particular the ideal can be just **one prime above a split rational prime**. Its weight is $f_v\log p/d$, with residue degree $f_v$, not $\log p$ in general.

To see necessity, if $R(S)>R(T)$ the images have exponentially smaller value than $S^n$. At every $v\mid\mathfrak b$ they bound the local residual above by $-k(S)\operatorname{ord}_v(\mathfrak b)\log p/e_v$. The weighted sum of these bounds equals $-k(S)b$. Every other finite contribution is nonpositive, and all infinite contributions sum to at most $h(S)$. Strict negativity contradicts $\mathcal P$. This proof works even with a subexponential sum of arbitrary local images along an unbounded subsequence, provided the output is integral and has the stated congruence. It also works at any real rate strictly greater than $h(S)/b$, rounding the required exponent up.

For sufficiency in the stronger sense of testing fewer premises, suppose $\mathcal P$ fails. In §2 take $\mathfrak a=\mathfrak b^j$, $s=g=jb$. The proof gives, for some $\delta>0$ and all large $j$, integral $X,B$ with
$$
 X\equiv B\bmod\mathfrak b^j,\quad
 \log A(X)\le(1-\delta)jb,\quad
 u=R(B)/R(X)\le e^{-\delta jb}.
$$
This uniform positive margin uses both terms in the displayed bound for $A(X)$. Fix $l\ge2$ with $l\delta>1$, then $j$ so large that $2^l u(1+2u)^{l-1}<1$. Set
$$
 S=X^l,\qquad
 T=\Delta_{2^l}\otimes B\otimes(B\oplus(X-B))^{l-1}.
$$
Here the label is supported on all sites, and the alphabet can grow. By [the explicit maps in precision §2](precision.md), $R(T)<R(S)$ and at length $n$ one zero-one image of $T^n$ agrees with $S^n$ modulo $\mathfrak b^{j(l-1)n}$. The maps only use ordered words and common labels, and ideal powers multiply in the required direction. Since $j(l-1)b>l\log A(X)\ge\log A(S)\ge h(S)$, either rate is attained. This contradicts the rule.

For instance if $K=\mathbb Q(i)$ and $\mathfrak b=(2+i)$, then $b=\tfrac12\log5$. Even a scalar test would detect the mistake of using $\log5$ instead. For $S=2+i$ it would prescribe exponent one. Sending a nonzero supply to zero attains that congruence at every length. A strict wrong price order is obtained on two sites with $S=(2+i)I_2$ and scalar supply. The Frobenius norm is $\sqrt{10}<5$ and the absolute sum is $2\sqrt5<5$, so the incorrect rate is again one. The zero map passes it at all powers although the rank drops from two to one in the proposed price comparison.

## 4 · Scope

For homogeneous geometries use these tests at every positive-width placement. At width zero only the zero subtraction meets a strict value gap on nonzero inputs, and the scalar product formula on one entry suffices. For the absolute-sum choice, $\mathcal P$ implies the finite-place condition in [bidirectional §1](bidirectional.md) by bounding infinite residuals by the ordinary norms. Conversely the whole-plane comparison there implies $\mathcal P$ by [reverse](reverse.md). Thus the one-rate rule at any specified ideal, and also the first-power test in §1 along any sequence of primes, are each equivalent to the full AAC condition on the **same** homogeneous geometry with those dependencies. For the Frobenius norm the corresponding whole-plane statement uses the additional argument of [bidirectional §5](bidirectional.md) or the cited geometry and extension results. The fixed-placement proofs here use neither a change of norm nor a change of coefficient field.

The test is for a nontrivial finite arithmetic scale. The unit ideal has $b=0$ and supplies no one-rate criterion. The estimates do not show that an arbitrary homogeneous geometry obeys $\mathcal P$, or that the one-rate premises automatically yield the all-rate modular comparison.

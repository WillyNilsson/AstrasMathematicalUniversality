# V88 · Two genuine positive triples already separate the quantities

[The question](positive.md) · [Common spectra](threespectra.md) · [Checks and constants](mixchecks.md)

Use $T=T_m(1,2)$ and $T'=T_m(2,1)$. For every $m\ge2$ write
$$
 N=\binom{2m}{m}^2,\qquad
 w_s=\frac{\binom{2m}{m-s}^2-\binom{2m}{m-s-1}^2}{N},\qquad
 \eta_m=\sum_{s=0}^m -\log(1-w_s).
$$
A binomial with negative lower argument is zero. For any positive $q$ with
$$
 q<\frac{\log N}{2m\eta_m}
 \tag{1}
$$
the expression $\min_J h_J-qr$ is unbounded on primitive positive rational combinations of just these two arrays. The right side tends to $2\log2=1.38629\ldots$. The result concerns combining different addition triples. The two individual tests remain in the original family.

## 1 · Weights which separate the third cut

Let $U=2^b$, $b=1,2,\ldots$, and $V$ the largest power of 3 at most $U/2$, allowing $3^0$. Then $U/6<V\le U/2$. Use
$$
 X=(U+V) T + (U-V) T'
$$
and divide by its positive content. Both weights are positive, comparable to $U$ and relatively prime since they are odd and $U,V$ are coprime. The content divides $3^m(2^m-1)$ by the two rows $a^m,c^m$ of the word table and the coprimality of the weights. This bound is fixed with $m$.

The eigenvalues at the third cut change under interchange of $a,b$ by the factor $(-1)^s$. This follows by reversing the binomial sum in
$$
 Q_{3,s}=(a+b)^{m-s}\sum_j\binom{s}j^2(-a)^{s-j} b^j .
$$
For any positive $a\ne b$ the sum is nonzero. After factoring out $b^s$ it evaluates a monic integer polynomial with constant term one at $-a/b$, which could only have rational root $-1$ on that half-line. The constant case $s=0$ is immediate. Therefore before content removal the eigenvalues for $X$ are $2U Q_{3,s}(1,2)$ for even $s$ and $2V Q_{3,s}(1,2)$ for odd $s$. They all have size comparable to $U$ with $m$ fixed. Only a fixed set of primes divides them. This cut contributes $O_m(1)$ to $r$, even though $h_3=(\log U)/m+O_m(1)$.

## 2 · Two other cuts with distinct coefficient ratios

Put $G_s(u)=\sum_{j=0}^s\binom{s}j^2u^j$ and $H_s(u)=(1-u)^{-s}G_s(u)$ for $0<u<1$. Then
$$
 Q_{1,s}=a^m H_s(b/c),\qquad Q_{2,s}=b^m H_s(a/c).
$$
For $0<v<u<1$ the sequence $H_s(u)/H_s(v)$ is strictly increasing. Indeed the ratio of the $j$-th coefficients in $G_s,G_{s+1}$ equals $(s+1-j)^2/(s+1)^2$ for $0\le j\le s+1$, using zero outside the smaller row. It is decreasing in $j$. Pairing the $(i,j)$ and $(j,i)$ terms in $G_{s+1}(u)G_s(v)-G_s(u)G_{s+1}(v)$ leaves nonnegative products, since for $i\ge j$ one has $u^iv^j\ge u^jv^i$. This proves weak monotonicity of the ratio for $G_s$. The factor $((1-v)/(1-u))^s$ makes it strict for $H_s$. See [BinomialRatio](lean/V88/BinomialRatio.lean). This proof works for any two distinct positive projective points.

In particular, separately within cut 1 and within cut 2, the rows $(Q_{J,s}(1,2),Q_{J,s}(2,1))$ are pairwise nonproportional. All readings are positive, and each reading of $X$ is comparable to $U$. Thus all three cuts have full rank and $h_J=(\log U)/m+O_m(1)$ for each.

## 3 · Why two cuts cost about two units

Include in the fixed set of exceptional primes all primes at most $2m$, divisors of the content bound, divisors of the fixed third-cut coefficients, 2 and 3, and divisors of the nonzero two-row determinants just proved within each of the first two cuts. Their contribution is $O_m(1)$ by primitivity. At every remaining prime at most one row in each of the first two cuts can vanish. Otherwise a nonsingular two-by-two system would annihilate the pair of coprime weights modulo that prime. Coincidences **between** cuts are allowed.

By [the common basis](cutprime.md), a vanishing row $s$ contributes $-\log(1-w_s)$ times $\log p/\log N$. For each row the sum of $\log p$ over prime divisors is at most $\log U+O_m(1)$. Summing gives
$$
 r\le O_m(1)+\frac{2\eta_m}{\log N}\log U,
$$
which proves (1).

Finally, $\sum w_s=1$ and
$$
 w_s=\frac{\binom{2m}{m-s}^2}{N}
       \left(1-\left(\frac{m-s}{m+s+1}\right)^2\right)
 \le e^{-s^2/m}\frac{4s+2}{m}.
$$
Hence $w_*=\max_s w_s=O(m^{-1/2})$. The bounds $x\le-\log(1-x)\le x/(1-w_*)$ on $[0,w_*]$ give $\eta_m\to1$. Together with $\log N/m\to4\log2$ this proves the claimed limit.

The argument proves failure for factors **below** the displayed thresholds. It does not by itself prove a matching estimate above them.

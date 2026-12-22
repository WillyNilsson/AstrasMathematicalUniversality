# V88 · Even the full pattern of signs can be kept

[Main theorem](linearspan.md) · [Construction without sign constraints](pencil.md)

Retain $L_0$ of [the pencil construction](pencil.md) and $h=\lfloor m/2\rfloor$. For $P=\sum p_j b^j c^{m-j}$ instead use
$$
 L_1^+(P)=(-1)^h p_h + w\,(-1)^{h+1}p_{h+1},
 \qquad 1\le w\le m+1 .
$$
For each $s>0$ the two adjacent coefficients in $Q_{1,s}$ cannot both vanish, so some such integer $w$ makes every $L_1^+(Q_{1,s})\ne0$. At $s=0$ the value is positive for every such $w$ by the signed binomial formula.

**Signs.** For the word polynomial $(c-b)^i(-b)^j(-c)^k$, the coefficient of $b^l c^{m-l}$ is either zero or $(-1)^{l+k}\binom{i}{l-j}$. Thus $L_1^+$ gives the same sign as $L_0$ whenever it is nonzero. On $L_0+tL_1^+$, $t>0$, all entries that can occur are nonzero and the word signs are $(-1)^k$ throughout. This is the sign pattern of the actual power at $a=2,b=-1,c=1$, including the fixed signs used in the array. By [the permutation rule](wordline.md) that array becomes a positive primitive example after a permutation and an overall sign. Use the same change on the pencil. No value of $h(X)$ or $r(X)$ is changed by this operation.

Now $\det$ on the first cut has degree $N$ since the slopes of **all** eigenvalues are nonzero. As before all three ranks are full for large powers of two $t$, and the gcd stays bounded for fixed sufficiently large $m$. Put $\beta_m=N_0/N$. Just one eigenspace in the first cut, of relative dimension $\beta_m$, has a nonzero constant term as well as a nonzero slope. Every other eigenvalue there has only the fixed prime factors of a constant and the power of two. At primes outside a fixed exceptional set the loss in this cut therefore has rank fraction at most $\beta_m$.

Use the same estimate $-\log(1-u)\le2u$ for $u\le1/2$ once $m$ is large. The other two cuts still have varying fractions at most $\tau_m$. For the primitive array $X_t$ this gives
$$
 h(X_t)\ge \frac{\log t}{m}-O_m(1),\qquad
 r(X_t)\le O_m(1)+\frac{2\beta_m+4\tau_m}{\log N}\log t .
$$
Therefore the factors excluded by this sign-preserving example include every positive
$$
 q<\frac{\log N}{m(2\beta_m+4\tau_m)} .
$$
The right hand side is asymptotic to $m\log2$. This proves [the main failure statement](linearspan.md).

One remaining distinction is important. Entrywise signs specify inequalities on individual monomials. They do not imply that the coefficient functional is integration against a nonnegative measure on the interval used to define $L_0$. For instance the direction $L_1^+$ vanishes on the two endpoint monomials for large $m$ and is strictly positive on suitable interior monomials after signs are removed. A positive measure with zero integral of both endpoint monomials would vanish. The direction is outside that smaller cone.

# V88 · Controlling primes that change with the sector

[Claim](marks.md) · [Block and rank calculation](markrank.md) · [Consequences](markscale.md)

The prime sums in this note are over ordinary rational primes. Work with any one cut of the same four-leg tensor, and use $M,x,y,R,N$ as in [the rank proof](markrank.md). Let $\Gamma$ be the positive gcd of the rank-$R$ minors. Define
$$
 E=\log(4^n/R),\quad D=\tfrac12\sqrt{nE},\quad
 U=\begin{cases}
 \log((\sqrt{x}+\sqrt{y})^2/M),& x>0,\\
 0,& x<0 .
 \end{cases}
$$
In particular $E\le 3\log(n+1)$ by that proof. We will show
$$
 (m-D)\log M\ \le\ \frac{\log\Gamma}{R}\ \le\ m\log M+D U,\qquad
 \sum_{p\nmid M}\frac{\operatorname{ord}_p\Gamma}{R}\log p
 \le D(\log M+U)\le D\log(4c).
 \tag{1}
$$
Here $m=n/2$ and $U=0$ at the cut for $c$. Even if the first lower bound is negative the estimates remain valid.

## 1 · How much can compression select?

Consider the list of numbers $m-j$ with multiplicities $\binom{n}{j}^2$, $0\le j\le n$. Every choice of $R$ terms has mean at most $D$. Indeed for $u>0$ the sum of $e^{4u(m-j)}$ over the whole list satisfies
$$
 \sum_j\binom{n}{j}^2e^{4u(m-j)}
 \le\left(\sum_j\binom{n}{j}e^{u(n-2j)}\right)^2
 =(2\cosh u)^{2n}\le4^n e^{nu^2}.
$$
By Jensen the selected mean is at most $(E+nu^2)/(4u)$. Take $u=\sqrt{E/n}$, or a limit at zero. [V88.Mark.submass](lean/V88/WedgeTail.lean) checks the moment estimate and the Jensen step even with fractional selections. The lower bound on $R$ is what makes $D=o(n)$.

## 2 · Two bounds on one determinantal divisor

At every $p\mid M$ each rank-$R$ minor has order at least $R(m-D)\operatorname{ord}_p M$ by the diagonal description of the **full** exterior power, Cauchy–Binet and §1. This proves the lower bound in (1) with just those primes.

For the other direction balance the real matrix $A$ in (1) of [the rank proof](markrank.md) by diagonal row factors $\sqrt y,1/\sqrt{|x|}$ and column factors $1,\sqrt{|x|/y}$. Their product is one, so each balanced entry of the exterior compression remains exactly the same. The resulting two-by-two matrix is
$$
 \begin{pmatrix}\sqrt y&\sqrt{|x|}\\
        \operatorname{sgn}(x)\sqrt{|x|}&\sqrt y\end{pmatrix}.
$$
For $x<0$ it is $\sqrt M$ times an orthogonal matrix. For $x>0$ its two singular values are $\sqrt y+\sqrt x$ and $\sqrt y-\sqrt x$. In both cases the product of singular values is $M$ and their log ratio is $U$.

Consequently the log singular values of the full exterior power are $m\log M+(m-j)U$ with exactly the multiplicities of §1. Every rank-$R$ minor of the compressed matrix has absolute value at most the product of the $R$ largest singular values of the full operator. Indeed it is an entry in the $R$-th exterior power of that operator in orthonormal subset bases. Some such minor is nonzero, giving the upper bound on $\log\Gamma/R$. Subtract the contribution already forced at primes dividing $M$ to obtain the extra-prime inequality in (1). The estimate $\log M+U\le\log(4c)$ follows in both cases.

## 3 · Passing to the full price sum

At each $p$ let $u_i$ be the $R$ Smith orders of the compressed matrix. Their sum is $\operatorname{ord}_p\Gamma$. By the [two-point formula](markproof.md) and Jensen,
$$
 0\le H_d(X)-P_{p,d}(X)
 =-d\log\left(R^{-1}\sum_i e^{-u_i/d}\right)
 \le R^{-1}\operatorname{ord}_p\Gamma .
$$
Thus the contribution to $B_{n,J}(d)$ from the entire set $p\nmid M$ is at most $D\log(4c)/(2dn)$. Combining with the finite-sector error on the other primes gives the explicit estimate
$$
 |B_{n,J}(d)-B_M(d)|
 \le\frac{2[1+(1+5\lceil\log_2 n\rceil)\log(1+2n)]}{n}
       \log\operatorname{rad}(M)+\frac{D}{2dn}\log(4c).
$$
We used that the ordinary and local errors are one-sided, so their difference is bounded by the larger bound. This proves [the limit at fixed $d$](marks.md). The last term lacks uniformity as $d$ tends to zero. A separate estimate for the actual endpoint follows.

## 4 · A uniform estimate on logarithmic rank losses

For $p\nmid M$, put $z_p=R/R_p\in[1,m+1]$ using the [alternating vectors](markrank.md). At least $R-R_p$ of the orders are positive. Since $\log z\le z-1$,
$$
 \log z_p\le(1+\log z_p)(1-1/z_p)
 \le (1+\log(m+1))\,\frac{\operatorname{ord}_p\Gamma}{R}.
$$
Summing with weights $\log p$ and using (1) gives a bound of $(1+\log(m+1))D\log(4c)$ for the sum over extra primes. These scalar implications, with explicit hypotheses, are checked in [RankTail](lean/V88/RankTail.lean). This bound is sublinear in $n$ uniformly after division by $\log c$.

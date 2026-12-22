# V88 · Two orders of limits and a finite formulation of abc

[One family of arrays](marks.md) · [Uniform estimates](marktail.md) · [Lean boundary](markchecks.md)

## 1 · The two scales

Let $F(k,d)=\log2-\log(1+\exp(-k/(2d)))$ for $k,d>0$. As $d\downarrow0$, $F(k,d)\to\log2$. At the other end
$$
 F(k,d)=\frac{k}{4d}-\log\cosh\!\frac{k}{4d},\qquad
 0\le k-4dF(k,d)\le \frac{k^2}{8d}.
$$
The inequality uses $1\le\cosh t\le e^{t^2/2}$. The finite sum $B_M(d)=\sum_{p\mid M}(\log p)F(\operatorname{ord}_p M,d)$ therefore has limits $\log2\log\operatorname{rad}M$ at zero and, after multiplying by $4d$, $\log M$ at infinity. Since each pair in $a,b,c$ is coprime the small-scale contributions add to $\log2\log\operatorname{rad}(abc)$. These statements for the prime sums are [in Lean](lean/V88/MarkedProduct.lean).

## 2 · Keep the length fixed first

At each $n=2m$ and each cut $J$ let $R,R_p$ be its rational and reduced ranks and $\Gamma$ the gcd of its **rank-$R$** minors. Define two ordinary matrix invariants with all primes included,
$$
 r_{n,J}=\frac{1}{\log R}\sum_p\log p\,\log(R/R_p),\qquad
 h_{n,J}=\frac{\log\Gamma}{mR}.
$$
Here $R\ge2$ by the scalar blocks, $R_p\ge1$ by primitivity, and only primes dividing $\Gamma$ can contribute. By the Smith formula,
$$
 \lim_{d\downarrow0} B_{n,J}(d)=\frac{\log R}{2n}\,r_{n,J},\qquad
 \lim_{d\to\infty}4d B_{n,J}(d)=h_{n,J}.
$$
For the first limit each exponential of a positive order vanishes and each unit contributes one. For the second, the derivative of the logarithm of the normalized sum of exponentials at inverse distance zero gives minus the mean order.

By [rank-one detection](markrank.md) and [the extra-prime estimates](marktail.md),
$$
 0\le r_{n,J}-\log\operatorname{rad}M_J
   \le \frac{(1+\log(m+1))D}{\log R}\log(4c).
 \tag{1}
$$
For the $c$ cut one has the sharper one-sided height comparison
$$
 (1-D/m)\log c\le h_{n,3}\le\log c
 \tag{2}
$$
from its scaled orthogonal matrix. All $D$ and ranks are those of the corresponding cut. For $J=1,2$ the error in the height comparison is at most $(D/m)\log(4c)$ in absolute value. Also $\log R/(2n)\to\log2$. Consequently taking the scale limits first and then $n\to\infty$ gives the same arithmetic endpoints. The uniform estimates (1)–(2) are independent of the analytic sector theorem. They use just the integer matrices, singular values and their ranks.

## 3 · Equivalent finite inequality

Put $r_n=\sum_{J=1}^3r_{n,J}$, $h_n=h_{n,3}$. For all sufficiently large even $n$ we have, simultaneously for every primitive positive triple,
$$
 (1-\delta_n)\log c\le h_n\le\log c,\qquad
 \log\operatorname{rad}(abc)\le r_n\le
 \log\operatorname{rad}(abc)+\delta_n\log c ,
$$
where one explicit choice is
$$
 D_*=\tfrac12\sqrt{3n\log(n+1)},\quad
 \delta_n=\max\left\{\frac{D_*}m,\
 \frac{9(1+\log(m+1))D_*}{2n\log2-3\log(n+1)}\right\}\longrightarrow0 .
$$
Use $c\ge2$, $\log(4c)\le3\log c$ and the uniform lower bound for $R$. Take $n$ large enough for the denominator to be positive.

**Equivalence.** The conventional rational abc estimate is equivalent to the following family of inequalities. For every $q>1$, for arbitrarily large **fixed even lengths** $n$, there exists a real constant $C_{q,n}$ such that
$$
 \boxed{h_n\le C_{q,n}+q\,r_n}
 \tag{3}
$$
on the entire family of primitive positive triples. The constants may depend arbitrarily on the chosen length.

Indeed an abc bound gives (3) at **every** even length by the one-sided comparisons. Conversely, for a target exponent $Q>1$ choose $1<q<Q$ and then a length in (3) so large that $1-(1+q)\delta_n>0$ and $q/(1-(1+q)\delta_n)\le Q$. Then
$$
 (1-(1+q)\delta_n)\log c\le C_{q,n}+q\log\operatorname{rad}(abc).
$$
Divide through and exponentiate. Only one of the constants was used. [V88.Mark.absorb](lean/V88/RankTail.lean) checks the scalar absorption step. This argument would fail if $n$ were chosen separately for every input with no control of the constant.

## 4 · What an independent proof would have to explain

Inequality (3) compares a maximal-minor cost in one regrouping with the aggregated rank losses in all three regroupings. It is an exact target for a comparison theorem on this family. Estimating each split separately cannot be enough by itself. Without the shared addition relation the three separate diagonal tests on $1,1,2^k$ have unbounded height and constant radical. The actual four-vector presentation rules out that family for $k>1$ by the determinant identity.

The common prime-by-prime formula does not imply the needed comparison across cuts. Both [the cited OpenAI manuscript and the AAC source](marks.md) address the arithmetic estimate through additional machinery. Invoking that estimate to get (3) would give a consistency check, with no new route to abc.

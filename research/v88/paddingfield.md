# V88 · What can go wrong with an unlabelled aggregate?

[One-reading construction](padding.md) · [Proof](paddingproof.md) · [Checks](paddingchecks.md)

## 1 · An exact field criterion

Omit the ramification marker, or take it to be a unit column. The recovery in [the proof](paddingproof.md) still gives the normalized orders $k/e_v$ on each input, jointly, weighted by local degree $m_v=e_v f_v$. For every rational prime $p$, consider subsets of the places $V_p$ above it. The precise condition for recovering all the indicated **truncated rank sums for arbitrary matrices** from this unmarked data is
$$
 \sum_{v\in U}m_v=\sum_{v\in V}m_v
 \quad\Longrightarrow\quad
 \sum_{v\in U} f_v=\sum_{v\in V} f_v
 \qquad(U,V\subseteq V_p).
 \tag{20}
$$

Indeed every group with identical observed normalized orders has a known total $m$. If (20) holds, it has a determined total $f$, so its rank contribution is known. Its **full** order contribution was already determined because it uses $m$ times the normalized order. Constant ramification index within each $V_p$ is sufficient, though (20) is the exact finite test.

If (20) fails, take the two ideals $\prod_{v\in U}\mathfrak p_v^{e_v}$ and $\prod_{v\in V}\mathfrak p_v^{e_v}$. A column generating each ideal has normalized order one on the chosen subset and zero elsewhere. Adjoin three unit entries on the diagonal to make rank four. One may instead raise both ideals to the same positive principalizing power and use diagonal square matrices, giving the same argument with a common nonzero normalized order. The unmarked data agree for every scale and every common unit padding. The ranks drop from four to three on the chosen subset. Their truncated sums differ. This establishes necessity for arbitrary matrices. The next example also uses three regroupings of the original array.

## 2 · Identical unlabelled prices and different marked rank sums

Let $t^2-t+3=0$, $L=\mathbb Q(t)$ and $K=L(\alpha)$ where $\alpha^2=-t$. In particular $\alpha^4+\alpha^2+3=0$. The norm of $t$ in $L$ is 3, so $-t$ is not a square there. Thus $[K:\mathbb Q]=4$. Use the two inputs $P=(-t:1)$ and $\widetilde P=(-(1-t):1)$.

For every matrix of rational functions with rational coefficients evaluated on these arguments wherever defined, the two resulting matrices are conjugate over $L/\mathbb Q$. At a fixed rational prime the **weighted distribution** of their normalized local Smith data over $K$ is identical. In fact for a fixed matrix over $L$ the normalized absolute values are unchanged under extension, and the sum of the relative local degrees over each $L$-place is its original weight. Conjugation permutes the $L$-places over $p$. At infinity the conjugates have identical singular values. Thus all the corresponding unlabelled two-site numerical prices averaged in (18), including every distance and common unit padding, agree. This holds jointly for any finite list of such expressions. There is no assertion for tests with arbitrary $K$-coefficients or for higher-site functionals.

The two marked-rank sums from [equation (8) before normalization](allcovers.md) are nevertheless
$$
 \begin{aligned}
 r(P)&=\tfrac{1+6\tau}{4}\log3+\tfrac{1+\tau}{2}\log5,\\
 r(\widetilde P)&=\tfrac{2+3\tau}{4}\log3+\tfrac{1+\tau}{2}\log5 .
 \end{aligned}
$$
In particular the difference is nonzero since $(4/3)^3<4$. Both determinant heights are $\tfrac18\log15$.

**Check.** The primary factors are $-t,1+t,1$, and the secondary factors are $2+t,1-t,1+2t$. Their respective absolute norms over $L$ are $3,5,1$ and $9,3,15$. The discriminant of the quadratic equation is $-11$. At 3 it has the two simple roots 0 and 1. Above the first, $-t$ has order one in $L$ and the extension is Eisenstein. Above the second, $-t$ is a nonsquare unit modulo 3 and the extension is unramified quadratic. The respective pairs $(e,f)$ over $\mathbb Q$ are $(2,1)$ and $(1,2)$. Their local degrees are both two. At $t=0$ only one primary factor vanishes, and at $t=1$ all three secondary factors do. Conjugation interchanges the two roles. At 5 the two reductions of $t$ are $-1,2$. One primary vanishes at the first and one secondary at the second. Both primes of $L$ are unramified in $K/L$, with total residue degree two on either side. The height comes from $1+2t$ in the third determinant and its norm 15 over $L$.

The canonical ideal in [the construction](padding.md) may here be restricted to the ramified place above 3. The only possible ramification in $K/L$ lies over 2 and 3, by the discriminant of $X^2+t$. The prime 2 is inert in $L$, and all indices above it coincide. Those above 11 also coincide by unramified extension from $L$. Thus one can take $E=2$. At 3 the indicator block distinguishes the two otherwise identical local degrees. No new rate is needed.

This is a finite-height discrepancy. The bad rational primes are fixed, so the resulting error in a truncated sum is bounded for a fixed matrix size and field. After division by height this type of discrepancy disappears, in agreement with [field extension of the limiting profiles](changes.md).

## 3 · Why inequalities between aggregate losses do not suffice

Even over $\mathbb Q$, let $p$ run over odd primes and choose $k$ minimal with $2^k>p$. Compare $\operatorname{diag}(1,2^k)$ with $\operatorname{diag}(1,p)$. At every positive ratio $\sigma=\lambda/g$ and for every common number $u$ of padded unit entries the respective losses divided by $g$ have the form
$$
 \log\frac{2+u}{1+u+M^{-\sigma}},\qquad M=2^k,\ p .
$$
The first loss is strictly larger for every such test. Yet the normalized truncated rank readings are $\log2$ and $\log p$. The determinant sizes are even within a factor two. Hence no fixed multiplicative comparison of the truncated readings in that order follows from the entire family of these loss inequalities. The identification in the preceding note genuinely uses numerical values.

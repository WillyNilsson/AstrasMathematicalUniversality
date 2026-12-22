# V88 · The real error and the integral part

**Status.** Hand proof for review. At any positive-width placement the single-prime asymptotic $\ell_1$ estimate implies monotonicity for the two-error preorder. As a result Eto's question L(a), if answered positively, implies the homogeneous clause of M. No homogeneity or minimality enters this direction. We do not prove the converse or either universal assertion.

We give the short bounded-denominator proof first. The second proof allows arbitrary rational denominators. It also covers the real error in the square lemma. Both use [retention](retention.md). The argument is indebted to [Rodgers, Theorem 2.2, Corollary 2.4 and Lemma 2.5][r]. His dyadic differences recover an integral tensor from approximations to a list of its rescalings. Here two integer arrays suffice because the two-error witness already contains a high multiple.

## 1 · Two integer arrays suffice

Work over $\mathbb Q$. Keep the notation and laws on $R$ of [retention §1](retention.md). Assume (1) there with the entrywise $\ell_1$ norm at **the prime 2 alone**, for all nonzero integral tensors on the placement, with arbitrary finite alphabets. In particular we may test a tensor built using very large denominators and then hold it fixed throughout its power test. Assume also the local restriction law for $R$.

Suppose $S,T$ are nonzero integral tensors and $S\preceq_M T$ in [Eto v2, Definition 4.1][m]. Set $d$ equal to the number of entries of $S$. Fix $\epsilon>0$ and choose a positive integer $c$ with $2^c>\max(d,\|S\|_1)$. For all sufficiently large $n$ we have
$$
S^{\otimes n}=D_n+2^{cn}Z_n+L_n,\qquad
Z_n\text{ integral},\quad \|L_n\|_1\le(d\,2^{-c})^n,\qquad
R(D_n)\le 2^{\epsilon n}R(T)^n .
\tag{1}
$$
Indeed $D_n$ is a sum of at most $2^{\epsilon n}$ local images of $T^{\otimes n}$. The maps are dyadic of height at most $Kn$, for a fixed $K$ after $c,\epsilon$ are chosen. Thus $2^{hn}D_n$ is integral for a fixed integer $h\ge0$, for instance $K$ times the number of legs.

Use two integral targets $Y$ with rational approximants $A$ as follows.

| $Y$ | $A$ | $Y-A$ |
|---|---|---|
| $S^{\otimes n}-2^{cn}Z_n$ | $D_n$ | $L_n$ |
| $Z_n$ | $-2^{-cn}D_n$ | $2^{-cn}(S^{\otimes n}-L_n)$ |

For both rows $\|Y-A\|_1\le e^{-an}$ eventually, for some $a>0$ independent of $n$. The integer $Q=2^{(h+c)n}$ clears both approximants. If $Y\ne A$ put $X=Q(Y-A)$, $B=-QA$. Then $X\ne0$, $X\equiv B\bmod Q$ and
$$
1-\frac{\log\|X\|_1}{\log Q}\ge\delta_0=\frac{a}{(h+c)\log2}>0 .
$$
Decrease $a$ if needed. By [retention (4)](retention.md) with $z=2$,
$$
R(Y)\le R(Y-A)+R(A)\le
\left(1+\frac{2}{2^{\delta_0}-1}\right)R(A).
\tag{2}
$$
Equality $Y=A$ and zero targets are immediate. The target $X$ changes with $n$. This is permitted because the finite calculation proving (4) takes arbitrarily large tensor powers of **one fixed** $X$ first. There is no uniform starting index assumption in (1) of retention.

Add the two bounds, using scalar invariance to restore $2^{cn}Z_n$. The resulting factor in front of $2^{\epsilon n}R(T)^n$ is independent of $n$. Take $n$-th roots, then send $\epsilon$ to zero. This proves $R(S)\le R(T)$. The proof only needs arbitrarily large $n$ for each $\epsilon$.

For a flat the conclusion at width zero is automatic. Thus $\mathcal A_1$ implies (Mod) of [Eto §8.2][q] by his Corollary 4.5 on integral inputs. The fixed-placement implication uses only the corresponding single-prime test. It does not assert a comparison of the two preorders with exact asymptotic restriction or the height-free preorder.

## 2 · Arbitrary denominators, bounded real size

Here we remove the condition on $h$ in (1) assuming instead $\|D_n\|_1\le e^{Cn}$ for some fixed $C$. This version will matter for the square. In fact (2) holds for any family of integral $Y$ and rational $A$ with
$$
\|Y-A\|_1\le e^{-an},\qquad \|A\|_1\le e^{Cn}
\tag{3}
$$
for $a>0$, $C\ge0$, all sufficiently large $n$, with a constant depending only on $a,C$. There is no requirement that the arrays be powers of fixed arrays.

First, the single-prime hypothesis precludes a fixed nonzero integral $Y$ and an unbounded sequence $m$ with rational approximations $W_m$ such that
$$
R(W_m)\le e^{-bm}R(Y)^m,\qquad \|Y^{\otimes m}-W_m\|_1\le e^{-dm}
\tag{4}
$$
for $b,d>0$ **and** $D^m W_m$ integral for a fixed integer $D\ge1$. Indeed $\|W_m\|_1\le e^{Em}$ eventually for some $E\ge0$. Fix an integer $J>0$ with $J\log 2>\log D+E+d$. Put $Q=2^{Jm}$, $M=D^m\lfloor Q/D^m\rfloor$. Apply retention (4) at $z=2$ to
$$
X_m=QY^{\otimes m}-MW_m,\qquad B_m=-MW_m .
$$
These are congruent integral tensors modulo $Q$. We have $\|X_m\|_1/Q\le 2e^{-dm}$, yet $R(X_m)\ge(1-e^{-bm})R(Y)^m$. The relative gap stays positive and $R(B_m)/R(X_m)$ tends to zero, a contradiction. This is the rounding argument of [Rodgers §2.2][r] with $\ell_1$ throughout.

Now fix $n,Y,A$ as in (3), $Y\ne0$. Let $0<t<1$ satisfy $(1-t)a>tC$. Expand $(A+(Y-A))^{\otimes m}$, keeping words with more than $tm$ letters $A$ in $W_m$. Each discarded word has norm at most $\exp(-(a(1-t)-Ct)nm)$. Their sum has norm at most $2^m$ times this bound, exponentially small in $m$ for large enough **fixed** $n$. A common denominator for $A$ at this $n$, raised to the $m$th power, clears $W_m$. Regrouping as in retention (5) gives for every $z>1$
$$
R(W_m)\le R(Y)^m\left(\frac{1+zR(A)/R(Y)}{z^t}\right)^m .
$$
By the preceding paragraph the base is at least one. With $z=2$ this gives
$$
 R(Y)\le\frac{2}{2^t-1}R(A)
\tag{5}
$$
for all sufficiently large $n$. No bound on how the denominator changes with $n$ enters (5). The parameter $n$ in (3) may equally well be real and tend to infinity. Applying (5) to both rows of §1 proves the extension.

## 3 · The square with real error

Use the square of [Eto, Theorem 5.11][sq] with alphabet size $q$ and $X_q$ the two diagonal wires. For any flat with the $\mathcal A_1$ hypothesis, [Eto, Proposition 8.4(b) and Appendix D][exact] give the exact conclusion $F(U)=4\log q$ for every integral $U\equiv X_q\bmod 2$. This input uses all placements.

Suppose $D$ is rational, $Z$ is integral,
$\|\tfrac12X_q-D-Z\|_\infty\le q^{-6}$ and $\|D\|_\infty\le q^k$ for fixed real $k$. Take
$$
Y=X_q-2Z,\qquad A=2D .
$$
We have $Y\equiv X_q\bmod 2$, $\|Y-A\|_1\le2q^{-2}$ and $\|A\|_1\le2q^{k+4}$. Apply (5) with $n=\log q$, $a=1$, $C=1+\max(0,k+4)$, $t=1/(2(1+C))$. If $w_\square$ is the width,
$$
 F(D)\ge 4\log q-w_\square\log\frac{2}{2^t-1}
$$
for all sufficiently large $q$. In particular $D\ne0$. This gives the (Err) conclusion with an additive constant under (A1), using the exact statement from Eto. It avoids putting the original real error through uncontrolled powers of $D$. It also avoids using (Mod) and Alpöge's square lemma in this step.

## 4 · Why one still needs size control

The bounded-real-size extension does not cover the deletion of all height conditions. At a single entry one could approximate an integer on the torus using arbitrary multiples of a number with many digits. Across tensor coordinates [Eto, Appendix B.1][variants] explains the collapse on removing the map height bound altogether. In §1 it is enough to bound the dyadic denominator. In §2 it is enough to bound the ordinary size. Neither argument silently supplies both.

[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
[m]: https://hexagonmath.org/pdf/2612.04265v2#page=15
[q]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[sq]: https://hexagonmath.org/pdf/2612.04265v2#page=23
[exact]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[variants]: https://hexagonmath.org/pdf/2612.04265v2#page=50

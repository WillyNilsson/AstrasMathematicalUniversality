# V88 · The exact finite-place loss of the supremum

**Status.** Hand theorem for review. The unlabelled derivative in §1 is [Rodgers R2 Lemma 3.4][r3]. The whole-plane step uses [two crossing wires](anchors.md). We give a finite-congruence formula with no functional selection in it. The conclusion compares **a prescribed** homogeneous geometric log functional $H$ over **one** number field $K$. See [the comparison](comparison.md) for what the existence results already furnish.

## 1 · Differentiation after imposing the two wires

Use $v$ nontrivial finite, $N=N_v$, $p_\lambda=p_{v,\lambda}$ as in [minorants](minorants.md), $B_\lambda=B_{v,\lambda}$ the whole-plane maximum when it exists, and $c_v$ as in [reverse (4)](reverse.md), allowing $-\infty$. Write $D_n$ for the two independent wires at $\pm ne_i$ of alphabet $2^n$. For nonzero $T$ define
$$
 c_v^*(T)=\inf_{n\ge1} c_v(TD_n),\qquad
 L_v(T)=\log N(T)-c_v^*(T)\ \in[0,+\infty].
\tag{1}
$$
Juxtaposition is tensor product. The same $D_n$ work at every finite place.

First, if $k\ge n$, each wire of $D_k$ can be supplied from the corresponding wire of $D_n$ by joining the ends to the new ends with two $2^n$-letter wires and adding an independent $2^{k-n}$-letter wire between the new ends. The contractions are integral and the cost of the new wires on each axis is exactly
$$
 (2(k-n)n+2k(k-n))\log 2=2(k^2-n^2)\log 2.
$$
This works with arbitrary extra tensor factors. By product subadditivity, integral monotonicity and the singleton bound on the new factors,
$$
 p_\lambda(TD_k)-H(D_k)\le p_\lambda(TD_n)-H(D_n).
\tag{2}
$$

Recall that for every nonzero $X$
$$
 c_v(X)=\lim_{\lambda\downarrow0}\frac{p_\lambda(X)-H(X)}{\lambda}
       =\inf_{\lambda>0}\frac{p_\lambda(X)-H(X)}{\lambda}.
\tag{3}
$$
Indeed in the short decompositions of [minorants §2](minorants.md), put all terms of $H$ below $m(H(X)-\eta)$ in $Z$. Their subexponential count costs $o(m)$, and the rest have log norm at most $m(p_\lambda(X)-H(X)+\eta+o(1))/\lambda$. Use ultrametricity, then let $\eta$ decrease. Conversely for any $a>c_v(X)$ take a subsequence with $X^m=E+Z$, $H(Z)\le m(H(X)-\eta)$ for a fixed $\eta>0$ and $\log N(E)\le ma$. Then $H(E)\le mH(X)+O(1)$ and $\log N(Z)\le m\max(a,\log N(X))$. For all sufficiently small $\lambda>0$, both terms have cost at most $m(H(X)+\lambda a)+O(1)$. This proves (3) by letting $m$ increase. In particular (2) makes the sequence in (1) decreasing. It starts at most at $c_v(T)$ by the singleton bound on $D_1$.

Assume any one of the equivalent local existence conditions of [anchors §1](anchors.md). Then
$$
 \boxed{c_v^*(T)=\lim_{\lambda\downarrow0}\frac{B_\lambda(T)-H(T)}{\lambda}
        =\inf_{\lambda>0}\frac{B_\lambda(T)-H(T)}{\lambda}.}
\tag{4}
$$
Indeed at each $\lambda$ the quotient is the infimum of the quotients in (3) for $X=TD_n$. This gives the lower bound. Keeping any one $n$ fixed as $\lambda$ decreases bounds the limsup by $c_v(TD_n)$. There is no uniformity assumption in $n$. In particular $c_v^*(T^m)=mc_v^*(T)$ by exact powers of $B_\lambda$, and $\lambda L_v(T)$ bounds the finite-price loss $H(T)+\lambda\log N(T)-B_\lambda(T)$ from above.

## 2 · One-shot tests for the loss

Use $\beta$ of [retention (2)](retention.md). For $m,n,j\ge1$ put $X=T^mD_n^j$ and $w$ the width of the union of the sites. Test any $K$-array $Z$ of that format with $N(X-Z)<N(X)$ and $H(Z)<H(X)$. Define its score by
$$
 \frac1m\log\frac{N(X)}{N(X-Z)}\
 \beta\!\left(\exp\frac{H(Z)-H(X)}{w}\right).
\tag{5}
$$
There is no bound on its height at other places. For integral primitive $T$ at $v$ the first factor is the precision in natural log units per copy. At a place above $p$ with ramification index $e$ this is $b\log p/(em)$ for exact order $b$. Scalar normalization of $T$ only rescales the test array by the corresponding $m$th power.

**Claim.** $L_v(T)$ equals the supremum of zero and the scores (5), even when it is infinite.

For the upper bound on a score, let $u$ be the argument of $\beta$ and $b=\log(N(X)/N(X-Z))$. For any $z>1$ and $0<t<1$ with $1+zu<z^t$, apply the retained-word calculation of [retention §2](retention.md) to $X^r=(Z+(X-Z))^r$. Keep the words with more than $tr$ letters $Z$. Re-expansion gives exponential decay relative to $\exp(rH(X)/w)$ by the factor $((1+zu)/z^t)^r$. This step uses only integer coefficients, scalar invariance and ordinary sums at width $w$. The discarded words together have log norm at most $r\log N(X)-(1-t)rb$ by ultrametricity and $N(Z)=N(X)$. Thus
$$
 c_v(X)\le \log N(X)-\beta(u)b.
\tag{6}
$$
By (1) and (4), $mc_v^*(T)=c_v^*(T^m)\le c_v(X)$ for $j=1$. The wire supply argument just below gives this inequality for all $j$. This proves the score bound when a local price exists.

If no local price exists, some $p_\lambda(D_n)<H(D_n)$ by [anchors §1](anchors.md). Then $c_v(D_n)<0$ by (3). For any $j\ge1$ and $k\ge jn$, the same wire supply as in §1 builds $D_k$ from $D_n^j$ with extra cost exactly $H(D_k)-jH(D_n)$, using $2^{jn}$ letters on the end connectors. Hence $c_v(TD_k)\le\log N(T)+j c_v(D_n)$ by (3). The construction with $T^m$ in place of $T$, keeping $D_n^j$ attached when applying (2), also gives $c_v^*(T^m)\le c_v(T^mD_n^j)$ as used above, whether or not a local price exists. In the case $c_v(D_n)<0$, this makes $L_v(T)=+\infty$ for **every** $T$, so the score bound holds here too.

For the reverse bound use just the following sequence. For each $m\ge1$ put
$$
 n_m=\lceil\sqrt m\rceil,\qquad X_m=(TD_{n_m})^m .
$$
Here (5) is evaluated at $n=n_m$ and $j=m$.

For each $m$ let $A_m$ be the supremum of zero and the numbers
$$
 \frac1m\log\frac{N(X_m)}{N(X_m-Z)}
 \quad\text{for}\quad H(Z)\le H(X_m)-m^{3/4}.
\tag{7}
$$
In fact
$$
 \boxed{L_v(T)=\lim_{m\to\infty} A_m.}
\tag{8}
$$
The width of $X_m$ is $O_T(\sqrt m)$, so $\beta(\exp(-m^{3/4}/w))\to1$. The score upper bound gives $\limsup A_m\le L_v(T)$ whenever the latter is finite.

For the other side take any fixed $r$ with $c_v(TD_r)<a<\log N(T)$. By [the common-length block argument](reverse.md) there are approximants to $(TD_r)^m$ at log error at most $ma$ with gap at least $m\eta$ for a fixed $\eta>0$ and all sufficiently large $m$. Supply $D_{n_m}^m$ from $D_r^m$ using the integral construction in §1 on each copy. Apply exactly the same operations to the approximant. Its gap stays at least $m\eta$ because the extra factors cost exactly the difference, and its error norm cannot increase. Hence $A_m\ge\log N(T)-a$ eventually. Vary $a,r$ to obtain (8), including the infinite case. The same approximants have $\beta$ tending to one and establish the claimed supremum of scores. This uses the order of quantifiers in (1). The small fixed gap may depend on $r$ and on the chosen error exponent.

More generally, $n_m\to\infty$ and a threshold $g_m$ with $1+n_m=o(g_m)$ and $g_m=o(m)$ work. The multiplicity of the two wires in $X_m$ matters. Moving a single pin out to radius proportional to $m$ could make the width of order $m$ and spoil the factor tending to one.

## 3 · Finite search for the same limit

Suppose $T$ has entries in $\mathcal O_K$. In (7) keep only $Z$ with entries in $\mathcal O_K$ and
$$
 \max_{\sigma:K\to\mathbb C}\max_i|\sigma Z_i|\le \exp(m^2).
\tag{9}
$$
Call the new maximum $A_{v,m}^{\rm fin}(T)$, including zero as a possible **score**. This list of arrays is finite by discreteness of $\mathcal O_K$ in the product of its infinite completions. It is the same list at every finite place. For any one $m$ only finitely many places have positive score, since there are finitely many nonzero differences and a positive score requires every entry of the difference to vanish modulo the prime.

The limit in (8) is unchanged. Indeed the fixed blocks for the lower bound have a common finite set of denominator primes, denominator exponents $O(m)$ and maximum entry size $\exp(O(m))$ at infinity. This follows by the word construction in [reverse §3](reverse.md) since the chosen block and its alphabet are fixed. The wire enlargements just append zero-one entries and identify matching letters. For any output entry the letters on the end connectors are determined by the output, so they copy an entry or give zero. In particular these bounds survive.

At the particular $v$, the approximant $Z$ is integral since $N(X_m-Z)\le e^{ma}< N(X_m)\le1$. Let $\mathfrak a_m$ clear its denominators away from $v$, with log absolute ideal norm $O(m)$ and coprime to the prime $\mathfrak p_v$. Choose $\alpha_m\in\mathfrak a_m$ congruent to one modulo $\mathfrak p_v^{Cm}$ with fixed positive integer $C$ large enough that $|1-\alpha_m|_v\le e^{ma}$. Use the Chinese remainder theorem and reduce the coordinates in an integral basis modulo the positive integer $\operatorname{Norm}(\mathfrak a_m\mathfrak p_v^{Cm})$. This integer lies in the product ideal, and has log $O(m)$. The new approximant $\alpha_m Z$ has the same $H$, still has log error at most $ma$ by the ultrametric inequality, and meets (9) eventually. The multiplier can depend on the place. There is no claim of one approximant optimal at every place.

## 4 · An exact test of the product inequality

Put
$$
 h_2(T)=\sum_{v\ {\rm finite}} n_v\log N_v(T)+
        \sum_{u\mid\infty} n_u\log\|T\|_{2,u}.
$$
Use the same relative local degrees as in [reverse](reverse.md). Scalar invariance follows from the product formula. For $T$ integral and nonzero,
$$
 \boxed{\lim_{m\to\infty}\sum_{v\ {\rm finite}} n_v A_{v,m}^{\rm fin}(T)
       =\sum_{v\ {\rm finite}} n_v L_v(T).}
\tag{10}
$$
The lower bound follows by restricting to arbitrary finite sets before taking the limit. For a finite right side the score bound gives the upper bound **simultaneously** at every place with the same factor $\beta(\exp(-m^{3/4}/w))\to1$. No sparsity assumption on the set of primes entering at successive lengths is needed.

For this fixed $H$ and $K$ the following are equivalent.

1. At all finite places there exist prices as in [ERH (4.3)][erh] for every $\lambda>0$, and their pointwise suprema satisfy (4.4) for all $T,\lambda$.
2. For every nonzero integral $T$ the limit on the left of (10) is at most $h_2(T)$. Even a liminf bound suffices.
3. For every such $T$, every finite set of finite places and any one test (5) at each, the sum of the scores weighted by $n_v$ is at most $h_2(T)$.
4. For every such $T$, every $n\ge1$ and every finite set $J$ containing the places where $N_v(T)\ne1$,
$$
 \sum_{v\in J}n_v c_v(TD_n)+\sum_{u\mid\infty} n_u\log\|T\|_{2,u}\ge0 .
\tag{11}
$$
The archimedean norm here is that of $T$ **without** the extra wires.

Indeed 2 and 3 each say $\sum n_v L_v(T)\le h_2(T)$ by §§2–3. This also follows from 4 using monotonicity in $n$ on each finite set. Conversely that bound implies 4 by dropping nonnegative losses. Applied to the unit the bound gives local existence at every place by §2. By (4) it then implies 1, with convergence by comparison and extension to arbitrary nonzero $K$-arrays by the product formula. For the reverse, apply 1 on a finite set of places, omitting nonnegative losses. Divide by $\lambda$ and take $\lambda\downarrow0$ using (4). This proves the bound for every finite sum.

This argument also works if a single $\lambda$ works for **all placements** in 1. Scale placements and rescale local prices as in [reverse §1](reverse.md). The same equivalences hold with a consistent replacement of the infinite norm by the entrywise absolute sum. Neither equivalence on its own changes that norm. At a trivial valuation there is no arithmetic loss, and the formula with a nontrivial residue prime does not apply.

## 5 · Scope

This gives the exact worst loss over $\lambda$ for the **pointwise supremum**, on the original field. The finite searches are mathematical tests conditional on evaluating $H$. Their formats can be enormous and the proof gives no effective lower convergence rate. The unlabelled quantity $c_v(T)$ can be used in (11) in the necessary direction. A direct equality $c_v(T)=c_v^*(T)$ at an individual place has not been used or proved here. Nor does (10) produce a law whose average attains every maximum. [Rodgers Theorem 4.6][r4] gives (11) under the rational residual hypothesis, by a stronger labelled result at all places. The equivalence above needs neither the passage to the algebraic closure nor the binary extraction theorem.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

# V88 · Two crossing wires determine the local comparison

**Status.** Hand theorem for review. We use the [regularized envelope and its additive minorants](minorants.md), the integral shifted crossing inequality in [V88.Rates](lean/V88/Rates.lean), AAC convexity over a valued ring, and the OpenAI mean-width theorem on the residue field. The latter is a theorem for ordinary spectral spaces. We pass to the residue field before using it. See §3 for the exact dependencies.

## 1 · Local existence and the target value

Fix one homogeneous geometric log functional $H$ over a number field $K$, a **nontrivial** finite place $v$, and $\lambda>0$. Use $p=p_{v,\lambda}$, $q_S$ and $\mathcal M$ of [minorants](minorants.md), $N(T)=\max_i|T_i|_v$, and $w$ the Euclidean width. A local price means exactly the [ERH §4.2][erh] rules on $K$ with $P\le H+\lambda\log N$, including the prescribed direct sums. No assertion concerning simultaneous probability laws or product inequalities is part of this definition.

Write $e_1,e_2$ for the fixed coordinate vectors. Let $D(q)$ be the product of two $q$-letter wires between $\pm e_1$ and between $\pm e_2$. Put $D_n$ at the four points $\pm ne_i$ with alphabet $2^n$ on each wire, so $H(D_n)=4n^2\log 2$. The wire letters on the two axes are **independent**.

The following are equivalent.

1. For every $q\ge2$ and every $v$-integral lift $U$ of $D(q)$ modulo the maximal ideal at $v$, $H(U)=4\log q$. At $K=\mathbb Q$, $v=2$ this is [Eto's (Ex)][ex]. For the converse direction it suffices to test $q=2^a$, $a\ge1$.
2. There is a local price at some $\lambda>0$.
3. There is a local price at each $\lambda>0$.
4. For some $\lambda>0$, $p_{v,\lambda}(D_n)=H(D_n)$ for an unbounded sequence of $n$.
5. The residue field has a plane spectral geometry $H_0$ satisfying $H_0(\bar T)\le H(T)$ whenever $N(T)=1$. Its scalar convention is trivial and the placement is unchanged.

When these statements hold, the pointwise supremum $B_{v,\lambda}$ over the whole-plane local prices is a maximum at every nonzero $T$, and
$$
 \boxed{B_{v,\lambda}(T)=
 \lim_{n\to\infty}\big[p_{v,\lambda}(T\otimes D_n)-4n^2\log2\big]
 =\inf_{n\ge1}\big[p_{v,\lambda}(T\otimes D_n)-4n^2\log2\big].}
\tag{1}
$$
This specifies a single sequence of two extra labels, independent of $T$, $K$, $v$, $H$ and $\lambda$. Attainment is for a chosen tensor. There is no assertion of one maximizer for all tensors.

## 2 · Two axes force every distance

For $P\in\mathcal M$ put $d(x,y)=P(D_{\{x,y\}}(2))/\log2$, with distance zero on the diagonal. It is a nonnegative pseudometric by projection and wire composition. It satisfies $d(x,y)\le|x-y|$ by dominance. Assume
$$
 d(-Re_i,Re_i)=2R\qquad(i=1,2)
\tag{2}
$$
for arbitrarily large common $R$. We prove $d$ is Euclidean everywhere, without assuming translation or rotation invariance of $P$.

Take arbitrary $a,b\in\mathbb R^2$ with both coordinate differences nonzero. Reflect the **coordinate directions used to name the terminals** so $a-b=t e_1+u e_2$ with $t,u>0$. Condition (2) is unchanged by swapping the ends of either labelled wire. Put $s=t^2+u^2$ and choose $0<\delta<s$. Apply the integral shifted crossing inequality [Rates.limiting](lean/V88/Rates.lean) with parameters $t,u,\delta$, first terminals $Re_1,-Re_1$, second terminals $Re_2,-Re_2$, and the following two pairs of auxiliary positions.

* For the first cut use $a,b$.
* For the reversed second wire use $a'=(t e_1-u e_2)/2$, $b'=-a'$.

In detail the inequality bounds $2R(t+u)$ above by the larger of
$$
\begin{aligned}
 &t[d(Re_1,a)+d(-Re_1,b)]
  +u[d(Re_2,a)+d(-Re_2,b)]+\sqrt{s+\delta}\,d(a,b),\\
 &t[d(Re_1,a')+d(-Re_1,b')]
  +u[d(-Re_2,a')+d(Re_2,b')]+\sqrt{s-\delta}\,d(a',b').
\end{aligned}
\tag{3}
$$
This inequality applies to $\mathcal M$ directly. The [crossing proof](rigidity.md) uses factorizations over the integers, local contractions of norm at most one, the value of wires at their own distances from (4) of minorants, and an ordinary two-term sum bound on the fixed set of eight positions. It does not need a Euclidean distance in advance. The crossing dimension tends to infinity for each **fixed** $R$ before $R$ increases.

Bound every distance above by its Euclidean length except $d(a,b)$. For a fixed vector $x$ and unit vector $e$ use $|Re-x|=R-e\cdot x+o(1)$ as $R\to\infty$. Each of the two terminal contributions in (3), summed over the four terminals, is bounded above by $2R(t+u)-s+o(1)$. Subtract $2R(t+u)$ and let $R$ increase. We obtain
$$
 s\le \max\{\sqrt{s+\delta}\,d(a,b),\sqrt{s-\delta}\sqrt s\}.
$$
The second term is strictly smaller than $s$. Letting $\delta\downarrow0$ gives $d(a,b)\ge\sqrt s$. Since $d$ is a pseudometric bounded by Euclidean distance it is continuous in the Euclidean coordinates, covering vanishing differences. This argument also works if both deficits in (2) tend to zero in absolute value.

## 3 · From the distances to all label widths

Suppose now that $P\in\mathcal M$ has the Euclidean wire metric. First $P$ is convex in the simultaneous placements. Here are the details of the interface. On $\mathcal O_K$ take the zero **seminorm** for testing forms and the separate absolute value $|\cdot|_v^\lambda$. The proof of [finite §3](finite.md) makes $\exp P$ an AAC functional. Only the ordinary sum inequality at a finite upper width, product and scalar laws, and integral restrictions are used in that direction. Apply [AAC `comap_le_of_isBetween`][convex] along segments in the Euclidean metric. A common denominator and the scalar rule transfer convexity to all $K$-arrays. The movement bound follows from wire transport in each direction.

For a nonzero residue tensor $\bar T$ over $\kappa_v$, choose any $v$-integral lift $T$ of norm one. At any placement $y$ put
$$
 P_0(\bar T;y)=\lim_{\rho\downarrow0}\rho^{-1} P(T;\rho y).
\tag{4}
$$
At coincident sites $P(T;0)=0$ by projection and dominance. Thus convexity gives this limit, between zero and $H(T;y)$. Two lifts differ by an array $E$ with $N(E)<1$. If $E\ne0$, its price at $\rho y$ is at most $\rho H(E;y)+\lambda\log N(E)$, bounded above by a strictly negative constant for small $\rho$. The ordinary soft sum inequalities at width $\rho w(y)$ in both directions show the limit is independent of the lift. Indeed the lift prices are nonnegative and after division by $\rho$ the error is bounded by $w(y)\log(1+\exp(-c/(\rho w(y))))$ with $c>0$ at positive width. At zero width the maximum gives equality.

Take zero price in the exponential convention for zero arrays. Products, local restrictions, grouping and dummy legs descend by lifting the local matrices integrally. Equality labels lift as equality labels. Put $b_0(S)=P_0(D_S(2))/\log2$. By projection to wires $b_0(S)$ is positive on sets of positive diameter. Divide the direct-sum law (4) of [minorants](minorants.md) at $\rho y$ by $\rho$ and take the limit, using $b_P(\rho S)/\rho\to b_0(S)$. The resulting direct sum is at $b_0(S)$. Zero terms can be omitted. This is a spectral space over $\kappa_v$ with Euclidean wire metric, with the normalization $\exp(P_0/b_0(S))$ on each finite positive-diameter set. It is homogeneous by changing the variable in (4).

By [OpenAI ETG Theorem 5.3][width] on this **ordinary** spectral space, $b_0(S)=w(S)$. Convexity at the origin and the upper bound now give
$$
 w(S)=b_0(S)\le b_P(S)\le w(S).
$$
Hence $P$ has the required direct sums everywhere. Together with the preceding laws it is a local price. The residue geometry satisfies condition 5 of §1. This proof uses neither homogeneity of $P$ nor a scalar-trivial interpretation of a nontrivial local valuation.

## 4 · The existence criterion

Condition 2 implies 5 by §3 since a local price has the right wire metric. Condition 5 implies 1, since the residue product of wires has value $4\log q$ and $H(U)\le4\log q$ for every nonzero array of this format. For the upper bound send four $q$-letter wires from the origin to the four sites and contract there using the desired coefficients. For $K=\mathbb Q$ the choice of $v$-integral lifts instead of ordinary integral lifts changes nothing. Clear a denominator prime to the residue characteristic by a multiplier congruent to one. In general clear denominators by a scalar in $\mathcal O_K$ equal to one modulo the prime and in the required powers of the finitely many other denominator primes, by the Chinese remainder theorem.

Assume 1 for the powers of two. Take any decomposition of $D_n^{\otimes m}$ over $K$ and discard all terms with $N<1$. The sum $U$ of the remaining terms is $v$-integral even if the separate terms are not. It reduces to the required product of wires of size $2^{nm}$. By homogeneity and 1 we have $H(U)=mH(D_n)$. By the sum inequality for $H$ and $\lambda\log N\ge0$ on retained terms, the decomposition in (1) of minorants costs at least $mH(D_n)$. The singleton decomposition attains this. Thus $p(D_n)=H(D_n)$ for **every** $n,\lambda$.

Given condition 4, choose $P_n\in\mathcal M$ attaining $p(D_n)$ by [minorants (3)](minorants.md) along the sequence. Each of its two axis distances at radius $n$ is maximal since the weighted sum is maximal. The triangle inequality and the Euclidean upper bound then give equality on the two segments, hence at all smaller radii. A cluster point in $\mathcal M$ satisfies (2) for every fixed radius. Apply §§2–3 to obtain a local price. This proves 4 implies 2, and the argument from 1 works for every $\lambda>0$, proving 3. The other implications are immediate.

## 5 · The maximum and the possible difference

If a local price exists it is bounded by $p$ and evaluates every $D_n$ at $H(D_n)$. Hence each adjusted term of (1) is at least $B(T)$. Let $P_n$ attain $p(TD_n)$ in $\mathcal M$. Projecting $T$ to a largest entry gives
$$
 0\le H(D_n)-P_n(D_n)\le d(T)-\lambda\log N(T)=H(T),
$$
where $d$ on the right is the upper price from [minorants (1)](minorants.md). Every axis deficit at radius $n$ is thus at most $H(T)/(n\log2)$, as the alphabet is $2^n$. The deficit on a smaller concentric interval cannot exceed that on the larger one. Every cluster point of this sequence as $n$ increases satisfies (2), and so is a genuine local price. Take a subnet along the limsup of the adjusted terms. Its limiting value at $T$ is at least that limsup, which proves (1) and attainment.

For every finite $S$ containing the original sites, write $S_n=S\cup\{\pm ne_1,\pm ne_2\}$. By (5) of minorants,
$$
 B(T)\le q_{S_n}(T)\le p(TD_n)-H(D_n),\qquad
 B(T)=\inf_{U\supseteq S,\ U\ {\rm finite}} q_U(T)=\lim_n q_{S_n}(T).
$$
In particular a strict loss from $q_S(T)$ to $B(T)$ occurs **if and only if** one can exhibit a finite $n$ with $p(TD_n)-H(D_n)<q_S(T)$. Neither equality at the original $S$ nor a strict example follows from the criterion alone. This is the precise comparison with the fixed-support stabilization in [R1 Definition 5.19][r1] at its scalar convention.

At the **trivial** absolute value $r_S=p=H$ by the ordinary sum bound for $H$, and $H$ itself is an admissible price attaining the supremum. There is no nontrivial congruence test from §4 in that case.

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[ex]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[convex]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Convexity.lean#L268-L311
[width]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25
[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-6.md

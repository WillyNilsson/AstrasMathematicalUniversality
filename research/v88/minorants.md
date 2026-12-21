# V88 · What the local decomposition actually maximizes

**Status.** Hand proof for review. We use regularization as in OpenAI ADL §A7 and [Rodgers R2 Lemma 3.4][r3], and selection as in [R2 Lemmas 4.1 and 4.2][r4]. The use of these arguments here is to keep track of the exact constraints on the maximizing functions. [Two crossing wires](anchors.md) then impose the missing geometric constraint.

## 1 · Three quantities

Let $K$ be a number field, $v$ a finite place with the usual nontrivial absolute value, and $\lambda>0$. Fix one homogeneous geometric log functional $H$ over $K$ as in [OpenAI ERH §4.2][erh]. Write $N(T)=\max_i|T_i|_v$ and $w(S)$ for half the perimeter of the convex hull of a nonempty finite set $S$ of sites. Group legs at the same site, and include trivial legs as needed. For a cost $a_i$, use $\operatorname{soft}_w(a_i)=w\log\sum_i e^{a_i/w}$ at positive width and the maximum at zero. All prices are $-\infty$ at zero.

For $T\ne0$ on $S$ set
$$
 d(T)=H(T)+\lambda\log N(T),\qquad
 r_S(T)=\inf_{T=\sum_i T_i}\operatorname{soft}_{w(S)}(d(T_i)),\qquad
 p(T)=\lim_{n\to\infty}\frac1n r_S(T^{\otimes n}).
\tag{1}
$$
Use finite decompositions over $K$ in the same format, omitting zero terms. Let $D_A(q)$ be the unit equality tensor on $A$ of alphabet size $q$. For finite $S$ containing the sites of $T$, define
$$
 q_S(T)=\inf_{D}\big(p(T\otimes D)-H(D)\big),
\tag{2}
$$
over products of equality tensors on nonempty subsets of $S$, empty product allowed. At $K=\mathbb Q$, $\lambda=1/\log p_{\rm prime}$, these use exactly the correction $-\operatorname{ord}_{p_{\rm prime}}$ and the three operations in [Rodgers R1 Definition 5.19][r1] for distinct grouped sites of positive width. At coincident sites use the grouping convention. The final candidate is $B(T)$, the supremum over actual local prices in [ERH (4.3)][bound] on the **whole plane**. Assume that family is nonempty for statements about its maximum. The existence test in [anchors](anchors.md) has no such assumption.

## 2 · Power regularization

On a fixed finite set $S$, $r_S$ is subadditive on products, has the soft sum bound for ordinary sums by concatenation, has the exact scalar shift $\lambda\log |a|_v$ and is monotone under local $v$-integral matrices. For products use the product of the decompositions and the additivity of $d$ on products. For the last property apply the maps termwise. We have
$$
 \lambda\log N(T)\le r_S(T)\le d(T)
$$
by $H\ge0$, ultrametricity and the singleton decomposition. Subadditivity gives the limit in (1). Bounds, scalar shifts, integral monotonicity and product subadditivity pass to it, and $p(T^n)=np(T)$. Here and below $T^n$ means an ordered tensor power. For the ordinary sum inequality at $w(S)$, expand $(A+B)^n$. A word with $j$ letters $A$ has $r_S$ at most $jp(A)+(n-j)p(B)+n\epsilon+O_\epsilon(1)$ by regrouping and convergence for powers of each letter. Sum at width $w(S)$, divide by $n$ and send $\epsilon$ to zero. At width zero use the maximum.

Here is why $p(T)$ is independent of adding unused sites. For every $\epsilon>0$ choose a fixed power $m$ and a decomposition within $m\epsilon$ of $mp(T)$ in soft cost. In its $k$th power group terms by counts. Within each group the $d$ costs are identical. Its sum has $H$ bounded by the common $H$ plus $w(S)$ times log count, and $N$ at most the common norm, so its $d$ is at most the soft cost of the full expansion. There are polynomially many groups for fixed $m$ and decomposition. Append fewer than $m$ ordinary factors for leftover powers. In particular there are decompositions at all large $n$ of subexponential length and maximum $d$ at most $n(p(T)+\epsilon)+O(1)$. The same decompositions after padding work at any larger **fixed** width, giving the same upper bound per copy. The reverse follows by monotonicity of soft cost in the width, or by projecting dummy coordinates. This proof works also if one begins with $w(S)+\lambda$ in (1), as in [R2 §3.2][r3], because $v$ is finite.

## 3 · Maximizing without prescribing the width

Let $\mathcal M$ consist of log functions $P$ on the whole plane, finite off zero, additive on products, invariant under grouping and dummy legs, monotone under $v$-integral local maps, with the scalar shift $\lambda\log|a|_v$, bounded above by $d$ and satisfying the ordinary soft sum bound at $w(S)$ on each support. We include the unit value zero. No equality for the values of shared labels is imposed.

**Claim.** For every nonzero $T$,
$$
 p(T)=\max_{P\in\mathcal M} P(T).
\tag{3}
$$
Indeed any such $P$ is bounded above by $r_S$, then by $p$ on taking powers. We recall the attainment argument to specify the support issue.

Work first on one finite set $S$, using the common upper width $w(S)$ even for tensors with smaller support. Start with $f=p$. Given a nonzero $V$, replace $f$ by
$$
 f_V(X)=\lim_{m\to\infty}\big(f(V^m X)-mf(V)\big).
$$
The sequence decreases by product subadditivity. Projecting $X$ to a largest entry gives a lower bound $\lambda\log N(X)$ since $f$ has exact powers and scalar shifts. Splitting $2m$ copies gives product subadditivity of the new function. Taking multiples of a power index gives exact powers. Factoring out the unchanged auxiliary product preserves the scalar rule, uniform sum inequality and local monotonicity. Shifting $m$ gives exact additivity against $V$ and preserves $f(V)$. Additivity against any factor already treated, including its value, is preserved. Use finite ordinal alphabets and well-order the nonzero tensors on $S$, starting with the desired $T$, taking pointwise decreasing limits at limit stages. All inequalities and all established equalities persist. This gives a product-additive minorant attaining $p(T)$.

For any nonempty $A\subseteq S$, $P(D_A(m))=b_P(A)\log m$ by monotonicity in $m$ and additivity on products. Compare powers with consecutive powers of two. Here $0\le b_P(A)\le w(A)$ by projection and the bound $d$. For a direct sum over $A$ group the words in its $n$th power by counts $n_i$. A group is locally equivalent, by coordinate permutations, injections and projections, to the product of the corresponding powers of the terms and a shared label of size $\binom{n}{(n_i)}$ on $A$. Projection bounds the value below by the largest group value. The ordinary sum adds at most the fixed $w(S)$ times the log of a polynomial in $n$. Taking roots in exponential form, or taking the maximum at $b_P(A)=0$, yields
$$
 P(\textstyle\bigoplus_A X_i)=\operatorname{soft}_{b_P(A)}(P(X_i)).
\tag{4}
$$
Folding by integral matrices recovers the ordinary sum bound on $A$ at its **own** upper width. The same argument applies when some terms vanish.

Finitely many desired conditions now fit in a common finite site set containing the sites of $T$, and (1) is independent of this enlargement. For all nonzero arrays the intervals $[\lambda\log N(X),d(X)]$ are compact. The stated laws are closed conditions in their product, omitting trivial zero cases. Compactness gives a simultaneous $P$ attaining $p(T)$ on the whole plane. This proves (3). The construction can be made with just one finite set $S$ throughout when no extension is requested.

## 4 · Pinning the labels on one finite set

Assume $p(D)=H(D)$ for every product of labels on subsets of $S$. This holds in particular in the presence of a whole-plane local price dominated by $d$. Then
$$
 q_S(T)=\max\{P(T):P\in\mathcal M,\ b_P(A)=w(A)
                          \text{ for every nonempty } A\subseteq S\}.
\tag{5}
$$
The same maximum results if $P$ is required only on $S$. Each feasible $P$ is bounded by the right side of (2) for every product there. For the other direction, let $D_*$ be the product of one binary label on each nonempty subset of $S$. For $m\ge1$ take a maximizer $P_m$ of $p(TD_*^m)$. Then
$$
 P_m(T)\ge p(TD_*^m)-mH(D_*)\ge q_S(T).
$$
By projecting $T$ to a largest entry the middle term is at least $\lambda\log N(T)$. Consequently
$$
 0\le m\big(H(D_*)-P_m(D_*)\big)\le d(T)-\lambda\log N(T)=H(T).
$$
A cluster point has every required binary cost, since all the deficits are nonnegative. Equation (4) and (5) follow, and the adjusted costs for $D_*^m$ tend to $q_S(T)$. No multiplication of unrelated pointwise suprema is involved.

In the presence of a whole-plane admissible price this gives $B(T)\le q_S(T)\le p(T)$. [The next note](anchors.md) identifies precisely what happens when the allowed positions for the extra labels increase. Equations (3) and (5) do not say that the same $P$ maximizes every coordinate.

[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-6.md
[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[bound]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

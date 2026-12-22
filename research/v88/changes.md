# V88 · What changing the representation does

[Profile theorem](contacts.md) · [One complete family of tests](allcovers.md) · [Information retained by the tests](readmarks.md) · [Checks](coverchecks.md)

**Scope.** These transformation rules hold along actual sequences with the indicated limits. They use no abc estimate. They also define a transformation of candidate data satisfying the individual restrictions of [equation (1)](contacts.md), even before imposing the total bound two.

## 1 · One variable over a fixed field

Let $f:\mathbb P^1\to\mathbb P^1$ be a nonconstant rational map of degree $D$ over a fixed number field $K$. Write $j$ for a closed point of the target and $i\mid j$ for the distinct closed points above it. Use $d'_j,d_i$ for their degrees over $K$ and $l_i$ for the local degree of $f$ at each geometric point of $i$. Thus $\sum_{i\mid j}l_i d_i=Dd'_j$.

For a profile $(\delta,z,\alpha)$ of a sequence $P$, the profile of $f(P)$ along the **same sequence** satisfies
$$
 \boxed{\quad
 D\delta'_j=\sum_{i\mid j}\big(\delta_i+(l_i-1)d_i\big),\qquad
 z'_v=f(z_v),\qquad
 D\alpha'_{j,v}=\sum_{i\mid j} l_i\alpha_{i,v} .
 \quad}
 \tag{5}
$$
In particular the rules for the two kinds of loss differ. Prime counts ignore repeated hits of the same divisor. Local orders count them with multiplicity.

**Proof.** Write $f$ in relatively prime homogeneous coordinates of degree $D$. Pulling back an equation $G_j$ gives a nonzero constant times $\prod_{i\mid j}F_i^{l_i}$. We have $h(f(P))=D h(P)+O_f(1)$ as in [the marked-line reduction](contactupper.md). At each fixed place, coefficient factors and the ratio of output norm to input norm to the $D$th power have bounded logarithms. Hence the local quantity $e'_{j,v}(f(P))$ equals $\sum l_i e_{i,v}(P)+O_{f,j,v}(1)$. For the truncated count we have instead
$$
 T'_j(f(P))=\sum_{i\mid j}T_i(P)+O_{K,f,j}(1).
$$
Outside the bad reduction and factorization primes the condition of a positive order is the union. Distinct factors have no common reduction away from their pairwise resultants. The remaining finitely many primes have bounded cost in a truncated count. Dividing by height proves (5). No assertion is uniform over a sequence of changing maps.

For $a_i=\sum_v\alpha_{i,v}$, subtract the speed formula from the first formula to get
$$
 D(\delta'_j-a'_j)=
 \sum_{i\mid j}\big((\delta_i-a_i)+(l_i-1)(d_i-a_i)\big).
 \tag{6}
$$
Ramification can **create** a contribution from primes moving to infinity. For example take $\delta_i=0$ everywhere. Under squaring the marks zero and infinity each acquire deficit $1/2$, although the fixed-place speeds stay zero.

## 2 · The measure and its composition rule

Put mass $\delta_i/d_i$ at each geometric root of $F_i$, defining a Galois-invariant measure $\mu$ on $\mathbb P^1(\overline K)$. This is a countable collection of individual weights. Finiteness of total mass is not required for (5). Let $R_f$ put mass $l_x-1$ at each point $x$ of local degree $l_x$. Then
$$
 \mu'=\frac{f_*(\mu+R_f)}{D}.
 \tag{7}
$$
Each geometric point of $j$ has $d_i/d'_j$ preimages belonging to $i$ by Galois symmetry. This proves (7). The local degrees multiply, so $R_{g\circ f}=R_f+f^*R_g$ with multiplicities in $f^*$, and $f_*f^*R_g=D R_g$. Thus (7) composes exactly. For finite total mass $M$, Riemann–Hurwitz gives
$$
 M'-2=(M-2)/D.
$$
For infinite mass the output mass stays infinite. The individual atom cap one and all local constraints are preserved by (5) and (6) even when $M>2$. For instance the assignment of mass one to each of $0,1,\infty$ and zero local speeds passes these tests on every cover. Consequently **consistency of transformation alone does not force the shared arithmetic bound**.

## 3 · Extending the field of a fixed sequence

For a fixed finite extension $L/K$, retain the same points $P\in\mathbb P^1(K)$. Suppose $F_i$ splits over $L$ into distinct factors of degrees $s_j$. Then
$$
 \delta_j^L=(s_j/d_i)\delta_i.
$$
In particular the geometric mass function $\mu$ itself does not change.

To see this, first use a finite Galois extension $E/K$ containing $L$ and splitting the one form. Outside finitely many primes the sum of the truncated counts of its linear factors over $E$ equals the original count. For each prime hit, each place above it counts just one root and the normalized weights upstairs sum to the original weight at unramified primes. Galois transitivity makes the counts of individual roots equal, since the argument $P$ is fixed. Bad primes contribute $O(1)$. Grouping the roots of each intermediate factor and applying the same union argument to $E/L$ gives the formula. Heights in these normalizations are absolute.

At $w\mid v$ the limiting position is the image of $z_v$ in $L_w$. If $\alpha_{i,v}>0$, exactly one factor over $L$ vanishes there. Its speed is $[L_w:K_v]\alpha_{i,v}/[L:K]$. All other factors have speed zero. This follows by locally factoring the equation, using the ratio of the two weights. It applies also at real places becoming complex. This is a claim for a fixed base sequence, with no assertion that arbitrary data over $L$ descend.

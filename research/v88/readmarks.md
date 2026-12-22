# V88 · Exactly what the global readings retain

[The fixed array](allcovers.md) · [Profile theorem](contacts.md) · [Formal and independent checks](coverchecks.md)

**Hand theorem.** Fix $K$, and use candidate profiles of finite total mass $M$, including every profile satisfying (1). For $m\ge1$ consider all nonconstant $f\in K(t)$ of degree **at most** $m$. Put $a_i^\infty=\sum_{v\mid\infty}\alpha_{i,v}$.

| Available readings from (8) | Exactly the data determined |
|---|---|
| All normalized rank losses $\rho_f$ | $\delta_i$ at every closed point of degree $d_i\le m$ |
| All normalized determinant heights $H_f$ | $a_i^\infty$ at every such point |
| Both | These two lists together |

“Exactly” means that two profiles give the same indicated readings if and only if the corresponding lists agree. There is also an order statement. Smaller rank loss for every map is equivalent to coordinatewise **larger** deficit on the relevant list. The corresponding statement holds for determinant height and infinite-place contact. No map of higher degree and no estimate uniform over changing maps is needed to read a degree-$m$ mark. The converse realization of candidate examples uses fixed-field abc as in [the classification](contacts.md).

## 1 · Why the degree is necessary

All six targets are $K$-rational. Every preimage of one of them has degree at most $\deg f$. Equations (5) and (8) therefore give the forward dependence and the order direction from the data to the readings.

For example, over $\mathbb Q$ compare the zero profile with one unit of deficit at $X^{m+1}-2Y^{m+1}$ alone, with all speeds zero and identical local limiting positions. The polynomial is irreducible by Eisenstein. Both candidates are realized under abc and agree for **every** map of degree at most $m$. They are distinguished at degree $m+1$ by the construction below.

## 2 · Recovery using ranks alone

More generally let $I$ be a nonempty finite set of marks of total degree $D$. Take $F=\prod_{i\in I}F_i$ and a form $G$ of degree $D$ with no common root with $F$. A power of a linear form suffices. For positive integers $n$ use the degree-$D$ maps
$$
 f_n=\frac{3nF}{nF+G}.
$$
Every point of $I$ maps to zero. At each zero of $G$ the image is 3, outside the six marks. With $U_n=f_n^{-1}(A)$ and $V_n=f_n^{-1}(B)$ define the corrected reading
$$
 L_n=D(3+3\tau-\rho_{f_n})-r_{U_n}-\tau r_{V_n}
     =\delta_{U_n}+\tau\delta_{V_n}.
 \tag{11}
$$
Ramification is determined solely by the chosen map. It can be computed as the sum of the degrees lost upon taking the squarefree parts of the three fibers in each group. These are geometric corrections and require no arithmetic data about the input sequence.

The other five target values correspond to
$$
 nF/G\ \in\ \{1/2,-1,2,-1/4,1/5\}.
$$
For distinct integers $N<n\le2N$ their extra preimages are disjoint across the different maps. Indeed the ratio of two parameters is strictly between $1/2$ and $2$, and no ratio of two distinct listed values lies in that interval. The preimages are also disjoint from $I$. Thus for every $N\ge1$
$$
 \delta_I\le \min_{N<n\le2N} L_n\le
 \frac1N\sum_{N<n\le2N} L_n
 \le\delta_I+\frac{M-\delta_I}{N}.
 \tag{12}
$$
This gives an explicit error bound, at most $2/N$ for (1). The bound is for ideal limiting readings. If each measured $\rho$ is within $\epsilon$ of its limit, add $D\epsilon$ to the error. No general rate for convergence to these limiting readings is asserted.

Taking $I=\{i\}$ proves the rank assertion including the order converse. In particular a difference at one mark can always be detected at its own degree, even if other coordinates differ as well.

## 3 · Recovery of contact at infinity

Use instead
$$
 g_n=3+\frac{G}{nF}.
$$
Now every selected mark maps to infinity with degree one locally since $F$ is squarefree. The only other contribution to $4D(1-H_{g_n})$ comes from the fiber $g_n=1/2$, with multiplicity. For any one infinite place with limit outside $I$, its limiting position can be in this fiber for **at most one** $n$. At a limit in $I$ the fiber is impossible. Consequently
$$
 3a_I^\infty=\min_{1\le n\le s+1} 4D(1-H_{g_n}),
$$
where $s$ is the number of archimedean places of $K$. This proves the remaining claim. If one also keeps the normalized **full order at a fixed place**, the analogous formula with $n=1,2$ and the local positive contact sum $3\alpha'_{\infty,v}+\alpha'_{1/2,v}$ recovers $\alpha_{I,v}$ there.

## 4 · Two ways information can disappear

**Omit the place labels.** Over $\mathbb Q$ set $\delta_0=1$, all other deficits zero and all local limiting positions equal to zero. Put one unit at the prime 2 in one profile and no fixed-place speed at all in the other. The latter loss comes entirely from moving primes. Both satisfy (1). They agree on **every** global reading in (8) after **every** rational substitution. A single full local order separates them. Thus even a complete set of tests of the global bound need not identify a local witness.

**Restrict the coefficient field.** If the points are over $K$ but all maps are taken over $\mathbb Q$, group the closed points over $K$ by the same closed point over $\mathbb Q$. At degree at most $m$ the tests recover exactly the sums of $\delta_i$ and $a_i^\infty$ in each group of **rational-field degree** at most $m$. Indeed preimages of the rational targets are unions of entire groups with equal local degree within each group. Conversely take $F$ to be the irreducible equation over $\mathbb Q$ and $G$ over $\mathbb Q$ in the two constructions. For example, unit deficit at $\sqrt2$ and unit deficit at $-\sqrt2$ over $\mathbb Q(\sqrt2)$ with zero speeds give identical readings for all maps over $\mathbb Q$. A linear map over $\mathbb Q(\sqrt2)$ can separate them.

Rational substitutions already suffice for the [total bound](allcovers.md). Distinguishing its individual summands over a larger field can require the larger coefficient field.

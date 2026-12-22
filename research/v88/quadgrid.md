# V88 · Measuring the difference between exact and approximate information

[Grid proof](quadgridproof.md) · [Reading sizes and examples](quadgridratio.md) · [Scope and handoff](quadgridchecks.md)

**Claim for review.** Imagine knowing how to tell the two wires from a cheaper substitute using one integer linear combination. How large must the coefficients be? Under the real-error square test there is a small certificate. If the test fails, even combinations vastly longer than that must be completely uninformative for some substitutes. The large gap recurs at every sufficiently large alphabet size.

Use the assumptions of [unitrow](unitrow.md) with $P$ symbols, $t=\log P$ and $H$ the largest Euclidean norm over embeddings. In particular $F$ is an ordinary plane flat over a fixed number field, and $F_0$ its rational restriction. Define
$$
 \lambda_P(U)=\min\{\ H(h):h\in O^{P^4},\ h\cdot U=0,\ h\cdot D(P)\ne0\ \}.
$$
Every nonzero discounted $U$ is nonproportional to $D(P)$. Thus there is such an integral row using just two entries of $U$. Its norm is at most $H(U)$. A minimum exists by discreteness and finiteness of bounded subsets of the lattice. In particular $1\le\lambda_P(U)\le H(U)$. This test can use **any nonzero** integer reading, including even ones.

## 1 · Two possibilities

Exactly one of the following holds, by the hand proofs here and in the preceding comparisons.

**If $F_0$ satisfies (Err).** For every $\epsilon>0$ and all sufficiently large $P$, all nonzero integral $U$ satisfying
$$
 H(U)\le e^{t^2},\qquad F(U)\le (4-\epsilon)t
$$
admit a **unit** reading of norm at most $C_K P^{11+12[K:\mathbb Q]}$. In particular $\lambda_P(U)$ is at most this bound. This follows directly from [the field unit theorem](unitrowfield.md), since the threshold there is $O_K(1+\log t)$. The smaller radius $C'_K P^{11}$ already suffices for a nonzero reading.

**If $F_0$ fails (Err).** There exist $\epsilon,\eta,C>0$ such that for every sufficiently large integer $P$ and **every real $A$** with
$$
 C t\le A\le t^2
$$
there is a nonzero $U$ with rational integer entries such that
$$
 \boxed{\quad H(U)\le e^A,\qquad F(U)\le(4-\epsilon)t,\qquad
                   \lambda_P(U)>e^{\eta A}.\quad} \tag{22}
$$
In fact every $O$-row of **entry** house at most $e^{\eta A}$ killing $U$ kills $D(P)$ exactly. The same choice of constants and integer arrays works simultaneously in every number field for every extension of this $F_0$. Here the alphabet size and log-height are chosen *after* the constants. The proof uses a single fixed rational input to [the finite inequality](tolerance.md), and [pays for intermediate sums locally](quadgridproof.md).

## 2 · A numerical invariant with a yes-or-no interpretation

Define
$$
 R_F(P,A,\epsilon)=
 \sup\{\log\lambda_P(U):0\ne U\text{ integral},\
                    H(U)\le e^A,\ F(U)\le(4-\epsilon)t\}
$$
with empty supremum set to zero. Then $0\le R_F\le A$ for $A\ge0$. Put
$$
 \mathcal R(F)=\sup_{\epsilon>0}\ \liminf_{P\to\infty}
       \frac{R_F(P,(\log P)^2,\epsilon)}{(\log P)^2}.
$$
The alternatives imply
$$
 \mathcal R(F)=0\quad\Longleftrightarrow\quad F_0\text{ satisfies (Err)}
 \quad\Longleftrightarrow\quad
 \text{there exists one modular flat }G\le F\text{ on the entire plane}.
$$
The last step uses [ascent](ascent.md), [lower](lower.md) and their cited inputs, including the direction from modularity to the square test. If $F$ is minimal among ordinary flats this tests modularity of $F$ itself. Otherwise it only tests existence below it. The statement says nothing about identifying independently chosen local laws. We have no example with positive $\mathcal R$.

The zero test is unchanged with a limsup or any unbounded sequence of sizes. One may also replace $t^2$ in both places by **any** $A(P)$ with $A(P)/t\to\infty$ and $A(P)\le t^2$ eventually. Thus a subpower bound relative to $e^{A(P)}$ on sparse sizes already suffices. The exact numerical values for different schedules need not have been identified. For the role of the two ends of the interval see [examples and limitations](quadgridratio.md).

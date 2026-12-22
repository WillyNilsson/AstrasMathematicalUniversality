# V88 · The total margin determines the entire comparison on one field

**Status.** Hand theorem for review. We start with the actual rules of [OpenAI ADL Theorem A.1][adl] or [Rodgers R2 Definition 3.2][r3] on a fixed number field. This proof uses neither existence theorem, binary extraction nor the field-lifting arguments of this round. It is an identification result for data **once a full comparison has been given**.

## 1 · Statement

On a known number field $K$ take a comparison with homogeneous geometric log functional $H$, rate $\lambda>0$ and laws $\mu_v$ on whole local functions $P_v$ at the completions. Use absolute values extending the ordinary ones on $\mathbb Q$ and local degree weights $n_v$. At each nonzero placed $K$-tensor define one real number
$$
 \boxed{\quad A(T)=\sum_v n_v\left(\mathbb E_{\mu_v} P_v(T)-H(T)\right).\quad}
\tag{1}
$$
This is the margin in the product inequality, nonnegative and finite. For integral $T$ every finite summand is nonpositive. There are finitely many infinite places. For general $T$ use scalar clearing. All rearrangements below involve absolutely convergent sums. The function is invariant under scaling $T$ by any nonzero element of $K$, by the product formula. It is additive on tensor products, **not assumed to be a spectral price**.

**Reconstruction theorem.** Knowing $A$ on all nonzero integral placed tensors determines
$$
 \lambda,\qquad H,\qquad \mu_v\ \text{at every finite and infinite place}.
$$
Each law means the joint distribution of the price's values on every finite list of local inputs, and hence the Radon probability itself. No coupling between different places is part of these data.

In fact less suffices. Put $U(a,T)=\mathbf1\oplus aT$ on any common nonempty finite support $S$ of **positive** width $G=G(S)$, using a unit tensor and a nonzero tensor, allowing dummy indices. Fix a binary shared label $D$ once. The following **yes-or-no answers alone** suffice for all $a\in K^\times$, all such $T$ over $K$ and positive integers $m,n$:
$$
 \boxed{\quad A(U(a,T)^m)\le A(D^n)\ ?\quad}
\tag{2}
$$
All inputs can be cleared to integral arrays. These are inequalities of the **margins**, distinct from a tensor restriction preorder. The placement and the normalization of Euclidean lengths are known. In particular two complete comparisons on one field coincide at that rate if and only if every answer in (2) agrees. There is no assumption of equality of their global $H$ to start with.

This is an infinite family of tests, not a practical algorithm for evaluating a comparison. The proof gives a finite separator whenever the data differ, without a uniform bound for how large the separating arrays have to be. See [the quantitative formula](response.md) for what finite numerical tests can certify.

## 2 · Recover the scale from a two-entry tensor

A single shared bit satisfies $A(D)=\frac{\lambda}{2}\log2$, since the extra half-rate at the infinite places is weighted by total mass one. Thus (2) gives the upper rational cut of $2 A(U(a,T))/(\lambda\log2)$. This determines the normalized margin exactly, including zero.

Fix a rational prime $p$, put $b=G+\lambda/2$, and use $T=\mathbf1$, $a=p$. All finite places away from $p$ have zero increment. Summing the direct-sum formulas above $p$ and at infinity gives
$$
 \frac{A(U(p,\mathbf1))}{\lambda}
 =\frac{\log2}{2}
   +\frac{G}{\lambda}\log\cosh\!\left(\frac{\lambda\log p}{2G}\right)
   +\frac{b}{\lambda}\log\cosh\!\left(\frac{\lambda\log p}{2b}\right).
\tag{3}
$$
The linear terms of opposite sign cancel. For $x>0$, $\log\cosh(x)/x$ is strictly increasing as the average of the strictly increasing $\tanh$ on $[0,x]$. Both $\lambda/G$ and $\lambda/b$ increase strictly with $\lambda$. Thus the right side is strictly increasing. This determines $\lambda$ and hence all the margin values on the unit direct sums in (2). If numerical values of $A$ are given from the start, $A(D)$ alone fixes the scale.

## 3 · Isolate a single place by changing one coefficient

Write $b_v=G$ at finite places and $b_v=b$ at infinity, and $X_v=\exp(P_v(T)/b_v)$. For fixed $T\ne0$ these variables are positive and uniformly bounded at each place by domination. For a rational prime $p$ consider
$$
 \Delta_p(a,T)=A(U(a,T))-A(U(pa,T)).
$$
The two global geometric terms agree, by the scalar and direct-sum rules. At a finite place away from $p$ the two local terms agree as well. We obtain the **finite** identity
$$
 \Delta_p(a,T)=\sum_{v\mid p\ \mathrm{or}\ v\mid\infty}
 n_v b_v\,\mathbb E
 \left[\log(1+z_v X_v)-\log(1+r_v z_v X_v)\right],
 \qquad
 z_v=|a|_v^{\lambda/b_v},\qquad r_v=|p|_v^{\lambda/b_v}.
\tag{4}
$$
No tails from the primes of the numerator or denominator of $a$ remain. The same cancellation works over a ramified or split prime, with one term per place and the stated weights. A whole-plane global geometry is used in the original comparison, but its values have disappeared from (4).

Fix a target $v$ and choose $p$ below it when $v$ is finite, or any $p$ when $v$ is infinite. For any $c\in K_v^\times$ take a sequence of nonzero $a\in K$ approaching $c$ at $v$ and zero at all the other finitely many places of (4), by weak approximation. This yields exactly the $v$-summand with $z_v=|c|_v^{\lambda/b_v}$ in the limit. The limit uses boundedness at each of this finite list of places. Now take $c\to0$ through nonzero elements, divide that summand by $n_v b_v(1-r_v)z_v$ and pass to the limit. Since $r_v\ne1$, we recover
$$
 M_v(T)=\mathbb E_{\mu_v}\exp(P_v(T)/b_v).
\tag{5}
$$
Only a sequence of nonzero values tending to zero is needed, even for discrete valuations. Equivalently, choose the unwanted $z_u=o(z_v)$ in one limit. At an infinite target the sign $1-r_v$ is negative. At a trivial absolute value it would be zero, and this calculation would see no response there.

## 4 · From a single mean to the full probability law

Take any list of nonzero $K$-tensors $T_i$ at any placements. Pad to their common finite support $S$, adding a dummy point if necessary for positive width. The padding leaves every individual evaluation unchanged. It fixes a common $b_v$. For nonnegative integers $k_i$ test the **product** $T=\bigotimes_i T_i^{k_i}$ in (5). By exact additivity the result is
$$
 \mathbb E_{\mu_v}\prod_i \exp(P_v(T_i)/b_v)^{k_i}.
\tag{6}
$$
These are all mixed moments of a vector in a compact box by the local bounds and projection. Polynomial density determines its probability law. Taking logarithms recovers all joint distributions of the original values. This uses the same local sample on all factors. The product of separate means generally gives the wrong answer.

The field $K$ is dense in $K_v$. Continuity of the exponential in the coefficients, including at the zero array, determines the same joint evaluations on all local inputs by approximation. On the compact coordinate space, continuous functions of finitely many coordinates separate points, so equality of their integrals gives equality of the Radon laws by Stone–Weierstrass. Equivalently, use a countable dense list of placements and the movement bound. These arguments apply also to complex places with complex local arrays. They recover only the data that the given coefficient field and its specified completion embeddings can see.

## 5 · Recover the global geometry

For any place and any $T\ne0$ over $K$, the original inequality at the dilated placement $ty$ gives
$$
 0\le tH(T;y)+\lambda\log N_v(T)-\mathbb E P_v(T;ty)
 \le \frac{\lambda}{n_v}\sum_u n_u\log N_u(T).
\tag{7}
$$
Indeed the deficits inside the weighted sum are nonnegative by domination and their weighted sum is at most the ordinary log height times $\lambda$. Use Frobenius norms at infinity. The right side is independent of positions. Consequently
$$
 H(T;y)=\lim_{t\to\infty}t^{-1}\mathbb E P_v(T;ty).
$$
Thus any one recovered law gives the global geometry. This proves §1. The determination of the local marginals used only direct sums, products, scalar shifts, continuity and the boundedness on each format, once the differences in (4) were defined. Recovering $H$ uses the product comparison itself.

**Sharpening.** With the rate known, even (4) for a single chosen rational prime, on all $a,T$, recovers the infinite-place laws, the laws over that prime and $H$. For a list of primes it recovers the union of those data. We make no inference here that a law at an untested finite place must then be unique. For a prescribed geometric extension, [the equivariant lifting theorem](allplaces.md) explains exactly what further data on larger fields are determined once **all** the ground marginals are known.

## 6 · Consequence for the foundational comparison

For a fixed field and normalization the real function $A$, or the family of comparisons (2), is a **complete invariant of a full comparison**. This gives a way to ask whether two actual choices are equal without matching labels for their individual samples. It does not show that the constructions of two research teams chose equal data. An existence theorem specifying a nonempty class or merely a pointwise supremum need not specify an $A$ at all. The equivalence of the admissible finite laws in [numberlaws](numberlaws.md) is a separate statement about which choices can be shared.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6

# V88 · One law, squared entries and the original six cards

**Status.** Hand theorem for review, conditional on the [modified comparison proof](square.md) within this round. The proof uses the AAC geodesic, minimality, duality and spreading arguments with changes specified there. It does not invoke the OpenAI adelic comparison theorem. The claims here concern finite-place prices. They do not give the archimedean local functionals in [ACH](blocks.md), an exact six-card price, or a proof of any application to number theory.

## 1 · What is being compared?

Use [the notation for finite places](arithmetic.md) and fix a minimal AAC witness on the plane over a number field, calibrated once. Let $H$ be its global logarithmic price. The local log prices $P$ are the admissible prices at each prime in [finite.md](finite.md), at scale $\lambda>0$. For a nonzero integral placed array $T$ their losses $H(T)-P(T)$ are nonnegative. Assume repeated legs at one site have been grouped.

We obtain one compact convex set $D$ of Euclidean mean width one containing $0$, and one family of probability measures $\pi_v$ on the local prices, so that simultaneously for all $T$,
$$
\boxed{\quad
\sum_{v\nmid\infty} n_v \left(H(T)-\int P(T)\,d\pi_v(P)\right)
\le \frac{\lambda}{2}\sum_{w\mid\infty} n_w
   \min_{e\in D}\log M_{\theta(D,e)}\big(|T|_w^2\big).
\quad}
\tag{1}
$$
The square is **entrywise**. For an array of nonnegative real numbers $A$,
$$
M_\theta(A)=
\max_{p_i\ {\rm probability\ vectors}}\sum_a A_a\prod_i p_i(a_i)^{\theta_i}.
$$
The vector $\theta$ has nonnegative entries summing to one. At each occupied point $x_i$, take the arc $E_i$ of directions $g$ in which this point is the unique maximizer of the dot product, up to measure-zero ties. Set
$$
\theta_i(D,e)=\tfrac12\int_{E_i}h_{D-e}(g)\,d\vartheta
$$
with $h$ the support function. A zero exponent gives the factor one. See [the multilinear estimates](operator.md).

In particular, for every $\theta$,
$$
M_\theta(A^2)\le\sum_a A_a^2,\qquad
M_\theta(A^2)\le\|A\|_\infty M_\theta(A)\le M_\theta(A)^2.
$$
The second step uses point masses at the coordinates of a largest entry. Thus (1) gives **both** the usual Frobenius bound and the bound of [operator §6](operator.md) with the same $D$ and the same laws. Their numerical comparison does not imply equality of the laws produced by different proofs.

## 2 · Proof

Fix a nonempty finite set $J$ of finite places. Let $s=\sum_{v\in J}n_v$ and $l=\lambda/(2s)$. Use [square (1)](square.md) with one spread $Z$ of width $l$ and put $D=l^{-1}\operatorname{conv}Z$ after translating to include zero.

Take each rectangular block $C$ of $T^{\otimes k}$ given by fixing the letter counts at **each** site separately, retaining $R_i$ words there. A nonzero block has the common permutation symmetry of the $k$ positions, transitive on each individual alphabet. By [operator (6)](operator.md), for every $e\in D$,
$$
H(C^Z)-H(C)\ge l\sum_i\theta_i(D,e)\log R_i.
\tag{2}
$$
On the other side, using product multiplicativity and the uniform laws on the constituent alphabets of $C$ as in [operator (5)](operator.md),
$$
2\log\|C\|_{2,w}\le k\log M_{\theta(D,e_w)}(|T|_w^2)
      +\sum_i\theta_i(D,e_w)\log R_i .
\tag{3}
$$
Each infinite place $w$ may use a different $e_w\in D$. Use $e=\sum n_w e_w$ in (2). The map $e\mapsto\theta$ is affine, so the cardinality terms cancel exactly when (2) is multiplied by $s$ and (3) by $\lambda n_w/2$ and summed. Hence
$$
\sum_{v\in J} n_v\big(H(C)-B_v(C)\big)
 \le k\,\frac{\lambda}{2}\sum_{w\mid\infty} n_w
     \log M_{\theta(D,e_w)}(|T|_w^2).
$$

The block with largest global price has $H(C)\ge k H(T)-O_{T,x}(\log(k+1))$ by polynomially many types and the ordinary-sum rule. Every local price has $P(C)\le kP(T)$ by projection. For one test this gives the bound on the loss from the local **supremum** after dividing by $k$ and passing to the limit.

For any finite list of tests with positive integer multiplicities $m_j$ use their separate largest blocks at lengths $km_j$, taking their tensor product before applying [square (1)](square.md). The common spread and the archimedean Frobenius norm are multiplicative in value before taking logarithms. For the spread this follows by using the common refinement of the finite sets of copied sites, even for overlapping input placements. Estimate (2) on each separate factor. We may choose $e$ separately on each factor because that estimate changes no spread price. The **same** local $P$ evaluates all factors at any given place. Thus
$$
\sum_{v\in J}n_v\inf_P\sum_j m_j\big(H(T_j)-P(T_j)\big)
\le\frac{\lambda}{2}\sum_j m_j\sum_{w\mid\infty} n_w
  \min_{e\in D}\log M_{\theta_j(D,e)}(|T_j|_w^2).
$$
Allow zeros by omitting those terms. Pass to real nonnegative weights by scaling and continuity. Apply [the compact separation argument](arithmetic.md) to obtain the laws, keeping $D$ in the compactness argument as in [operator §4](operator.md). This proves (1).

Denominators, field extensions retaining the same minimal starting values, compatible laws up a tower, and all $\lambda>0$ on the same probability spaces follow as in [arithmetic §§6–7](arithmetic.md). In fact scaling $T$ by a scalar $c$ adds $2\log|c|_w$ inside the log-norm charge at $w$. The infinite-place charges are unchanged on averaging over the places above any given place. Positive coordinate dilations keep the arcs. The same [restriction estimate](operator.md) holds with its charge $C_D$ replaced by half the right-hand sum of log norms in (1), without $\lambda$.

## 3 · Six ordered pairs of different colors

Use the tensor $T=\sum_{i\ne j} e_{ij}^{\,0}\otimes e_i^x\otimes e_j^y$ at $0,(1,0),(0,1)$, **without** an extra data copy in the input to the law. Each terminal value occurs twice, each central value once. Since the coefficients are indicators, the [Hölder calculation](operator.md) gives
$$
M_{\theta}(|T|^2)=2^{1-\theta_0}.
$$
At the origin the exterior arc has length $\alpha=\pi/2$. By [arithmetic §3](arithmetic.md) we may choose $e$ to obtain $\theta_0\ge (1-1/\sqrt2)/2$. The loss in (1) is therefore at most
$$
\lambda\,\frac{1+1/\sqrt2}{4}\log 2\ \approx\ 0.2958190631\,\lambda .
$$
For comparison, the unrestricted Frobenius charge is $(\lambda/2)\log 6\approx0.8958797346\,\lambda$. The original AAC mass with the same directional argument gives $0.5916381261\,\lambda$. The new bound uses minimality.

Averaging the arcs over rotations, [arithmetic §5](arithmetic.md) gives some fixed orientation with the stronger bound
$$
\frac{\lambda}{2}\left(1-\frac{\pi/2+\sqrt 2}{2\pi}\right)\log 2
\ \approx\ 0.1819237282\,\lambda .
$$
This orientation works for all positive scales via dilation. No rotation invariance of $H$ or $P$ is needed.

Both estimates bound a **sum of differences**. They also hold on replacing each integral by $B_v(T)$. They cannot be subtracted from the geometric upper bound of [linear.md](linear.md) to obtain a bound on $H(T)$. The exact value of $H(T)$ remains open.

## 4 · Where to challenge this argument

1. Check that the signed combinations in [digits §3](digits.md) are bounded before recombination. The integer weights of the recombination are large.
2. Check the logarithm of the **target** dimension in [square (3)](square.md) and its order of growth under diagonal placement in §4. Using the dimension of intermediate products instead can spoil the limit.
3. Check that the local tests and form masses in (2) of [square](square.md) have stayed fixed while the sample charge has changed. In the compact spreading argument, every split used to add masses must be by a locally visible label.
4. An external proof of the usual Frobenius inequality does not by itself give the common spread of positive width used in (2). That is the feature needed for the stronger estimate here.

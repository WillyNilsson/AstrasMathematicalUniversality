# V88 · Recovering a prescribed geometry from pointwise best margins

**Status.** Hand theorem for review. We address a different question from [reconstruction](reconstruction.md). The experiment here may use a **different optimal comparison on every input**. We recover which global geometries are available, and the best margin on a new input conditional on a prescribed geometry. We do not assume there is one jointly optimal comparison.

## 1 · Setup and scope

Fix a number field $K$, the normalization of [reconstruction](reconstruction.md), and a common $\lambda>0$. Let $\mathcal C$ be a nonempty compact family of comparisons, topologized by the global geometric values and the laws on the local prices. Write $H_C,A_C$ for the global geometry and margin of $C$, and
$$
 M(T)=\sup_{C\in\mathcal C} A_C(T).
$$
Thus the input is a supremum of **whole margins**. In particular it need not be the sum of independent suprema in ERH (4.4). Section 4 describes the precise compactness conditions needed. We allow all nonzero integral placed tensors, arbitrary finite alphabets and products. Nonzero scalar multiplication does not change $A_C$.

**Theorem.** From $M$ one can determine

1. the full set of possible $H_C$, jointly on all tensors, and
2. for each such $h$, the function $M_h(T)=\sup_{C:H_C=h} A_C(T)$.

The same applies inside a compact subfamily. In particular a candidate comparison $C_*$ whose margins satisfy $A_*(T)\le M(T)$ for all $T$ has $H_*$ among the available geometries, and $A_*(T)\le M_{H_*}(T)$ for all $T$. [A further order theorem](order.md) explains when one competitor suffices.

## 2 · Two opposite changes of scale

Fix $T$ on a padded support of positive width $G$. Set
$$
 \phi_G(x)=G\log(1+e^{x/G}),\quad
 x=H_C(T),\quad b_v=G+\tfrac{\lambda}{2}\mathbf 1_{v\mid\infty},
 \quad U(a,T)=\mathbf1\oplus aT.
$$
Write $h_2(T)=\sum_v n_v\log N_v(T)$ with Frobenius norms at infinity. Local domination and the product comparison imply
$$
 0\le \sum_v n_v\mathbb E [x+\lambda\log N_v(T)-P_v(T)]\le \lambda h_2(T).
$$
As each $\phi_{b_v}$ is increasing and 1-Lipschitz, **uniformly** over $C$ and $a$ we have
$$
 0\le
 \sum_v n_v\left[\phi_{b_v}\big(x+\lambda\log(|a|_v N_v(T))\big)-\phi_G(x)\right]
       - A_C(U(a,T))
 \le\lambda h_2(T).
\tag{1}
$$
The sum on the left has finite support. Its error bound concerns $T$ alone, however large the height of $a$.

Take $D_j$ to be the product of $j$ distinct rational primes, disjoint from the finitely many places of non-unit norm for $T$, with the smallest prime tending to infinity. Then, uniformly in $C$,
$$
\begin{aligned}
 \frac{A_C(U(D_j,T))-\lambda\log D_j}{j}&\longrightarrow-\phi_G(x),\\
 \frac{A_C(U(D_j^{-1},T))-\lambda\log D_j}{j}&\longrightarrow-\phi_G(-x).
\end{aligned}
\tag{2}
$$
Indeed $0\le x\le G\log d$ for $d$ entries. Each prime $p\mid D_j$ contributes $\phi_G(x-\lambda\log p)-\phi_G(x)$ in the first case. Its first term is at most $Gd\,p^{-\lambda/G}$. The infinite places together contribute $\lambda\log D_j+O_T(1)$. In the second case the contribution at $p$ is
$$
 \lambda\log p-\phi_G(-x)+\phi_G(-x-\lambda\log p)
$$
by $\phi_G(x)-x=\phi_G(-x)$. The infinite places now contribute $O_T(1)$. The remaining exceptional contributions and the error in (1) are bounded in either case. The weights sum to one over each rational place, even in the presence of splitting or ramification.

## 3 · Force the same geometry across every test

For a target value $x_0$ let $s_0=e^{x_0/G}/(1+e^{x_0/G})$ and $s(x)=e^{x/G}/(1+e^{x/G})$. Then
$$
 L_{x_0}(x)=(1-s_0)\phi_G(x)+s_0\phi_G(-x)
             =\phi_G(x)-s_0x
$$
has its unique minimum at $x=x_0$. More precisely
$$
 L_{x_0}(x)-L_{x_0}(x_0)
 =G\left(s_0\log\frac{s_0}{s(x)}
    +(1-s_0)\log\frac{1-s_0}{1-s(x)}\right).
\tag{3}
$$
This is the relative entropy of two Bernoulli distributions times $G$. Strictness follows also by differentiation, as $L'_{x_0}(x)=s(x)-s_0$.

For a proposed geometry $h$ and finite list $F$ of test tensors put
$$
 \mathcal L_F(C)=\sum_{T\in F}
 \left[L_{h(T)}(H_C(T))-L_{h(T)}(h(T))\right],
$$
using the appropriate width in each term. Equations (2)–(3) allow one to read from $M$, for any nonzero $W$ and $k>0$,
$$
 \sup_{C\in\mathcal C}\{A_C(W)-k\mathcal L_F(C)\}.
\tag{4}
$$
Here are the operations in detail. Replace both negative $\phi$ terms by the normalized expressions on the left in (2). There are now only **nonnegative** coefficients on unknown margins, plus explicitly known constants. At fixed $j$ approximate the coefficients by nonnegative rationals, using boundedness of the finitely many individual margins, then clear the common denominator. The sum of the integer multiples is the margin of a single product. Evaluate $M$ on that product, divide and restore the constants. First take the rational approximation limit for this $j$, then $j\to\infty$. Uniformity in (2) permits taking the supremum. Subtracting separately optimized margins would have been unjustified.

Use $W=\mathbf1$ in (4). A zero answer for every $F$ is equivalent by compactness to a single $C\in\mathcal C$ with $H_C=h$. In its absence some finite list gives a strictly negative answer. If $h$ is available, then for every $W$,
$$
 \boxed{M_h(W)=
   \inf_{F\ \mathrm{finite},\,k>0}
   \ \sup_{C\in\mathcal C}\{A_C(W)-k\mathcal L_F(C)\}.}
\tag{5}
$$
The right side is at least the left. If larger, take a level strictly between them. The closed sets where the penalized objective is at least that level have the finite intersection property by taking unions of lists and increasing $k$. A point in all these sets has $\mathcal L_F=0$ for every $F$, and margin above the alleged supremum on that fiber. This is impossible. The argument for $C_*$ in §1 uses its very same test products, so its score with $h=H_*$ is a lower bound in (4).

## 4 · Topology

We used only compactness, continuity of geometric coordinates and upper semicontinuity of each $A_C(T)$. Here is one way to check these hypotheses for the family of full comparisons of [R2 Definition 3.2][r3] on $K$.

* On each nonzero input the geometric values range between zero and the shared-label bound. The geometric rules are closed in the product topology. At each completion take the corresponding local coordinate intervals from projection to an entry and the shared-label upper bound (or extend the bound on $K$ by density). Projection gives $P_v(T)\ge\lambda\log \max_i |T_i|_v$. The upper endpoint can be taken as $G\log d+\lambda\log N_v(T)$.
* The continuity requirements survive pointwise limits. In fact the ordinary sum of $q$ tensors at $m$ sites costs at most the maximum price plus $(b_v+\mathbf1_{v\mid\infty}m\lambda/2)\log q$. Fold a direct sum with $m$ local maps of norm at most $\sqrt q$ at infinity or one at a finite place. Apply this to powers of $X+Y$, first grouping words by count. The polynomial number of groups then costs $o(1)$ per copy and gives the ordinary soft bound at the displayed width. Hence the exponential with inverse of that width satisfies a triangle inequality, with a uniform modulus of continuity on bounded coefficient sets by the upper endpoint. At zero width use the ultrametric bound. On nonzero complex arrays there is local uniform convergence of the log by the lower bound. Plurisubharmonicity persists there and across zero by the scalar law and the removable singularity theorem. Movement and the other pointwise laws are closed.
* The operation condition is closed even when $H$ varies. The optimal uniform $H$-increase for a nonzero matrix $L$ is $H(C_L)$ for its coefficient tensor with all input and output slots. For the upper bound contract the input slots locally, and for the lower bound feed identity pairs with one extra leg at each input site. These pairs cost zero globally. Test every fixed nonzero local input with nonzero output, using $H(C_L)+\lambda\log\|L\|_v$ as upper bound.
* Thus the admissible pairs of global and local functions form a closed subset of a compact product. Take Radon probabilities on the compact local spaces with the weak topology. Support on the permitted pairs is closed, as can be seen by testing continuous functions of the pair against $\delta_H\otimes\mu_v$. Finally $A_C(T)$ equals $\lambda h_2(T)$ minus a sum of nonnegative continuous expected deficits. It is upper semicontinuous. Requiring $A_C(T)\ge0$ for all $T$ is closed. This proof allows for loss of mass in a **sum of deficits** along ever larger primes. It does not exchange an infinite sum with an arbitrary limit.

The common rate matters. For different rates first use the position rescaling of [R2 (3.2)][r3] on each comparison. One cannot silently rescale a single envelope taken over unknown rates.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md

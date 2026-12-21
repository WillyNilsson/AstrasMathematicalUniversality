# V88 · Testing an entire arithmetic comparison on tensors of known geometry

**Status.** Hand theorem with [separate Lean steps and controls](recordchecks.md). The statement concerns one rate on one number field. It also distinguishes a family with fixed geometry from a family in which that geometry can vary. No arithmetic existence theorem is being assumed for the test of validity.

[Proof](recordproof.md) · [AAC and ERH tests](recordfinite.md) · [Reading all places](readall.md) · [Families and optimizers](recordfamily.md) · [A lattice test without taking a limit](rowtest.md) · [Controls](recordchecks.md)

## 1 · What is surprising about the restriction?

Give one site an additional block of rows containing an entire copy of every other index. The resulting array has an elementary global value, the sum of the prices of independent wires. Its product inequality is automatic for any choice of normalized local prices. **Even so**, the margins on these arrays determine whether the product inequality holds everywhere. They recover the original margins exactly, and in a valid comparison they determine the joint law of the local prices at each place.

There is only one prescribed sequence of coefficients, the same for every tensor. A full record enlarges just one leg. No change of the placement is needed. This refines the [previous recovery theorem](reconstruction.md), which used inputs whose global values were generally unknown.

## 2 · Set-up and formula

Use the normalization of [reconstruction §1](reconstruction.md), from [OpenAI ADL Theorem A.1][adl] and [Rodgers R2 Definition 3.2][r2]. Choose a number field $K$, a positive rate $\lambda$, one homogeneous calibrated geometry $H$, and at every nontrivial completion a law on normalized local prices. Point masses are allowed. Assume the algebraic, point map, direct sum and scalar rules there, and the bound
$$
 P_v(T)\le H(T)+\lambda\log\|T\|_v
\tag{1}
$$
on nonzero ground-field tensors. The norm is Euclidean at infinity and maximum entry norm at a finite place. Do **not** assume the product inequality yet. We do not need the extra operation inequality or plurisubharmonicity for this test. Write $n_v=[K_v:\mathbb Q_q]/[K:\mathbb Q]$ with $q$ the place below $v$, and
$$
 A(T)=\sum_v n_v(\mathbb E P_v(T)-H(T)).
$$
On integral tensors all finite contributions are nonpositive. We allow $-\infty$ pending the test. The product inequality is $A(T)\ge0$ on every nonzero input.

Write the given nonzero integral placed tensor $T$ as a matrix with the distinguished leg indexing its rows. All the other legs of respective sizes $n_i$ **remain at their original positions** $y_i$. At position $a$ of the distinguished leg let $U$ be the identity matrix on the $N=\prod_i n_i$ columns. A dummy distinguished leg can be adjoined. Put
$$
 u=H(U)=\sum_i\|y_i-a\|\log n_i,\qquad
 \delta(T)=u-H(T).
$$
We have $\delta(T)\ge0$. Use the first $m$ rational primes and define
$$
 D_m=\prod_{j=1}^m p_j,\qquad C_m=2D_m+1,\qquad k=m+1 .
$$
For $m=0$ take $D_0=1$. The sole test array for this $T,m$ and distinguished leg is the row stack
$$
 Y_m(T)=\begin{pmatrix}D_m^k U\\ C_m^k T\end{pmatrix}.
$$
Every one of these has $H(Y_m(T))=u$ and finite, nonnegative $A(Y_m(T))$. Define the observable
$$
 L_m(T)=A(Y_m(T))-\lambda k\log C_m.
$$

**Validity theorem.** For every $T$ as above,
$$
 \boxed{A(T)=\lim_{m\to\infty}\big[L_m(T)+(m+1)\delta(T)\big]
               =\inf_{m\ge0}\big[L_m(T)+(m+1)\delta(T)\big].}
\tag{2}
$$
Thus the product inequality holds if and only if
$$
 A(Y_m(T))\ge (m+1)\big[\lambda\log C_m-\delta(T)\big]
\tag{3}
$$
for every $m$ and nonzero integral $T$. A failure at a fixed $T$ is witnessed by **every** sufficiently large index. For a fixed $T$ validity is also equivalent to
$$
 H(T)=u+\inf_{m\ge0}\frac{L_m(T)}{m+1}.
\tag{4}
$$
All the quantities on the right use only known geometric values. These formulas are about margins with numerical values, not the signs of those margins alone.

**Identification theorem.** For a valid comparison the same measurements give
$$
 \boxed{\quad H(T)=u+\lim_m\frac{L_m(T)}{m+1},\qquad
       A(T)=\lim_m\big(2L_m(T)-L_{2m+1}(T)\big).\quad}
\tag{5}
$$
One scalar instance determines $\lambda$. Knowledge of the full-record margins for all integral $T$ therefore determines the global geometry, rate and **entire law at every place** by [reconstruction](reconstruction.md). In particular if two comparisons agree on those margins for all sufficiently large $m$ depending on $T$, they agree on all of the indicated data. We make no claim about couplings between distinct places.

## 3 · Why this bears on the two constructions

Fixed geometry, fixed local laws and a pointwise optimum over choices are different inputs. In [the preservation comparison](synthesis.md) the precise data available from the source determines which implication is legitimate. Here the geometry of every test array is independent of that choice. Two claimed complete constructions over a common field and normalization can be compared on **just this one family**, without matching their internal constructions. A discrepancy on any test excludes equality. Agreement on **all** the tests would prove equality of their complete comparison data on that field. We have no such blanket agreement result.

One should also distinguish two problems with similar words. The full record in this theorem is used to measure *how the price responds when the coefficient changes*. The direct inequality $A(Y_m)\ge0$ has no power to detect a failure. The sharper growth bound (3) does. We do not infer validity for arbitrary $H$ from the easy direct inequality.

[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6
[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md

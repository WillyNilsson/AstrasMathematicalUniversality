# V88 · Passing to bounded blocks by amplifying the small-form test

**Status.** Hand proof for review, with a [Lean proof of the finite amplification and rounding result](certificate.md). We use two quantitative transference statements in the pinned AAC library, [`AddMonoidHom.mem_closure_of_dual`][dual] and [`exists_abs_sub_le_of_orthogonal`][congruence]. The test on the OpenAI side is [ACH Definition A.2, pp. 8–9][blocked]. Its prescribed seed partition is part of the conclusion. In particular a block size may depend on the accuracy, term rate and seed bound, and must be fixed before the total power tends to infinity.

**Result.** For integral arrays $X,Y$ over a number field $K$ on the same finite set of at least two slots, the following are equivalent.

* The unblocked comparison $X\le_M Y$ in [modular.md §1](modular.md), agreeing over $\mathbb Q$ with [ATG Definition 5.1][atg].
* The blocked comparison $X\preceq Y$ of [ACH Definition A.2][blocked].
* For any fixed $a>0$, the AAC relation $(X,0)\preccurlyeq\{(Y,0),(X,a)\}$.

The [previous proof](modular.md) gives the equivalence of the first and third assertions. The blocked test gives the unblocked test by grouping all block maps at each slot and absorbing the scalar at one slot. Their entries have exponential height because the blocks use a fixed finite list. We prove that the unblocked test gives the blocked one. In fact every summand for a given test can use the same coarsening of the seed partition and zero-one maps on the blocks, with one dyadic scalar per summand.

**Earlier bounded-block argument.** In [the elliptic RH manuscript, §3.2.2.3, pp. 151–153][ellblock], the passages “Independent cutoffs for size and divisibility” and “Sparse use of the errors” already turn a number-field modular comparison into bounded blocks inside the grid argument. The text explicitly says that the cutoff argument applies to any fixed nonzero integral tensors in §3.2.1.3. Briefly, keeping only suitable signed digits first makes the denominator bound for the low error independent of the high precision. In the block expansion, summing over non-low choices gives the target minus its low error. Thus many low errors are negligible at infinity. Many high errors in the remaining terms are divisible to the required order, so only a small total length of exceptional blocks requires coordinate expansion. Prescribed seeds can be grouped greedily into comparable lengths before that step, as in §3 here. We give an alternative derivation from the AAC short-form test using integer projections. We make no priority claim for the bounded-block reduction.


The difficulty with simply multiplying approximate identities is that a high error on one block can multiply a low error on another. We work first with exact vanishing of small linear forms. Vanishing amplifies across blocks if a small proportion of the blocks are allowed arbitrary coordinates. We convert back to the two errors only at the end.

## 1 · Amplification for integer vectors

Let $0\le r\le t$ be integers, with $t>0$. For each block $i=1,\ldots,t$ take a positive integer dimension $D_i$, an integer vector $x_i\in\mathbb Z^{D_i}$, a finite family $\mathcal R_i\subseteq\mathbb Z^{D_i}$ and a threshold $q_i>0$. Assume

$$
z\in\mathbb Z^{D_i},\quad \|z\|_2\le q_i,\quad
z\perp\mathcal R_i
\quad\Longrightarrow\quad z\cdot x_i=0.
\tag{1}
$$

Let $U_i=\operatorname{span}_{\mathbb R}\mathcal R_i$. Write $\pi_i$ for orthogonal projection onto $U_i^\perp$. We claim $x_i$ is an integer linear combination of vectors $b$ with

$$
b\in\mathbb Z^{D_i},\qquad \|\pi_i b\|_2\le 3D_i^3/q_i .
\tag{2}
$$

Indeed apply [the AAC transference statement][dual] to $f=\pi_i:\mathbb Z^{D_i}\to U_i^\perp$. Its target dimension is at most $D_i$, which remains a valid positive bound even when the target is zero. A covector in $U_i^\perp$ has integer inner products with $f(\mathbb Z^{D_i})$ precisely when it has integer coordinates in the ambient space, as seen by testing the coordinate vectors. Thus hypothesis (1) is exactly the required orthogonality of short dual vectors to $f(x_i)$. The conclusion of the AAC theorem uses *additive subgroup generation*, so (2) is a finite integer combination. The sizes of $b$ themselves and the number of such vectors need no bound.

Suppose an integral multilinear form $\Psi$ is zero on all products in which at most $r$ blocks are arbitrary coordinate vectors and each other block uses a vector from $\mathcal R_i$. If $\Psi(x_1,\ldots,x_t)\ne0$, there exists a set $I$ of more than $r$ blocks with

$$
1\le \|\Psi\|_2
\prod_{i\in I}\frac{3D_i^3}{q_i}
\prod_{i\notin I} B_i,
\qquad
B_i=\max\big(\{1\}\cup\{\|R\|_2:R\in\mathcal R_i\}\big).
\tag{3}
$$

Here $\|\Psi\|_2$ is the Euclidean norm of its coefficient array. To prove this, fix a finite representation as in (2) for each block. Among nonzero evaluations on tuples of those integer vectors and vectors from the families $\mathcal R_i$, choose one with the fewest factors of the first kind. Such a tuple exists by multilinearity. Let $I$ be the set of its factors of the first kind. By hypothesis and expansion in coordinate vectors, $|I|>r$. For $i\in I$ replace its chosen $b_i$ by $\pi_i b_i$. The value of the form is unchanged. Indeed $b_i-\pi_i b_i$ belongs to the real span of $\mathcal R_i$, and expanding the replacements, every changed term vanishes by the minimal choice of $I$. The original value is a nonzero integer. Bound the new expression by Cauchy–Schwarz and (2) to get (3).

## 2 · Small test families on a single block

Fix an integral basis $e_1,\ldots,e_d$ of $O=\mathcal O_K$ and use brackets for the corresponding integer coordinate array. Let $D\ge1$ be the number of entries in the chosen format of $X$. For each positive constant $A$ and each $\eta>0$, the unblocked comparison gives, for every sufficiently large block length $\ell$, a list $\mathcal S_\ell$ of at most $e^{\eta\ell}$ zero-one local images of $Y^{\otimes\ell}$. Put

$$
x_\ell=[X^{\otimes\ell}],\qquad
\mathcal R_\ell=\{[e_j S]: S\in\mathcal S_\ell,\ 1\le j\le d\}.
$$

Then (1) holds for these integer vectors in dimension $dD^\ell$ with $q_\ell=e^{A\ell}$. Moreover, for a constant $C_0$ independent of $A,\eta,\ell$,

$$
\max_{R\in\mathcal R_\ell}\|R\|_2\le e^{C_0\ell}.
\tag{4}
$$

For (1), use [modular.md §2](modular.md) with the identity test. It produces a short list of zero-one images detecting the target against all $O$-forms of any specified exponential mass bound. In detail the copy rate can be taken below $\eta/2$, leaving room to expand the dyadic maps into polynomially many masks. If $z$ is an integer form of norm at most $e^{A\ell}$ on basis coordinates, it is the trace against coefficients in the trace-dual basis. Clearing a fixed denominator gives an $O$-form $\varphi$ of mass at most $C_KD^\ell e^{A\ell}$. Orthogonality to every $[e_j S]$ means that the trace pairing with every $e_j$ kills $\varphi\cdot S$, hence $\varphi\cdot S=0$. The small-form test on $O$ kills $\varphi\cdot X^{\otimes\ell}$, giving (1) by taking traces. This includes arbitrary large fixed $A$ by taking the unblocked precision large enough first. For (4), a zero-one image entry sums a subset of the input entries. Its house is at most the $\ell$th power of the sum of houses of $Y$. Multiplication by a basis element and conversion to integral coordinates cost a constant, and the number of output coordinates is at most exponential. In particular (4) has no dependence on the precision of the dyadic maps.

We henceforth assume $Y\ne0$. For $Y=0$ the unblocked comparison forces $X=0$, for instance by the small-form test with coordinate functionals. Choose a nonzero entry $y$ of $Y$. Alongside the cheap family $\mathcal S_\ell$ allow the exceptional family of $D^\ell$ arrays

$$
\mathcal E_\ell=\{y^\ell E_j:1\le j\le D^\ell\},
$$

where $E_j$ is a coordinate array in the target format. Each is a zero-one local image of $Y^{\otimes\ell}$ since at each slot one may select the required input index and place it in the desired output index. The vectors $[e_a R]$ for $R\in\mathcal E_\ell$, $1\le a\le d$, span the entire real coordinate space because multiplication by $y^\ell$ is invertible over $K$. Their norms also satisfy (4) after increasing $C_0$.

## 3 · One list of bounded block maps

Fix the parameters of [ACH Definition A.2][blocked], namely precision $c\ge1$, positive rate $\epsilon$ and seed bound $b\ge1$. Choose $\eta<\epsilon/4$ and $0<\theta<1$ with $3\theta\log D<\epsilon/4$. For a large fixed $m\ge b$ group whole seeds into blocks of lengths $\ell_i\in[m,3m]$. Accumulate seeds until reaching $m$, restart, then join the final remainder to the preceding block. This works whenever $n\ge m$. For $t$ blocks, $n/(3m)\le t\le n/m$.

Form the product arrays $S=\bigotimes_i S_i$ with $S_i\in\mathcal S_{\ell_i}$ except on at most $r=\lfloor\theta t\rfloor$ exceptional blocks where $S_i\in\mathcal E_{\ell_i}$. Reorder the output indices according to the given copy positions. There are at most

$$
2^t e^{\eta n}D^{3m\theta t}\le\exp\left((\log 2/m+\eta+3\theta\log D)n\right)
$$

such arrays. For $m$ large this is below $e^{\epsilon n}$. For fixed $m$ the zero-one maps are from a finite list, independent of $n$ and the seed partition.

We show that for every prescribed $C>0$, if $A$ is chosen sufficiently large *before* $m$, then every integer form $z$ on the $dD^n$ integral coordinates with $\|z\|_\infty\le e^{Cn}$ and

$$
z\cdot[e_jS]=0\quad\text{for all products in the list and every }j
\tag{5}
$$

also kills $[X^{\otimes n}]$. Pull back $z$ through the multilinear map over $\mathbb Z$ sending vectors of block coordinates to the coordinates of their product array. This gives an integral multilinear form $\Psi$. On coordinate vectors it evaluates $z$ on the coordinates of a single product of $t$ basis elements in one array entry. The integral basis has fixed multiplication constants. Thus each coefficient of $\Psi$ is bounded by $e^{Cn}$ times a fixed exponential in $t$, and the number of coefficients is $d^tD^n$. In particular

$$
\|\Psi\|_2\le e^{(C+C_1)n}
$$

for a constant $C_1$ independent of $A,m,n$. A product of any chosen basis elements is an integral linear combination of the $e_j$. Hence (5) kills products of the block coordinate families $\mathcal R_{\ell_i}$ with at most $r$ exceptional families. The spanning property of the exceptional families gives exactly the arbitrary-coordinate condition of §1.

For another fixed constant $C_2$, $3(dD^\ell)^3/e^{A\ell}\le e^{-(A-C_2)\ell}$. If $\Psi$ is nonzero at the target, (3) and (4) give

$$
1\le\exp\left((C+C_1+C_0)n-(A-C_2)\sum_{i\in I}\ell_i\right),
\qquad
\sum_{i\in I}\ell_i> m\theta t\ge\theta n/3.
$$

This is impossible once $(A-C_2)\theta/3>C+C_1+C_0$. This proves the claimed vanishing. No selected integer lift from (2) appears in the final list of maps.


## 4 · Returning to the two errors

The ambient integral coordinate count is $dD^n$. All selected $S$ are genuine zero-one local images of $Y^{\otimes n}$, so for every coordinate $u$ and all $n$ sufficiently large

$$
(dD^n)^3+\sum_{S,j}\big|[e_j S]_u\big|\le e^{C_3n}
$$

with $C_3$ depending only on the fixed arrays, field basis and $\epsilon$, independent of $A$ and $m$. This is the same bound as (4) applied to a full image and the term count of §3. Choose an integer $L$ with $L\log 2>C_3+c\log 2+1$ and set $q=2^{(L+c)n}$. The vanishing in §3 with $C=(L+c)\log 2$ now verifies the hypotheses of [`exists_abs_sub_le_of_orthogonal`][congruence] with this modulus, target $2^{Ln}[X^{\otimes n}]$ and generators $[e_j S]$.

As in [modular.md §3](modular.md), reduce the resulting integral coefficients modulo $q$ by adjusting the high-error vector. Convert out of the integral basis and divide by $2^{Ln}$. The resulting expression is

$$
X^{\otimes n}=\sum_S a_S S+E_{\rm high}+E_{\rm low},
\qquad a_S=2^{-Ln}\sum_j u_{S,j}e_j,\quad 0\le u_{S,j}<q .
$$

Here $E_{\rm high}$ is entrywise in $2^{cn}O$, and $E_{\rm low}$ has house at most $C_K e^{C_3n}2^{-Ln}\le 2^{-cn}$ entrywise for $n$ large. Each scalar is in $O[1/2]$ with the required exponential bounds.

For clarity, the choices in order are $\eta,\theta$ from the output rate, $C_3$ from the uniform zero-one bounds, then $L,C$, then $A$, then $m$ large enough for all the single-block tests and the term count. Finally $n$ grows and the seed partition is arbitrary. All map lists are fixed before $n$ and the seeds. This proves the claimed equivalence, including the bounded-block requirement. No direct product of approximate identities was used.

## 5 · Consequence for the choice of a global functional

The following consequence uses the **proof** of the OpenAI adelic comparison theorem as an external input. The block argument above is independent of that height argument.

On a fixed Euclidean plane over a number field, identify $H$ and $F$ by $H(T)=\log F(T)$ on nonzero integral tensors and by clearing denominators thereafter. With calibrated coordinates as in [rigidity.md](rigidity.md), we obtain an order-preserving correspondence between AAC geodesic functionals with this wire metric and modular spectral price systems on the Euclidean plane in the sense of [ACH §§A2–A3][minimal].

Indeed [modular.md](modular.md) proves the finite-site correspondence and its converse, and §§1–4 above replace unblocked by blocked comparison. On each finite set $U$ of positive diameter the common normalizing exponent is $W(U)$ by [ETG Theorem 5.3][width]. A singleton and the empty list give value one on nonzero arrays before taking logs. Inserting a trivial slot leaves the array evaluation unchanged in both models. When several indices are placed at the same point the output space is their tensor product. For modularity on lists with repeated positions, a comparison still holds after merging the corresponding slots since the block maps can be tensored within each block. This checks compatibility, including for all finite tests of an AAC relation on the full plane. Inequalities of values on integral tensors are equivalent to inequalities of prices over the number field by nonzero scalar invariance. The original AAC coordinate change is invertible, so it preserves order and minimality amongst systems with the corresponding distances.

The normalized homomorphism at a finite list $U$ is $\phi_U(T)=\exp(H(T)/W(U))$ when $W(U)>0$. Thus $\phi_U$ is additive on direct sums on that whole list, while the compatible quantities on different lists are the unnormalized $H(T)=W(U)\log\phi_U(T)$.

In particular a **minimal** AAC witness, calibrated once, has precisely the property in [ACH Lemma A.5][minimal]. It is homogeneous by [AAC minimality][aacminimum]. Every modular spectral price system on the same Euclidean plane dominated by it gives a geodesic AAC functional with the same distances, hence coincides with it by minimality. The comparison works in the reverse direction as well. Here equality of wire distances in the competitors is essential.

For a totally imaginary $K$ take this calibrated $H$. [ACH §A3, p. 12][height] starts with “Fix $H$ as in Lemma A.5.” The use of minimality in the square argument is the exclusion of a strictly smaller modular plane at [p. 15][square]. The proof continues with the same $H$ through [the local envelope][envelope], [simultaneous selection][selection] and [§A9][completion]. Thus, conditional on that upstream argument, it supplies the local laws of [Theorem A.1][theorem] for the prescribed minimal $H$. The bare existential statement of Theorem A.1 alone would leave the choice of $H$ open.

At a finite place the operator norm for the maximum norm is the largest absolute value of a matrix entry. Consequently the supported local prices satisfy the finite-place rules and domination of [ERH §4.2 and (4.3)][erh]. For an integral nonzero tensor, omitting all but a finite set $J$ of finite places in the product inequality and applying the upper bound at infinity gives

$$
\sum_{v\in J} n_v\big(H(T)-\mathbb E P_{v,\lambda}(T)\big)
\le \lambda\sum_{w\mid\infty} n_w\log\|T\|_{2,w}.
$$

In this formula $\|T\|_{2,w}$ is the Frobenius norm. Each omitted finite-place term on the left is nonnegative, so one may increase $J$ to all finite places.

To include a field $K$ with real places, first extend a prescribed minimal witness to a minimal witness over $K(i)$ by [arithmetic.md §6](arithmetic.md). Restrict the prices back and average over places above each given one with the local degree weights. More generally the tower argument of [arithmetic.md §7](arithmetic.md) can start with this adjunction and use the Frobenius laws at each totally imaginary level. The resulting single global $H$ on $\overline{\mathbb Q}$ retains every price of the prescribed starting witness.

**Another route for finite-place laws.** [The elliptic RH manuscript, §3.2.2, pp. 141–156][ellproof] works directly with the unblocked modular comparison. It fixes a minimal modular flat at p. 141, uses minimality in the grid argument, and obtains (3.4) for that flat. With dimension two and the same prescribed minimal $H$, this is a second conditional route to the finite-place Frobenius estimate. The input values and charges there use binary logarithms. Multiplication by $\ln 2$ converts the prices and charges to our units without changing $\lambda$ or the distances, as stated on p. 124. Care is needed with Definition 3.35. Before the simultaneous selection and stationarity argument its admissible prices can have smaller wire distances. For the selected laws p. 144 proves equality of wire distances. To apply the width assertion of §3.2.1.2, which assumes infinite residue field, one may follow the proof through the tower using [arithmetic.md §§6–7](arithmetic.md) to retain the prescribed global values. At each finite stage compactness for the local laws before the tower limit uses the bounded distances and the variable widths determined by their diagonal prices, as on p. 126. The compatible limit is over an algebraic closure, and restriction then preserves every diagonal. The alternate route uses no identification between the unselected local classes of Definition 3.35 and the calibrated classes in [finite.md](finite.md).


By [finite.md](finite.md) the calibrated AAC and ERH admissible finite-place classes agree after restriction, and these laws can be lifted continuously to AAC local functionals. The local selections here could be different. [The squared mass argument](square.md) proposes a direct proof from the AAC approach with a single law satisfying both the Frobenius and sharper six-pair estimates. None of these arguments requires uniqueness of any global or local choice, nor do we recover the archimedean part of ACH.

The ACH route to local laws is conditional on the cited proof of ACH. The equivalence of the three comparison tests uses no such height theorem. For a finite, kernel-checked version of the amplification step with explicit constants see [the integer certificate](certificate.md).

[ellproof]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=141
[ellblock]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=151
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L160-L176
[congruence]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L247-L256
[aacminimum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/NormedPlane/Minimal.lean#L35-L80
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
[width]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[blocked]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=8
[minimal]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=11
[height]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=12
[square]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=15
[envelope]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=20
[selection]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=24
[completion]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=25
[theorem]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6

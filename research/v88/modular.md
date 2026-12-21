# V88 · Small forms and two-error comparison give the same spectral tests

**Status.** Hand proof for review. We use [AAC's integer transference lemma][transfer] exactly as stated, in a broader application than its [use for thin cycles][cycles]. The comparison on the OpenAI side is **unblocked**, as in [Arithmetic tensor geometry (ATG), Definition 5.1][atg]. A [separate comparison with prescribed blocks][blocked] is used in the proof of the adelic comparison theorem (ACH). The extra block constraint is handled in [blocks.md](blocks.md).

## 1 · Statement and normalizations

Fix a number field $K$, write $O=\mathcal O_K$ and let $V$ be a finite set with at least two slots. We use $|a|_{\rm house}=\max_{\sigma:K\to\mathbb C}|\sigma a|$ and the AAC [trivial `abv` on $O$][scalar]. Start with integral representatives of arrays in fixed bases of positive dimensions. An empty sample presentation represents the zero array, for which a one-dimensional format at every slot suffices.

Write $X\le_M Y$ if for each $\eta>0$ and positive integer $c$, all sufficiently large $k$ admit

$$
X^{\otimes k}=\sum_{i=1}^{L_k} \left(\bigotimes_{v\in V}M_{iv}\right)Y^{\otimes k}+G_k+L'_k,
\quad L_k\le e^{\eta k},\quad
G_k\in 2^{ck}O^{D_k},\quad \max_t |(L'_k)_t|_{\rm house}\le 2^{-ck}.
\tag{1}
$$

Here $D_k$ counts target entries. The matrices are over $O[1/2]$, with common denominator $2^{O(k)}$ and houses at most $e^{O(k)}$ for their entries. Constants may depend on the fixed data and test parameters. At $K=\mathbb Q$ this is exactly [ATG Definition 5.1, p. 12][atg] on integral representatives. A restriction from a direct sum is the sum of its restrictions on each coordinate block, and conversely. Quantifying over all positive rates removes the base-of-logarithm convention. At general $K$, (1) is precisely the comparison of [the elliptic RH manuscript, Definitions 3.30–3.31, p. 132][ellmod]. Testing positive integer rates covers any positive real precision by increasing to the next integer. The algebraic integer in the high error is shared by all embeddings of a given entry. Both formulations permit arbitrary matrices on the whole power at each slot.

An ordinary spectral point $\phi$ on $V$ over $K$ preserves zero and unit, multiplies on Kronecker products, adds on direct sums on $V$, and is monotone under local $K$-linear restrictions. Say that it is modular if $X\le_M Y$ implies $\phi(X)\le\phi(Y)$ on integral representatives.

**Theorem.** A nonnegative [AAC functional][functional] on $O$-tensors indexed by $V$ is either the indicator of a nonzero array or of the form

$$
F(T)=\phi(T)^\rho,\qquad \rho>0,
\tag{2}
$$

where $\phi$ is a modular spectral point over $K$. Conversely each of these functions on the arrays represented by weighted samples is an AAC functional. In (2) $\rho=\log_2 F(\Delta_V(2))$ and the extension $\phi$ to $K$ is uniquely determined by the integral evaluations.

This is an identification of the **functionals**. The AAC relation with a single zero-cost alternative asks even very large forms to vanish if all the comparison images vanish. We keep an explicit additional alternative in the proof. Simply identifying that one raw AAC relation with (1) would skip this issue.

## 2 · Two errors imply the AAC functional inequality

Assume (1). Choose any fixed $a>0$. We prove

$$
(X,0)\preccurlyeq\{(Y,0),(X,a)\}
\tag{3}
$$

in the [AAC asymptotic relation][relation]. As in [the local matrix argument](rigidity.md), the use of ordinary arrays includes every weighted sample presentation and allows zero padding.

Given $\epsilon>0$, take $\eta<\epsilon/2$. For any merge of the slots and any zero-one test image $S$ of $X^{\otimes k}$, apply the same test to (1). Write $D_k=D^k$ for the dimension of the output array before this test. Each tested high-error coordinate remains in $2^{ck}O$. Each tested low-error coordinate has house at most $D^k2^{-ck}$, independent of the output index set of this test.

Each tested principal summand comes from postcomposing the local matrices grouped at each merged slot with a zero-one matrix. As in [rigidity.md §1](rigidity.md) the outside tests are unchanged. The resulting matrices still have dyadic denominators and entries of house bounded by a fixed exponential in $k$, since a single entry sums at most $D^k$ terms, each a product over at most $|V|$ slots. After clearing a common dyadic denominator, the integral basis coordinates of each matrix entry have magnitude at most $e^{O(k)}$ by equivalence of norms on $K\otimes_\mathbb Q\mathbb R$. Expand these coordinates in signed binary, collecting equal bits into zero-one matrices. Distributing over the bounded number of merged slots writes the tested principal part as a $K$-linear combination of at most $e^{\eta k}\operatorname{poly}(k)$ genuine images $R_j$ of $Y^{\otimes k}$ for the same merge and output partitions. These are chosen before testing any form.

Take $C>a/\epsilon$ and then $c$ so large that $c\log 2>C+\log D+1$. Suppose $\varphi$ is an $O$-valued form of mass at most $e^{Ck}$ vanishing on all these $R_j$. Then $\varphi\cdot S$ is congruent to an element of house at most $e^{Ck}D^k 2^{-ck}<1$ modulo $2^{ck}O$. More explicitly, its difference from the tested high-error contribution is an algebraic integer of house less than one, hence zero. Thus $\varphi\cdot S\in 2^{ck}O$. Also

$$
|\varphi\cdot S|_{\rm house}\le e^{Ck}D^k\max(1,\max_t |X_t|_{\rm house})^k .
$$

Choose $c$ large enough for this to be strictly below $2^{ck}$ as well. A nonzero algebraic integer has house at least one, so $\varphi\cdot S=0$.

For the [hull test][hull] append the same image $S$ from $X^{\otimes k}$ at total log bound $ka$. By [the trivial-valuation criterion][scalar], for a form of log mass bound $b\ge0$, vanishing is required when the form kills the images of cost at most $\epsilon k+D_\epsilon+\epsilon b$. If $b\le Ck$ the principal images suffice by the previous paragraph. If $b>Ck$ the appended image itself is cheap enough. For all sufficiently large $k$ the number of images is bounded by $e^{\epsilon k+D_\epsilon}$. For the finitely many remaining powers use only the appended image and enlarge $D_\epsilon$ so its cost is covered. This proves (3). In particular $c$ is fixed before $k$ grows. The degree and coefficients of the polynomial image count may depend on $c$.

Applying [`le_mul_exp`][monotone] with multiplier $\max(F(Y),e^{-a}F(X))$ to (3) gives $F(X)\le F(Y)$. The proof works also if one of the arrays is zero.

By [rigidity.md §§1, 4](rigidity.md), the value of an AAC functional depends only on the ordinary array. The proofs of the local matrix lemma, scalar equality, clearing denominators and direct-sum law there used only a functional on a finite set for these steps. In particular for $\rho>0$ they give the spectral point of (2) over $K$ without any geodesic assumption. If $\rho=0$, a nonzero tensor restricts to scalar one over $K$ and is a restriction of a sufficiently large diagonal by its coordinate expansion. Thus its value is one. Nonnegativity of $\rho$ follows by projection. This proves the forward assertion.

The normalization in this application can be seen directly. With $G$ denoting the scalar-invariant extension of $F$ to $K$ and $U=V$ fixed, the common $r$-label has value $r^\rho$, where $\rho=\log_2 G(\Delta_V(2))$. For $\rho>0$ the binomial type argument of [rigidity.md §4](rigidity.md) gives
$$
G(A\oplus_V B)^{1/\rho}=G(A)^{1/\rho}+G(B)^{1/\rho}.
$$
Indeed the $j$th class of words in power $k$ has value $\binom{k}{j}^\rho G(A)^jG(B)^{k-j}$. Its projection gives a lower bound and the sum of the $k+1$ classes costs at most $(k+1)^\rho$ times the largest value by the [AAC ordinary-sum bound][sum]. Taking powers $1/(\rho k)$ gives the asserted equality in the limit. The normalization is taken afresh on each entire slot set. In particular it is $\log G$, without division by a slot-dependent factor, that is unchanged when a trivial slot is inserted.


## 3 · Small forms give a two-error approximation

Suppose now that

$$
(X,x)\preccurlyeq B .
$$

The [definition][relation] gives a *fixed finite* list $(Y_j,y_j)$ from $B$ which works at every accuracy. We show the following statement for every $\eta,\delta>0$ and positive integer $c$. For all sufficiently large $k$ there is an approximation (1) with at most $e^{\eta k}$ terms, where each occurrence of $Y^{\otimes k}$ is replaced by a product of $k$ members of that list of total log bound at most $k(x+\delta)$. The matrices can be chosen to be zero-one except for an overall dyadic coefficient per term of height $O(k)$, absorbable at one slot.

Use the identity merge and the identity test image of the whole array $X^{\otimes k}$ in product coordinates. As in [rigidity.md §1](rigidity.md), the identity image is available even for sparse sample presentations. Write $D^k$ for the number of target coordinates and $d=[K:\mathbb Q]$. Each candidate image $R_i$ supplied by the hull test is an integral array obtained from a product over the finite list by zero-one matrices. Independently of which products are used, every entry is bounded in house by $e^{A k}$ for some fixed $A$. For instance one can use the product of the sums of houses of sample weights. The bound is uniform before choosing the hull exponent.

Choose an integral basis $b_1,\ldots,b_d$ of $O$ and let $[R]$ denote the integer vector of coordinates of $R$ in this basis, of length $N=dD^k$. For any at most $e^{\eta k}$ candidate images, the quantities

$$
N^3+\sum_{i,l}\big|[b_lR_i]_t\big|
$$

are at most $e^{A'k}$ for all coordinates $t$, where $A'$ depends only on fixed data and $\eta$. Choose an integer $L$ so large that dividing these bounds by $2^{Lk}$ converts them to at most $2^{-ck}$ in house after conversion back to $O$-coordinates, for all large $k$. Set $q=2^{(L+c)k}$.

Here is the bound on forms needed for [AAC's transference lemma][transfer]. For any integer vector $z$ with coordinate magnitudes at most $q$, contraction $z\cdot[R]$ is a sum of traces $\operatorname{Tr}_{K/\mathbb Q}(\beta_t R_t)$ using the trace-dual basis. One fixed positive integer $d_0$ clears all dual basis denominators. Thus $\varphi_t=d_0\beta_t$ is integral and its mass is at most $C_KD^k q\le e^{Ck}$ for a fixed $C$. If $z\cdot[b_l R_i]=0$ for every $i,l$, the nondegeneracy of the field trace pairing implies $\varphi\cdot R_i=0$ for every $i$.

Now choose a hull exponent $\epsilon>0$ with $\epsilon<\eta/2$ and $\epsilon(1+C)<\delta/2$. For all large $k$ the hull supplies at most $e^{\eta k}$ images. Keep just the $R_i$ whose total bounds are at most $k(x+\delta)$. This contains every image needed to test an integral form of mass at most $e^{Ck}$, because $kx+\epsilon k+D_\epsilon+\epsilon Ck\le k(x+\delta)$ for large $k$. The trivial-valuation criterion implies that if $z$ is as above and annihilates all $[b_lR_i]$ in the retained list, then $\varphi\cdot X^{\otimes k}=0$. Taking the trace gives

$$
z\cdot \left(2^{Lk}[X^{\otimes k}]\right)=0.
$$

Apply [`exists_abs_sub_le_of_orthogonal`][transfer] with modulus $q$, target $2^{Lk}[X^{\otimes k}]$ and integer generators $[b_lR_i]$. It supplies integers $m_{il}$ and an integral vector $Z$ such that

$$
\left|2^{Lk}[X^{\otimes k}]_t-\sum_{i,l}m_{il}[b_lR_i]_t-qZ_t\right|
\le N^3+\sum_{i,l}|[b_lR_i]_t|
$$

at every coordinate. Reduce $m_{il}$ modulo $q$ by adjusting $Z$. Convert back and divide by $2^{Lk}$. The term involving $Z$ is in $2^{ck}O^{D^k}$, the remaining error has house at most $2^{-ck}$, and the coefficient $2^{-Lk}\sum_l m_{il}b_l$ at each $R_i$ has dyadic denominator and house at most exponential in $k$. This is precisely the promised approximation. The choice of $C$ and $L$ preceded the use of the small hull exponent, which prevents a circular dependence on its loss constant.


## 4 · From weighted products to one spectral bound

Let $F=\phi^\rho$ with $\rho>0$ and $\phi$ modular. Suppose $F(Y_j)\le e^{y_j}$ for every member of the finite list from §3. Fix $\delta>0$ and take a large integer $b$. Form $Z_b$ as the direct sum of **one** product for each multiplicity vector of length $b$ with total bound at most $b(x+2\delta)$. If there are no such vectors take the zero tensor. The number of summands is at most $(b+1)^m$, where $m$ is the list length.

For $k=bn$ and any word admitted by §3, one can partition its letters into $n$ blocks of length $b$ so each block has cost at most $b(x+2\delta)$. Indeed sort the letters into one run for each $j$ and deal them cyclically to $n$ blocks. Each block contains a number of occurrences of letter $j$ differing by at most one from that letter's count divided by $n$. Thus the cost differs from the average by at most $\sum_j|y_j|$, at most $b\delta$ when $b$ is large. Each such word is a restriction of $Z_b^{\otimes n}$ by selecting blocks and reordering basis coordinates independently at each slot.

Consequently $X^{\otimes b}\le_M Z_b$. To obtain any prescribed rate $\eta_0$ and accuracy $c_0$ at length $n$, use §3 at length $k=bn$ with $\eta<\eta_0/b$ and $c\ge c_0$. The maps selecting and reordering blocks have entries zero or one and introduce no height growth. The bound on $k$ required in §3 may depend on these choices, as permitted by (1).

Modularity and ordinary additivity of $\phi$ now give

$$
\phi(X)^b\le \phi(Z_b)\le (b+1)^m \exp\big(b(x+2\delta)/\rho\big).
$$

Take $b$th roots, then send $b$ to infinity and $\delta$ to zero. This proves $F(X)\le e^x$, precisely the AAC functional requirement. For the indicator of a nonzero array only $x<0$ needs consideration. Every retained nonzero product would have nonnegative total bound since every nonzero $Y_j$ has $y_j\ge0$. Taking $0<\delta<-x$ leaves only zero images. In §3 the small-form test applied to each coordinate then forces $X^{\otimes k}=0$ for large $k$ and $X=0$. This completes the theorem.

On an infinite set of sites the converse implication still works by restricting to the finite union of the supports of $X$ and the fixed finite list. Adjoin a dummy site if needed. The identity test in §3 uses coordinate partitions on that union and trivial ones elsewhere. Thus the finite calculation applies whenever the finite-site valuations are compatible under insertion of trivial legs. In particular a plane calibrated as in [rigidity.md](rigidity.md) carries modular spectral points on every finite set of positive diameter, and the AAC functional property follows from such compatible modular evaluations in the reverse direction.

## 5 · A fixed extra alternative and every integer radix

In fact for each fixed $a>0$ the precise equivalence on integral arrays is

$$
\boxed{X\le_M Y\quad\Longleftrightarrow\quad
(X,0)\preccurlyeq\{(Y,0),(X,a)\}.}
\tag{4}
$$

The forward implication is §2. For the converse use §3 with $x=0$ and this list. Each selected word has at most $\delta k/a$ copies of $X$. If $Y=0$ and $0<\delta<a$, all those words vanish, so the small-form argument with coordinate tests forces $X=0$. If $Y\ne0$, one copy of $X$ is an ordinary sum of at most $r$ local restrictions of $Y$ over $K$ for some fixed $r$. Project onto a nonzero entry of $Y$ and generate each coordinate term of $X$ separately. Substitution for every occurrence of $X$ multiplies the number of terms by at most $r^{\delta k/a}$. We can meet every prescribed output rate by taking $\delta$ and the rate of §3 sufficiently small.

After substitution the local maps over $K$ have entries of house at most $e^{O(k)}$ since they use products of fixed matrices, zero-one maps on exponential dimensions and the controlled scalars from §3. Choose the initial accuracy with one extra unit of slack. Round each local map entry in the archimedean embedding space to the lattice $2^{-Bk}O$ for a sufficiently large fixed integer $B$. The rounding error per entry in house is $O_K(2^{-Bk})$. At most exponentially many terms and index summands occur, with a fixed number of local factors bounded exponentially in each product. Thus by choosing $B$ large the total additional low error is at most $2^{-(c+1)k}$ for all sufficiently large $k$. The high error is unchanged. This gives (1).

Every step works with $2$ in the definition of the *comparison* replaced by any fixed integer $d\ge 2$. Use $d^{(L+c)k}$ and $d^{Lk}$ in §3, and round in the lattice $d^{-Bk}O$ above. The signed binary expansion of integral coordinates in §2 remains an exact expansion into masks for any original denominator. Thus (4) shows that the unblocked comparisons at all such radices are equivalent, even for relatively prime radices. [ATG Lemma 5.4][radix] gives the even-to-dyadic implication by a direct rounding argument.

## 6 · A criterion without a chosen prime or number field extension

For integral arrays, another equivalent condition is the following. For every $A,\eta>0$ and all sufficiently large $k$, choose at most $e^{\eta k}$ zero-one local images of $Y^{\otimes k}$ in the format of $X^{\otimes k}$. Every $O$-linear form of mass at most $e^{Ak}$ annihilating the whole list must annihilate $X^{\otimes k}$. The maps may depend on $A,\eta,k$. Choose them **before** the form.

The forward proof is §2 with the identity test, taking $C\ge A$ and choosing $c$ after $C$. The reverse proof uses the integral-basis argument of §3 directly on this list. Choose $L$ from the format, image bound, term rate and desired output precision, then set the required test exponent $A$ sufficiently large to cover the trace-dual conversion. This needs no auxiliary tensor.

This also gives field independence directly. If $K\subseteq L$ are number fields, an approximation over $K$ remains valid over $L$. In the reverse direction, all zero-one images of arrays defined over $O_K$ are still defined over $O_K$. Every form over $O_K$ is also one over $O_L$ with exactly the same mass because every embedding of $K$ extends. Apply the criterion over $L$, keep the very same list and restrict the tests to $O_K$. This proves the equivalence on extending $K$, simultaneously for every fixed radix by §5. It does not assert that every spectral point is invariant under every automorphism of the field.

The amplification argument in [blocks.md](blocks.md) adds the required coarsening of any bounded seed partition. For each fixed output test the coarsening can be shared by every summand.


[ellmod]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=132
[sum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L284-L299
[functional]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L94-L117
[transfer]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L247-L256
[cycles]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Uncrossing/ThinCycles.lean#L218-L257
[monotone]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L51-L68
[scalar]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Scalars.lean#L43-L65
[hull]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Hull.lean#L107-L120
[relation]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L86-L108
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
[radix]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=14
[blocked]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=8

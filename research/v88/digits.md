# V88 · Signed masks and small images

**Status.** Hand proof of a finite linear-algebra statement and its consequence for AAC hulls. [The next note](square.md) uses it to change the archimedean charge. The underlying idea has an important precedent. See **random binary signs with a residual matrix** in [OpenAI's elliptic-curve manuscript, pp. 153–154][digit] and centered lifts in [ACH §A6][lift]. Here we start with zero-one maps, control every digit on a specified family of rows and keep the residual exactly. The later use of this procedure in the [AAC form test][hull] is the point of the construction.

## 1 · One row, many contractions

Let $U\in\{0,1\}^d$, $d\ge1$, and let $\mathcal B$ be a list of $m\ge1$ complex vectors of length $d$. Write $\langle u,b\rangle=\sum_i u_i b_i$, without conjugation. Choose $L$ with $2^L\ge\sqrt d$ and put $a=2\sqrt{\log(8m)}$.

There are $U_0,\dots,U_{L-1}\in\{-1,0,1\}^d$ and $U_L\in\{0,1\}^d$ supported in $U$ such that
$$
U=\sum_{\ell=0}^L 2^\ell U_\ell,\qquad
|\langle U_\ell,b\rangle|\le(1+a)\|b\|_2
\quad(b\in\mathcal B,\ 0\le\ell\le L).
\tag{1}
$$

To see this, start at $R_0=U$. Given the zero-one row $R_\ell$, give every active entry a sign, independently and fairly, to make $U_\ell$. For real $x$ the elementary exponential-moment bound
$$
\mathbb E\exp(t\langle U_\ell,x\rangle)
=\prod_{i:R_{\ell,i}=1}\cosh(t x_i)
\le \exp(t^2\|x\|_2^2/2)
$$
follows by the power series. Markov's inequality, optimized in $t$, gives a two-sided tail at $b_0\|x\|_2$ of at most $2e^{-b_0^2/2}$ for a strict exceedance. Apply this to both real and imaginary parts, with $b_0=a/\sqrt 2$. The probability that any of the $m$ bounds with constant $a$ fails is at most $4m e^{-a^2/4}=1/2$. Zero rows have zero contraction.

Fix one successful signing. Put $R_{\ell+1}=(R_\ell-U_\ell)/2$. It is a zero-one row on the retained negative entries. After $L$ steps use $U_L=R_L$. The telescoping identity is exact. The last row need not be centered. Nonetheless
$$
|\langle U_L,b\rangle|
\le 2^{-L}\sqrt d\,\|b\|_2 + (1-2^{-L})a\|b\|_2 .
$$
Thus the residual obeys (1) without any divisibility error. Sorting the input into digits independently of the vectors would not ensure these simultaneous bounds. This construction is existential and need not be computationally efficient.

## 2 · An image with finitely many active slots

Here and below the **house** of an algebraic integer is the largest modulus over its complex embeddings. For a finite array $T$ over the integers of a fixed number field, set
$$
M(T)=\sum_a \operatorname{house}(T_a)^2.
$$
For a sample presentation use the array obtained by **summing the sample weights at each full tuple of local indices**. In particular two samples of weight one with identical indices cost four together. They would cost only two if still distinguishable. This distinction is essential before an image is formed.

Consider an AAC image $S$ of $T$, after any merge, with at most $r$ active input slots. Suppose the number of full input entries and the number of output coordinates are each at most $e^{Ck}$, where $r,C$ are fixed and $k\ge1$. Then
$$
S=\sum_{\ell} a_\ell S_\ell,\qquad
\max_z\operatorname{house}((S_\ell)_z)
\le \operatorname{poly}(k)\sqrt{M(T)} .
\tag{2}
$$
There are polynomially many terms. Each $a_\ell$ is an integer. Each $S_\ell$ uses a signed sum of at most $2^r$ zero-one images of the original $T$, on the **same** merge and output partitions. Only the displayed bound is asserted for the signed combinations $S_\ell$. It can fail for their unsigned pieces.

**Proof.** By [the box definition][image], for each active input slot a zero-one matrix decides whether a given input index is retained in each output class at that slot. Slots with trivial input partition only impose a fixed output mask. Merging merely groups indices and preserves the full tuple. Ignore unused output classes. If there are no output coordinates, or the input array is zero, use the zero image. With no active slots the scalar bound is immediate.

Replace the first matrix, row by row, by (1). For each row test against all fibres of $T$ along that slot, at every embedding. For each digit the absolute value of every new entry at an embedding is bounded by $1+a$ times the Euclidean norm of its old fibre at that embedding.

Proceed one input slot at a time. When splitting a new matrix use, as the family of tested vectors, all the old fibres from **all previous choices of digit indices**, embeddings and previous output indices. The number of all such tests is at most $e^{O(k)}$. Indeed there are a fixed number of slots, at most $e^{Ck}$ occupied indices per slot and $O(k+1)$ digits per matrix, choosing the least allowed $L$. Consequently each $1+a$ is $O(\sqrt{k+1})$. At any fixed output, repeated squaring and summing of the fibre estimates gives a bound by the product of those constants times the Frobenius norm at that embedding. This norm is at most $\sqrt{M(T)}$. The full output may use a subset of the product of active output alphabets. Extending to that product before restriction still costs at most $\exp(O(k))$ coordinates since $r$ is fixed. The integer coefficients in (2) are products of digit weights. Expanding each signed matrix into its positive and negative masks gives the asserted zero-one images. Reinstate the fixed output mask on each term.

## 3 · Why these images suffice in a form test

Use the notation of [AAC's Liouville lemma][liouville]. Let $v$ run over a fixed nonempty finite set, with weights $w_v>0$ summing to one, and absolute values $\alpha_v$ on the ring of integers. Assume for nonzero algebraic integers $z$ that
$$
0\le\sum_v w_v\log\alpha_v(z)+\rho\log\operatorname{house}(z)
\quad(\rho>0).
\tag{3}
$$
Take the ordinary finite-place absolute values, possibly raised to positive powers. Suppose all images of $T$ at $v$ admit the AAC local hull against alternatives $(B,y)$ with target budget $u_v$ and loss $e\ge0$. The finite-place rings have zero seminorm. Thus for each such zero-one image there is a list of at most $\exp(e)$ images of alternatives, chosen before the form, with this consequence for all integral forms $\varphi$ and all $t$:
$$
\varphi\text{ kills the listed terms with }y\le t
\quad\Longrightarrow\quad
\alpha_v(\varphi S_{\rm image})\le e^{u_v+e-t}.
\tag{4}
$$
This is [AAC's local test][val]. The entries of every image are defined over the original ring before base change.

For a **fixed output as in §2**, form the union of the local lists (4) for all zero-one pieces of (2) at all places. The total count is at most $\exp(e+O(\log(k+1)))$. If $\varphi$ kills its terms of cost at most $t$, then (4) holds for each **signed** $S_\ell$ by the ultrametric inequality. Independently, for a form of mass at most $\exp(c)$ we have
$$
\operatorname{house}(\varphi S_\ell)
\le \exp(c)\operatorname{poly}(k)\sqrt{M(T)} .
$$
Take any $h$ with $M(T)\le\exp(h)$. For
$$
t=\sum_v w_v u_v+\frac{\rho}{2}h
   + e + D\log(k+1)+\rho c ,
$$
a sufficiently large fixed $D$ makes (3) impossible if $\varphi S_\ell\ne0$. Indeed the weighted sum of the log bounds from (4) is at most $\sum w_v u_v+e-t$, and the added house term is at most $\rho(c+h/2+O(\log(k+1)))$. Choose $D$ to give a strict negative total and pay for the list size. Therefore $\varphi S_\ell=0$ for every $\ell$, so $\varphi S=0$.

This is why the potentially exponential digit weights do no harm. They are used **after exact vanishing**. Taking a house bound on the recombined array would largely undo the gain.

## 4 · Restoring unbounded output sizes

Use the following elementary fact about the global, trivially valued hull. Let the full array of a source have $D$ coordinates. Suppose for this array itself there is a list of genuine zero-one images of alternatives, with the original sites, log count at most $b$ and vanishing threshold
$$
x+b+\eta c
$$
for all forms of mass at most $\exp(c)$, $c\ge0$, with $\eta\ge0$. All the alternative inputs in the list are supported on one fixed finite set $I$ including the source sites. Then the same implication holds for **every** merge and output size, with threshold increased by $\eta\log D$ and log count increased by at most
$$
|I|\log(1+\lfloor\log_2 D\rfloor).
\tag{5}
$$
Use $D\ge1$ by padding. For a zero source the conclusion holds directly.

Indeed postcompose with the desired test. The pulled-back form has mass at most $D\exp(c)$, since each entry of the test as a map from the full source array to the output is zero or one. Each postcomposed alternative is a product of local integer maps with entries between $0$ and $D$. At a merged slot, first take the tensor product of its original local maps, then sum through the intermediate basis at that slot. There are at most $D$ intermediate indices. Off the active slots retain the outer test's dummy mask. The intermediate output is a **full product** of local alphabets, with singleton dummy alphabets, so this composition really does factor slot by slot. Expanding the entries of each resulting matrix in binary produces at most $(1+\lfloor\log_2 D\rfloor)^{|I|}$ zero-one terms with the same merge and final partitions. Vanishing on all these terms implies vanishing on the postcomposition, with no price for the integer multipliers.

When the source is $q^{\otimes k}$ one may use $D=D_q^k$ for the size $D_q$ of its single full array, padded if necessary. Thus (5) is logarithmic in $k$. The term $\eta k\log D_q$ is **linear** in $k$ at fixed $\eta$. It cannot simply be dropped. [The word argument](square.md) removes it only in a subsequent limit.

[digit]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=153
[lift]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=19
[hull]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Hull.lean#L74-L118
[image]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Image.lean#L140-L192
[liouville]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L138-L175
[val]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/BaseChange.lean#L84-L119

## 5 · Precisely what the finite Lean calculation proves

[Grid.finite](lean/V88/FiniteImage.lean) starts at an actual AAC image after an arbitrary specified merge. Choose a finite set $Q$ containing the nontrivial sites of both partitions, including a dummy site if the ambient set is nonempty and $Q$ would be empty. Let $I_v$ be nonempty finite alphabets inducing exactly the input partitions. Empty sample sets are allowed. Use any finite output set $X$ and any $L$ with $2^L\ge\sqrt{|I_v|}$ at all sites. Set
$$
m=\#\{\sigma:K\to\mathbb C\}\ |X|\prod_v |I_v|\ (L+1)^{|Q|},\qquad
a=\sqrt{2\log(4m+2)}.
$$
This version pairs the bounds separately on the real and imaginary parts with their own Euclidean lengths. Hence it can use a slightly different constant from §1. It only needs the ternary alphabet on the final digit. The code controls **all** old digit choices during induction and contracts the array of sums on the complete tuples of addresses.

Suppose $M(T)\le e^h$ and the AAC local hulls hold at log budgets $u_i$, loss $e$ and any common slope. Choose $b,e'$ satisfying
$$
(1+a)^{|Q|}\le \exp b,\qquad
\log\big(|J|(L+1)^{|Q|}2^{|Q|}\big)+e\le e',\qquad
e+\rho b<e'.
$$
Here $J$ indexes the valued points and $\rho$ is their mass coefficient. The conclusion [Cover](lean/V88/Descent.lean) has at most $\exp e'$ genuine images of alternatives, before choosing the form. Every form of log mass at most $c\ge0$ killing its terms up to
$$
\sum_i w_i u_i+(\rho/2)h+e'+\rho c
$$
kills the specified image. The last inequality for $e'$ above is strict. The proof uses the actual AAC product-formula hypothesis. [The module guide](lean/README.md) lists the dependencies.

Keeping $Q$ fixed is enough here for the canonical output on an exponential-sized product. The output restoration of §4, its use between two asymptotic comparisons and the subsequent spreading argument are separate obligations.

# V87 · A difference visible only after deleting labels

PAIR-087 and POLYGON-087. [`Pair.arithmetic`](lean/V87/Pair.lean) and [`Pair.free_max` and `Pair.parity_max`](lean/V87/Parity.lean) check the two-label results at abstract widths. The evaluation of the numerical widths, the full-price argument and the extensions are hand proofs. The full value uses two identified results from the OpenAI releases. The two-label values and the delayed threshold have shorter proofs from the direct sum rule alone. These statements concern actual placed tensors with one complete index at the center. A separate [argument for arbitrary centered tensors](mixture.md) explains how far the information interpretation extends.

## 1 · The smallest picture

Take three sites at the corners of an equilateral triangle, one unit from its center. At the center keep the complete name of one of eight equally likely outcomes. Each corner sees one bit.

* In the first experiment the corners receive three independent bits.
* In the second they receive $a,b,a+b\bmod 2$ for two independent bits. The third input bit is kept at the center.

Every one-corner and two-corner experiment is identical up to renaming the central labels. **Both full tensors cost $3\log 2$**, in the geometric comparison and at each finite place in the comparison below. Now keep the best two central labels and delete the other six.

* In the first experiment choose two opposite strings. The bit distinguishing the two labels reaches all three corners. Its price is $3\sqrt3\,\log 2/2$.
* In the second experiment two different output strings always agree at one corner. A distinguishing bit reaches at most two corners. Its largest price is $(1+\sqrt3/2)\log 2$.

Thus the best restricted prices differ by $(\sqrt3-1)\log 2$. The full price alone loses information about which reports can change together. Looking at the joint triple of corner bits would of course distinguish the two laws immediately. So would flattening the center against the full triple. We are specifying exactly which tests are blind.

## 2 · Two published inputs and a finite list of reports

Let $G$ be a finite abelian group. Keep $x\in G$ at the origin $o$ and the homomorphism values $f_j(x)$ at distinct sites $v_j$ in the plane away from $o$. Group several readings at one site into one tuple. The tensor is
$$
T_G=\sum_{x\in G}e_x\otimes\bigotimes_j e_{f_j(x)}.
$$
All its coefficients on this support are one. The alphabets are fixed, including in residue characteristic dividing $|G|$. Reducing coefficients never identifies labels. We use natural logarithms and the normalized mean width $W$, equal to half the perimeter of the convex hull with a segment counted twice.

For a line cutting the configuration, let $C$ be the set of sites on the side opposite $o$. Ignore lines through points and empty cuts. Write $w_C$ for the measure of the cuts giving $C$, normalized so that cuts separating two points have total measure their distance. Explicitly, with $g$ a standard two-dimensional Gaussian, integrate over $t\in\mathbb R$ the indicator that the line $g\cdot v=t$ gives this $C$, take expectation and multiply by $\sqrt{2\pi}/2$. Write $F_C=(f_j)_{j\in C}$. Then
$$
\boxed{P(T_G)=\sum_C w_C\log |F_C(G)|.} \tag{1}
$$

Here is the source and scope of (1).

1. [Arithmetic tensor geometry, Theorem A.1, pp. 92–93][atg] gives the Gaussian cut formula for a subgroup code over **any** field. Our tuples form the graph subgroup of the homomorphisms. The projection containing $o$ has size $|G|$, so the rank across the cut is exactly $|F_C(G)|$. The factor $\log 2$ converts the paper's bits to natural units. Translates of subgroups give the same conclusion by local permutations.
2. In [the Dedekind zeta paper, Theorem 4.2 and Lemma 4.3, (4.5), pp. 29–30][erh], the comparison functionals satisfy $J(\overline T)\le P(T)\le H(T)$ on integral tensors. Equation (1) gives **the same number at both ends**, hence also in the middle. This applies to every finite place and scale for the functionals specified there. We impose the comparison hypothesis for that step. We make no assertion about every conceivable local functional or changes to the alphabets.

Useful identities follow by integrating projections, or applying the width formula to a single copied bit. With $W_*=W(\{o,v_1,\ldots,v_n\})$,
$$
\sum_{C\ne\emptyset} w_C=W_*,
\qquad \sum_{C\ni j} w_C=\|v_j\|,
\qquad w_{\{1,\ldots,n\}}=W_*-W(\{v_1,\ldots,v_n\}).
\tag{2}
$$
In the last identity the extra cuts separate $o$ from every outer site. More generally the weight of cuts meeting a given index set $D$ is $W(\{o\}\cup\{v_j:j\in D\})$.

## 3 · An exact interpretation using the hidden choice

For any subgroup $U\le G$ retain one coset $x+U$ of central labels. The tensor still has the form in (1), up to permutations. For $X$ uniform on $G$ let $Z=X+U$ be the hidden choice of coset. Then
$$
P(T_G)-P(T_{x+U})
=\sum_C w_C \log\frac{|F_C(G)|}{|F_C(U)|}
=\sum_C w_C I(Z;F_C(X)).
\tag{3}
$$
Indeed the law given a coset is uniform on a translate of $F_C(U)$. **The left side uses actual tensor prices.** The right side uses ordinary finite mutual information. Its terms can be evaluated by the two constructions in [sampling.md, (6)](sampling.md), including the arithmetic pairing at an arbitrary reading prime. All experiments here have uniform presentations. This combines the source theorem with that comparison. It does not require equating the two constructions on general tensors.

For $G=\mathbb F_2^d$ put $r_C=\dim F_C(G)$. Among affine restrictions to $2^k$ labels, $0\le k\le d$, the minimum loss in units of $\log 2$ is
$$
\sum_C w_C(r_C-k)_+
+\min_{\dim U=k}\sum_C w_C\left(\min(r_C,k)-\dim F_C(U)\right).
\tag{4}
$$
The first term is unavoidable even for separate choices of $U$. Each cut individually can meet its rank target by extending a partial basis. The second measures the extra cost of using **one** $U$ across all cuts. For $k>1$ this formula optimizes only over affine restrictions.

For $k=1$ all two-element subsets are affine. Any distinct pair $x,y$ has price
$$
W\big(\{o\}\cup\{v_j:f_j(x)\ne f_j(y)\}\big)\log 2. \tag{5}
$$
This last formula works for arbitrary maps as well. Constant legs can be erased and restored, and on every remaining leg the two possible basis indices are distinct. The resulting tensor is a shared label of size two. No arithmetic comparison assumption is needed for (5).

For nonzero one-bit linear maps, when is the second term of (4) zero for $k=1$? Precisely when the equations $f_j(u)=1$ are simultaneously soluble at the **outer vertices of the full convex hull**. Indeed (5) has to retain the entire width. Missing an extreme point strictly decreases the support function on an open set of directions. Equivalently no odd number of those vertex maps sum to zero. This last assertion is the linear consistency criterion over $\mathbb F_2$ applied to the all-ones right side.

## 4 · Any number of corners

Use $n\ge3$ outer sites. The first map on $\mathbb F_2^n$ is the identity. The second uses the first $n-1$ bits at the first $n-1$ sites, their sum modulo two at the last, and ignores the last input bit away from the center. Projection onto **every proper subset** of sites is uniform and has the same fibre cardinalities for both maps. The tensors remaining after omitting any one outer observation are therefore isomorphic by a permutation at the center. In a cut with all $n$ outer sites, the ranks differ by one bit. From (1)–(2) the difference of the full prices, first minus second, is
$$
\left(W_*-W(\{v_1,\ldots,v_n\})\right)\log 2.
$$
When $o$ belongs to the convex hull of the outer sites, both prices equal $\sum_j\|v_j\|\log 2$. Moving the center outside the hull makes the full prices differ.

For odd $n$, the second output cannot flip all $n$ bits at once. It can flip any $n-1$. The first can flip all of them. The difference of the best two-label prices is exactly
$$
s\log 2,\qquad s=W_*-\max_i W(\{o\}\cup\{v_j:j\ne i\}). \tag{6}
$$
This is strictly positive when every outer site is a vertex of the full hull. It vanishes when one is redundant. For even $n$ the full flip is allowed in both systems. These are controls on the roles of the algebra and of the placement.

At the unit equilateral triangle every singleton cut has weight $s=\sqrt3-1$. Each two-corner cut has weight $1-\sqrt3/2$. These follow from (2) and symmetry. The three pair reports see two bits each, explaining why the best two labels already have an unavoidable loss of $3(1-\sqrt3/2)\log 2$ in either system. Only the parity system loses the additional $s\log 2$. That is the [one-bit obstruction](rounding.md) with its actual geometric weight.

## 5 · Delay the first difference to any prescribed budget

Keep the odd example with $s>0$ and $o$ inside the hull. Take a direct sum of $m\ge1$ copies at all sites, including the center. Equivalently give each label an extra index $h\in\{1,\ldots,m\}$ visible at every site. Each full price increases by $W_*\log m$. The isomorphisms after deleting an outer observation persist.

For each tensor maximize the price after retaining any $b$ central basis labels. Write $A_b,B_b$ for the maxima in the first and second systems. Only coordinate deletions are allowed at this step. Then
$$
A_b=B_b=W_*\log b\quad(1\le b\le m),
\qquad
A_{m+1}=W_*\log(m+1),\quad
B_{m+1}=W_*\log\left(m-1+2^{1-s/W_*}\right).
\tag{7}
$$
Here the retained labels are arbitrary subsets. No affine condition is imposed.

**Proof.** Any $b$ terms cost at most $W_*\log b$ by direct sum and local folding of blocks. Distinct indices $h$ attain this for $b\le m$. At $m+1$ some two labels share $h$. In the second system their price is at most $(W_*-s)\log2$ by (5)–(6). Group that pair as one summand and leave the other $m-1$ terms separate. The direct sum rule bounds the price by the stated logarithm. Choose a maximizing pair and one label for every other $h$. This already is a direct sum at every site, giving equality. In the first system choose a pair flipping everything. This proves (7), including $m=1$. The first difference is at $m+1$ even though observing the entire, unrestricted price again gives equality.

**Longer exact interval for the equilateral example.** Put $q=2^{1-s/W_*}$ for the unit triangle. Then for all $m\le b\le2m$,
$$
A_b=W_*\log b,\qquad
B_b=W_*\log\left(m+(b-m)(q-1)\right). \tag{8}
$$
Measure the contribution of a block of price $p$ in units $e^{p/W_*}$, so blocks add. A nonempty parity block with $t$ retained terms contributes at most $1+(t-1)(q-1)$. For $t=1,2$ this follows from (5). For $t\ge3$ use monotonicity and the full block bound $2^{2/\sqrt3}<2q-1$. Indeed $2/\sqrt3<7/6$, $2^{7/6}<9/4$, $1-s/W_*=1/3+2/(3\sqrt3)>5/7$ and $2^{5/7}>13/8$. The two rational power comparisons follow by raising to the sixth and seventh powers. Summing with at most $m$ occupied blocks gives the upper bound because $q<2$. Put one label in every block and a maximizing pair in exactly $b-m$ blocks to attain it. In the first system use opposite strings.

The experiment only restricts the given central basis. Permitting an arbitrary linear change at the center before deleting coordinates gives a different problem. The [checks](checks.md) cover the counting, the geometry and the integer allocations. Equations (1) and (3) depend on the named results and their hypotheses.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

# V88 · From one crossing to a whole plane

[Statement](lower.md) · [Marked values](lowermarks.md) · [Checks](lowerchecks.md)

## 1 · A cheap supply spoils every large binary length

Suppose (1) of [the statement](lower.md) fails. Fix $S,a,V$ and $\delta=4a\log 2-F(V)>0$. Given a desired positive integer precision rate $c$, choose $\eta>0$ with $w(S)\eta\log2<\delta/2$, where $w$ is half the perimeter. Use $D^a\preceq_M V$ at copy exponent $\eta$ in base two and precision $ca+1$. For all sufficiently large $j$ this gives
$$
 D^{aj}=P_j+2^{(ca+1)j}Z_j+L_j,\qquad
 \|L_j\|_\infty\le 2^{-(ca+1)j}.
$$
The integer tensor $Z_j$ and small error may overlap. The dyadic tensor $P_j$ is a restriction of a direct sum of at most $2^{\eta j}$ copies of $V^j$, so
$$
 F(P_j)\le jF(V)+w(S)\eta j\log 2.
$$
This uses only ordinary restriction and the price of a shared copy label. The output is nonzero, as seen at an entry of the demand equal to one. Each entry is a sum of exponentially many products of one entry of $V^j$ with one matrix entry from each of the fixed number of sites. The latter have height $O(j)$. A common power of two of exponent $O(j)$ thus clears all denominators, even after summation, and the absolute values are at most $2^{O(j)}$.

Write $n=aj+r$ with $0\le r<a$. Tensor the display with $D^r$ and set $A_n=P_j\otimes D^r$. The output at extra sites is still one dimensional. Removing these legs preserves all entries and prices. As soon as $j\ge c(a-1)$, $(ca+1)j\ge cn$, so both errors meet rate $c$ at length $n$. The height is at most $Bn$ for a fixed integer $B$ depending on the comparison and $c$. Finally
$$
 F(A_n)\le 4n\log2-j\delta/2.
$$
For $n\ge 2a$ take for instance $\epsilon=\delta/(8a\log2)$. This contradicts the sparse test at $c=6$. The argument uses the order of quantifiers in [ATG Definition 5.1][atg]. A single comparison supplies **all** sufficiently large powers after the two rates are fixed.

## 2 · Selection on a finite set

Here is a general lemma. Let $M$ be a commutative monoid with unit $1$, a binary operation $\oplus$ distributing under multiplication, and a preorder $\preceq$ preserved by both operations with $1\preceq X$ for all $X$. Assume
$$
 H(1)=0,\quad H\ge0,\quad H(XY)\le H(X)+H(Y),\quad
 H(X\oplus Y)\le\max(H(X),H(Y))+C.
$$
No monotonicity of $H$ is required. Write
$$
 f(X)=\inf_{X\preceq Y}H(Y),\qquad
 p(X)=\inf_{m\ge1}f(X^m)/m.
$$
Call $g$ admissible if it has the same bounds, lies below $H$, is monotone for $\preceq$, and is **additive** on products.

**Selection lemma.** For every $U$, $p(U)=\max_g g(U)$ over admissible $g$. In particular there is such a $g$ with $g(U)=H(U)$ if and only if $mH(U)\le H(Y)$ whenever $U^m\preceq Y$.

The maximum statement is pointwise. It follows from the following argument, in the spirit of [the local selection proof](minorants.md) and its cited sources.

* The same inequalities hold for $f$ by independently approaching two infima, and it is monotone. Fekete's lemma gives $p(X)=\lim_m f(X^m)/m$ with exact powers, monotonicity and product subadditivity. For $r>\max(p(X),p(Y))$ there are bounds $f(X^i)\le ir+A$ and $f(Y^j)\le jr+B$ for all $i,j\ge0$. Distribute one factor at a time in $(X\oplus Y)^m$. Each branch costs at most $mr+A+B$ and there are $m$ applications of the binary bound on a path. Thus $p(X\oplus Y)\le r+C$, and decrease $r$.
* In the compact box $\prod_X[0,p(X)]$ minimize pointwise among functions satisfying these closed inequalities, monotonicity, exact powers and equality to $p$ at $U$. The set contains $p$. Compactness bounds chains below, yielding a minimal $q$. For any $V$ put
  $$
  q_V(X)=\lim_{j\to\infty}\big(q(V^jX)-j q(V)\big).
  $$
  The terms decrease and are nonnegative by $1\preceq X$ and exact powers. We have $q_V\le q$, $q_V(V)=q(V)$ and $q_V(XV)=q_V(X)+q(V)$. Monotonicity passes to the limit. Use the same auxiliary index on both summands for the join bound. For products use the subsequence $2j$ and split equally. For a positive power $k$ use the subsequence $kj$ and exact powers. The unit stays at zero.
* First take $V=U$. Minimality forces $q_U=q$, so $q$ is additive against $U$. Now any $V$ has $q_V(U)=q(U)$ by this additivity. A second application of minimality forces $q_V=q$ for every $V$. This proves attainment by $q$. Every admissible $g$ is bounded above by $p$ by testing $U^m\preceq Y$. This proves the lemma.

Apply the lemma on $S$ to nonzero rational tensors up to mutual local restriction, with products, direct sums on all sites, $\preceq_M$ and $H=F$. Use integral representatives after scaling. [ATG Lemma 5.2][atg] gives the preorder, inclusion of restrictions, grouping, dummy legs and compatibility. Every nonzero tensor supplies the unit by selecting a nonzero entry and rescaling. Product distributes up to isomorphism. Use $C=w(S)\log 2$ from the ordinary sum law applied to the two disjoint embeddings. These choices do not assume modularity of $F$.

## 3 · Recovering the sum rule on smaller supports

Each selected $g$ automatically satisfies the sum rule on any nonempty subset $A\subseteq S$, with each argument padded by trivial legs outside $A$. Here is the normalization detail. Write $\Delta_A(l)$ for the label of size $l$ shared on $A$. Then
$$
 g(\Delta_A(l))=b(A)\log l,\qquad 0\le b(A)\le w(A).
$$
Sandwich powers of $l$ between consecutive powers of two and use projection, product additivity and dominance. For a direct sum on $A$ group the words in its $m$th power according to the number $i$ of copies of the first factor. Each group has value
$$
 i g(X)+(m-i)g(Y)+b(A)\log\binom mi.
$$
Indeed the words are permuted into a common product with the indicated shared label by local permutations on the blocks. Projection gives the maximum of the $m+1$ group values as a lower bound. For an upper bound, the direct sum **on $A$** is a restriction of the direct sum on $S$ after folding the extra selector legs. Combining groups in a balanced tree costs at most $C\lceil\log_2(m+1)\rceil$. Divide by $m$. The binomial theorem gives
$$
 g(X\oplus_A Y)=b(A)\log\big(e^{g(X)/b(A)}+e^{g(Y)/b(A)}\big)
$$
when $b(A)>0$ and the maximum when $b(A)=0$. This limit also follows by bounding a sum of $m+1$ positive terms by $m+1$ times its maximum. Ordinary nonzero sums follow by folding. In particular the needed inequality uses the actual binary label price and is closed even when that price vanishes. Compare [Eto §3.3][flat] and [the local version](minorants.md).

## 4 · Keeping the plane and the upper bound

Here are the compactness details, useful also for [the marked test](lowermarks.md). For any integer $R\ge1$ put $U_R=D_R(2)$. Condition (1) for $D$ gives the same test for $U_R$ against **all** supplies on all finite enlarged supports. Indeed, divide positions by $R$ without changing any coefficients or maps. By joint convexity and the value zero at a constant placement,
$$
 F(V;y/R)\le F(V;y)/R
$$
([Eto Theorem A.11(b)][convex]). A cheaper supply would therefore contradict (1). There is no assumption of dilation invariance here. The selection lemma gives one choice on each finite $S$ containing the four sites of $U_R$, attaining $4R\log2$ there.

For any selected $g$ define $d(x,y)$ to be its price of a binary wire divided by $\log2$. This is a pseudometric on $S$. The triangle inequality follows by contracting two wires at the middle site. It is bounded above by Euclidean distance. Saturation at $U_R$ forces equality on both diameters separately and then on every subsegment present in $S$ by the triangle inequality.

Take all nonzero placed tensors with finite ordinal alphabets, in the compact product of intervals $[0,F(X)]$. Require restriction monotonicity, product additivity, the modular inequalities, grouping and dummy-leg invariance, the ordinary sum rule with the function's own binary label, vanishing on constant placements and saturation of both diameters at all positive integer radii. These are closed constraints on finitely many coordinates apiece. For any finite collection choose $R$ at least as large as the radii requested, and include the four new endpoints and all sites in one finite $S$. The choice just constructed, used on grouped tensors and padded with dummy legs, meets the collection by §3. Grouping and padding preserve the preorder. At a single site all nonzero tensors are equivalent. Extend unused coordinates within their intervals. The finite intersection property gives one function $G$ on the whole plane.

Now [the two-axis argument, §2](anchors.md) makes the pseudometric Euclidean everywhere. Its proof uses ordinary restrictions over the integers, wire values, products and a two-term sum bound on each finite support. These hold here by §§2–3. One may use the coarser bound $w(S)\log2$ for the sum. No translation invariance of the selected function was imposed. Thus $G$ is a flat in [Eto's sense][flat], modular and below $F$. Its exact widths also follow from [Eto Theorem 3.4][flat] or [OpenAI ETG Theorem 5.3][width].

Finally minimize within the compact class of modular flats below $G$. The class is closed since each comparison is an inequality at fixed tensors. Any smaller modular choice would also lie in this class. For a minimal choice $J$, the flat $\lim_{t\downarrow0}J(X;ty)/t$ exists by joint convexity, is dominated by $J$, and remains modular since every scaled placement is permitted. The flat axioms pass to the limit, including the wire normalization. Hence $J$ is homogeneous. This finishes the geometric implication independently of any arithmetic height estimate.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
[flat]: https://hexagonmath.org/pdf/2612.04265v2#page=8
[convex]: https://hexagonmath.org/pdf/2612.04265v2
[width]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25

# V88 · Passing a squared coefficient bound through the AAC proof

**Status.** Hand proof for review. We change a definition inside an existing proof. The cited AAC theorems with their original hypotheses do **not** themselves establish the result with the new definition. We specify the replacement at each affected step. [The finite argument](digits.md) uses the signed-binary idea also used by OpenAI on [pp. 153–154 of the elliptic-curve manuscript][digit]. The [comparison by bounded blocks](blocks.md) is not used. No claim of novelty or machine verification of this full chain.

## 1 · Statement

Use the notation of [arithmetic §§1–2](arithmetic.md). Take any minimal geodesic AAC witness $F$ over the integers of a number field and a fixed Euclidean calibration. Write $H$ for its global log price. Let $\lambda>0$, let $J$ be a nonempty finite set of finite places, $s=\sum_{v\in J}n_v$, $w_v=n_v/s$ and
$$
\rho=\lambda/s,\qquad l=\rho/2,\qquad \alpha_v=|\cdot|_v^\lambda.
$$
The product formula with the house uses **$\rho$**. We claim that there is a compact spread $Z$ of width **$l$**, common to all nonzero integral placed tensors $T$, such that
$$
sH(T^Z)\le \sum_{v\in J}n_v B_v(T)+\lambda h_{2,\infty}(T).
\tag{1}
$$
The layout $T^Z$ keeps the basis index at each slot at all its translates by $Z$, as in [arithmetic](arithmetic.md). $B_v$ is the supremum of log prices allowed at $v$ for this $H$. In particular the ordinary Frobenius estimate follows by translating $Z$ to contain zero. [Combined](combined.md) retains the gain and obtains a stronger simultaneous estimate.

There are two distinct uses of a coefficient size in AAC. One controls the house in a product-formula argument. The other pays for copying a locally visible label. With the new size these uses have different constants. Keeping just one constant throughout would give a false scalar product formula or pay twice for each label.

## 2 · The modified bounds

On an integral tensor class $T$ let $a$ run over the full tuples of local indices. Define
$$
T_a=\sum_{s:\,[s]=a}\mu_s,\qquad
M(T)=\sum_a \operatorname{house}(T_a)^2.
$$
Trivial slots have one index. The full array, with unoccupied tuples padded by zero, has finite size. This quantity is unchanged by renaming samples or pushing along **any** map of sites. At a merged site the new local index is the tuple of old indices, so the equivalence relation of agreeing at all sites has not changed. The occupied tuples of a product are pairs of occupied tuples, with entry the product of the two entries. Thus $M(T\otimes U)\le M(T)M(U)$ by submultiplicativity of the house. The unit has $M=1$. Each binary wire has $M=2$, even with both ends at the same site.

For any set $B$ of global log bounds write $\mathcal A_2(B)$ for the following set of proposed bounds on the same site space as $B$ given by
$$
\left(T,\ \sum_{v\in J}w_v u_v+l h\right)
\quad\text{where}\quad
M(T)\le\exp(h),\qquad (T,u_v)\in{\rm localLogBounds}_v(B)
\quad\text{at each }v.
\tag{2}
$$
Use the original [AAC local implication][local] on the scalar extension to the ring of real powers. In particular every bound in $B$ is locally implied. Products of such bounds can be taken with their budgets added, and pushing the tensor pushes the local hypotheses. These are precisely the elementary operations in [AdelicLogBounds, lines 87–137][adelic], using $M$ in place of mass and $l$ in place of the coefficient of its logarithm. The relation $\preccurlyeq$ everywhere else, including the mass of a **testing form**, is unchanged.

## 3 · Returning to an ordinary comparison

For a fixed tensor $q$ take $D_q\ge1$ equal to the full product of its local alphabet sizes, padding if needed. Let $\preccurlyeq_\delta$ denote the [AAC relation at slope $\delta$][rel], with a singleton on the left. We claim
$$
(q,x)\preccurlyeq\mathcal A_2(B)
\quad\Longrightarrow\quad
(q,x+\rho\log D_q)\preccurlyeq_\rho B .
\tag{3}
$$

In the hypothesis fix the finite list $Y\subseteq\mathcal A_2(B)$ of right-hand alternatives. Fix a certificate (2) for each. For all their local implications take the finite union $Z_0\subseteq B$ of the lists of alternatives before choosing an accuracy. There are finitely many places. All source tensors in $Y,Z_0$ together with $q$ use a fixed finite set $I$ of slots up to trivial slots. The sizes of all their $k$-fold products are bounded by $\exp(O(k))$. These constants can depend on the finite lists.

For arbitrary $\epsilon>0$ run the outer comparison on the **full identity array of $q^{\otimes k}$**. The output has at most $D_q^k$ coordinates, one for each full tuple. Use singleton alphabets off the source sites. A coordinate local identity is an allowed box map. Padding or combining samples with identical tuples changes none of the tested images. With $e=\epsilon k+C_\epsilon\ge0$, the outer comparison supplies at most $\exp(e)$ images $R$ of products of $k$ members of $Y$. For any integral form of mass at most $\exp(c)$ on this array, vanishing on those $R$ of total budget at most
$$
kx+e+\epsilon c
$$
forces vanishing on the array. This is the trivial-valuation version of [the hull test][hull].

At each place the local hulls for products of $k$ members of $Y$ hold with the same $e$ after enlarging $C_\epsilon$. This follows by the finite-family rule [`IsAsympRestriction.of_forall`][rel], as in [the AAC product proof][products]. The local form seminorm is zero. For any one of the images $R$, write $a_R=\sum_v w_v u_v+l h$ for the sum of its input budgets. The $u_v$ and $h$ here are sums for that product. They are valid by the product bound on $M$. By [digits §§2–3](digits.md), there is a list of at most $\exp(e+O(\log(k+1)))$ images of products of $k$ members of $Z_0$. Vanishing on its terms of budget at most
$$
a_R+e+O(\log(k+1))+\rho c
$$
forces vanishing on $R$. The polynomial factors are uniform over those products and $R$, since the slots, exponential size bound and number field are fixed. Take the union over **all** $R$ before seeing the form. It forces vanishing on our full array at threshold
$$
kx+2e+O(\log(k+1))+(\rho+\epsilon)c
$$
and its log count is at most $2e+O(\log(k+1))$.

Now use [digits §4](digits.md) to restore arbitrary merges and outputs. Replace $c$ by $c+k\log D_q$, and add $O_I(\log(k+1))$ to the log count. The new threshold is
$$
k(x+\rho\log D_q)+(\rho+\epsilon)c+
 (2+\log D_q)\epsilon k+O_\epsilon(\log(k+1)).
$$
Given any accuracy in the conclusion of (3), take $\epsilon$ small enough to leave room for the logarithmic terms. A larger additive constant handles the bounded powers, including $k=0$ by the scalar unit. This proves (3) with the fixed list $Z_0$. In particular **no union bound over all possible outputs or all forms** has been taken.

## 4 · Why the extra term disappears

We spell out the change to [Segments, lines 83–190][segments]. Use AAC's same positionwise bounds on words of $N$ letters, but form the word bounds using $\mathcal A_2$. In the key step take a finite set $C$ of true bounds of $F$, a fixed tensor $S$, and a number $x$. Suppose for every sufficiently large $N$ there exists $t=t_N\ge1$ for which
$$
\left({\rm diag}(S^{\otimes t}),Ntx\right)
\preccurlyeq
\mathcal A_2\big({\rm positionwiseLogBounds}(\mathrm{const}(tC))\big).
\tag{4}
$$
Here $tC$ consists of all products of $t$ members with costs added. At $\mathrm{diag}$ each site is put at the constant word. The full output size for this target is at most $D_S^t$, **independent of $N$ for fixed $t$**. It is not $D_S^{Nt}$.

Apply (3). Divide all budgets by $N$ using [the scale rule for the trivial valuation][scale]. The new slope is $\rho/N$ and the new target budget is at most
$$
t\left(x+\frac{\rho\log D_S}{N}\right).
$$
Every product of positionwise bounds can now be sent to a coordinate with summed cost no more than its mean. The diagonal target projects back to $S^{\otimes t}$ at every coordinate. [The outcomes lemma][outcomes] permits the coordinate to depend on the product, since all outputs and merges have already been restored. Then compose the implied bounds with $tC$ exactly as in `isAsympRestriction_of_mem_wordBounds`. We obtain the comparison of the power against $tC$ at slope $\rho/N$.

Fix $\sigma>0$ and any $\delta>0$. Choose $N$ so large that $\rho/N\le\delta$ and $\rho\log D_S/N\le\sigma$, before finding $t_N$. Enlarge the target budget to $t_N(x+\sigma)$. [The root rule][root] gives
$$
(S,x+\sigma)\preccurlyeq_\delta \{0\}\cup C .
$$
Since $C$ is fixed and finite, the rule for all positive slopes gives the same implication at slope zero. Hence $F(S)\le \exp(x+\sigma)$. Decrease $\sigma$ to zero. This proves the required replacement of `Functional.le_exp_of_forall_mem_wordBounds`. Allowing $t_N$ to grow arbitrarily fast has no effect.

## 5 · The minimal global witness obeys the modified bounds

We give the dependency check in some detail because invoking the **statement** of AAC's Liouville theorem with a smaller mass would not be justified. Take $U=\mathcal A_2(F.{\rm logBounds})$. The following replacements in the [segment proof][weave] suffice.

* The placement of a move in a single position of a word uses pushing of the local implications and the equality of $M$ before and after the push. In every other position the integral tensor has coalesced at a single site and has the usual bound one. The membership rule for a jump with known coordinate bounds now pays $l\log M$.
* For the product of the $2b$ binary jump wires used for a list of $b$ segments, $M\le2^{2b}$. Thus its extra log budget is at most $2bl\log2$. In [the arrangement argument][weave] the condition $2bl\le N$ pays this cost. The segment arrangements, true bounds for their projected wires and their sums are unchanged. More explicitly, assuming that the product of the $b$ segment wires admits a saving of $2b$ bits, the resulting bound in the words per copy of the outer product is the sum of the allowed path lengths less **one** bit, after dividing by the word length. More precisely in §4 take $S$ to be $b$ copies of the outer product and $x=b(\sum_i\ell_i-1)\log2$ for the path budgets $\ell_i$ in bits. The arrangement and the powers $t_N$ are the ones in [`exists_finite_jumps_add_moves_mem`][weave]. The finite set of true bounds at one position is chosen from the segment endpoints and paths **before** $N$. Apply §4 to this bound. It gives the same one-bit shortening of the outer wires. Choosing the outer endpoints on nearly straight paths with total slack less than one contradicts it.
* The [duality reduction from short distances to the assumed saving][long] works for $U$. It only requires a finite upper bound on every tensor, invariance under translation and the preceding contradiction. Indeed for any true bound $x$ on $T$ add $l h$ with $M(T)\le\exp(h)$. Translating preserves $M$ and the local implications since $F$ is homogeneous. If no functional under the translated bounds is long enough on the chosen segments, all are strictly below the proposed shortened product bound. [AAC duality][dual] then implies that bound. The wire upper bound in $U$ is the given length plus $l$ in bits.

The output of this step is the same `IsLong` conclusion with the modified $U$. The [exact metric theorem][metric] takes only bounds, lengths and their common additive allowance. Apply it to get a functional $G$ obeying $U$ and with the distances of $F$. Repeating [the final minimality argument][minimal], we have
$$
G(T)\le F(T)\exp(lh),\qquad M(T)\le\exp h.
$$
Apply this to the placement dilated by a positive integer $n$. The factor $\exp(lh)$ is fixed and $F$ is homogeneous. The AAC geodesic convexity estimate gives $G(T)^n\le G(n\cdot T)$, where $n\cdot T$ here means spatial dilation. Take roots to get $G\le F$. Minimality forces equality. Consequently
$$
(T,P)\in U\quad\Longrightarrow\quad F(T)\le\exp P .
\tag{5}
$$

## 6 · Spreading with coefficient $l$

Here is the second modification of the argument. We use the [AAC spreading proof][spreading] with $U$ in place of its original log bounds, and with single-label charge $l$. We describe the properties needed by that proof to make the substitution checkable.

1. With zero spread the required size bound holds by (5), since keeping a finite list of legs and dropping the others can only decrease the value. The statement concerns the actual unmodified $F$.
2. For the vector of $m>0$ ones at a site, $M=m$ and the local price is at most zero in log units. Thus its bound is $l\log m$. In particular the rate of any admissible spread at a specified site is at most $l$, using the two-entry vector. These are the only mass-dependent steps of [Spreading.Basic][basic]. The case of an empty vector, if used, has value zero and can take any log bound.
3. For a message readable from the leg at $q$, the fibres partition the **full tuples**. Let $T_i$ be $T$ with coefficients retained only on fibre $i$. Then $\sum_i M(T_i)=M(T)$ exactly. Each $T_i$ has the same local upper bounds $u_v$ as $T$ because selection at $q$ is a zero-one map. Products and powers of messages are valid by §2.
4. In [the large tight set lemma][tight] let $P=c+lh$, $c=\sum w_v u_v$, and let $z_i$ be the size of the spread fibre even after its fixed label is told on $E$. That label is constant within the fibre so this last operation is free. The current spread family keeps (2). Apply that fact on each fibre and take a decreasing limit of the allowed log mass to obtain
   $$
   z_i^{1/l}\le M(T_i)\exp(c/l),\qquad
   \sum_i z_i^{1/l}\le\exp(P/l).
   $$
   The zero case follows by using arbitrarily negative mass budgets for that fibre. For a compact region $E$ containing the old spread support with $V(E)\ge l$, the ordinary direct-sum bound for a label recorded throughout $E$ gives size at most $(\sum_i z_i^{1/V(E)})^{V(E)}$. The power mean bound above makes this at most $\exp(P)m^{V(E)-l}$ for $m$ fibres. This proves tightness with the modified constant.
5. The remaining [cut][cut] and [contraction][contract] steps take products and powers of messages, apply functions to the message, use the bare indices in item 2, compare sizes and use the tight-set inequalities with constant $l$. There is no further estimate of a coefficient norm. In particular a minimal convex tight set containing $q+k_q$ has rate at least $l$ by the bare-index test. If the spread $k_q$ has smaller rate, the removal argument gives a point of zero extra price outside $q+k_q$. Adding that point extends the family. For a fixed finite set of sites the maximal families therefore have rate $l$ at all those sites. Closedness, compactness by the rate bound, convexity and translation invariance in [Spreading.Main][spreading] now give one common compact $Z$ of rate $l$, for all finite sets and all bounds in $U$.

## 7 · Pinning the local witnesses

For the common $Z$, one can take as pins just the monoid of products of binary diagonals at their exact log prices, including the empty product. The log bounds belong to $F.{\rm logBounds}$. Each binary diagonal has $M=2$, and spreading it increases its log value by $l\log2$ by additivity of width under Minkowski sums. A product of $b$ pins thus gains $bl\log2$ on spreading and has $M\le2^b$.

For $y_v>B_v(T)$ use [AAC pin duality][pins]. In detail, any functional dominated on the transported global bounds and exact on this monoid is a local functional by the very definition. Thus the strict bound at $T$ implies that some pin $D_v$ at its true log price makes the sum of the two bounds locally implied. This is [`exists_add_rel_of_forall_lt`][dual], with finiteness from the wire bounds. Use the product $D$ of all $D_v$ at all places. At a given place the additional pins already have their true upper bounds. The single product therefore works simultaneously.

Writing $z=H(D)$ and $b$ for its bit count, apply the spread bound to $T\otimes D$ with $M(T\otimes D)\le M(T)2^b$. All slots can be retained. At each finite selection of copied slots the product is the tensor product of its two parts, and finite selections have a common refinement by taking their union. Hence
$$
H(T^Z)+z+bl\log 2\ \le\
\sum_v w_v(y_v+z)+l\left(\log M(T)+b\log 2\right).
$$
Cancel both pin charges and decrease the $y_v$ to $B_v(T)$. This uses the same pin principle as [AAC's `size_spread_le`][pins] without assuming its old mass hypothesis for $T$.

Finally set $a_w=\log\|T\|_{2,w}$ at the infinite places. For $k\ge1$ choose units $u_k$ with $\log |u_k|_w=k(\sum n_{w'}a_{w'}-a_w)+O_K(1)$ as in [arithmetic §2](arithmetic.md). Then
$$
M(u_k T^{\otimes k})
\le\sum_{w\mid\infty}|u_k|_w^2\|T\|_{2,w}^{2k}
\le\exp(2k h_{2,\infty}(T)+O_K(1)).
$$
The units are invisible to the prices. Use the same spread and divide by $k$. Multiplication by $s$ gives (1), since $2sl=\lambda$.

## 8 · Failure modes and scope

* Merely squaring **sample** weights fails for coincident samples. A one-entry array equal to $m$ can be written as $m$ samples of weight one. Its squared norm is $m^2$.
* The $O(\log(k+1))$ price for signed digit selection holds for the canonical exponential-sized output. The unrestricted hull in (3) has an extra **linear** cost from pulling forms back. The proof needs the diagonal placement on words to control this cost.
* For real fields the weighted infinite-place average and the finite-place normalization still use the ordinary local degrees. No complexification of real embeddings or assumed archimedean local tensor functional enters (1).
* The change of mass is made inside the minimal-witness proof. For a witness only known to satisfy the original Liouville inequality we have proved [the original-mass result](arithmetic.md). Nothing here upgrades the inequalities for every such witness without minimality.

[digit]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=153
[local]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/BaseChange.lean#L48-L80
[adelic]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L87-L137
[rel]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L85-L136
[hull]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Hull.lean#L92-L150
[products]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L178-L214
[segments]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/Segments.lean#L83-L190
[scale]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L261-L275
[outcomes]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/RandomPoint.lean#L39-L79
[root]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L157-L182
[weave]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/Segments.lean#L192-L338
[long]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/Segments.lean#L351-L412
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L197-L244
[metric]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/ExactMetric.lean
[minimal]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L94-L126
[spreading]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/Main.lean
[basic]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/Basic.lean
[tight]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/TightSets.lean#L167-L218
[cut]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/CutTightSet.lean
[contract]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/Contraction.lean
[pins]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/ProductFormula/LocalFunctional.lean#L119-L228

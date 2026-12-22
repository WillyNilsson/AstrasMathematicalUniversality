# V87 · Which observations determine the reports?

VISIBLE-087 and IDENTIFY-087. [Interactions.lean](lean/V87/Interactions.lean) checks the finite transform and its exact kernel. [Identification.lean](lean/V87/Identification.lean) proves the necessary and sufficient condition for identifying centered views with the actual OpenAI price. The geometric applications and finite precision estimates are hand proofs.

There are two different experiments. First we switch off **reports**, keeping a fixed distribution of labels. Then we vary **labels and coefficients**, holding the reports fixed. The difference matters even with very simple examples.

## 1 · Switching off reports

Use the [finite construction](finite.md) with one fixed $Z$ satisfying (1) there. Keep all sites, replacing unused reports by constants. The geometry is the same in every test. Let $J$ be the set of sites other than the anchor $o$ with the complete label. Write
$$
h(A)=H_\mu(f_A),\qquad h(\emptyset)=0,\qquad
R(A)=\Phi_Z(A,\mu)-V(Z)H(\mu)=\sum_{C\subseteq J} w_C h(A\cap C).
\tag{1}
$$
This is a fixed-type comparison. If all projections of the uniform law have equal nonempty fibre sizes then these are also actual unweighted prices after the stated subtraction. For each nonempty $A$ put
$$
D_A h=\sum_{B\subseteq A}(-1)^{|B|}h(B),\qquad
k_A=\sum_{C\supseteq A}w_C .
$$
Then
$$
\boxed{D_A R=k_A D_A h.} \tag{2}
$$
In the alternating sum for a fixed $C$, any element of $A$ missing from $C$ pairs equal terms of opposite sign. If no element is missing we obtain the full contrast. This proves (2). For $|A|=2$ the contrast of $h$ is minus the mutual information. The factors $k_A$ measure exactly how much of each contrast can be seen.

**Exact equivalence.** Two tables $h,h'$ give the same entire list of measurements (1) if and only if $h(A)=h'(A)$ for every $A$ with $k_A>0$. Indeed the visible sets form a family closed under taking subsets. Equation (2) determines the values recursively there. Conversely, every $A\cap C$ with $w_C>0$ is visible. This is `Interactions.agree`. No assumption on which tables are possible entropy vectors is needed for the linear algebra.

**The geometric test.** Identify subsets with their locations. For every nonempty $A$,
$$
k_A=V(A\cup\{o\})-V(A).
\tag{3}
$$
Take $o=0$ by translation. The integral that defines $k_A$ uses the common length of the positive threshold intervals, $[\min_{j\in A}g\cdot x_j]_+$. Reversing $g$ gives the gain of the support function on adjoining zero, and the representing measure is even. For the Euclidean width, $k_A>0$ precisely when $o$ lies **outside** the convex hull of $A$. A strictly separating direction gives a nonempty open arc of positive gains. Inside the hull every gain vanishes. For another norm use (3) or apply the simultaneous calibration before this test.

Each geometric obstruction is real on finite reports. For an invisible set $A$ of $r$ distinct sites, take $r$ fair independent input bits and constant reports elsewhere. In one system report all $r$ bits. In the other report the first $r-1$ bits and their parity, keeping the final input bit at the anchor. Every proper subset of the $r$ reports is independent in both systems. Every relevant projection is uniform on its image. The joint entropies of all $r$ reports differ by $\log2$. A visible subset cannot contain $A$, so all measurements (1) agree. This is the general version of [the triangle example](polygon.md).

**Moving the anchor.** Put $o$ outside the hull of all sites. One such placement makes every joint entropy visible. Formula (2) of [finite.md](finite.md) uses only differences between reporting sites, so the same translations can be used after moving the anchor. There is also a stable regime. For two tables and their corresponding Euclidean measurements let $D=\max_A|h(A)-h'(A)|$. For an $A$ attaining this maximum, the all-site cut contributes $w_J D$ in absolute value. The other cuts together contribute at most $W(J)D$, by (3). Hence
$$
\max_A|R(A)-R'(A)|
 \ge \big(W(J\cup\{o\})-2W(J)\big)D . \tag{4}
$$
The factor is positive for an anchor sufficiently far away. This bound concerns all subset measurements. Their number can be exponential. Nor does an entropy table generally determine a labeled experiment.

## 2 · Changing which labels are present

Now use the **original placement**, without any translated copies. Let the input set be named. At every site, report names can be changed without affecting the partition into equal answers. Identifying a centered view means identifying all these partitions, with the full label at the anchor understood.

Fix a finite set of allowed sites $S$. For $A\subseteq S$ define
$$
q(A)=V(\{o\}\cup A).
$$
A site at the anchor is redundant, so the criterion below compares subsets with the anchor adjoined. We can simply take $o\notin S$.

**Theorem.** For an OpenAI `Price` with a fixed absolute value, knowing the price of a centered view for **every coefficient vector** determines every local partition on every finite input set exactly if $q$ separates the subsets of $S$. Moreover, in the positive case the unit-coefficient price on every named pair of distinct inputs suffices. No change of the sites or of the absolute value is needed.

**Proof.** For a pair $i,k$ let $A_{ik}$ be the sites where the answers differ. [`Pair.value`](lean/V87/Pair.lean) gives exactly
$$
P_{ik}=q(A_{ik})\log2 . \tag{5}
$$
The pair experiment can be obtained by giving these two labels coefficient one and all others zero. This uses the center and an injective choice of the two labels. If all subset widths are distinct, (5) recovers $A_{ik}$. Reading membership of a fixed site for every pair recovers that site's relation.

For the converse let $q(A)=q(B)$ for two different subsets. In one experiment give the entire label to the sites of $A$ and constant reports elsewhere. In the other use $B$ in its place. Already with two labels the partitions differ. For arbitrary coefficients the two prices are the same soft maximum with the same width, by [the weighted formula](lean/V87/Diagonal.lean). This proves failure even when all weights can be varied. The two directions are [`Identification.criterion`](lean/V87/Identification.lean). They concern a single fixed input labeling. No independence of the reports is assumed.

**Arithmetic interpretation.** In (5) the factor $\log 2$ is also the AAC pairing of a fair bit with itself at any one finite prime by `Pair.arithmetic`. The geometry can be measured by the calibrated AAC shared-label prices in [translation.md](translation.md). Thus the same pair test works with those readings.

**Keeping every coefficient nonzero.** This extension is by hand. At any valuation permitting arbitrarily small nonzero coefficients, fix a pair with coefficient one and give the other $m-2$ rows coefficients with log prices at most $-M$. Let $B=q(S)>0$. Projection at the anchor and the direct sum bound on the pair block and the remaining singletons give
$$
0\le P_M-P_{ik}\le B\log\big(1+(m-2)e^{-M/B}\big). \tag{6}
$$
All blocks can be tagged at the full set of sites and folded locally. We used $P_{ik}\ge0$. At an ordinary finite place, powers of one element of positive valuation suffice. Choose $M$ so the upper bound is less than half the smallest nonzero gap in (5), and include measurement error in the same budget. The converse examples already agree on all nonzero coefficients. For a trivial absolute value keep the pair restrictions of the theorem.

## 3 · An explicit arrangement with no extra sites

This proof shows that the separation condition is achievable and quantifies the precision required. Set $o=0$ and use the points
$$
p_j=(t_j,t_j^2),\qquad t_j=\tfrac12\,8^{1-j},\qquad 1\le j\le d.
$$
Every point lies in the Euclidean unit disk. The ordering of the subset widths is the lexicographic ordering of their membership bits, with the largest $t$ first. The minimum width gap is at least $t_d^3/32=2^{1-9d}$.

**Proof.** The selected points in increasing order and the origin trace the convex chain of the parabola. The return edge joins the last point to zero. If the smallest positive selected parameter is $H$ and $0<t\le H/8$ is inserted, the increase relative to this hull is
$$
\Delta(t,H)=\tfrac12\big[t L(t)+(H-t)L(H+t)-H L(H)\big],
\qquad L(s)=\sqrt{1+s^2}.
$$
The weighted mean of $t,H+t$ with weights $t/H,(H-t)/H$ is $H$, and their variance is $t(H-t)$. On $[0,1]$ the second derivative of $L$ lies between $1/3$ and $1$. Subtract the tangent at $H$ and bound its remainder to obtain
$$
H t(H-t)/12 \le \Delta(t,H) \le H t(H-t)/4.
$$
Compare two subsets at their first differing bit $t$. If they share a larger parameter, let $H$ be the smallest shared one preceding $t$. Choosing $t$ gains at least $7H^2t/96$. Even choosing the entire smaller tail without $t$ can gain at most $H^2t/28$, using $\sum_{s<t}s\le t/7$ and the upper bound with successive previous parameters at most $H$. The difference exceeds $H^2t/32$. If there is no shared larger point, $t$ alone gives at least $t$ and the smaller tail can contribute at most $\sum_{s<t}2s\le2t/7$. Both cases imply the stated gap.

This uses a number of precision bits linear in the number of sites. Exponential resolution in width is unavoidable for a single scalar in a bounded interval encoding $2^d$ possibilities. [An alternative construction](placement.md) uses known copies of the whole label and improves the precision requirement to $d+O(1)$ bits. Neither experiment claims that measurements of a single unweighted tensor determine every underlying report.

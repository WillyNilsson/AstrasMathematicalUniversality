# V87 · Calibrating one tensor geometry against another

TRIANGLE-087, ROTATE-087 and SYNC-087. The triangle comparison is in the [joint Lean build](lean/README.md). The general translation is a hand proof for review. The [companion proof](latin.md) supplies the nontrivial class of inputs. All coefficients in its comparison are one.

**Stronger finite test.** [The overlap proof](finite.md) uses these same operations and calibration to obtain agreement for arbitrary centered reports with a finite collection of translated copies at fixed counts. For two balanced, jointly identifying reports a single extra translate gives [an actual price comparison in Lean](lean/V87/Coupled.lean).

## 1 · What is actually being compared?

There are two different stages at which the December papers admit a comparison. The [earlier one in the proofs](sources.md) assigns a size to a tensor with one index at each of several points. The later one reads information in a metric space of filtrations. Our [sampling result](sampling.md) relates costs to the later arithmetic readings. Here we compare the **two tensor constructions themselves**.

Use $F$ from the Sernau and Claude edition of Alpöge, Anonymous and Claude, abbreviated AAC. Take a homogeneous geodesic functional on the ring of integers of a number field, in the sense of [Geodesic.Basic][basic]. Its wire distance comes from a norm $\nu$ on the ordinary real plane. Its value for an array is multiplicative. Write $P_F$ for **the natural log of the size** of the corresponding finite layout, and $V_F(A)$ for `ghzRateOn`, the log cost of a shared label on $A$ divided by the log alphabet size. We use only layouts whose unit entries are distinct because a complete index is recorded. Their sizes are positive by projection onto one entry. On finite support the supremum defining size is attained by keeping all sites, by `apply_tensorOn_mono`.

On the OpenAI side use an ordinary Euclidean geometric functional $H$ in [the Dedekind zeta paper, §4][erh]. Also allow its comparison functionals $P$ at a finite place from Theorem 4.2, subject to the all-tensor upper bound (4.3). The logarithmic convention is already built into these prices. Write $W$ for Euclidean half-perimeter. The two planes come with different norms. We do **not** assume $\nu$ is Euclidean, and no preferred identification of the two models is needed.

**What the proof gives.** Fix any finite set of sites $S$. We can choose rotations $R_i$ and nonnegative numbers $b_i$, using the sites and $\nu$ alone, with at most $\binom{|S|}{2}+1$ terms. For all centered label tensors $T$ on those sites satisfying the [quasigroup hypothesis](latin.md), simultaneously,
$$
\boxed{H(T)=P(T)=\sum_i b_i\, P_F(R_iT).} \tag{1}
$$
This includes a complete central index and arbitrary homomorphic observations of it in finite groups. Local translations of the resulting group coordinates are reversible, hence have the same prices. $R_iT$ rotates only the placement, leaving the tensor entries unchanged. The coefficient $b_i$ includes a common units conversion. The same rotations work for every smaller set of sites. Section 5 gives a second class of exact transfers, with an important change in the order of the optimizations.

## 2 · Checking the hypotheses against the actual definitions

The following correspondences are specific enough to transfer a proof. The first column of links is to the pinned AAC edition. The companion note explains how the corresponding OpenAI hypotheses are used.

| Operation | AAC result | Consequence for finite arrays |
|---|---|---|
| Change local coordinates, multiply, use a shared index | [Layout.Basic][layout], `size_le_of_isSimulatedBy`, `size_prod`, `size_discreteOn` | Observe local images, add log sizes, pay $V_F(A)\log r$ for $r$ values shared on $A$. |
| Keep separate blocks at every site | [Layout.Sums][sums], `size_indexed` and `size_sum_le` | For positive rate $V$, block log sizes $p_i$ combine to $V\log\sum_i e^{p_i/V}$. Embed the blocks in a common layout by a disjoint union of sample sets and zero weights off the chosen block. The all-site tag separates blocks. |
| Tell another set what one set already knows | [Layout.TwistedProduct][twist], `size_refineByFibres_le_mul_exp_sub` | Telling a symbol known at every point of $A$ to all of $B\supset A$ costs at most $(V_F(B)-V_F(A))\log r$. Compare [OpenAI, Proposition 3.5][tap]. |
| Change the second experiment according to a locally known value of the first | [The same file][twist], `size_mul_size_le_twisted` | A change that preserves the second experiment at each fixed value cannot reduce the joint log size below the sum. This is the key step in [the projection formula](latin.md). |
| Translate, dilate, interpolate | [Geodesic.Basic][basic], `comap_add_const`, `IsHomogeneous`, `comap_le_rpow_mul_rpow` | A translation leaves the price fixed. Positive dilation scales it. For fixed leg data the log price is jointly convex in their locations. |
| Combine the sites | [GHZRate][ghz], [RateAdditivity][add], [Sums][sums] | $V_F$ depends only on the convex hull, adds under Minkowski sums, and is at most half the norm perimeter on triangles. |

For a support of zero diameter the unit layouts considered here cost zero. At a single point the standard basis vectors can be created or projected onto by local maps. Include the anchor in the support throughout. Under these conventions the arguments of [mixture.md](mixture.md) also apply to these AAC centered basis layouts with $W$ replaced by $V_F$. The required restrictions, block tags and conditional word permutations are local basis operations or zeroing samples on a union of classes at the anchor. No optimization over arbitrary real coefficients in the ring of integers is needed.

In addition to the 14 ingredients in the first source test, we checked the compiled proof bodies for five more. The following counts are path lengths to named declarations, obtained by [Roots.lean](lean/Roots.lean).

| Declaration | abc | Riemann |
|---|---:|---:|
| `ghzRateOn_add` | 22 | 13 |
| `size_indexed` | 23 | 14 |
| `size_refineByFibres_le_mul_exp_sub` | 24 | 15 |
| `size_mul_size_le_twisted` | 24 | 15 |
| `two_mul_ghzRateOn_triangle_le` | 25 | 16 |

The two source proofs actually use all five. Neither the translation here nor any new declaration of this project occurs in those upstream proofs.

## 3 · Why calibrating the edges suffices for shared labels

For every finite nonempty set $A$,
$$
V_F(A)=\tfrac12\operatorname{perim}_{\nu}(\operatorname{conv} A).
\tag{2}
$$
Count a segment twice. For a pair this follows from `ghzRateOn_pair`. For a triangle we give a short derivation, complementing the [two-edge calculation in Rank.Edge][edge]. Put $T=\{x,y,z\}$. In Minkowski addition one has
$$
T+(-T)=\{0,y-x\}+\{0,z-y\}+\{0,x-z\}.
$$
The eight sums are zero twice and the six directed differences, counted before coincidences. Additivity gives $V_F(T)+V_F(-T)$ equal to the full perimeter. The published upper bound on each triangle is half that number. Thus both attain it, including coincident and collinear cases. [Triangle.lean](lean/V87/Triangle.lean) checks this argument directly for the AAC rate.

On the Euclidean side [Width.lean](lean/V87/Width.lean) proves the analogous triangle identity from the **Gaussian integral** in the OpenAI `Flat.width` definition. The sum of the maximum projected coordinate in a direction and its opposite is the range of three real numbers. Twice the range is the sum of the three absolute differences. Use the symmetry of the Gaussian. The joint theorem `V87.Triangle.match_three` equates the actual OpenAI centered price of a label and the weighted sum of the logarithms of actual AAC layout sizes, assuming just the three wire equalities. Its hypotheses on the weights are linear. The existence of simultaneous positive calibrations in §4 is a separate argument.

For the polygon step take convex polygons $A,B$ whose union is convex and whose intersection is nonempty. For every linear functional the support of $A\cap B$ is the smaller of the two support values. Indeed connect the two maximizing points. The segment belongs to the union and meets the intersection at a point of value at least the smaller maximum. Consequently
$$
A+B=(A\cup B)+(A\cap B)
$$
by equality of support functions. Apply Minkowski additivity. Triangulate a convex polygon by a fan. Each new triangle glues along one segment and the growing union is convex. Each internal edge contributes twice to the sum of perimeters and is subtracted once in units of its length. This proves (2). In particular $V_F$ is invariant under reflection in the origin, even without any assumption of rotation invariance.

## 4 · A finite calibration shared by all the observations

Let $R_\theta$ be rotation by angle $\theta$. Put
$$
c_\nu=\frac{1}{2\pi}\int_0^{2\pi}\nu(R_\theta e_1)\,d\theta>0 .
$$
For each difference $d$ between two sites, averaging $\nu(R_\theta d)$ gives $c_\nu\|d\|_2$. Make a single vector with these coordinates for **all** unordered pairs. Its average is in the convex hull of a compact curve in dimension at most $\binom{|S|}{2}$. Carathéodory gives rotations and convex weights $\rho_i$ with the same average. Set $b_i=\rho_i/c_\nu$. For every subset $A\subseteq S$ the cyclic sequence of convex hull vertices is unchanged under a common rotation. Summing matched edge lengths in (2) gives
$$
W(A)=\sum_i b_i V_F(R_i A). \tag{3}
$$
A lower-dimensional hull is included.

A cut weight on a fixed configuration is a linear combination of these values. Indeed, for cuts opposite the origin, let $J$ be the set of other sites and $V$ the relevant width function. Then
$$
\sum_{\emptyset\ne C\subseteq D} w_C=V(S)-V(\{o\}\cup (J\setminus D)).
$$
The sites of $J$ are identified by their indices on the right. Inclusion-exclusion recovers each $w_C$. Thus the **same numbers** $b_i$ also calibrate every cut weight. The [companion lemma](latin.md) identifies both prices on its class with the sum of these weights times log projection sizes. This proves (1) for the geometric value. Reduce the fixed zero-one array at any prime, keeping the labels distinct. The same Euclidean formula over the residue field and the inequalities [ERH, (4.5)][erh] force the comparison price at that prime to equal it. This proves (1) in the stated scope.

The equality also holds with the continuous rotation average in place of its finite realization. No algorithm for finding the rotations from a black-box norm with finite queries is asserted.

## 5 · Why the law must sometimes be chosen jointly

Let the records be arbitrary functions of a common label. Suppose every positive Euclidean cut has a report determining the others in the cut. In each rotated AAC plane a positive cut also occurs with positive Euclidean weight. Indeed it comes from strict separation of finite sets by a line, and strict separation persists on an open set of lines. This uses the positive measure representation in [latin.md, §1](latin.md).

Consequently [the cut criterion](cuts.md) applies to all these systems. At a fixed law $\mu$ the limiting type prices agree after calibration, since they are sums of the very same entropies with the matched cut weights. For coefficients of unit size the actual Euclidean price is therefore
$$
\max_{\mu}\sum_i b_i\,\Phi_{F,R_i}(\mu).
\tag{4}
$$
This includes the OpenAI finite-place functionals with the stated tap and direct sum rules, for centered labels. For general nonzero coefficients add their mean log price **once** inside the maximum. On the AAC side $\Phi$ still uses unit coefficients. For a common maximizing law (4) reduces to (1). For example this happens if a law makes every individual report uniform on its image.

**Failure of separate maximization.** Consider two distinct outer sites $u,v$ away from the origin. Put a fine report distinguishing three labels at $u$ and a coarse report of sizes two and one at $v$. At a particular rotation put $a=\nu(Ru)$, $D=V_F(\{0,Ru,Rv\})$. The exact objective is
$$
aH(\text{fine})+(D-a)H(\text{coarse}).
$$
Given total probability $t$ on the doubleton, the fine report is optimized by sharing that probability equally. The remaining objective is $D h(t)+at\log2$, with unique optimum $t/(1-t)=2^{a/D}$. If $a/D$ varies with the rotation, there is no common optimizer. Compactness, uniqueness and continuity imply the normalized rotation average of the separately optimized prices is **strictly larger** than (4) for the rotation integral.

For any norm $\nu$ not proportional to the Euclidean norm there are noncollinear $u,v$ and a choice of fine corner for which this happens. Otherwise both $\nu(Ru)/D$ and $\nu(Rv)/D$ would be constant in $R$ for every such pair. The ratio $\nu(Ru)/\nu(Rv)$ would be constant, so averaging both sides of the resulting proportionality gives $\nu(u)/\nu(v)=\|u\|_2/\|v\|_2$ for all independent pairs. Homogeneity takes care of parallel pairs. This contradicts the hypothesis. This is a conditional statement about the norm. We have no proof that an AAC witness specifically chosen in the original construction is anisotropic.

**Three signals for reviewers.** The calibration works on the tensor side, before the later information point is constructed. Individual terms can also be evaluated on that later side using the Shannon identity. The existence of such translations does not establish that the models have identical points, that the two groups independently arrived at each argument, or that one has an account of the Witt or arithmetic lifting steps.

[basic]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Basic.lean#L84-L145
[layout]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Basic.lean
[sums]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Sums.lean
[twist]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L119-L173
[ghz]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/GHZRate.lean
[add]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/RateAdditivity.lean#L65-L86
[edge]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Rank/Edge.lean#L98-L134
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29
[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25

# V87 · A cut formula from a common reversible operation

LATIN-087. Hand proof for review. This is the main remaining proof obligation for (1) of [the tensor comparison](translation.md). It is independent of the longer arguments about general tensors on a line and conditional type prices. The paper [Arithmetic tensor geometry, Appendix A][atg] supplies the projection-order strategy for abelian subgroup codes. We adapt it to a normed plane and **centered** records. The lower bound for copying along a segment uses [AAC's twisted products][twist]. We spell out the assumptions because the abelian theorem in the source also covers codes without a complete record at any one site.

**Shorter proof route.** [`Table.turn` and `rectangle`](lean/V87/Latin.lean) check the permutation and block steps. To derive (1), one can now combine the segment identity in §2 with [the finite formula, §3](finite.md). Every projection is uniform by translation, and the polytope there is a sum of segments. This avoids the large-distance limit. We retain the projection-order proof to make the earlier calculations auditable.

## 1 · Statement

Let $I$ be a finite nonempty set. Record $x\in I$ at $x_0=0$ and $f_j(x)$ at sites $x_j$ in the plane. We use $x$ for a label and $x_j$ for a location. Write $f_0=\mathrm{id}$. The tensor is the sum of these distinct basis entries with coefficient one. We allow repeated sites by grouping their indices.

Suppose $I$ admits a binary operation $*$ such that each row and column of its table lists every element once. Assume each $f_j$ respects this operation, meaning
$$
f_j(x*y)=f_j(x)*_j f_j(y)
$$
for some operation on its image. This is the quasigroup hypothesis. Neither associativity nor commutativity is used. It holds, for example, for any finite group and a list of homomorphisms out of it. The output operations also have bijective rows and columns. For example, after choosing a preimage of a fixed left input, surjectivity of the corresponding translation on $I$ gives surjectivity on the finite image.

Let $P$ denote either $P_F$ of [translation.md](translation.md) or an ordinary Euclidean geometric tensor functional as there, including a residue-field one. Put $V$ for the log price per log alphabet size of a common label. Write $\nu$ for the wire norm and $C$ for a nonempty set of outer indices cut off from the origin. Then
$$
\boxed{P(T)=\sum_C w_C\log |f_C(I)|,\qquad
f_C(x)=(f_j(x))_{j\in C}.} \tag{1}
$$
Cut weights depend only on $V$ and the locations. For a uniform label all projections are uniform on their images, so the logarithms in (1) are exactly the report entropies. This makes (1) accessible to the arithmetic information readings of [sampling.md](sampling.md).

**Representing widths by directions.** For a compact convex set $A$, let $h_A(g)=\max_{x\in A}g\cdot x$ on the ordinary Euclidean unit circle. We have
$$
V(A)=\int h_A(g)\,d\sigma(g)
$$
for an even positive finite measure. For the Euclidean width use half arc length. In the AAC case use Minkowski additivity, positive homogeneity and monotonicity on compact convex sets. They give a positive linear functional on differences of support functions by $h_A-h_B\mapsto V(A)-V(B)$. It is well-defined because equality of support functions is equality of convex bodies. Its norm is its value on the constant one, the support function of the Euclidean unit disk. Extend preserving the norm by Hahn–Banach. The extension is positive since it attains its norm on one. Apply the representation theorem for positive functionals on continuous functions on a compact space. The reflection average gives the same values on polytopes by (2) of [translation.md](translation.md). That is all we need. By approximation and continuity it also works on compact convex sets.

For a direction $g$ and a threshold $t>0$, set $C=\{j:g\cdot x_j>t\}$. Define $w_C$ by integrating that event against $dt\,d\sigma(g)$, for $C$ nonempty. This gives
$$
\sum_{C:C\cap A\ne\emptyset}w_C=V(\{0\}\cup\{x_j:j\in A\}).
$$
Indeed the integral of the indicator over positive $t$ is the support function of the set on the right. Thus the weights are uniquely determined even if a representation of the norm was chosen. For the Euclidean norm this normalization agrees with the Gaussian normalization of [polygon.md](polygon.md) by (2) there and inclusion-exclusion.

## 2 · Two operations on the array

**Controlled permutations.** Suppose a first array $L$ makes a symbol $d$ available in the basis at a site $o$. Take an independent second array $B$ of unit entries, with a complete record at some site. Permute its local indices according to $d$, separately at each leg of $B$, and retain all the data of $L$. Denote the result by $D$. Then
$$
P(D)\ge P(L)+P(B). \tag{2}
$$
We use this only for arrays of distinct basis terms and permutations bijective at each fixed $d$. For AAC this is `Gaussian.Layout.size_mul_size_le_twisted` in logarithmic units. At fixed $d$ the new partitions on the second array recover the original ones. The first array knows $d$ at $o$.

Here is the finite version of that proof for geometric functionals. Use $0<\theta<1$. Give $L$ extra copies of $d$ at $o+\theta(y-o)$ for every site $y$ of $B$, calling the result $L_\theta$. Freeze these extra copies while moving all legs of the controlled array's second factor from $o$ to their final positions. At time zero all permutations can be undone locally at $o$ and the second array at one point has price zero. At time $\theta$ each moved leg has access to $d$, so again the permutations can be undone. The price there is $P(L_\theta)+\theta P(B)$ by homogeneity and translation invariance. Joint convexity bounds this by $(1-\theta)P(L_\theta)+\theta P(D_\theta)$, with $D_\theta$ denoting the array at the **final positions** retaining the extra copies. Cancel and divide by $\theta$. Let $\theta$ decrease to zero. The added copies become free at $o$, by continuity of the placement price. This proves (2). The placement properties here are the ones in [ERH, §§4.2, 4.5][erh]. Common translation invariance for a homogeneous geometric price also follows by subadditivity in placements, since putting every leg at any one point costs zero.

**Copying all observations by a displacement.** Denote the array by $T(x_\bullet)$. Give each leg at $x_j$ a second copy, in its basis, at $x_j+v$, and call the result $T^{0,v}$. Then
$$
P(T^{0,v})=P(T)+\nu(v)\log |I|. \tag{3}
$$
For the upper bound split the placement into two lists of vectors. One places both copies at $x_j$ and the other places the first copies at zero and the second copies at $v$. Subadditivity follows from joint convexity and homogeneity for this fixed tensor. Local duplication is reversible and the second layout shares the whole label between two points.

For the converse concatenate $n$ copies, translated by $iv$ for $0\le i<n$, with independent labels $a_0,\ldots,a_{n-1}$. On the interior layers keep
$$
d_i=a_{i-1}*a_i,\qquad f_j(d_i)=f_j(a_{i-1})*_j f_j(a_i)\quad(1\le i<n).
$$
This uses only indices at the same point. At the two end layers keep just the full labels $a_0,a_{n-1}$ at $0,nv$. The map to $(a_0,d_1,\ldots,d_{n-1})$ is bijective by unique left division. For fixed $d$ the rule taking $a$ to the unique $b$ with $a*b=d$ is a permutation by unique right division as well.

Start with a wire carrying $a_0$ between $0$ and $nv$. Append the array of $d_1$, permuting the label at $nv$ by that rule. Repeat with the independent array of $d_2$, and so on. The last label is precisely $a_{n-1}$. Each new array knows its own $d_i$ at its translated center. Applying (2) with that array as the controller and the previously built array as the other input shows the final price is at least
$$
n\nu(v)\log |I|+(n-1)P(T).
$$
The concatenated array produces this final one by local maps, so $nP(T^{0,v})$ bounds it above. Divide by $n$ and let $n$ grow. This proves (3). The complete central record is used here. In particular we do not need commuting translation matrices or a choice of characters of $I$.

Iterating (3) for a Minkowski sum of segments $Z$ gives an array with copies at $x_j+V_Z$, where $V_Z$ is the set of vertices of $Z$. Its price is $P(T)+V(Z)\log|I|$. To justify the iteration, every intermediate array still has a complete label, and repeated maps respect the operation. A common translation is immaterial. Endpoint sums other than vertices can be erased and restored from the vertices at zero cost by the tap bound and the convex hull property. We may always retain a complete record somewhere during the iteration.

For the six pairs, [the local table analysis](seam.md) bounds the successful fraction of a more permissive version of the joining step, even allowing long words. The failure of this step for that example does not settle (3) without the quasigroup hypothesis.

## 3 · Digits that can be sent from a single site

Fix any order of the maps including $f_0$. With $J$ the prefix before $j$, the possible next symbols given a prefix form disjoint or identical blocks, all of size
$$
m_j=\frac{|f_{J\cup\{j\}}(I)|}{|f_J(I)|}.
$$
For uniformity, a left translation on $I$ can take any chosen label to any other. It acts by permutations on every observed coordinate. This carries the extensions of one occurring prefix bijectively to those of another. It likewise identifies fibres of any projection.

For the block claim, use left and right divisions $a\backslash b$ and $a/b$ defined by $a*(a\backslash b)=b$ and $(a/b)*b=a$. Every homomorphism in the hypothesis respects both divisions by uniqueness. The ternary operation
$$
m(x,y,z)=(x/(y\backslash y))*(y\backslash z)
$$
satisfies $m(x,y,y)=x$ and $m(y,y,z)=z$. The relation of feasible (prefix, next symbol) pairs is closed under coordinatewise $m$. Applying it to $(p,a),(q,a),(q,b)$ gives $(p,b)$. This proves that overlapping extension sets are identical.

Number each disjoint block by the same alphabet of $m_j$ digits. The digit is a function of the symbol at $j$ alone. The prefix identifies the block and the digit determines the next symbol in it. Thus the digits parametrize the whole label set bijectively, and every initial part of the list decodes the corresponding observations. In particular $\sum_j\log m_j=\log |I|$. This is the role of [ATG, Lemma A.4][atg] in the abelian proof.

Equal sizes of the extension sets alone do not suffice. For the six pairs $(i,j)$ with $i,j\in\{0,1,2\}$ and $i\ne j$, after the first symbol there are two choices for the second. A two-valued digit on the second alphabet would have to distinguish every pair of its three symbols. That is impossible. This example tests the argument, without asserting a failure of (1).

## 4 · Gathering and distributing in projection order

We include the details of the directional limit, following [ATG, Proposition A.5][atg]. Suppose first that the tied directions of distinct sites have zero $\sigma$-measure. Combine coincident sites, or order them arbitrarily within ties. Form the sum $Z$ of segments $[-d,d]$ with one nonzero difference vector $d$ for each distinct pair of locations. Add two spanning segments with generic directions to ensure the origin is interior and the added ties have measure zero. Scale $Z$ until $h_Z(g)>\max_j |g\cdot x_j|$ in every direction.

The directions exposing a vertex $v$ form a chamber $\Gamma_v$ up to its boundaries. Each difference vector has a fixed projection sign there. Indeed the supporting endpoint of each summand must be selected. A different sign on any summand gives a strictly smaller projection in the original open chamber. Order the coordinates by decreasing $u_j=g\cdot x_j$ within $\Gamma_v$. Use the digits of §3 in that order. Write $a_{vj}=\log m_j$ and $a_j(g)=a_{vj}$ in this chamber. Let $B$ be the vertex set of $Z$.

For a symbol available at $p+tB$, the increase in width on adding copies at $(t+1)v+Q$ is
$$
D_{v,t}(p,Q)=\int\left[t(g\cdot v-h_Z(g))+g\cdot(v-p)+h_Q(g)\right]_+\,d\sigma(g).
$$
Here $Q$ is a nonempty finite set. The integrand is bounded by a constant depending on $v,p,Q$ uniformly in $t\ge0$. It tends to zero off the closed chamber and to $[h_Z(g)-g\cdot p+h_Q(g)]_+$ on its interior. Thus dominated convergence applies. To copy a digit of log size $a$ the tap bound costs at most $aD_{v,t}$. It can be applied successively, retaining all original records.

**Gathering.** Start with copies of each $f_j$ at $x_j+tB$ at price $P(T)+tV(Z)\log|I|$ by (3). For each $v,j$, send the digit of its order to $(t+1)v$, taking $p=x_j$ and $Q=\{0\}$. Each vertex can now recover the whole label. Discarding the other registers gives a shared label of price $(t+1)V(Z)\log|I|$. Hence
$$
(t+1)V(Z)\log |I|\le P(T)+tV(Z)\log |I|+\sum_{v,j}a_{vj}D_{v,t}(x_j,\{0\}).
$$
In the limit the last sum equals $V(Z)\log |I|-\int\sum_j a_j(g)u_j\,d\sigma(g)$, since the positive part is $h_Z(g)-u_j$ on the chamber. This bounds $P(T)$ below by the integral of the weighted projections.

**Distribution.** Start instead with a shared label at $tB$. For each vertex $v$ send its digit $j$ to $(t+1)v+Q_{vj}$, where $Q_{vj}$ consists of $x_j$ and all sites later in that order. Each receiver gets the prefix it needs. Keep only the prescribed output records. This produces the array priced at $P(T)+(t+1)V(Z)\log |I|$. In the width formula $p=0$ and $h_{Q_{vj}}(g)=u_j$ in the relevant chamber. The limiting total cost of the new copies is $V(Z)\log |I|+\int\sum_j a_j(g)u_j\,d\sigma(g)$. The opposite inequality follows.

We have proved $P(T)=\int\sum_j a_j(g)u_j\,d\sigma(g)$. In each direction all digits after the full label at projection zero have log size zero. For positive threshold $t$, the increments above $t$ sum to $\log|f_{\{j:u_j>t\}}(I)|$. Integrating over positive thresholds gives (1).

**Ties of positive measure.** A finite measure on the circle has at most countably many atoms. Perturb the finite list of outer sites by arbitrarily small amounts avoiding every tied projection at those atoms, keeping the complete site fixed. The forbidden perturbations form a countable union of proper linear hyperplanes in the placement space. Nonatomic mass gives zero weight to the finitely many remaining ties. Pass to the limit by continuity of the prices, and of the cut weights by inclusion-exclusion from the continuous widths. The former follows from finite joint convexity on the full finite-dimensional placement space, or by moving a leg with a wire. This step matters for a norm that may have flat sides.

## 5 · What is inherited and what needs checking?

The source abelian theorem applies to more general placements of subgroup codes without requiring a complete site. The argument here uses a complete site to replace its segment proof. It also uses projection blocks from quasigroup division, the calibrated normed plane and the two different realizations of (2). For an associative group written multiplicatively, the local update is $d=ab$ with $b=a^{-1}d$. No commutation of updates is required. An operation satisfying the hypothesis may still be a relabeling of simpler data. We make no classification of the resulting partition families or claim of priority.

The [tests](checks.md) exercise local decoding, shifts at the endpoints, noncommutative and nonassociative examples, the six-pair obstruction, and the directional calculation. The passage to all scales and primes in (1) of [translation.md](translation.md) uses the geometric formula on both sides of the comparison at a finite place. We have not assumed homogeneity of a positive-scale local price.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[twist]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L119-L173
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28

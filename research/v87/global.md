# V87 · A comparison over all primes on the line

FLAGS-087. Proof draft for independent review. This is the general, uneven-rank case. The [determinant proof](determinants.md) is much shorter when its dimension condition holds. The argument here uses the local line formula and elementary filtration and volume comparisons. It does **not** use OpenAI's global arithmetic tensor comparison as a premise.

## 1 · Statement

Use the ordered sites, lengths $\ell_j$, rational minimal matrix product and cut ranks $r_j$ of [line.md](line.md). Let $T$ be a nonzero **integer** tensor. For the moment let $P_{p,\lambda}$ denote the minimum in that file at the usual rational prime $p$, with $\theta=\lambda\log p$. Thus it is also the value of every local functional satisfying the three specified rules.

Define $H_*$ by the following ordinary optimization over **rational bases** of the bond spaces. At every site require

$$
F_{ji}\ge G_{j+1,h}\qquad
\text{if some }(A_{j,a})_{ih}\ne0,\qquad F_0=G_{m+1}=0 .
\tag{1}
$$

The uppercase letters are real lists, using trivial valuation. Minimize

$$
H_*=\min \sum_{j=1}^m\ell_j\log\sum_i e^{(F_{ji}-G_{ji})/\ell_j}.
\tag{2}
$$

At an optimum set $q_{ji}$ proportional to $e^{(F_{ji}-G_{ji})/\ell_j}$, normalized on each bond. At the ends take $q_0=q_{m+1}=(1)$. Write $h(q)=-\sum_i q_i\log q_i$. Write $\sigma_{ji}$ for the positive singular values of the matrix at cut $j$, counted with multiplicity. Arrows below sort decreasingly.

**Proposed comparison.** Every geometric functional $H$ with the placed tensor rules of [Simultaneous adelic comparison, Definition 1.2][sa] over $\overline{\mathbb Q}$ gives

$$
H(T)=H_*=\sum_j\ell_j h(q_j).
$$

For any finite set of primes $S$ and arbitrary **separate** scales $\lambda_p>0$,

$$
\boxed{\displaystyle
0\le \sum_{p\in S}\frac{H_*-P_{p,\lambda_p}(T)}{\lambda_p}
\ \le\ \min_{1\le j\le m}\sum_i q_{ji}^{\downarrow}\log\sigma_{ji}^{\downarrow}
\ \le\ \log\|T\|_F-\tfrac12\max_j h(q_j).}
\tag{3}
$$

The differences on the left are individually nonnegative. One may therefore take the sum of the suprema of the individual normalized differences over scales. No exchange of an infimum with a derivative is needed. The last inequality follows by applying concavity of log to $\sum_i q_i\log(\sigma_i^2/q_i)$ at each cut. The middle expression reduces to the log product of singular values divided by rank in the uniform case.

[The derivative argument](firstorder.md) further gives a simultaneous finite set of exceptional primes for all collinear placements of the same integer tensor.

The right side is a proposed sharpening **on a line**. The comparison for an unrestricted plane in [the source][sa] has additional content. No arithmetic application of that paper outside this setting follows just by substituting (3).

## 2 · The geometric optimization

There are finitely many possible zero patterns of the site matrices. In each realized pattern (1) is closed. For bounded objective shift the two weight lists of each interior site together to equalize the minima of $G_j-F_j$ on the bonds, as in [line.md, §2](line.md). Every difference is now bounded below. Every bond coordinate occurs on at least one path of nonzero entries from end to end, by the spanning prefixes and suffixes. Along a path the sum of the differences is nonpositive by (1). Thus all differences and all intervening nonnegative slacks are bounded. Starting at the fixed exterior weight gives bounds on the weights themselves. This proves attainment. Scaling all the weights by a positive constant preserves (1), so the derivative at one vanishes. Hence

$$
\sum_{j,i}q_{ji}(G_{ji}-F_{ji})=0,\qquad H_*=\sum_j\ell_j h(q_j).
\tag{4}
$$

The weighted zero-pair condition (6) in [line.md](line.md) holds on the lists $N_{j,a}$ obtained by keeping exactly the entries with $F_{ji}=G_{j+1,h}$. Here the entries are rational. For clarity, the proof is the optimality argument of that file with fractional classes replaced by **equal real levels**. A maximizing pair with largest first space and smallest second space is unique, descends to $\mathbb Q$ by conjugation and splits by equal levels under the simultaneous opposite rescalings. A pivot of lower probability can absorb a coordinate of higher probability in its own level. On the row side with equal $F$, this means the pivot has higher or equal $G$. On the column side with equal $G$, it means the pivot has lower or equal $F$. Thus the changes preserve both filtrations on the affected bond. After eliminating the selected zero block one obtains the same strictly decreasing perturbation. This proves the condition over $\overline{\mathbb Q}$.

At each site this condition also holds with the **original** matrices in the optimizing bases, over $\mathbb Q$. Otherwise apply diagonal row and column scalings of exponents $F_{ji}$ and $-G_{j+1,h}$ to the matrices and the inverse scalings to a violating pair. One may use rational approximations retaining the exact tight entries and strict slacks, and clear denominators. Let the parameter tend to zero. A limiting pair of the same dimensions exists by taking the lowest powers in Plücker coordinates. It remains a zero pair for $N$. A coordinate minor nonzero at the limit was nonzero originally, so a minimum coordinate weight cannot decrease. This contradicts the condition for $N$.

### Why $H(T)\le H_*$ and $P_{p,\lambda}(T)\le H_*$

In the $n$th tensor power group the intermediate index strings by their letter counts on each bond, retaining a whole list of types $u_j$ at once. Each group is obtained from wires of dimensions at most $\exp(n h(u_j))$. For a nonzero group some path contributes and (1) gives $\sum_{j,i}u_{ji}(G_{ji}-F_{ji})\le0$. The log-sum inequality then gives $\sum_j\ell_j h(u_j)\le H_*$. There are at most $\prod_j(n+1)^{r_j}$ groups. Forming a direct sum of them and folding each site costs at most $L$ times the log of this number above the largest group value. Divide by $n$ and pass to the limit. This proves the claim for $H$.

For a finite place use the rational site presentation from the optimizing bases. Its entries may have denominators, so simply declaring the group maps integral would be invalid. Instead choose any integral matrix product for $T$ of the same cut dimensions at $p$ by using the lattices generated by the suffix vectors at each bond. Retain the **filtrations** specified by (1) on the rational bond spaces. Each has an adapted basis of its lattice, but a pair of filtrations need not have a simultaneous integral splitting. We give a separate upper bound that avoids this problem.

For each site take a lattice basis adapted to the output flag $F_j$ and an independently chosen lattice basis adapted to the input flag $G_{j+1}$, flags in decreasing order. Such bases exist by extending saturated sublattices. Site matrices are integral and have support in (1). An intervening wire is now the integral change of coordinates between the two bases.

Use the weights $F/\theta,G/\theta$ in the respective adapted integral bases, where $\theta=\lambda\log p$. The site constraints (2) of [line.md](line.md) now hold for these split norms. At an edge, the sum of the $k$ largest values of $\theta(f-g)$ in a simultaneous splitting equals

$$
\max_{I,J,\ |I|=|J|=k}
\left(\sum_{i\in I}F_i-\sum_{h\in J}G_h-\theta\nu(\det U_{J,I})\right)
$$

for the change matrix $U$ taking $F$ coordinates to $G$ coordinates. This is the log operator norm on the $k$th exterior power, computed first in a simultaneous splitting and then in the individual splittings. Zero minors are omitted. Dropping the nonnegative valuation penalty gives precisely the same computation with trivial valuation. Thus every top partial sum is at most that of the original $F-G$ in the geometric simultaneous basis. The total sums agree since $\det U$ is a unit. Convexity of the exponential under majorization bounds the cost by $H_*$. Alternatively sum the positive parts above each threshold using the partial-sum bounds, then integrate them against the second derivative of the exponential. This proves the claimed upper bound.

### Why $H(T)\ge H_*$

Here is a direct argument in trivial valuation. It also explains why typical string counts matter. Use the tensorization and replication lemmas of [line.md, §§4–6](line.md) for the tight matrices $N_{j,a}$ and the probabilities $q_j$. Use the same multiplicities $n_{jI}$ of common total $D$, the same amplification $t$, and the selected subsets of size $Dt$. At this stage allow all slots up to $\max_I n_{jI}$. Work with rational approximations to $F,G$ retaining tightness and the order and ties of all length-$n$ sums of $G-F$. Use a common indeterminate $z$ in place of $\pi$, clearing denominators in the exponents. Site normalization now multiplies by $z^{F-G}$ with integer powers after clearing. The retained site matrices at $z=0$ are the tight matrices. The auxiliary wires have diagonal entries $z^{-c_{jb}}$ with the thresholds of §6 scaled in the same units. Consequently the lowest Laurent coefficient of the endpoint determinant is nonzero and comes from the unique selected subsets, exactly as in the proof there.

Fix $\epsilon>0$. On bond $j$ keep only the first

$$
K_j=\left\lceil D e^{-n(h(q_j)-\epsilon)}\right\rceil
$$

slots, or all if fewer exist. Enlarge $D$ by a common multiple as needed so the ceiling costs at most a factor two. To see the effect on rank, first mark every omitted slot by a factor $u$ on its wire. The lowest Laurent coefficient of the determinant in $z$ is now a nonzero constant times $u^b$, where

$$
b=t\sum_{j,I}(n_{jI}-K_j)_+ = o(Dt).
$$

Indeed $n_{jI}\le2D\prod_\alpha q_{j,I_\alpha}$. Strings exceeding the cap have self-information per letter less than $h(q_j)-\epsilon+(\log 2)/n$, an event of probability tending to zero by the weak law for the independent letters. The bound is uniform in $D,t$.

At a generic nonzero algebraic value of $z$ the determinant has order at most $b$ in $u$ at zero, since its coefficient of $u^b$ is a nonzero Laurent polynomial. An integral-power polynomial matrix has determinant vanishing to order at least its corank at zero, by constant basis changes and expansion. Hence the endpoint rank at $u=0$ is at least $Dt-b$. Setting $u=0$ deletes the omitted wire slots. The surviving wires have dimensions at most $t K_j$. Monotonicity and the two-point rank rule give

$$
nH(T)\ge L\log(Dt-b)-\sum_j\ell_j\log(tK_j).
$$

Divide by $n$, use (4), then let $\epsilon$ decrease to zero. This proves equality without using an adelic result.

## 3 · Volumes along two flags

We give details of the comparison because **which filtration comes first** affects the sign.

On a rational space take split additive norms at the finite primes, in natural log units, standard away from finitely many primes. At infinity take minus the log of a Euclidean norm. At a finite prime a split norm is the minimum of the coordinate valuations times $\log p$ plus the respective basis weights. On subspaces take restrictions and on quotients the supremum over lifts. On a determinant line take the exterior norm. Thus in a split basis the weight of the top wedge is the sum of the weights, and for a general subspace its Plücker coordinates give a minimum over minors. These conventions give additivity of determinant weights in a subspace and its quotient. For finite places one can eliminate pivot coordinates of a basis of the subspace, choosing least weighted valuation each time, to obtain an adapted splitting basis. At infinity use orthogonal projection.

The degree of a rational subspace is the sum over all places of the weights of a nonzero rational generator of its determinant line. Scaling it changes the sum by zero by the rational product formula. For ordinary lattice norms this is minus log covolume. We use two consequences.

* At each place the determinant weights, in compatible coordinates, are supermodular on subspaces. More precisely compare the quotient $U/(U\cap V)$ with $(U+V)/V$. The natural isomorphism does not decrease weights, since more lifts are available on the right. Taking determinants gives supermodularity. Summing gives the same property for degrees.
* If maps have local operator norms at most one everywhere, degrees cannot decrease under any one of them on a subspace where that map is injective, with the induced norm on the image. An arbitrary kernel is first divided out with the quotient norm. If the bound at infinity is $M>0$ the loss is at most $\log M$ per dimension.

For an ordered basis $b$ of a space $E$ let $d_{v,i}$ be the weight at $v$ of $b_i$ modulo the span of the basis vectors earlier in the specified order. It is the increment of the determinant weight along that flag. Write $d_i=\sum_v d_{v,i}$. Ties in an order may be broken arbitrarily if they have the same probabilities.

### Weighted form of the lattice inequality

Let $A_a:X\to Y$ satisfy the zero-pair condition (6) of [line.md](line.md), with output probabilities $q$ and input probabilities $s$. Use decreasing $s$ for the input flag and **increasing** $q$ for the output flag. If the maps have the local bounds above, then

$$
\sum_i s_i d_i(X)-\sum_i q_i d_i(Y)\ \le\ \log M .
\tag{5}
$$

To prove this choose $U_t$ maximizing $\deg U-t\dim U$ in $X$, and choose $W_{t-\log M}$ of largest dimension maximizing the corresponding expression in $Y$. The maxima exist as in [determinants.md, §4](determinants.md). The finitely modified norms change the standard wedge heights by bounded amounts in each rank. In particular only finitely many primitive integral wedges can occur above a fixed degree. Every rational quotient of $U_t$ has degree per dimension at least $t$, and every nonzero subspace of the quotient by $W_{t-\log M}$ has degree per dimension strictly less than $t-\log M$. Thus all maps carry $U_t$ into $W_{t-\log M}$. By the zero-pair condition,

$$
s_{\min}(U_t)\le q_{\max}(W_{t-\log M}).
\tag{6}
$$

For precision, in either space let $B_t$ be its largest maximizer. Supermodularity implies nesting as $t$ increases. Away from the finitely many breakpoints of the maximum value the maximizing dimension is fixed, and the space is unique by supermodularity. At a breakpoint the larger and smaller neighboring subspaces both maximize. Thus the successive graded pieces have degree per dimension equal to their breakpoint and no subspace in a piece has larger degree per dimension, by lifting such a subspace to the optimizing flag.

For any subspace $E$ this gives
$$
\deg E\le \int_{-C}^{C}\dim(E\cap B_t)\,dt-C\dim E
$$
when $C$ exceeds all absolute breakpoints. Indeed filter $E$ by these intersections. Each successive quotient injects into a graded piece without decreasing its degree. Equality holds for the whole space. Apply this inequality to initial coordinate flags. For decreasing weights the weighted sum of degrees of successive quotients is bounded **above** by the integral of the minimum coordinate mass minus $C$ by (5) of [line.md](line.md). For increasing weights it is bounded **below** by the integral of the maximum coordinate mass minus $C$, since successive weight differences are nonpositive and the total degree is exact. Integrate (6), shifting the output threshold by $\log M$ and taking $C$ large enough for both filtrations. This proves (5).

## 4 · Applying (5) without a simultaneous integral basis

For every $p\in S$ use an optimizer of [line.md, §2](line.md) for $P_{p,\lambda_p}$. Give the input and output spaces at each site its $g$ and $f$ norms respectively, multiplied by $\log p$ to put them in natural log units. At the other primes take the same suffix lattice norm on the two sides of each bond. At infinity fix a cut $j_0$ and use the prefix and suffix metrics from [determinants.md, §4](determinants.md), with both metrics at the cut. The exterior scalar spaces are standard. Every site map has norm at most one everywhere.

At each site restrict the maps to **matched graded levels** of (1). The input is filtered by decreasing $G$, the output by decreasing $F$. The induced maps between their level-$c$ quotients are exactly the tight matrices on that block. Subquotient norms preserve the operator bounds. The row and column probability masses in a matched level coincide, by taking a zero pair consisting of that level on one side and its complement on the other, in both orders. The zero-pair condition within the block follows by adjoining the complement of the block on one side. Divide its probabilities by the common mass to apply (5), then multiply back.

Thus on an interior bond there are two orders. The input order $\mathcal B$ for the site to its left is decreasing $G$ followed by decreasing $F$ within a tie, since there we want decreasing $q$. The output order $\mathcal A$ for the site to its right is decreasing $F$ followed by decreasing $G$, since there we want increasing $q$. The basis is the **one rational basis from (2)** at this bond. Use that basis for all degree calculations. There is no assumption that this basis splits any of the finite-place norms.

For local norms $g,f$ at this bond, denote the contribution from summing (5) by

$$
J_v=\sum_i q_i\big(d_{v,i}(g,\mathcal B)-d_{v,i}(f,\mathcal A)\big).
$$

The sum of $J_v$ over all bonds and places is at most zero, since the contributions at the outer scalar spaces vanish. We claim at each bond

$$
J_v\ge\sum_i q_i^\downarrow w_{v,i}^\uparrow ,
\tag{7}
$$

where the $w_{v,i}$ are the differences $g-f$ in a simultaneous splitting, already in log units. At infinity use simultaneous orthogonal axes for the two positive definite forms.

First replace $\mathcal B$ by $\mathcal A$ in the $g$ term. In every adjacent inversion so exchanged, the earlier coordinate in the new order has larger or equal $F$, smaller or equal $G$, hence larger or equal $q$. Its increment is now taken modulo fewer vectors and cannot increase. The sum of both increments is unchanged. Therefore the weighted $g$ term cannot increase. This is the direction needed for a lower bound.

With the same flag on both sides, the sum of any $k$ of the differences of increments is at least the sum of the $k$ smallest relative weights. Indeed, for each norm take a splitting basis adapted to the flag with the prescribed generators of the successive quotient lines. At infinity use Gram–Schmidt. The matrix of the identity between these bases is triangular with diagonal one. Its $k$th exterior operator norm is at least the contribution of any one principal minor, and equals $\exp(-\sum_{i\le k}w_{v,i}^{\uparrow})$ by simultaneous splitting. This proves the claimed partial-sum bounds. Use the indices of the $k$ largest probabilities and sum the bounds with coefficients $q_k^\downarrow-q_{k+1}^\downarrow$. This gives (7).

At a chosen finite prime the log-sum inequality, pairing the largest probabilities with the smallest differences, gives on this bond

$$
\ell\log\sum_i e^{-\lambda_p w_{p,i}/\ell}
\ \ge\ \ell h(q)-\lambda_p\sum_i q_i^\downarrow w_{p,i}^\uparrow .
$$

At other finite primes the right hand side of (7) is zero. At infinity the relative weights vanish except at the chosen cut. There the input metric comes from the prefix embedding $L_{j_0}$ and the output metric from the suffix quotient $R_{j_0}$. The relative weights, in increasing order, are $-\log\sigma_{j_0,i}^\downarrow$, since the nonzero singular values of $L_{j_0}R_{j_0}$ are those of the identity from the quotient metric to the prefix metric. Now sum over all bonds and all places. The total of the $J_v$ is nonpositive, proving (3).

## 5 · Limits of the argument

The proof of (3) compares a rational tensor with its own reductions and the metrics of its own prefix and suffix spaces. Different primes may use different local optima. Replacing the tensor by an unrelated tensor separately at each prime is not covered. The cut correction uses singular values, not just matrix ranks. The result gives no prime multiplicity gain by itself. That would require a family of arithmetic objects on which the left side becomes large enough, with the right side still controlled.

[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf

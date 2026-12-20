# Version 24 · When does the shortest design also minimize error?

Proof drafts for independent review. This note treats scalar targets with bounded adversarial noise. It uses standard linear programming, rederives classical finite transport identities, and proposes classifications for measurement budgets. No priority or Lean verification claim.

## 1. SECTION-024 · A test for a whole measurement menu

Let A be a finite set of nonzero real rows, with unknown real vector x. A query returns ax with additive error bounded by ε. Unequal positive error scales can be absorbed by dividing each row and reply by its scale. Given a nonzero target t in the row span, write m(t) for the least number of rows spanning t. The error factor is worst-case absolute error divided by ε for positive ε. Budgets are deterministic worst-case budgets.

At budget k the optimal factor is

$$F_k(t)=\min\{\|c\|_1:\ \sum_{a\in A}c_a a=t,\ |\operatorname{supp}c|\le k\}.$$

An empty minimum is infinity. For a fixed subset S, linear programming duality equates its minimum coefficient norm to the supremum of tv subject to $|av|\le1$ on S. The reconstruction gives the upper bound. On the adaptive zero transcript, the inputs $\pm\epsilon v$ can both give all replies observed, yielding the lower bound. If t lies outside the span, scale a null direction arbitrarily. This proves the formula including adaptivity.

Put $P=\operatorname{conv}(\pm A)$. The unrestricted factor $F_*$ is the gauge of P, the least positive f with $t/f\in P$. For one target, equality at the shortest budget holds exactly when $t/F_*$ is a convex combination of at most m(t) signed rows. A supporting functional forces these rows to lie in the same exposed face. This follows by normalizing the coefficients, and conversely by scaling the convex combination.

**All-target criterion.** Every target has a shortest design attaining its unrestricted factor if and only if every nonzero subspace L spanned by a subset of A satisfies

$$P\cap L=\operatorname{conv}(\pm(A\cap L)).$$

In words, allowing measurements outside the subspace must never enlarge the section of the unit ball inside it. The quantifier is existence of a good shortest design for each target. It permits other shortest designs to perform poorly.

**Sufficiency.** For t take L spanned by a shortest design. Its dimension is m(t) by independence. The equality gives an optimal representation inside L. It can be reduced to at most dim L terms. Indeed all its signed rows lie in a supporting hyperplane in L of affine dimension at most dim L−1. Use affine dependence to remove terms while preserving the convex combination.

**Necessity.** Fix L of dimension r. Exclude from L every intersection with a span of at most r menu rows that does not contain L. The excluded set is a finite union of proper subspaces, so its complement is dense in L. Each remaining nonzero target has minimum budget r and every shortest design spans exactly L. The hypothesis gives equality of the full and restricted gauges there. Both are norms on L and continuous, so equality extends throughout L. Their unit balls yield the assertion.

A basis passes because each target has a unique representation. Pairwise independence alone cannot replace the section condition. For example take rows $(1,0),(2,1),(2,-1)$. Target $(1,0)$ costs one query at factor 1, but two rows give factor 1/2 by summing the last two with coefficients 1/4.

## 2. DEPTH-024 · A wider range of forced designs

A known nonnegative vector splits into unknown nonnegative real weights X and Y indexed by 1 through B. Set $T(j)=\sum_k X_k\min(k,j)$. Seek T(B) from noisy $K(a,b)=T(a)+T(b)-T(a+b)$, for positive integer inputs with $a+b\le B+d$, $1\le d\le B$. Identify swaps and clip arguments at B. All combined vectors are allowed. The coordinates T(1) through T(B) have an inverse by first differences followed by adjacent slope differences, with initial T(0)=0 and terminal slope zero. Section 1 applies around a sufficiently large baseline. Choose one dual witness per possible subset in advance, using arbitrarily large finite null witnesses for nonspanning sets. Center replies at the baseline and perturb X oppositely to Y, so the combined vector is unchanged.

Put $q=\lceil B/d\rceil$, $h=\lceil\log_2 q\rceil$ and $N=2^h$. For q=1 one query suffices at factor 1. Assume q at least 2.

**Proposed classification.** At least h+1 queries are necessary. If $B>3Nd/4$, every spanning set of that size consists of a seed $(s,B)$ and h doubles $(2^is,2^is)$ for $0\le i<h$, with $1\le s\le d$ and $B\le Ns\le B+d$. Each such set works. The previous window in v22 was $B>7Nd/8$. The new strict endpoint matters. At B=3,d=1 the three pairs (1,3), (1,1), (1,2) attain the lower bound without being a doubling design.

### Determinant reduction

Each row is $e_a+e_b-e_{\min(a+b,B)}$. Take n independent rows spanning $e_B$. Retain B and n−1 ordinary columns making a nonsingular Q. The vector with coordinates j gives right side $(a+b-B)_+$. Every solution has final coordinate B by spanning. Set omitted variables to zero and use Cramer's rule with the last column expanded into thresholds $c_t=\mathbf1_{a+b\ge B+t}$.

$$2B|\det Q|=\left|\sum_{t=1}^d\det Q_{B\gets -2c_t}\right|.$$

Let z be the replacement unit, $u_i$ the ordinary projected unit, zero for B and omitted columns. At threshold t call rows reaching B+t hits and the rest misses. Split the new rows into two terms.

- Hits give $(u_a-z)+(u_b-z)$.
- Misses give $u_a+(u_b-u_{\min(a+b,B)})$ in either input order.

Each of the $2^n$ labeled choices has determinant 0 or ±1. Expand along a row of support at most one, or use zero row sums when all have support two. Thus $2B\le d2^n$ and $n\ge h+1$.

Now suppose n=h+1 and $B>3Nd/4$. For each Q some threshold gives absolute determinant greater than $3\cdot2^n/4$, by averaging. At such a threshold fewer than a quarter of choices vanish. No two hits share an input, since picking the corresponding terms gives identical rows in a quarter of choices. The same holds for two misses by putting the common input first.

### Counting incidences

Call an ordinary column active when nonzero. Any active index j can be retained together with B since a row combination giving the target distinguishes their columns. Every active index occurs in at least two rows by minimality. An active j lacking a row $(j,j)$ must occur in **at least three** rows. Otherwise choose Q retaining j and its good threshold. At most one term per incident row uses j, so at least a quarter of choices leave its column zero. This argument may use different thresholds for different j. The incidence conclusion is independent of thresholds.

Fix one good threshold for the rest of the proof and write C=B+t. Let r count active indices, k doubled rows, H hits and w unequal-input misses. We have $r\ge n-1$. There are at least $3r-k$ ordinary incidences, counting a row once per distinct active column. There are at most $3n-k-H$ since each double loses an input and each hit loses its ordinary output. At least one hit exists by the nonzero replacement determinant. Thus $r=n-1$ and $H\le3$. An input B, if present, loses a further incidence, so H=3 excludes it.

**Why no miss uses B.** Such a row $(s,B)$ would have modified miss terms $u_s$ and zero when s is first, forcing at least half the choices to vanish. The disjoint miss input sets therefore occupy $n-H+w$ ordinary indices. Consequently the number of active indices unused as miss inputs is exactly $H-1-w$.

Suppose j is the smallest active index lacking a double. As an output it can occur only from $(j/2,j/2)$. Indeed any unequal pair a<b summing to j would share a miss input with $(a,a)$ by minimality and $2a<j$. Thus j occurs as an output at most once. It must occur in both a hit and an unequal miss, and as a doubled output, since it needs three incidences. In particular $w\ge1$. Its miss partner exceeds j, since a smaller partner would have its own doubled miss. Hence $2j<C$.

Let x be the smallest active index. Then $x<j$ and its double is a miss. It cannot be an output and must occur again, necessarily in a hit. The hits containing x and j are distinct since $x+j<C$. Their partners are distinct and larger than j. Each ordinary partner is unused as a miss input. Indeed if the hit contains i equal to x or j and partner l, a miss containing l would require a partner $u<C-l\le i$. Then $u<j$, and $2u<C$, so $(u,u)$ is a conflicting miss.

If H=2 there is at least one ordinary partner, but $H-1-w\le0$. If H=3 both partners are ordinary, but $H-1-w\le1$. Both contradict the count. Every active index therefore doubles.

There are exactly n−1 doubles. The remaining row cannot have two ordinary inputs, since both corresponding doubles would have to be of the opposite threshold status, yet their sums average to the row sum. Thus it is $(s,B)$. Every active index other than s needs an incoming double to avoid a single occurrence. Descending to predecessors forces one chain starting at s. The last double must reach B, and the cap bounds it above by B+d. Conversely the seed reads T(s), and each doubling uses $T(2i)=2T(i)-K(i,i)$.

### What follows for relative error

The unrestricted factor is $2q-1$. Here is a short verification of the v20 formula. The upper bound follows by starting at d and merging to qd in increments of d. For the lower bound write $B=(q-1)d+r_0$ with $1\le r_0\le d$ and set

$$g(j)=\lfloor j/d\rfloor+\min(1,(j\bmod d)/r_0),\qquad v_j=2g(j)-1\quad(1\le j\le B).$$

For sums up to B the defect $g(a)+g(b)-g(a+b)$ lies in [0,1]. For residues u,w without carry use subadditivity and monotonicity of $f(u)=\min(1,u/r_0)$. With a carry, concavity gives $f(u)+f(w)\ge1+f(u+w-d)$ by minimizing at the endpoints of the fixed-sum segment in the square $[0,d]^2$. The upper bound follows from $f\le1$. For sums from B to B+d, monotonicity bounds $g(a)+g(b)$ between q and q+1. At B use the previous defect bound. At B+d the residues sum to $r_0$ or $d+r_0$ when $r_0<d$, giving the upper bound by substitution, and for $r_0=d$ g is linear. Thus every query on v has magnitude at most one and $v_B=2q-1$.

Every listed doubling design has factor $2N-1$. Propagate error from the seed by doubling and adding one. For equality assign $v_{2^is}=2^{i+1}-1$ for $0\le i<h$ and $v_B=2N-1$, zero elsewhere. Seed and doubles have unit magnitude.

- In the classified window **when a seed exists**, the shortest-budget ratio is exactly $(2N-1)/(2q-1)$. Zero penalty occurs precisely for q=N. If there is no seed, the minimum is at least h+2 and this formula makes no prediction about its error.
- Throughout the full range, any legal seed gives a minimum-budget design and ratio at most $(2N-1)/(2q-1)<2$ since $q>N/2$. In particular $d\ge N-1$ suffices by taking $s=\lceil B/N\rceil$. This is a uniform constant for a parameter region. The unrestricted constant question remains open here.
- The previous finite exclusions B=13 with d=1 and d=2 follow immediately. Neither [13,14] nor [13,15] contains the required multiple of 16 or 8 respectively.

## 3. PARTITION-024 · The entire budget curve in finite optimal transport

Let n distinct sites have metric D and nonzero signed masses $b_i$ summing to zero. The unknown values $x_i$ are arbitrary reals. We seek $\sum_i b_i x_i$. Allow every comparison $(x_i-x_j)/D(i,j)$ with absolute error at most ε. Write $W(C)$ for minimum transport cost between positive and negative masses restricted to a balanced subset C, with cost D per unit moved. No probability normalization is needed.

**Claim.** For every budget k,

$$F_k=\min_{\mathcal P:\ |\mathcal P|\ge n-k}\ \sum_{C\in\mathcal P}W(C),$$

where the minimum ranges over partitions into zero-sum blocks. If b admits at most p balanced blocks then the shortest budget is n−p. It incurs zero penalty exactly when some partition into p blocks admits globally optimal transport entirely within its blocks.

**Proof and classical transfer.** In §1 interpret a coefficient divided by D as a signed edge flow. The equation for the target prescribes net outflows b. The coefficient norm is the sum of absolute flow times distance. For all edges this equals ordinary transport cost. Orient positive flows, discard circulations, and split the rest into source-to-sink paths by successively sending the minimum of the remaining supply, demand and path capacities. Shortcut each path to its endpoints by the triangle inequality. Conversely any transport plan supplies such a flow. Together with §1 this recovers finite Kantorovich–Rubinstein duality,

$$W(V)=\max_{|x_i-x_j|\le D(i,j)}\sum_i b_i x_i.$$

For a flow with at most k edges, each connected component is balanced and there are at least n−k components. Its cost is at least the sum of their transport costs. Conversely choose an optimal transport plan in each proposed block. A cycle in its bipartite support permits alternating increases and decreases preserving margins. Take a non-increasing cost direction until one positive edge disappears. Repeating leaves a forest, using at most $|C|-1$ edges per block. This proves the budget formula and the zero-penalty criterion.

For generic masses in the zero-sum hyperplane no proper subset balances, so p=1 and n−1 comparisons always suffice for both goals. A penalty can occur only on the finite union of proper subset-sum hyperplanes. Even there it can vanish.

**Line metric.** Order sites by position $z_1<\cdots<z_n$. The classical one-dimensional transport identity is

$$W(V)=\sum_{j=1}^{n-1}(z_{j+1}-z_j)\left|\sum_{i\le j} b_i\right|.$$

The path flow given by prefix sums achieves this cost. For the lower bound choose successive potential drops equal to the gap times the sign of the prefix sum and telescope. The same formula within blocks shows exactly when a partition costs nothing extra. Across every gap its block prefix sums must all have the same weak sign, by equality in the triangle inequality.

**Four sites, arbitrarily large ratio.** For integer M at least 2 take positions $(0,1,M+1,M+2)$ and masses $(M,1-M,M-1,-M)$. The only two-block partition pairs the endpoints and the inner sites. Hence

$$F_2=M(M+2)+(M-1)M=2M^2+M,\qquad F_3=3M.$$

The ratio is $(2M+1)/3$. At M=100 two comparisons give factor 20,100 and three give 300. The middle gap carries opposing flows in the two pairs. Globally only one unit needs to cross it. This example varies the metric and masses while keeping the number of sites fixed. It does not imply an unbounded ratio for depth queries.

## 4. Review and reproduction

Run `python3 diagnostics/partition.py`. Eight small depth menus are enumerated through h+1 with a private-column filter valid for minimal representations, followed by a boundary control. On the line, 195 budget curves compare enumeration of balanced partitions against independent enumeration of forests with leaf elimination. All calculations are exact. These checks cover no general proof.

Review priorities are the incidence count with threshold choice depending on retained columns, the exceptional H=3 case, and the complete metric menu assumption in the budget formula. The polytope criterion and transport arguments use standard convex geometry and flow facts. Literature comparison is pending.

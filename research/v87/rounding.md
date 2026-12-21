# V87 · When do integer samples fit together?

GRID-087 and CYCLE-087. Proof drafts. [Sampling and exact duality](sampling.md) supply a universal comparison, including the case of arbitrary overlapping reports. Here we determine the best constant for a line, then find precisely when a method of attaining the separate marginal costs works for unrestricted rewards. The new steps below have exact finite checks in [sampling87.py](../../diagnostics/sampling87.py). They are outside the Lean claims.

## 1 · A sharp constant for one report

Use $N\ge1$ uniform slots. For a law $q$ on $r$ symbols let $t_i=Nq_i$. Write $g(t)=t\log t$, including $g(0)=0$, and let $\bar g$ be its piecewise linear interpolation between successive nonnegative integers. Put

$$
H_N(q)=\log N-\frac1N\sum_i\bar g(t_i),\qquad
\Delta_N(q)=H(q)-H_N(q).
$$

For any mixture of size-$N$ samples with mean law $q$, the expected sample entropy is at most $H_N(q)$ by convexity. Equality holds exactly when every count is always its floor or ceiling, by strict increase of the successive slopes. Such a mixture exists. In the box of floor and ceiling bounds intersected with the hyperplane of total $N$, two fractional coordinates can be moved oppositely. One fractional coordinate alone is impossible. Thus all vertices are integral and $t$ is a convex combination of them. By [the duality](sampling.md), $\Delta_N(q)$ is exactly the least information a random sample table must reveal about itself through a single observed slot value. Equivalently it is the worst reward error at that target law for the identity observation.

Here is an explicit maximum over $q$. Write $C(N,1)=0$. For $r\ge2$ set

$$
b_k=\frac{(k+1)^{k+1}}{k^k},\qquad
a_k=k(k+1)\log(1+1/k)
\quad (b_0=1,\ a_0=0).
$$

Then

$$
\boxed{\displaystyle
C(N,r)=\max_q\Delta_N(q)=
\max_{\max(0,N-r+1)\le k\le N-1}
  \left[\log\frac{b_k+r-1}{N}-\frac{a_k}{N}\right].}
\tag{1}
$$

The last maximum uses integers. This is also the worst error of the discrete Gibbs optimization for an arbitrary vector of rewards. In information theory language it gives the reverse relative entropy covering radius
$\sup_{p_i>0,\sum p_i=1}\min_{n_i\in\mathbb Z_{\ge0},\sum n_i=N}D(n/N\Vert p)$.
Indeed take rewards $\log p_i$ in [the Gibbs formula](sampling.md). The order of the arguments matters.

**Upper bound.** Write $t_i=k_i+u_i$ with $k_i$ integral and $0\le u_i<1$. For fixed $u$ the expression
$$
\phi_u(x)=(1-u)g(x)+u g(x+1)-g(x+u)
$$
is convex for real $x\ge0$. On $x>0$ its second derivative is nonnegative by convexity of $1/x$. Use continuity at zero. Thus keeping the $u_i$ fixed while varying nonnegative $k_i$ of total $k$ can only increase the maximum of $\sum_i\phi_{u_i}(k_i)$ if all $k$ are placed on a single coordinate. More explicitly the original vector of integer parts is a convex combination of the concentrated vectors, so one of those vectors is at least as good. If all $u_i$ vanish there is no loss. Otherwise $\sum_i u_i=N-k$ is an integer from $1$ to $\min(N,r-1)$, giving exactly the range in (1).

Relabel the concentrated coordinate as the first. On $[k,k+1]$ one has $\bar g(t)=t\log b_k-a_k$. On $[0,1]$ one has $\bar g(t)=0$. Hence

$$
N\Delta_N(q)\le
\max_{\sum t_i=N}\left[t_1\log b_k-\sum_i t_i\log t_i\right]-a_k
=N\log\frac{b_k+r-1}{N}-a_k .
$$

In this display the maximum on the right ranges over nonnegative reals. It may leave the original interpolation cell.

**Sharpness without a cell assumption.** Take rewards $(\log b_k,0,\ldots,0)$. The unrestricted value is $\log(b_k+r-1)$. At integer counts the best score is $\log N+a_k/N$, since $n\log b_k-g(n)\le a_k$ for every integer $n\ge0$, and $g(n)\ge0$. Take the first count equal to $k$ and put ones on $N-k$ distinct other symbols. This attains equality. Thus each expression in (1) is an actual reward gap and cannot exceed $\max_q\Delta_N(q)$. The formula follows.

For fixed $r$ the constant is $(r-1)/(eN)+O_r(N^{-2})$. To check, write $k=N-s$ with $1\le s\le r-1$ and expand $b_k=e(k+1/2+O(1/k))$ and $a_k=k+1/2+O(1/k)$. This improves on $\log(1+(r-1)/N)$ for this problem. For $r=N=2$ the sharp constant is $\log(5/4)$, attained by odds $4:1$.

## 2 · Why the same constants work simultaneously on a line

In the fixed-basis path formula of [sampling.md, §5](sampling.md), replace each bond entropy by $H_N$. **The resulting continuous optimization equals the optimization over $N$ equally likely paths.** The paths may repeat. This statement includes arbitrary additive rewards on the transitions, even with repeated parallel transitions.

Take a law on paths, multiply its flows by $N$, and split each intermediate vertex into an entrance and an exit connected by a single counting edge. Put the floor and ceiling of its flow as bounds on that edge. Use bounds $0,N$ on the other edges. The supply and demand are $N$. The given flow is a mixture of integer flows. Indeed any fractional edge belongs to a subgraph in which each incident vertex has at least two fractional edges by integer balance. Find an undirected cycle, allowing a pair of parallel edges. Send a small signed flow around it in either direction until a next integer is reached. Both perturbations preserve balance, and the original flow is a convex combination of them. Iteration terminates because each branch reduces the number of fractional edges. An integral flow is a multiset of $N$ paths by tracing unit flows in the acyclic graph.

This rounding conserves each mean transition count and attains every expected polygonal entropy at once. The mean reward is exact. One realization scores at least the interpolated objective. Conversely the interpolant equals entropy on the grid, proving equality of optima. In particular this is a finite flow optimization for fixed bases. Replace a counting edge by $N$ parallel unit-capacity edges with rewards equal to the successive increments of its concave objective. In a maximizing flow one may always use its best increments first.

For [centered records on a line](labels.md), each side forms a chain of coarsenings. Make a layered graph from the leftmost records toward the origin and then toward the rightmost records. Each complete label is a separate central edge joining its nearest left and right records, with its own reward. Farther records are then forced. Use one dummy endpoint on an absent side. Thus even arbitrary label rewards are allowed here.

It follows for the continuous price $P$ and its sample version $P_N$, including the outer minimization over bases in the general line formula, that

$$
\boxed{0\le P-P_N\le\sum_j\ell_j C(N,r_j).}
\tag{2}
$$

This is sharp as a supremum for prescribed positive gaps and ranks. For one diagonal wire use coefficients $(1,p,\ldots,p)$ at the prime $p$ and choose $\lambda\log p=\ell\log b_k$ for a maximizing $k>0$. Adding a constant to all rewards does not affect the gap. For $k=0$ take all coefficients one. The continuous value is the two-point price, and the grid value in the displayed diagonal basis has the desired gap. Minimizing over all bases cannot make that gap smaller, and (2) prevents a larger one.

For several gaps, tensor independent diagonal wires across the adjacent sites. Each cut rank is its prescribed $r_j$. In the product basis each sequence of wire labels is a valid path and the reward adds. Optimal grid counts for all wires can be placed in the same $N$ slots in any order. The continuous price adds by multiplicativity in logarithmic units. At one prime, to have a common scale approximate each $\ell_j\log b_{k_j}$ by nonnegative integer multiples of $\lambda\log p$ as $\lambda\downarrow0$, using integer powers of $p$ as coefficients. The continuous and grid objectives vary continuously under these perturbations. Apply (2) for the other direction. This proves sharpness as a supremum, with no assertion that a common fixed scale attains it.

**Restriction on rewards.** Arbitrary costs assigned to entire paths could depend on two distant transitions jointly. Conserving mean edge flows would no longer suffice. The following test identifies that issue without any tensor assumptions.

## 3 · An integer criterion for arbitrary overlapping reports

Return to an arbitrary finite set of outcomes, with arbitrary rewards on them. Let $A$ be the zero-one matrix with one column per outcome and one row per (report, answer) pair. Its row is the indicator of the answer. Let $d_j>0$. The following properties are equivalent.

1. For every $N$ and every target law $\mu$, the minimum leakage in [sampling.md, (5)](sampling.md) for the sample menu equals the sum of the **separate** minima $\sum_j d_j\Delta_N((F_j)_*\mu)$.
2. For every $N$ and every real reward vector, the continuous optimization with all $H$ replaced by $H_N$ equals the grid optimization.
3. Every nonsingular square minor of the matrix formed by adjoining a row of ones to $A$, **using that row**, has determinant of absolute value one.

Equivalently, for each choice of a reference column, subtract it from every other column and delete the reference column. Each resulting matrix must be totally unimodular. Indeed expand the indicated minors after subtracting their own reference column. Requiring every square minor of the original $A$ to obey the test would give a different prescription.

**Proof.** Write $x=N\mu$ for the real count vector. Exact simultaneous rounding at this target is membership of $x$ in the convex hull of the integer points of

$$
\mathcal P(x)=
\{y\ge0:\ \mathbf1^{\mathsf t} y=N,\quad
      \lfloor Ax\rfloor\le Ay\le\lceil Ax\rceil\}.
\tag{3}
$$

This is exactly equality in every interpolation bound by §1. The mixture must preserve $x$, since the actual outcomes have unrestricted rewards. Hence property 1 is equivalent to such membership for all $x$. This gives property 2 by averaging any reward. At any vertex of (3), restrict to the positive coordinates. The tight equations have full column rank there, and an independent list can be chosen to include the total row. Property 3 and integer right sides force integral coordinates by Cramer's rule, so property 3 gives property 1.

Suppose property 3 fails. Write $M$ for such a square matrix of size $m$ with determinant of absolute value greater than one. Some column of $M^{-1}$ is nonintegral. Take the coordinatewise fractional parts of this column and extend by zeros to all outcomes to obtain $x$. The selected row sums are integers, including $N=\sum_i x_i$. We have $0<N<m$. At this $x$ the constraints for those selected rows are equalities. Since other columns are zero, any mixture averaging to $x$ can only use the selected columns. Invertibility forces each constituent to be $x$ itself, which is not an integer vector. This disproves property 1.

Here is also a direct reward that disproves property 2. At every measured count choose a supporting slope to the corresponding concave interpolated entropy summand. At an interior integer take a slope strictly between the two adjacent slopes. At 0 or $N$ take a finite slope strictly beyond the one-sided slope in the supporting direction. Tightness of the supporting line for any such integer forces that count to be fixed. Take the negative sum of the weighted supporting linear terms as reward on the counts and subtract a positive penalty on every column outside $M$. Equivalently multiply the resulting coefficients by $N$ for reward on probabilities. The interpolated objective is maximized at $x$, and equality requires the selected integer row counts and zero mass outside $M$. This forces $x$ uniquely. No grid point attains the maximum. This completes the equivalence.

The test gives a finite bound on the first failure if there is any. In the fractional-parts argument one can also use the negative column. The two totals add to the number of fractional coordinates, so the smaller is at most $\lfloor m/2\rfloor$. Total one is impossible. With integer zero-one row sums all positive columns on such a probability vector would agree on all selected rows, contrary to independence. Thus one may test sample sizes from two through half the number of outcomes, rounded down, for property 1.

## 4 · An obstruction at any prescribed sample size

For any $s\ge2$ use $2s-1$ outcomes in an odd cycle and a last outcome outside it. Each edge asks whether the outcome is one of its two endpoints. The first failure of simultaneous rounding is **exactly $N=s$**, attaining the preceding state bound. Failure continues for every $N\ge s$.

For failure take count $1/2$ at each cycle vertex and all remaining mass $N-s+1/2$ outside. Every edge count is one. An integer realization would have alternating counts $a,1-a$ around an odd cycle, forcing $a=1/2$. Negative answers are redundant because the total is fixed.

For minimality, suppose a vertex of (3) has fractional coordinates. Consider the graph on just those coordinates with edges the tight cycle equations between them. A tight equation cannot meet exactly one fractional coordinate. Each component is a path, possibly isolated, or the whole cycle. Each path permits one alternating perturbation, and only the single total constraint is left. Two path components give a nonzero feasible perturbation. An even number of vertices on the only path also permits one. If the sole path has odd size and there is no cycle, its fractional parts alternate $a,1-a$ and sum to a noninteger, contrary to integer total. Thus a fractional vertex requires the entire cycle, all of whose fractional parts must be one half. The outside coordinate must have fractional part one half as well. This forces $N\ge s$. In all these perturbation arguments a sufficiently small step preserves the slack inequalities and positivity of the fractional coordinates.

**The first example in bits.** With $s=N=2$ the three answers can be written as

| Outcome | First | Second | Third |
|---|---:|---:|---:|
| Outside | 0 | 0 | 0 |
| A | 0 | 1 | 1 |
| B | 1 | 0 | 1 |
| C | 1 | 1 | 0 |

At the uniform target all three answers are fair. Each can be reproduced individually with two slots. Any two distinct rows disagree in exactly two positions, so one answer must be constant in each two-slot table. The best grid entropy sum is two bits and the continuous sum three bits, already at zero reward. Mixing uniformly over the six distinct unordered pairs recovers the uniform target and has leakage exactly one bit. Each separate minimum at the target is zero. Even the sum of the three **worst-case single-report** bounds $3\log_2(5/4)$ is less than one bit. This refutes applying (2) to general triples of observations. It is an obstruction for the experiment model. It does not calculate the price of a triangle of placed tensors.

## 5 · A universal sharp bound if the number of reports may grow

For arbitrary reports a bound sharper than (4) of [sampling.md](sampling.md) uses the actual expected bias
$$
B_N(q)=H(q)-\mathbb E H(\widehat q_N),\qquad B_{N,r}=\max_{q\text{ on }r\text{ symbols}} B_N(q)
$$
of the empirical law of $N$ independent draws. The same averaging argument proves $V(c)-V_N(c)\le\sum_j d_j B_{N,r_j}$. For total weight one and at most $r$ symbols per report, $B_{N,r}$ is the **exact supremum** if arbitrarily many reports and outcomes are allowed.

To see sharpness fix $q$ and $m\ge N$. Use $m$ outcomes, zero reward and all maps from these outcomes to $r$ symbols as reports, giving each map the probability of drawing its entries independently from $q$. Discard zero weights. The resulting entropy objective is concave and invariant under all permutations of the $m$ outcomes. Its maximum is at the uniform law, with value $\mathbb E H(\widehat q_m)$. Among size-$N$ tables the best law is uniform on $N$ distinct outcomes. Indeed splitting one occurrence off a repeated entry onto an unused outcome is a convex combination of keeping and swapping those two entries of the probability vector. Concavity and symmetry permit this without loss. At such a table the value is $\mathbb E H(\widehat q_N)$. As $m\to\infty$ the gap tends to $B_N(q)$ by (4) of the sampling note applied to the empirical bias, or bounded convergence. Optimize over $q$, using continuity on the compact simplex.

The two optima answer different questions. A line permits coordinated rounding of its edge flows. For unrestricted families of observations, independent trials can be optimal in the worst case even though one may choose the best deterministic sample. Neither conclusion requires an estimate of computation time.

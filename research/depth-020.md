# Version 20 · How many comparisons, how much error, and which relations?

Proof drafts for independent review. All claims remain conjectured in the registry pending formalization. No priority claim. Sections 1–2 continue the bounded length model of [version 19](depth-019.md) §4. Section 3 treats a separate class of branching diagrams.

## 1. DEPTH-020 · A stronger obstruction to short measurements

An observer knows a combined multiset of lengths in 1 through B, split secretly into A and D. Multiplicities are unrestricted. Write

$$T(j)=\sum_{k=1}^B X_k\min(j,k),\qquad X_k=\#\{k\text{ in } A\}.$$

We want the total T(B). One query returns a scalar
$K(a,b)=T(a)+T(b)-T(a+b)$ for positive integers with $a+b\le B+d$, where $1\le d\le B$. Clip each argument at B without changing the answer. Count deterministic queries in the worst case over all combined lists and splits.

**Claim.** With m exact queries we must have $B\le d\,2^{m-1}$. Put $q=\lceil B/d\rceil$. If $\ell(q)$ is the shortest addition chain length (number of additions starting from 1, each using two earlier entries, repeats allowed), the optimum satisfies

$$1+\lceil\log_2 q\rceil\le m_*\le 1+\ell(q).$$

For the upper bound take an increasing chain ending at q. Read $T(d)=K(d,B)$, then recover $T((i+j)d)$ from the two earlier values and $K(id,jd)$. The final index qd lies in $[B,B+d)$, so clipping gives the target. For q a power of two the bounds meet.

**Proof of necessity.** Use T(1) through T(B) as coordinates. The inverse takes successive differences $s_i=T(i)-T(i-1)$, with T(0)=0, then $X_i=s_i-s_{i+1}$ with $s_{B+1}=0$. A query row is $e_a+e_b-e_{\min(a+b,B)}$. As in v19, some transcript must span $e_B$ over the rationals. For each nonspanning subset of the finite menu choose an integer null vector changing T(B), and convert to X coordinates. Choose a common baseline with every multiplicity in both parts exceeding every absolute converted entry. On this input a failing transcript would persist if its vector were added to A and subtracted from D. Induction on adaptive choices gives identical answers and different totals.

Take h independent rows spanning the target, $h\le m$. Column B is nonzero and extends to h independent columns forming Q. On the full rows the vector $T(j)=j$ for $j\le B$ gives right side $w=(a+b-B)_+$. Every solution has last coordinate B by spanning. Solving on Q with omitted coordinates zero and applying Cramer's rule gives
$B|\det Q|=|\det Q_{B\gets w}|$.

Expand w as the sum of d threshold columns $c_t=\mathbf1_{a+b\ge B+t}$ for $1\le t\le d$. **Multiply a single replacement column by −2.** Let z be its coordinate unit and let $u_j$ be the projection of $e_j$ deleting B and omitted columns, with zero at z. Each resulting row is a sum of two terms.

- On a hit take $(u_a-z)+(u_b-z)$.
- On a miss take $u_a+(u_b-u_{\min(a+b,B)})$.

Each term has at most one +1 and one −1. A square matrix of such rows has determinant 0 or ±1 by expansion along a row of support at most one, or by zero row sums when there is no such row. Multilinearity gives at most $2^h$ in absolute value. Undoing the factor of two bounds each threshold by $2^{h-1}$. Sum and use $|\det Q|\ge1$.

**Where the lower bound misses.** Exact rational enumeration gives the following finite results.

| B | d | lower bound | subsets through bound | surviving filter | minimum | chain |
|---:|---:|---:|---:|---:|---:|---|
|13|1|5|2,138,409|2,536|6|1,2,3,6,12,13|
|14|1|5|4,216,422|2,935|6|1,2,3,6,7,14|
|13|2|4|368,830|423|5|1,2,3,6,7|

A minimal spanning representation cannot have a non-target coordinate appearing in exactly one row, since that coefficient would have to vanish. After this filter, elimination tests for a pivot in the last column, equivalent to spanning the last coordinate row. The listed chains certify sufficiency. A closed formula for general parameters remains open here.

## 2. NOISE-020 · Exact worst-case error in the real relaxation

Allow arbitrary nonnegative real weights in A and D with their sum known coordinatewise. Each reply may have an adversarial additive error of magnitude at most $\epsilon\ge0$. Allow real estimates and any finite number of adaptive queries. Take worst-case absolute error over weights, combined lists and errors.

**Claim.** The minimax error is exactly $(2q-1)\epsilon$. Even the addition chain above attains it. At index i the propagated error is at most $(2i-1)\epsilon$ by induction, since a merge adds both bounds and one fresh error. Reuse of a reply requires no independence.

**Matching ambiguity.** Write $B=(q-1)d+r$, $1\le r\le d$. Define

$$g(k)=\lfloor k/d\rfloor+\min(1,(k\bmod d)/r),\qquad v(k)=2g(k)-1\quad(1\le k\le B).$$

Set v(0)=0 and extend v constantly past B. Then $v(B)=2q-1$ and every allowed query applied to v has magnitude at most one. Here are the details.

For sums up to B, $0\le g(a)+g(b)-g(a+b)\le1$. With residues u,w and $f(x)=\min(1,x/r)$, without a carry this follows from subadditivity and monotonicity of f and $f\le1$. With a carry, $f(u)+f(w)\ge1+f(u+w-d)$ by concavity, minimizing at an endpoint of the fixed-sum segment in $[0,d]^2$. The upper bound follows from $f(u)+f(w)\le2$.

For sums from B through B+d, monotonicity and the inequality at B give $g(a)+g(b)\ge q$. For the upper bound increase arguments until their sum is B+d, using g without clipping. If r=d then g is linear. Otherwise the residues sum to r or r+d. In the first case the floors sum to q and the fractions to 1. In the second the floors sum to q−1 and the fractions to at most 2. Thus $g(a)+g(b)\le q+1$. Substitution proves the query bound in both regimes.

Convert $\epsilon v$ to weights by the inverse differences in §1. Perturb a sufficiently large baseline by this vector in opposite directions in the two parts, then reverse both signs for a second input. All replies can be held at the baseline values, even adaptively. The two targets differ by $2(2q-1)\epsilon$, proving the lower bound.

**Integer caveat.** For the original integer model errors below 1/2 disappear by rounding. More generally put $e=\lfloor2\epsilon\rfloor$. The exact unrestricted minimax error with real output is half the maximum $z_B$ over integer vectors z satisfying $|K_z(a,b)|\le e$ for every query. Indeed any two inputs consistent with all replies have such a difference. Query everything and take the midpoint of the extreme feasible totals. Conversely every such difference is realized using the integer inverse and a large baseline with opposite compensation in D, answering midway. The search is finite since $|z_1|\le e$ and adjacent merges give $|z_j|\le(2j-1)e$.

The chain gives an upper bound $(2q-1)e/2$ on the error. Equality follows when r divides 2e, since $ev$ is then integral. This is a sufficient condition. The remaining cases deserve a sharper analysis. At B=8,d=1 the real error factor is 15, and for integer multiplicities at error 1/2 the exact worst-case error is 7.5 with real output.

## 3. BRANCH-020 · What survives changes of coordinates?

Take labeled lines in a vector space over a field F. Choose a specified spanning basis of lines as axes (or work in the span). Record the remaining lines as nonzero columns. Fix their support graph G, with a vertex per axis and extra column, and an edge ij for each nonzero entry $u_{ij}$. Include isolated vertices. Equivalence allows a common invertible map preserving labels and arbitrary choices of representatives.

**Claim.** A complete invariant at fixed support consists of
$\beta=|E|-|V|+c$ nonzero field elements, where c counts components. Over a finite field of size Q greater than two, exactly β queries are necessary and sufficient if each query can return one arbitrary nonzero field element and the goal is the full equivalence class.

Indeed a map preserving the labeled axes is diagonal. Thus entries can be scaled by arbitrary row and column factors. Pick a spanning forest and normalize its edges to 1 by propagating factors from a root per component. Remaining freedom scales all rows of a component by one factor and all columns by its inverse. Each off-forest edge is now invariant, equal to the alternating product around its fundamental cycle, with that edge in the numerator. The β entries can be assigned freely. This gives $(Q-1)^\beta$ classes, and a decision tree of depth m has at most $(Q-1)^m$ leaves. For Q=2 fixed support suffices. This count assumes direct access to cycle ratios. A rank-only oracle can lose the information entirely.

For example, in a plane the axes plus $(1,1),(1,\lambda)$ give one square and one ratio λ. Over the field of five elements λ=2 and λ=3 have identical subset ranks. For a graph consisting of a single hexagon the one necessary ratio uses six edges, with no square available.

**Stability for positive real entries.** Compare two configurations on the same support. Write $h_{ij}=\log(u'_{ij}/u_{ij})$. Their distance after the best rescaling is

$$\min_p\max_{ij}|h_{ij}-(p_i-p_j)| =
\max_C \frac{|\sum_{e\in C}\pm h_e|}{|C|},$$

where C ranges over simple cycles with alternating signs, and empty maxima mean zero. Summing residuals around a cycle proves necessity. For sufficiency, at proposed tolerance t use directed edges from j to i of weight $t+h_{ij}$ and i to j of weight $t-h_{ij}$. The cycle condition excludes negative directed cycles, including immediate reversals since $t\ge0$. Shortest distances from an added source with zero edges to every vertex give feasible potentials by the triangle inequality. These potentials give log row factors and negated log column factors. Two classes with adversarial log errors at most ε per entry can produce a common observation exactly when this distance is at most 2ε, by subtraction and taking midpoints.

The forest normalization and difference constraints are standard arguments. A cycle basis suffices for exact classification. For the error formula every cycle matters in principle. In a graph of three disjoint two-edge paths between the same endpoints, give the paths oriented sums 0, 4 and −4. The two cycles using the first path give normalized defects 1 and 1, while the third gives 2.

## 4. Review and next tests

Run `python3 diagnostics/tradeoff.py`. The finite checks cover the table, every ordered clipped query for $1\le d\le B\le40$ with the witness scaled by r, and all 4,096 full-support two-by-three matrices over the field of five elements. They do not prove the general statements or test the continuous distance formula.

For independent review, prioritize the determinant expansion and clipped witness inequality. Then check the adaptive and integer quantifiers. A joint next question is whether every minimum-size exact query set can be replaced at the same size by one attaining the optimal noise factor. Both sections 2 and 3 use a linear combination that cancels nuisance parameters and a matching obstruction. This shared proof pattern alone implies no general equivalence of the two models.

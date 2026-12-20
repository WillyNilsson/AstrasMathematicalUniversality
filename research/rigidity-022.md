# Version 22 · When measurement savings force growing error

Proof drafts for independent review. The determinant method builds on versions 20–21. This note gives a self-contained argument for a larger range, then studies a different observation model on branching diagrams. No claim of novelty or formal verification.

## 1. Questions and conventions

How large can the price of using the fewest measurements be? Can the design be predicted from the allowed comparisons? Does a similar conflict occur for branching configurations?

All parameters are real unless stated otherwise. One scalar reply has arbitrary additive error of magnitude at most ε. A factor F means worst-case absolute error Fε, using maximum coordinate error for vectors. Budgets are worst-case deterministic budgets, allowing adaptive choices. The shortest budget is the least permitting exact recovery when ε is zero. Compare the **best** factor at that budget with the best factor using the full menu. Repetition cannot defeat errors that repeat identically. These results concern worst cases over all inputs, with no bound on input size.

## 2. RIGIDITY-022 · Predicting the shortest designs near a power of two

As in the earlier depth model, a known nonnegative vector is split into unknown nonnegative X and Y indexed by 1 through B. Define

$$T(j)=\sum_{k=1}^B X_k\min(k,j),\qquad K(a,b)=T(a)+T(b)-T(a+b).$$

Seek T(B). Query positive integer a,b with $a+b\le B+d$, identifying swaps and identifying inputs above B with B since T is constant there. All designs below refer to these canonical pairs. Take integers $1\le d\le B$ and $h\ge1$ satisfying

$$\tfrac78 d\,2^h < B\le d\,2^h.$$

**Claim.** At least h+1 queries are necessary. The spanning sets of that size are precisely the sets consisting of one seed $(s,B)$ and the h doublings $(2^is,2^is)$ for $0\le i<h$, where

$$1\le s\le d,\qquad B\le 2^h s\le B+d.$$

Consequently a design of that size exists exactly when the interval contains such a multiple of $2^h$. Whenever it exists, the minimax factor at that budget is $2^{h+1}-1$, even with several possible seeds. The strict lower endpoint of the window is excluded. We do not claim this window is maximal.

### Linear coordinates and adaptivity

Use coordinates T(1) through T(B). The inverse takes first differences $s_i=T(i)-T(i-1)$ with T(0)=0, then $X_i=s_i-s_{i+1}$ with $s_{B+1}=0$. A query row is $e_a+e_b-e_{\min(a+b,B)}$, clipping each input at B as well. A spanning set means rows spanning $e_B$.

For each nonspanning subset of the finite menu choose a null direction changing T(B) by any prescribed large amount. For each spanning subset for which a noise lower bound is needed, choose a direction v with query magnitudes at most one on it. Start X and Y at the same constant baseline large enough to absorb every chosen perturbation in weight coordinates. Answer at that baseline. Once the transcript is determined, perturb X in opposite directions on two inputs, with Y compensating so the known sum stays fixed. Use the null direction or $\pm\epsilon v$ as appropriate. All answers and choices persist, forcing error at least half the target separation. Finiteness lets the baseline be chosen before the strategy acts. This justifies applying fixed-set lower bounds to adaptive strategies.

### The determinant argument

Take n independent rows spanning the target. Column B extends to n independent columns forming Q. Applied to $T(j)=j$ on the first B coordinates the rows return $w=(a+b-B)_+$. Every solution has B-coordinate B by spanning. Set omitted variables to zero and use Cramer's rule. With $c_t=\mathbf1_{a+b\ge B+t}$ entrywise we have

$$2B|\det Q|=\left|\sum_{t=1}^d\det Q_{B\gets -2c_t}\right|.$$

For a fixed t call pairs with indicator one hits and the rest misses. Write z for the replacement coordinate unit and $u_i$ for the ordinary unit projected to retained columns, zero for B or omitted indices. Split each modified row into two terms.

- Hits give $(u_a-z)+(u_b-z)$.
- Misses give $u_a+(u_b-u_{\min(a+b,B)})$. Either input can be put first.

Choosing one term per row gives determinant 0 or ±1. Each term has at most one +1 and one −1, so expand along a row of support at most one, or use zero row sums when none exists. Multilinearity gives $2B\le d2^n$, hence $n\ge h+1$.

Now n=h+1. For **each** admissible Q there is a threshold t for which the absolute determinant exceeds $(7/8)2^n$ by averaging. At that threshold fewer than $2^n/8$ labeled choices give zero, in every ordering of miss inputs. The threshold may depend on Q.

### Why all active indices must double

Call an ordinary index $j<B$ active if its column is nonzero. Any such column can be retained together with B. A combination giving the target evaluates to zero on it and to one on B, so the two nonzero columns are independent.

Fix Q and a threshold as above. Two distinct misses cannot share an input. Put that input first in each and at least a quarter of choices have identical rows. Two distinct hits cannot share an input either, since the two corresponding terms would both be $u_i-z$. These arguments include projected zero units.

Suppose j is the **smallest active index lacking a doubled row** $(j,j)$. Choose Q retaining j and take its good threshold. At most one miss and one hit take j as input. Each occurrence of j as an ordinary output comes from a miss summing to j. Such a pair must be equal. Indeed, if $a<b$ and $a+b=j$, the smaller input a is active, so $(a,a)$ is present by minimality. Since $2a<j<B$, that row is another miss sharing a. Thus at most one output row involves j.

In total at most three rows involve j. In each, at least one of the two terms avoids column j since $(j,j)$ is absent. Choosing those terms leaves a zero column in at least one eighth of all choices, a contradiction.

### Why a single chain remains

Every active index has a doubled row. There are at least n−1 active indices by rank. All n rows cannot be doubles, since the smallest input would occur in only one row, forcing its coefficient to vanish in the target representation. That contradicts the lower bound on n. Hence exactly one row is not doubled.

Fix a good threshold again. If this exceptional row uses two distinct ordinary inputs, their doubles must both have the opposite hit/miss status from the row to avoid sharing. But the sum of the inputs is the average of their doubled sums. This is impossible. The row therefore has form $(s,B)$ with $s\le d$.

Every active index other than s must occur as an output of a double, or it occurs only in its own row. Following predecessors downward leads to s, hence the h active indices are consecutive doublings from s. The last double must reach B or higher, since otherwise its output is another active index. The cap gives the upper endpoint. Conversely any listed seed is legal, all intermediate indices are below B since $d<B$, and $K(s,B)=T(s)$ starts the reconstruction.

### Sharp error at the shortest budget

Doubling transforms an error factor f into at most $2f+1$, starting at 1. To attain the matching lower bound on each design assign $v_{2^is}=2^{i+1}-1$ for $0\le i<h$ and $v_B=2^{h+1}-1$, setting unused coordinates to zero. The seed evaluates to 1 and every double to −1, including a clipped last step. Apply the baseline argument.

## 3. GROWTH-022 · An unbounded additive penalty at fixed d

Take $d=16$, $B=15\cdot2^h$ and $h\ge5$. The only feasible seed at the shortest budget is 15. With the full menu the factor is exactly $2B/16-1$. Indeed read $T(16)$ and use an addition chain to $B/16$, subtracting one K reply per addition. Induction gives factor at most $2i-1$ at index $16i$. For the reverse inequality set $v_j=2j/16-1$ for $1\le j\le B$. A row evaluates to $2(a+b-B)_+/16-1$, in the interval from −1 to 1.

| h | B | Shortest budget | Shortest factor | Full factor | Extra factor |
|---:|---:|---:|---:|---:|---:|
| 5 | 480 | 6 | 63 | 59 | 4 |
| 6 | 960 | 7 | 127 | 119 | 8 |
| 8 | 3,840 | 9 | 511 | 479 | 32 |
| 12 | 61,440 | 13 | 8,191 | 7,679 | 512 |

The difference is $2^{h-3}$ and the ratio tends to $16/15$. This answers the additive question for general depth menus with a fixed precision allowance. It leaves open unbounded relative loss in the depth model and unbounded additive loss with d fixed specifically at 1. The proof uses real weights.

## 4. STRETCH-022 · Branching geometry and graph distances

Consider a plane with two labeled axes and n extra labeled lines of positive slopes $\exp(x_i)$. A common axis-preserving change taking one such configuration to another shifts every log slope by the same constant. The log of a ratio is $x_i-x_j$, an invariant of the two lines and axes. Fix a connected simple graph G on the extra lines. Allow noisy **log-ratio** queries only on its edges. The target is the vector of all G-edge log ratios. This is a specified observation model, different from noisy matrix entries in v20. Even if G is a cycle, the full target determines the diagram up to the stated equivalence.

**Claim for coordinate estimates.** At budget k the optimal factor is

$$\min_{H\subseteq G,\ |E(H)|\le k}\ \max_{ij\in E(G)} \operatorname{dist}_H(i,j),$$

where H uses all vertices and disconnected distances are infinite. This is the graph spanner problem, with tree stretch at the minimum budget n−1.

Sum signed replies on shortest H-paths for the upper bound. For the lower bound give zero replies and let H be the set actually queried. For a worst edge ij take $x_v=\pm\epsilon\operatorname{dist}_H(i,v)$ with one common sign. Every queried difference can be hidden, and the two targets on ij are separated by twice the claimed error. When disconnected, translate a component arbitrarily. The proof allows the output coordinates to be estimated separately.

**Cycles.** For the n-cycle, n−1 measurements leave a path and factor n−1. All n give factor 1. One extra query removes an arbitrarily large relative penalty. For the complete graph a star gives 2 and any missing edge costs at least 2, showing how the permitted comparisons change the answer.

**Requiring a consistent output.** Orient the cycle cyclically. The true edge vector sums to zero, and this condition suffices for realization by log slopes. With n−1 queries fill in the missing edge by the negative sum, still optimal at factor n−1. With all n the optimal consistent factor is $2-2/n$. Subtracting the mean of the replies attains it by the triangle inequality. For the lower bound give the constant reply $(1-2/n)\epsilon$ on each edge. For each j a possible truth has entry $(2-2/n)\epsilon$ at j and $-2\epsilon/n$ elsewhere. Every consistent estimate has some nonpositive entry, so choosing j there proves the bound. The relative penalty is exactly n/2 even with consistency.

## 5. Common mechanism and review

For a fixed set of real linear observations, the best scalar error factor is the minimum sum of absolute coefficients representing the target. The triangle inequality gives sufficiency. Finite-dimensional linear programming duality gives the matching maximum target on directions with observed magnitudes at most one. A target outside the span has unbounded ambiguity. This applies to arbitrary real parameters or to the large-baseline split model above. For separate coordinate estimates take the largest such cost on the same measurement set. A joint consistency constraint may change it, as the cycle illustrates.

The common optimization is choosing few rows while keeping reconstruction coefficients small. In the depth window the determinant forces doubling. In branching the graph controls detours. These examples do not establish a universal growth rate.

Run `python3 diagnostics/rigidity.py`. The finite checks enumerate seven small menus through h+1 queries, discarding subsets with a private ordinary column before rational elimination. This is safe for minimum spanning sets, whose coefficients must all be nonzero. Other checks cover the two constructions for h=5 through 40 and cycle errors at cube vertices with matching lower examples for n=3 through 12. They do not prove the parameterized statements. Review the dependence of the threshold on the retained columns, the least missing double, and the distinction between coordinate and consistent estimates first.

# Version 40 · Detector budgets, bounded noise and motion with faulty readings

Research draft for independent review, following [v39](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/23). These are model-specific results. The exact algebraic result uses the v39 reduction, and the metric and motion arguments are independent of it. Standard inputs include polynomial interpolation, the minimum-distance criterion, observability rank and deterministic bounded-error estimation. No novelty, engineering deployment or formal certification claim.

## 1. BUDGET-040 · Trading detector dimension for reliable inputs

Use the top-degree setting of v39. Over a field k, write the dual of the source as $U=\bigoplus_i W_i^{m_i}$ with pairwise nonisomorphic indecomposable types. Fix one finite-dimensional coefficient module N. One input is an R-linear map $u:U\to N$ and a packet gives the whole labelled response. In the v39 trace calculation the unknown is any linear functional on $\operatorname{End}_R(U)$ and the packet gives its evaluations at $vu$ for all return maps $v:N\to U$. This uses the full space of unknowns and arbitrary permitted choices of u.

Let h be the number of inputs, b the maximum number of arbitrary packet replacements and s the maximum number of flagged erasures. Write $r=h-2b-s$. For nonzero U, if $r\le0$ uniform recovery is impossible. Otherwise, when k has at least h elements, the minimum coefficient dimension is

$$\boxed{\sum_i\lceil m_i/r\rceil\dim_k W_i}.$$

Proof. For clean inputs $u_j$ the products $vu_j$ span the endomorphism space exactly when they span the identity, by postcomposition. This means the stacked map into copies of N has a left inverse. In particular U must split off $N^r$ for r clean readings to suffice. This is equivalent by Krull–Schmidt to at least $\lceil m_i/r\rceil$ copies of each type in N.

For any fixed robust plan every r-subset must suffice. Otherwise two possible inputs agree on that subset and the remaining places can be split between erasures and the two error budgets. The same lower bound holds with deterministic feedback. Erase the first s requests and give zero on the next r. If these cannot separate, take a nonzero alternative consistent with the zeros. Give that alternative's answers on the next b adaptive requests and zero on the last b. Both possibilities fit. For $r\le0$ erase up to s requests, then split the at most $2b$ survivors between two possibilities.

For attainment choose r clean inputs $u_0,\ldots,u_{r-1}$ from a splitting. Query $\sum_{j=0}^{r-1} t^j u_j$ at h distinct field elements t. Responses are a vector polynomial of degree below r. Distinct possibilities differ in some coordinate polynomial and coincide on at most $r-1$ readings. Thus distance is at least $2b+s+1$. The argument charges faults per packet, assumes exact good readings and says nothing about the numerical conditioning of interpolation.

**Example and limitation.** In v39's example with four copies of dimension three and two copies of dimension one, take six queries. With one bad packet, r is four and dimension four suffices. With two bad packets r is two and the minimum is seven. With two bad packets and one erasure r is one and the minimum is fourteen. A small field can obstruct equality. Over the binary field take U two copies of a one-dimensional simple module, h=4, b=1, s=0. A single copy in N would need four binary row vectors every two of which are independent. There are only three nonzero directions. Two copies work by repeating the identity. The diagnostic enumerates all 256 ordered four-row menus in the one-copy case.

## 2. WIDTH-040 · What replaces exact separation when every reading can drift?

Fix a list of h predicted outputs $F_j(x)$ in real normed spaces for a state x. At each good reading the error norm is at most $\epsilon$. Additionally b arbitrary replacements and s erasures are allowed. Assume $r=h-2b-s>0$. Define

$$\Delta_r(x,x')=\min_{|J|=r}\max_{j\in J}\|F_j(x)-F_j(x')\|.$$

Two states explain at least one common record exactly when $\Delta_r\le2\epsilon$. Necessity follows because at least r readings are good for both. Conversely take midpoints on r close readings, erase s other positions and copy each candidate on b of the remainder. This works even when no derivatives exist.

For a real quantity $g(x)$ the exact worst-case absolute error of the best estimator is

$$\frac12\sup_{\Delta_r(x,x')\le2\epsilon}|g(x)-g(x')|.$$

Any estimator faces both states on the same record. Conversely output the midpoint of the infimum and supremum of g over the states fitting that record, whenever the width is finite. A disconnected feasible set is allowed and the estimate need not be feasible. The conclusion concerns scalar losses. Separate coordinate midpoints also give simultaneous coordinate bounds, without asserting a Euclidean minimax result.

For linear measurements of an unrestricted finite-dimensional real unknown, use $\alpha_r=\min_{\|z\|=1}\Delta_r(z,0)$. A fixed plan separates exactly under the fault budget iff $\alpha_r>0$, by compactness. Its maximum ambiguity diameter at noise $\epsilon$ is $2\epsilon/\alpha_r$ by homogeneity. If $\alpha_r=0$ a whole line is invisible on r coordinates. This connects the exact budget with stability but requires specified norms and scales. A dimension count alone cannot guarantee conditioning, since rescaling all outputs changes $\alpha_r$.

## 3. POWER-040 · Nonlinear state transitions and sensor response

Consider a discrete system with real position p and hidden constant parameter u,
$$p_{t+1}=p_t+u^a,\qquad u_{t+1}=u_t,\qquad F_t=(p_t)^c,$$
where a and c are positive odd integers. Write physical velocity $v=u^a$ and initial position $x=p_0$. The clocks $0\le t_0<\cdots<t_{h-1}$ are fixed. Use the same error model on the scalar sensor output. Assume $r\ge2$, put $q=r-1$ and define

$$L=\min_{0\le i<h-q}(t_{i+q}-t_i),\qquad \delta=\epsilon^{1/c}.$$

L is the shortest span of any r sample times. The exact minimax radii are

$$R_v=2\delta/L,\qquad R_u=(2\delta/L)^{1/a},\qquad
R_x=\delta\max_i\frac{t_{i+q}+t_i}{t_{i+q}-t_i}.$$

For an odd power c, among pairs a fixed distance apart the smallest output gap occurs at opposite arguments, by centering the pair at zero (differentiate with respect to the center). Hence a gap at most $2\epsilon$ implies input gap at most $2\delta$, sharply. For two feasible trajectories this applies at r common good times. At their endpoints l and w the position difference is bounded by $2\delta$. Subtraction bounds the velocity difference by $4\delta/(w-l)$. Linear extrapolation to time zero bounds the initial-position difference by $2\delta(w+l)/(w-l)$. For nonnegative times both maxima are attained among consecutive r-subsets, since extending an interval can only decrease the respective ratios. Applying the same odd-power inversion to the velocity difference gives the bound for u.

For sharpness on a chosen window take the two opposite trajectories with one running linearly from $-\delta$ to $\delta$ over the window and the other its negative. Both can give zero readings throughout the window. Choose opposite real roots for u. Apply §2 to the remaining times. Optimizing each coordinate separately gives the equalities. With only one common good time there is no uniform velocity bound for unrestricted states.

**Implications.** For $a=c=3$ the worst uncertainty of u scales as $\epsilon^{1/9}$ at fixed L, despite exact identifiability at zero noise. Both nonlinearities are invertible reparametrizations here. This does not treat arbitrary nonlinear or chaotic dynamics. For even c, opposite trajectories give identical readings even with zero noise. For even a the signs of u cannot be identified. No physical comparison of sensor units across different exponents is intended.

## 4. MOTION-040 · Independent benchmark and a scheduling rule

**Comparison.** Recover initial position and velocity from six positions at distinct integer times from 0 to 15. Use the same constant-velocity system, measurement units, good-reading tolerance $1/8$ and at most one arbitrary bad reading for every plan. Compare uniform spacing with the plan maximizing L. Test all schedules by a separate direct optimization of the two-state ambiguity constraints. The initial-position comparison was added after the velocity check. A discrepancy in predicted radii or a strictly better velocity schedule would fail the check. The transition law is given, not learned.

**General integer design.** For h distinct integers in $[0,T]$ with $T\ge h-1$, put $d=\lfloor(h-1)/q\rfloor$. The greatest possible L is
$$L_* = q+\left\lfloor\frac{T-(h-1)}d\right\rfloor.$$
Indeed the $h-1$ consecutive gaps each cost at least one unit. There are d disjoint blocks of q gaps, each requiring $L-q$ extra units. Conversely put the indicated floor number of extras into every qth gap, numbering from one. Every q consecutive gaps contain one such gap. Unspent time is allowed. In this family the optimum is the same for any of the odd-power velocity or hidden-parameter objectives.

**Rank and error measure different properties.** For $a=c=1$ the classical sampled observability rows are $(1,t)$. Every pair of distinct rows has nonzero determinant. Both schedules meet the rank criterion, even after retaining just four rows. The bounded-error calculation distinguishes them.

| Times | L | Worst velocity error | Worst initial-position error |
|---|---:|---:|---:|
| 0, 3, 6, 9, 12, 15 | 9 | 1/36 | 7/24 |
| 0, 1, 2, 13, 14, 15 | 13 | 1/52 | 17/104 |

The second plan reduces the respective radii by $4/13$ and $40/91$ (about 30.8% and 44.0%). It is the unique velocity optimum and one of 56 position optima. These percentages concern worst-case error. There is no random noise law or average-case claim. With neither faults nor erasures, both span all 15 time units and tie for velocity. With process drift or a different loss the best plan may change.

**Independent check.** For every one of the 8,008 schedules, the separate program enumerates possible sets of four common good times and intersects the strips $|\Delta x+t\Delta v|\le1/4$. It solves all pairs of boundary equalities with both signs and checks feasibility at every retained time. The polygons are bounded because the retained rows span the plane. Coordinate extrema occur at vertices. Taking half the largest gaps gives the two radii without using the shortest-span formula or its optimizing construction. This shares the observation model and two-state principle with the proof. It is an independent calculation, not external review.

A second diagnostic actually estimates velocity by omitting each possible bad reading, intersecting pairwise slope intervals and taking the midpoint across feasible omissions. For a fixed slope the allowed intercept intervals share a point exactly when they intersect pairwise. It tests 768 endpoint-noise and large-fault combinations across the two schedules. Their maxima are below the true worst cases. Separate opposite-trajectory witnesses attain the sharp linear bounds and check nonlinear compatibility for the cubic sensor. A further 54 window tests iterate the odd-power dynamics directly for exponents 1, 3 and 5, using rational witnesses with window-dependent noise levels. The finite tests also cover 220 small scheduling problems, interpolation minors and the binary obstruction. They do not prove the general results.

Run `python3 diagnostics/check_motion40.py` and `python3 diagnostics/crosscheck40.py`. Review the packet budget proof, scalar midpoint convention, odd-power sharpness examples and integer schedule optimization separately.

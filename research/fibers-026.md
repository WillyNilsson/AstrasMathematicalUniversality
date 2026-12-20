# Version 26 · Shared replies, adaptive decisions and the cost of describing depth

Proof drafts for independent review. The first two sections use standard decision trees, set systems and inverse images. Section 3 gives a counting argument for the depth model. No formal verification or priority claim.

## 1. REPLIES-026 · An exact finite test for adaptivity

Let X be a finite nonempty state space, t a real target on X, and the menu a finite nonempty set of sensors. Each sensor i permits a nonempty set of replies at each x. An adversary can choose any permitted reply on every call, with the same underlying state throughout. There is no cross-call noise constraint. Strategies are deterministic and the loss is worst-case absolute error.

For each reply take its **fiber**, the set of states that could give that reply. Keep only the inclusion-maximal nonempty fibers of sensor i in a family $H_i$. Even with infinitely many replies these families are finite. A set of states shares a possible reply exactly when it lies inside one member. Hence one can equivalently use the downward closure of the family.

For a nonempty candidate set C put $r(C)=(\max_C t-\min_C t)/2$. The midpoint is optimal. Set $V_0(C)=r(C)$. Then

$$V_{k+1}(C)=\min_i\max_{F\in H_i,\ C\cap F\ne\varnothing} V_k(C\cap F).$$

This is exactly the minimax adaptive error. Induct on the remaining budget. The first measurement selects i, the reply restricts the state, and the continuation can be chosen separately for each reply. A feasible sequence always has at least one common underlying state. Values are monotone under enlarging C, so dropping contained fibers is harmless. Allowing early stopping does not change the result since a reply may be ignored.

For each pair x,y let $D(x,y)$ be the set of sensors for which no fiber contains both. The fixed-design error is

$$U_k=\tfrac12\min_{|S|\le k}\max_{x,y:\ S\cap D(x,y)=\varnothing}|t(x)-t(y)|.$$

Indeed a pair can share a full fixed transcript precisely when each queried sensor admits a common reply. At tolerance a, fixed recovery is possible iff k sensors hit every D for pairs with target gap greater than 2a. Adaptive recovery is possible iff $V_k(X)\le a$. Thus these are exact finite tests for strict advantage. They can be exponential in the state count. The criterion applies to finite state spaces.

### Equal pair data, different adaptive budgets

Take n at least 3 states, target the state label, and require exact recovery. For each unordered pair i,j provide a sensor with two fibers $X\setminus\{i\}$ and $X\setminus\{j\}$. This sensor separates exactly that pair. Add one more sensor with either

- **System A** — every two-element set as a fiber, or
- **System B** — the single fiber X.

The added sensor separates no pair in either system. Every fixed design therefore has the same error in both systems for every scalar target. Exact identification takes all $\binom n2$ pair sensors when fixed in advance.

In A, query the added sensor then the sensor for the returned pair. Two calls are necessary and sufficient. In B, whenever two or more candidates remain, query a pair of them to remove one. No query can force the removal of more than one, giving exactly n−1 calls. Thus equal pair data can hide an arbitrarily large difference in adaptive budgets.

**A useful boundary.** If the permitted replies of each state to a given sensor are closed bounded real intervals, every pairwise intersecting finite family has a common point. Compare the largest left endpoint with the smallest right endpoint. The same holds for axis-aligned boxes coordinatewise. Therefore in those models the maximal fibers are exactly the maximal cliques of the pairwise overlap graph. Pair data then determine even the adaptive value. This does not imply equality of adaptive and fixed budgets. The example above uses general set-valued replies.

## 2. TRANSFER-026 · What survives transformations?

For a map $f:X\to Y$ before a sensor on Y, the common-reply family transforms as

$$f^*H=\operatorname{Max}\{f^{-1}(F):F\in H\},$$

where Max deletes empty and strictly contained sets. If $g:Y\to Z$, then $(g\circ f)^*H=f^*(g^*H)$. Ordinary inverse images compose and preserve inclusion, so deleting smaller sets between steps loses nothing. A bijective relabeling preserves the game when the target is transported too. For a finite state space with no cross-call noise constraint as in §1, equality of these families sensor by sensor preserves every value in §1 for every target, budget and initial candidate set.

**Completeness for a specified class of experiments.** Two sensors have identical maximal families iff they are interchangeable in all tests of the following kind. Restrict to a nonempty prior C, use the sensor first, then allow one choice from an arbitrary finite menu of deterministic follow-up sensors, and test exact state identification.

Sufficiency follows by the same continuation argument. For necessity take a set C sharing a reply in the first system but not the second, swapping names if needed. Such a set exists if downward closures differ and has size at least two. For every proper subset S of C choose a deterministic sensor injective on S but noninjective on C. For nonempty S, merge one outside element with an element of S and leave all others distinct. For empty S take a constant. With the second system the reply always leaves a proper subset, so the corresponding sensor finishes. In the first system some reply leaves all C, and none of the follow-ups suffices. This proves completeness with the stated freedom of prior and follow-up. It does not assert necessity for one fixed target and menu.

**Output processing needs extra information.** If a deterministic map merges reply labels, take the union of the original labeled fibers in each output class before applying Max. Unlabeled maximal families alone do not generally suffice. For example, on three states start with a bijective labeled sensor and merge reply labels 1 and 2. Swapping the labels of states 2 and 3 before this operation changes which states are merged while leaving the original maximal family unchanged. Merging replies cannot improve optimal error since an observer of raw replies can simulate the merging.

This distinguishes passing information through a map before a sensor, using a sensor as a decision step, and merging its replies afterward. In the real linear depth model the common baseline below already gives the full adaptive lower bound. The finite game is not applied by discretizing those real weights.

## 3. COUNT-026 · The typical number of extra depth queries

A known nonnegative vector splits into unrestricted nonnegative real weights X and Y on lengths 1 through B. Write $T(j)=\sum_i X_i\min(i,j)$. Seek T(B) from comparisons $K(a,b)=T(a)+T(b)-T(a+b)$ with positive integer inputs, $a+b\le B+d$, $1\le d<B$. Clip all indices at B. The minimum noiseless worst-case query budget is m. Put $h=\lceil\log_2(B/d)\rceil$, so $d2^{h-1}<B\le d2^h$. All logarithms below are base two.

**Proposed result.** For any sequence of integers $d=d(h)\ge1$ with $\log(d+1)=o(h)$, the fraction of B in the indicated interval satisfying

$$m-h=\Theta\!\left(\frac{h}{\log h+\log(d+1)}\right)$$

tends to one as h grows, with absolute implied constants. In particular at fixed d the typical extra cost is of order $h/\log h$. The upper bound holds throughout the interval. The relative error at that support remains a separate question.

### A. Measuring how many rows are genuine doubles

Use coordinates T(1) through T(B). Their inverse takes first differences followed by adjacent slope differences, with initial T(0)=0 and terminal slope zero. Query rows are $e_a+e_b-e_{\min(a+b,B)}$. The minimum budget is the least size of a set spanning $e_B$. For necessity choose for each nonspanning subset a null vector changing the target. For unit-error lower bounds one can likewise preselect one dual witness per subset. There are finitely many subsets. Take both parts of the split large enough to absorb every perturbation after conversion to weight coordinates. Answer at this common baseline, then shift X oppositely to Y in either direction for the chosen transcript. This preserves the known sum and shows that adaptive selection cannot evade the span test. For a fixed independent spanning set the unique coefficients c representing the target have unit-error factor $F=\sum|c_i|$. The triangle inequality gives sufficiency and independence permits a direction realizing the coefficient signs on all rows, proving necessity by the baseline argument.

For a minimum set every coefficient is nonzero and rows are independent. Let u count rows with unequal inputs. At least one such row occurs since otherwise the smallest input would occur in only one row. Set $D=m-u$, $\lambda=\sqrt{13}/2<2$. We claim

$$B/d\le F\le 4u\,2^D\lambda^{u-1}.$$

For the lower bound evaluate the formula at $T(j)=j$. Each reply is $w=(a+b-B)_+\le d$, and the target is B.

For the upper bound project the m rows to ordinary columns (indices below B). Their rank is m−1 since projection kills exactly the target direction in their span. Retain all D columns corresponding to doubled inputs. They are independent on the doubled rows by triangularity with diagonal 2. Extend them to a basis of m−1 ordinary columns and append B. This square matrix is nonsingular because the target representation annihilates the ordinary columns and evaluates to one on column B.

By Cramer's rule each coefficient on an unequal row is bounded in magnitude by the ordinary determinant obtained by deleting that row, since the denominator is a nonzero integer. Eliminate all D doubled pivots. A doubled row substitutes $e_i=e_{2i}/2$ with clipped or omitted ordinary units treated as zero. Each unit becomes zero or a single remaining unit scaled by a nonnegative power of 1/2. Strictly increasing indices ensure termination. Each surviving unequal row is a sum of two such positive terms minus one such term. If the two positive terms occupy different coordinates, their squared norm is at most 2. If they coincide, at least one was scaled by at most 1/2 because the original inputs differed. The squared norm is then at most $9/4$. Subtracting a nonnegative term of norm at most one adds at most one to the squared norm. Hence each residual row has norm at most λ. Hadamard's inequality bounds the minor by $2^D\lambda^{u-1}$, including an empty residual determinant.

Let P and E be the sums of absolute coefficients on doubled and unequal rows respectively. In the ordinary columns the leading doubled terms have total norm 2P in the sum of absolute coordinates, because the doubled inputs are distinct. All remaining terms can cancel at most P+3E. Thus $P\le3E$, proving the claim.

Taking logarithms gives

$$m-h\ge u\log(2/\lambda)-\log u-O(1).$$

In particular many unequal rows force extra measurements. The coefficient norm also gains an exponentially decreasing factor $(\lambda/2)^u$ compared with the crude scale $2^m$, up to a linear prefactor.

### B. A short description determines the depth

Form a graph on the active ordinary indices. For each doubled input i draw an edge to 2i if $2i<B$, and otherwise mark a terminal comparison to B. Ignoring terminal marks, this is a disjoint union of increasing paths, including isolated vertices. The start of every path must occur in an unequal row. Without this, it either occurs only in its own double, impossible for a minimal representation, or is inactive. Thus there are at most 3u paths.

Encode their lengths in vertices, whether each ends in a terminal comparison and its overflow w if so. For each unequal row encode its two inputs and clipped output by path label and offset, or a special B label, and record w. Every unmarked double has zero overflow. This recovers the abstract row matrix on active columns and the distinguished B column, without the numerical indices. It also recovers the vector w. The matrix determines c uniquely. Since $B=c^Tw$, the code determines B itself. It need not determine all original indices.

For fixed h,d all minima satisfy $m\le 2h+1$ by reading T(d) and using binary doubling and increments to $q=\lceil B/d\rceil$. The final index qd lies in $[B,B+d]$ and earlier indices are below B. The code has $O(u)$ integer fields of size $O(h+d+1)$, since there are at most 3m ordinary vertices. Include the counts of paths and rows. Consequently at most

$$2^{C U(\log(h+1)+\log(d+1))}$$

different depths in this interval can have a minimum design with $u\le U$, for an absolute C and $U\ge1$. Choosing U the floor of a sufficiently small positive constant times $h/(\log(h+1)+\log(d+1))$ makes this at most $2^{h/2}$. There are $d2^{h-1}$ candidate depths. In the stated regime U tends to infinity. Outside a vanishing fraction, **every** minimum design has $u>U$. Part A now proves the lower bound.

### C. Matching upper order

Two constructions suffice. For large h precompute T(id) for all positive digits $i<2^b$ by increments, $b=\lfloor(\log h)/2\rfloor$. Scan q in base $2^b$, using b doublings and at most one digit addition for each subsequent digit. At most h doublings are needed since q has at most h+1 bits. Total cost is $h+O(h/\log h)$.

For the second construction take $b=\min(h,\lfloor\log(d+1)\rfloor)$ and round B upward to a multiple W of $2^b$. Then $B\le W\le B+d$ and $W\le d2^h$. Start from the leading seed $\lfloor W/2^h\rfloor$, using $K(s,B)=T(s)$ for a positive seed s and the known zero otherwise. Scan the h remaining bit positions downwards, doubling once per position and adding the block digit at its low position. The lowest b bits are zero. Blocks of width b above them, with a possibly shorter top block, have digits at most d. Each nonzero digit costs at most one seed and one merge. Skip zero operations. The last b steps are doublings, so the previous index is at most $W/2\le B$. This costs at most $h+1+2(\lceil h/b\rceil-1)$. Taking the better bound proves the stated upper order.

### D. What remains open

For the unrestricted error factor $F_*$, the direction $v_j=2j/d-1$ gives $F_*\ge2B/d-1$ since each reply has magnitude at most one. For any minimum design the estimate in A therefore gives

$$F/F_*\le \frac{4u\,2^{m-u}\lambda^{u-1}}{2B/d-1}.$$

This couples the excess budget and the number of unequal rows. The order estimates alone do not give enough control of their constants to prove a uniform ratio. In particular, growing excess does not imply growing relative error. A proof based solely on a bounded excess $m-h$ cannot cover typical fixed-d inputs.

## 4. Review and checks

Run `python3 diagnostics/fibers.py`. The finite checks compare both adaptive games for n=3 through 9, test successive inverse images on small labeled maps, and enumerate selected depth subsets with exact rational elimination. The private-column filter discards subsets that cannot be support-minimal. For independent full-support representations the checks verify the coefficient estimate by squaring, and test that no code encountered determines two depths. Finite tests cannot establish the counting limit. Review the pivot projection, the code's terminal marks and the quantifiers in the typical-depth claim first.
